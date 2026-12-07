module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Balcerzak, Tomasz Natkaniec, Piotr
   Szuca, "Point-set games and functions with the hereditary small oscillation property",
   arXiv:2405.15263, https://arxiv.org/abs/2405.15263. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Oscillation
public import Mathlib.Data.List.TFAE
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import Mathlib.Topology.Order.Real
public import Papers.arxiv_2405_15263.Games

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.UniformSpace.Real

/-!
# Hereditary Continuous Restriction, Small Oscillation, and Determinacy of Point-Set Games

This module formalizes Section 3 ("Functions with the hereditary small oscillation property on
large sets") of Marek Balcerzak, Tomasz Natkaniec, and Piotr Szuca, *Point-set games and
functions with the hereditary small oscillation property* (`arXiv:2405.15263v2`), in Lean with
standard axioms.

For a real-valued function `f : X → ℝ` and a family `S` of subsets of `X`, we relate Mathlib's
pointwise oscillation `oscillationWithin f A x` (`ℝ≥0∞`) to metric-ball image diameters and
continuity on `A`, introduce dense set families (`IsDenseFamily`), the hereditary continuous
restriction property (`HasHCRP`, `FamilyHasHCRP`), and the hereditary small oscillation property
(`HasHSOP`, `FamilyHasHSOP`), and establish the equivalence between `HasHSOP S f` and winning
strategies in `G_1(S, f)` and `G_{<ω}(S, f)` when `S` is a dense family of nonempty closed subsets
of a complete metric (or completely metrizable) space.

## Main declarations

* `Papers.«arxiv-2405.15263».oscillationWithin_eq_iInf_ediam_ball`,
  `tendsto_ediam_ball_oscillationWithin`, `continuousOn_iff_forall_oscillationWithin_eq_zero`,
  `oscillationWithin_mono_set`, `oscillationWithin_congr_nhds`,
  `oscillationWithin_le_ediam_image`, `oscillationWithin_le_of_forall_abs_sub_le`,
  `oscillationWithin_lt_of_forall_abs_sub_le`, `oscillationWithin_eq_zero_of_forall_pos_lt`:
  metric-ball limit/infimum formulas, continuity characterization, monotonicity, localization, and
  diameter bounds for `oscillationWithin`.
* `Papers.«arxiv-2405.15263».IsDenseFamily`, `isDenseFamily_iff_ball`, `HasHCRP`, `HasHSOP`,
  `hasHSOP_iff_ball`, `FamilyHasHCRP`, `FamilyHasHSOP`, `HasHCRP.hasHSOP`,
  `FamilyHasHCRP.familyHasHSOP`, `hasHCRP_iff_of_coinitial_subset`,
  `hasHSOP_iff_of_coinitial_subset`: dense set families, hereditary continuous restriction and
  small oscillation properties, and coinitial-subfamily invariance.
* `Papers.«arxiv-2405.15263».not_hasHSOP_imp_hasWinningStrategyIG1`,
  `HasWinningStrategyIIG1.hasHSOP`, `HasHSOP.hasWinningStrategyIIG1`,
  `hasHSOP_iff_hasWinningStrategyIIG1`, `not_hasHSOP_iff_hasWinningStrategyIG1`,
  `isDeterminedG1_of_isDenseFamily`, `theorem_3_1`, `hasHSOP_iff_hasWinningStrategyIIGFin`,
  `not_hasHSOP_iff_hasWinningStrategyIGFin`, `isDeterminedGFin_of_isDenseFamily`,
  `tfae_hasHCRP_hasHSOP_winningStrategyG1`: topological Player I winning-strategy construction when
  `HasHSOP` fails, complete-metric Player II winning-strategy construction from `HasHSOP`,
  determinacy of `G_1(S, f)` and `G_{<ω}(S, f)`, and equivalence with `HasHCRP`.
* `Papers.«arxiv-2405.15263».hasHSOP_and_determined_of_dense_closed_coinitial`,
  `hasHSOP_and_determined_of_dense_closed_coinitial_completelyMetrizable`,
  `hasHSOP_and_determined_of_isDenseFamily_completelyMetrizable`: coinitial dense closed subfamily
  transfers on complete metric spaces and completely metrizable spaces.
* `Papers.«arxiv-2405.15263».closedPosIntervals`, `isDenseFamily_closedPosIntervals`,
  `dirichletIndicator`, `not_hasHSOP_closedPosIntervals_dirichletIndicator`,
  `hasWinningStrategyIG1_closedPosIntervals_dirichletIndicator`: concrete witnesses on `ℝ`
  inhabiting both branches of the game characterization.

## Source correspondence

* Oscillation recall and continuity characterization (lines 274–278):
  `oscillationWithin_eq_iInf_ediam_ball`, `tendsto_ediam_ball_oscillationWithin`,
  `continuousOn_iff_forall_oscillationWithin_eq_zero`, `oscillationWithin_mono_set`,
  `oscillationWithin_congr_nhds`, `oscillationWithin_le_ediam_image`,
  `oscillationWithin_le_of_forall_abs_sub_le`, `oscillationWithin_lt_of_forall_abs_sub_le`,
  `oscillationWithin_eq_zero_of_forall_pos_lt`.
* Dense families, `HCRP`, `HSOP`, and `(i) ⇒ (ii)` (lines 280–296): `IsDenseFamily`,
  `isDenseFamily_iff_ball`, `HasHCRP`, `HasHSOP`, `hasHSOP_iff_ball`, `FamilyHasHCRP`,
  `FamilyHasHSOP`, `HasHCRP.hasHSOP`, `FamilyHasHCRP.familyHasHSOP`.
* Theorem 3.1 (`\label{TW}`, lines 300–369): `HasHSOP.hasWinningStrategyIIG1`,
  `hasHSOP_iff_hasWinningStrategyIIG1`, `not_hasHSOP_iff_hasWinningStrategyIG1`,
  `isDeterminedG1_of_isDenseFamily`, `theorem_3_1`, `hasHSOP_iff_hasWinningStrategyIIGFin`,
  `not_hasHSOP_iff_hasWinningStrategyIGFin`, `isDeterminedGFin_of_isDenseFamily`.
* Remark 3.2 (`\label{remark2}`, lines 371–373): `not_hasHSOP_imp_hasWinningStrategyIG1`,
  `HasWinningStrategyIIG1.hasHSOP`, `not_hasHSOP_imp_hasWinningStrategyIGFin`,
  `HasWinningStrategyIIGFin.hasHSOP`.
* Corollary 3.3 (lines 375–381): `tfae_hasHCRP_hasHSOP_winningStrategyG1`,
  `tfae_hasHCRP_hasHSOP_winningStrategyG1_completelyMetrizable`.
-/

public section

namespace Papers.arxiv_2405_15263

/-! ### Metric-ball oscillation, continuity on subsets, and diameter bounds -/

section Oscillation

open scoped ENNReal NNReal

/-- On a metric space `X`, `oscillationWithin f A x` equals the infimum over `r > 0` of the
extended diameter `Metric.ediam (f '' (A ∩ Metric.ball x r))`. -/
theorem oscillationWithin_eq_iInf_ediam_ball {X : Type*} [MetricSpace X] (f : X → ℝ) (A : Set X)
    (x : X) :
    oscillationWithin f A x = ⨅ r > (0 : ℝ), Metric.ediam (f '' (A ∩ Metric.ball x r)) := by
  refine le_antisymm (le_iInf₂ fun r hr ↦ ?_) (le_iInf₂ fun S hS ↦ ?_)
  · have hmem : A ∩ Metric.ball x r ∈ nhdsWithin x A :=
      inter_mem_nhdsWithin A (Metric.ball_mem_nhds x hr)
    exact biInf_le Metric.ediam (Filter.image_mem_map hmem)
  · obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hS
    refine (iInf₂_le r hr).trans (Metric.ediam_mono ?_)
    rw [Set.image_subset_iff, Set.inter_comm]
    exact hsub

/-- As `r → 0⁺`, the extended diameter `Metric.ediam (f '' (A ∩ Metric.ball x r))` converges in
`ℝ≥0∞` to `oscillationWithin f A x`. -/
theorem tendsto_ediam_ball_oscillationWithin {X : Type*} [MetricSpace X] (f : X → ℝ) (A : Set X)
    (x : X) :
    Filter.Tendsto (fun r : ℝ ↦ Metric.ediam (f '' (A ∩ Metric.ball x r)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (oscillationWithin f A x)) := by
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr
    rw [oscillationWithin_eq_iInf_ediam_ball] at hb
    exact hb.trans_le (iInf₂_le r hr)
  · rw [gt_iff_lt, oscillationWithin_eq_iInf_ediam_ball, iInf_lt_iff] at hb
    obtain ⟨r₀, hr₀_ex⟩ := hb
    rw [iInf_lt_iff] at hr₀_ex
    obtain ⟨hr₀, hlt⟩ := hr₀_ex
    filter_upwards [inter_mem_nhdsWithin (Set.Ioi (0 : ℝ)) (Iio_mem_nhds hr₀)] with r ⟨_, hrr₀⟩
    have hmono : f '' (A ∩ Metric.ball x r) ⊆ f '' (A ∩ Metric.ball x r₀) :=
      Set.image_mono (Set.inter_subset_inter_right A (Metric.ball_subset_ball hrr₀.le))
    exact (Metric.ediam_mono hmono).trans_lt hlt

/-- A real-valued function `f : X → ℝ` is continuous on `A` if and only if
`oscillationWithin f A x = 0` at every point `x ∈ A`. -/
theorem continuousOn_iff_forall_oscillationWithin_eq_zero {X : Type*} [TopologicalSpace X]
    (f : X → ℝ) (A : Set X) :
    ContinuousOn f A ↔ ∀ x ∈ A, oscillationWithin f A x = 0 :=
  forall₂_congr fun _ hx ↦ (OscillationWithin.eq_zero_iff_continuousWithinAt f hx).symm

/-- Monotonicity of `oscillationWithin` with respect to the domain set: `A ⊆ B` implies
`oscillationWithin f A x ≤ oscillationWithin f B x`. -/
theorem oscillationWithin_mono_set {X : Type*} [TopologicalSpace X] {A B : Set X} (hAB : A ⊆ B)
    (f : X → ℝ) (x : X) : oscillationWithin f A x ≤ oscillationWithin f B x := by
  refine le_iInf₂ fun S hS ↦ biInf_le Metric.ediam ?_
  exact Filter.map_mono (nhdsWithin_mono x hAB) hS

/-- Local congruence for `oscillationWithin`: if `A` and `B` agree on a neighborhood `U ∈ nhds x`,
then `oscillationWithin f A x = oscillationWithin f B x`. -/
theorem oscillationWithin_congr_nhds {X : Type*} [TopologicalSpace X] {A B U : Set X} {x : X}
    (hU : U ∈ nhds x) (hAB : A ∩ U = B ∩ U) (f : X → ℝ) :
    oscillationWithin f A x = oscillationWithin f B x := by
  have hnhds : ∀ C : Set X, nhdsWithin x (C ∩ U) = nhdsWithin x C := fun C ↦
    le_antisymm (nhdsWithin_mono x Set.inter_subset_left) <|
      nhdsWithin_le_iff.mpr (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hU))
  have heq : nhdsWithin x A = nhdsWithin x B := by
    rw [← hnhds A, hAB, hnhds B]
  simp only [oscillationWithin, heq]

/-- The oscillation of `f` within `A` at any point `x` is at most the extended diameter of
`f '' A`. -/
theorem oscillationWithin_le_ediam_image {X : Type*} [TopologicalSpace X] (f : X → ℝ) (A : Set X)
    (x : X) : oscillationWithin f A x ≤ Metric.ediam (f '' A) :=
  biInf_le Metric.ediam (Filter.image_mem_map self_mem_nhdsWithin)

/-- Pointwise bound on `|f y - f z| ≤ c` across `A` bounds `oscillationWithin f A x` by
`ENNReal.ofReal c`. -/
theorem oscillationWithin_le_of_forall_abs_sub_le {X : Type*} [TopologicalSpace X] {A : Set X}
    {f : X → ℝ} {c : ℝ} (h : ∀ y ∈ A, ∀ z ∈ A, |f y - f z| ≤ c) (x : X) :
    oscillationWithin f A x ≤ ENNReal.ofReal c := by
  refine (oscillationWithin_le_ediam_image f A x).trans (Metric.ediam_image_le_iff.mpr ?_)
  intro y hy z hz
  rw [edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (h y hy z hz)

/-- If `0 ≤ c < α` and `|f y - f z| ≤ c` for all `y, z ∈ A`, then
`oscillationWithin f A x < ENNReal.ofReal α` for every `x : X`. -/
theorem oscillationWithin_lt_of_forall_abs_sub_le {X : Type*} [TopologicalSpace X] {A : Set X}
    {f : X → ℝ} {c α : ℝ} (hc : 0 ≤ c) (hcα : c < α)
    (h : ∀ y ∈ A, ∀ z ∈ A, |f y - f z| ≤ c) (x : X) :
    oscillationWithin f A x < ENNReal.ofReal α :=
  (oscillationWithin_le_of_forall_abs_sub_le h x).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc).mpr hcα)

/-- If `oscillationWithin f A x < ENNReal.ofReal α` for every `α > 0`, then
`oscillationWithin f A x = 0`. -/
theorem oscillationWithin_eq_zero_of_forall_pos_lt {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    {A : Set X} {x : X} (h : ∀ α : ℝ, 0 < α → oscillationWithin f A x < ENNReal.ofReal α) :
    oscillationWithin f A x = 0 := by
  rw [← nonpos_iff_eq_zero]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  let δ : ENNReal := min ε 1
  have hδ_pos : 0 < δ := lt_min hε zero_lt_one
  have hδ_ne_top : δ ≠ ⊤ := ne_of_lt ((min_le_right ε 1).trans_lt ENNReal.one_lt_top)
  have hlt := h δ.toReal (ENNReal.toReal_pos hδ_pos.ne' hδ_ne_top)
  rw [ENNReal.ofReal_toReal hδ_ne_top] at hlt
  exact hlt.le.trans (min_le_left ε 1)

end Oscillation

/-! ### Dense families, HCRP, and HSOP -/

section Definitions

/-- A family `S` of subsets of a topological space `X` is dense when for every `P ∈ S`, every
`x ∈ P`, and every neighborhood `U ∈ nhds x`, there exists `Q ∈ S` contained in `P ∩ U`. -/
def IsDenseFamily {X : Type*} [TopologicalSpace X] (S : Set (Set X)) : Prop :=
  ∀ P ∈ S, ∀ x ∈ P, ∀ U ∈ nhds x, ∃ Q ∈ S, Q ⊆ P ∩ U

theorem isDenseFamily_def {X : Type*} [TopologicalSpace X] (S : Set (Set X)) :
    IsDenseFamily S = ∀ P ∈ S, ∀ x ∈ P, ∀ U ∈ nhds x, ∃ Q ∈ S, Q ⊆ P ∩ U := by rfl

@[simp, grind =] theorem isDenseFamily_iff {X : Type*} [TopologicalSpace X] (S : Set (Set X)) :
    IsDenseFamily S ↔ ∀ P ∈ S, ∀ x ∈ P, ∀ U ∈ nhds x, ∃ Q ∈ S, Q ⊆ P ∩ U := by rfl

/-- The empty family of sets is vacuously dense. -/
@[grind .] theorem isDenseFamily_empty {X : Type*} [TopologicalSpace X] :
    IsDenseFamily (∅ : Set (Set X)) := by simp

/-- On a metric space `X`, `S` is a dense family if and only if for every `P ∈ S`, `x ∈ P`, and
radius `r > 0`, there exists `Q ∈ S` with `Q ⊆ P ∩ Metric.ball x r`. -/
theorem isDenseFamily_iff_ball {X : Type*} [MetricSpace X] (S : Set (Set X)) :
    IsDenseFamily S ↔
      ∀ P ∈ S, ∀ x ∈ P, ∀ r : ℝ, 0 < r → ∃ Q ∈ S, Q ⊆ P ∩ Metric.ball x r := by
  rw [isDenseFamily_iff]
  refine ⟨fun h P hP x hx r hr ↦ h P hP x hx (Metric.ball x r) (Metric.ball_mem_nhds x hr),
    fun h P hP x hx U hU ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨Q, hQS, hQsub⟩ := h P hP x hx r hr
  exact ⟨Q, hQS, hQsub.trans (Set.inter_subset_inter_right P hball)⟩

/-- A function `f : X → ℝ` has the hereditary continuous restriction property (`HCRP`) with
respect to `S` when every `P ∈ S` contains some `Q ∈ S` on which `f` is continuous. -/
def HasHCRP {X : Type*} [TopologicalSpace X] (S : Set (Set X)) (f : X → ℝ) : Prop :=
  ∀ P ∈ S, ∃ Q ∈ S, Q ⊆ P ∧ ContinuousOn f Q

theorem hasHCRP_def {X : Type*} [TopologicalSpace X] (S : Set (Set X)) (f : X → ℝ) :
    HasHCRP S f = ∀ P ∈ S, ∃ Q ∈ S, Q ⊆ P ∧ ContinuousOn f Q := by rfl

@[simp, grind =] theorem hasHCRP_iff {X : Type*} [TopologicalSpace X] (S : Set (Set X))
    (f : X → ℝ) : HasHCRP S f ↔ ∀ P ∈ S, ∃ Q ∈ S, Q ⊆ P ∧ ContinuousOn f Q := by rfl

/-- Any function vacuously satisfies `HasHCRP` with respect to the empty family. -/
@[grind .] theorem hasHCRP_empty {X : Type*} [TopologicalSpace X] (f : X → ℝ) :
    HasHCRP (∅ : Set (Set X)) f := by simp

/-- Every globally continuous function `f : X → ℝ` satisfies `HasHCRP S f` for any family `S`. -/
theorem Continuous.hasHCRP {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    (S : Set (Set X)) : HasHCRP S f :=
  fun P hP ↦ ⟨P, hP, Set.Subset.rfl, hf.continuousOn⟩

/-- A function `f : X → ℝ` has the hereditary small oscillation property (`HSOP`) with respect
to `S` when for every `α > 0` and every `P ∈ S` there exists `Q ∈ S` with `Q ⊆ P` such that
`oscillationWithin f Q x < ENNReal.ofReal α` for all `x ∈ Q`. -/
def HasHSOP {X : Type*} [TopologicalSpace X] (S : Set (Set X)) (f : X → ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → ∀ P ∈ S, ∃ Q ∈ S, Q ⊆ P ∧
    ∀ x ∈ Q, oscillationWithin f Q x < ENNReal.ofReal α

theorem hasHSOP_def {X : Type*} [TopologicalSpace X] (S : Set (Set X)) (f : X → ℝ) :
    HasHSOP S f = ∀ α : ℝ, 0 < α → ∀ P ∈ S, ∃ Q ∈ S, Q ⊆ P ∧
      ∀ x ∈ Q, oscillationWithin f Q x < ENNReal.ofReal α := by rfl

@[simp, grind =] theorem hasHSOP_iff {X : Type*} [TopologicalSpace X] (S : Set (Set X))
    (f : X → ℝ) : HasHSOP S f ↔ ∀ α : ℝ, 0 < α → ∀ P ∈ S, ∃ Q ∈ S, Q ⊆ P ∧
      ∀ x ∈ Q, oscillationWithin f Q x < ENNReal.ofReal α := by rfl

/-- Any function vacuously satisfies `HasHSOP` with respect to the empty family. -/
@[grind .] theorem hasHSOP_empty {X : Type*} [TopologicalSpace X] (f : X → ℝ) :
    HasHSOP (∅ : Set (Set X)) f := by simp

/-- Metric-ball characterization of `HasHSOP S f` via `⨅ r > 0, ediam (f '' (Q ∩ ball x r))`. -/
theorem hasHSOP_iff_ball {X : Type*} [MetricSpace X] (S : Set (Set X)) (f : X → ℝ) :
    HasHSOP S f ↔ ∀ α : ℝ, 0 < α → ∀ P ∈ S, ∃ Q ∈ S, Q ⊆ P ∧
      ∀ x ∈ Q, (⨅ r > (0 : ℝ), Metric.ediam (f '' (Q ∩ Metric.ball x r))) < ENNReal.ofReal α := by
  simp only [hasHSOP_iff, oscillationWithin_eq_iInf_ediam_ball]

/-- A family `F` of functions `X → ℝ` has the hereditary continuous restriction property with
respect to `S` when every `f ∈ F` satisfies `HasHCRP S f`. -/
def FamilyHasHCRP {X : Type*} [TopologicalSpace X] (S : Set (Set X)) (F : Set (X → ℝ)) : Prop :=
  ∀ f ∈ F, HasHCRP S f

theorem familyHasHCRP_def {X : Type*} [TopologicalSpace X] (S : Set (Set X)) (F : Set (X → ℝ)) :
    FamilyHasHCRP S F = ∀ f ∈ F, HasHCRP S f := by rfl

@[simp, grind =] theorem familyHasHCRP_iff {X : Type*} [TopologicalSpace X] (S : Set (Set X))
    (F : Set (X → ℝ)) : FamilyHasHCRP S F ↔ ∀ f ∈ F, HasHCRP S f := by rfl

/-- A family `F` of functions `X → ℝ` has the hereditary small oscillation property with respect
to `S` when every `f ∈ F` satisfies `HasHSOP S f`. -/
def FamilyHasHSOP {X : Type*} [TopologicalSpace X] (S : Set (Set X)) (F : Set (X → ℝ)) : Prop :=
  ∀ f ∈ F, HasHSOP S f

theorem familyHasHSOP_def {X : Type*} [TopologicalSpace X] (S : Set (Set X)) (F : Set (X → ℝ)) :
    FamilyHasHSOP S F = ∀ f ∈ F, HasHSOP S f := by rfl

@[simp, grind =] theorem familyHasHSOP_iff {X : Type*} [TopologicalSpace X] (S : Set (Set X))
    (F : Set (X → ℝ)) : FamilyHasHSOP S F ↔ ∀ f ∈ F, HasHSOP S f := by rfl

/-- If `f` has the hereditary continuous restriction property with respect to `S`, then `f` also
has the hereditary small oscillation property with respect to `S`. -/
theorem HasHCRP.hasHSOP {X : Type*} [TopologicalSpace X] {S : Set (Set X)} {f : X → ℝ}
    (hf : HasHCRP S f) : HasHSOP S f := by
  intro α hα P hP
  obtain ⟨Q, hQS, hQP, hcont⟩ := hf P hP
  refine ⟨Q, hQS, hQP, fun x hx ↦ ?_⟩
  rw [(continuousOn_iff_forall_oscillationWithin_eq_zero f Q).mp hcont x hx]
  exact ENNReal.ofReal_pos.mpr hα

/-- If every function in `F` satisfies `HasHCRP S`, then every function in `F` satisfies
`HasHSOP S`. -/
theorem FamilyHasHCRP.familyHasHSOP {X : Type*} [TopologicalSpace X] {S : Set (Set X)}
    {F : Set (X → ℝ)} (hF : FamilyHasHCRP S F) : FamilyHasHSOP S F :=
  fun f hf ↦ (hF f hf).hasHSOP

/-- Passing to a coinitial subfamily `S' ⊆ S` preserves `HasHCRP` in both directions. -/
theorem hasHCRP_iff_of_coinitial_subset {X : Type*} [TopologicalSpace X] {S S' : Set (Set X)}
    {f : X → ℝ} (hsub : S' ⊆ S) (hcoinit : ∀ P ∈ S, ∃ Q ∈ S', Q ⊆ P) :
    HasHCRP S' f ↔ HasHCRP S f := by
  refine ⟨fun h P hP ↦ ?_, fun h P hP ↦ ?_⟩
  · obtain ⟨P', hP'S', hP'P⟩ := hcoinit P hP
    obtain ⟨Q, hQS', hQP', hcont⟩ := h P' hP'S'
    exact ⟨Q, hsub hQS', hQP'.trans hP'P, hcont⟩
  · obtain ⟨Q, hQS, hQP, hcont⟩ := h P (hsub hP)
    obtain ⟨Q', hQ'S', hQ'Q⟩ := hcoinit Q hQS
    exact ⟨Q', hQ'S', hQ'Q.trans hQP, hcont.mono hQ'Q⟩

/-- Passing to a coinitial subfamily `S' ⊆ S` preserves `HasHSOP` in both directions. -/
theorem hasHSOP_iff_of_coinitial_subset {X : Type*} [TopologicalSpace X] {S S' : Set (Set X)}
    {f : X → ℝ} (hsub : S' ⊆ S) (hcoinit : ∀ P ∈ S, ∃ Q ∈ S', Q ⊆ P) :
    HasHSOP S' f ↔ HasHSOP S f := by
  refine ⟨fun h α hα P hP ↦ ?_, fun h α hα P hP ↦ ?_⟩
  · obtain ⟨P', hP'S', hP'P⟩ := hcoinit P hP
    obtain ⟨Q, hQS', hQP', hosc⟩ := h α hα P' hP'S'
    exact ⟨Q, hsub hQS', hQP'.trans hP'P, hosc⟩
  · obtain ⟨Q, hQS, hQP, hosc⟩ := h α hα P (hsub hP)
    obtain ⟨Q', hQ'S', hQ'Q⟩ := hcoinit Q hQS
    refine ⟨Q', hQ'S', hQ'Q.trans hQP, fun x hx ↦ ?_⟩
    exact (oscillationWithin_mono_set hQ'Q f x).trans_lt (hosc x (hQ'Q hx))

end Definitions

/-! ### Game characterizations of HSOP and determinacy -/

section GameCharacterization

private lemma exists_mem_abs_sub_gt_of_le_oscillationWithin {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} {Q : Set X} {x : X} {α : ℝ} (hα : 0 < α)
    (hosc : ENNReal.ofReal α ≤ oscillationWithin f Q x) (prev : X) :
    ∃ w ∈ Q, α / 4 < |f w - f prev| := by
  have hlt_ediam : ENNReal.ofReal (3 * α / 4) < Metric.ediam (f '' Q) := by
    have hlt_α : ENNReal.ofReal (3 * α / 4) < ENNReal.ofReal α :=
      (ENNReal.ofReal_lt_ofReal_iff hα).mpr (by linarith)
    exact hlt_α.trans_le (hosc.trans (oscillationWithin_le_ediam_image f Q x))
  have hex_pair : ∃ y ∈ Q, ∃ z ∈ Q, 3 * α / 4 < |f y - f z| := by
    by_contra! hle
    have hediam : Metric.ediam (f '' Q) ≤ ENNReal.ofReal (3 * α / 4) := by
      refine Metric.ediam_image_le_iff.mpr fun y hy z hz ↦ ?_
      rw [edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal (hle y hy z hz)
    exact not_lt_of_ge hediam hlt_ediam
  obtain ⟨y, hyQ, z, hzQ, hyz⟩ := hex_pair
  by_contra! hsmall
  have hy := hsmall y hyQ
  have hz := hsmall z hzQ
  have htri : |f y - f z| ≤ |f y - f prev| + |f z - f prev| := by
    simpa only [abs_sub_comm (f prev) (f z)] using abs_sub_le (f y) (f prev) (f z)
  linarith

private noncomputable def oscJumpStepRev {X : Type*} (f : X → ℝ) (α : ℝ) (x₀ : X) :
    List (Set X) → X
  | [] => x₀
  | [P₀] => by
    classical
    exact if h : P₀.Nonempty then h.some else x₀
  | Q :: PPrev :: revRest => by
    classical
    let prev := oscJumpStepRev f α x₀ (PPrev :: revRest)
    exact if h : ∃ w ∈ Q, α / 4 < |f w - f prev| then h.choose
      else if hne : Q.Nonempty then hne.some else x₀

/-- On any topological space `X`, if every member of `S` is nonempty and `f` fails `HasHSOP S f`,
then Player I has a winning strategy in `G_1(S, f)`. -/
theorem not_hasHSOP_imp_hasWinningStrategyIG1 {X : Type*} [TopologicalSpace X]
    {S : Set (Set X)} {f : X → ℝ} (hne : ∀ P ∈ S, P.Nonempty) (h : ¬ HasHSOP S f) :
    HasWinningStrategyIG1 S f := by
  classical
  rw [hasHSOP_iff] at h
  push Not at h
  obtain ⟨α, hα, P₀, hP₀S, hbad⟩ := h
  let x₀ : X := (hne P₀ hP₀S).some
  let σ : StrategyIG1 X := ⟨P₀, fun l ↦ oscJumpStepRev f α x₀ l.reverse⟩
  have hjump : ∀ (s' : List (Set X)) (PPrev Q : Set X), Q ∈ S → Q ⊆ P₀ →
      σ.step (s' ++ [PPrev] ++ [Q]) ∈ Q ∧
        α / 4 < |f (σ.step (s' ++ [PPrev] ++ [Q])) - f (σ.step (s' ++ [PPrev]))| := by
    intro s' PPrev Q hQS hQP₀
    obtain ⟨x, _, hosc⟩ := hbad Q hQS hQP₀
    have hrev1 : (s' ++ [PPrev] ++ [Q]).reverse = Q :: PPrev :: s'.reverse := by
      simp [List.append_assoc]
    have hrev2 : (s' ++ [PPrev]).reverse = PPrev :: s'.reverse := by simp
    let prev := oscJumpStepRev f α x₀ (PPrev :: s'.reverse)
    have hex : ∃ w ∈ Q, α / 4 < |f w - f prev| :=
      exists_mem_abs_sub_gt_of_le_oscillationWithin hα hosc prev
    have hstep_eq : σ.step (s' ++ [PPrev] ++ [Q]) = hex.choose := by
      dsimp only [σ]
      rw [hrev1]
      dsimp only [oscJumpStepRev]
      exact dite_eq_left_of_eq_true (eq_true hex)
    have hprev_eq : σ.step (s' ++ [PPrev]) = prev := by
      dsimp only [σ]
      rw [hrev2]
    rw [hstep_eq, hprev_eq]
    exact hex.choose_spec
  rw [hasWinningStrategyIG1_iff]
  refine ⟨σ, (isWinningStrategyIG1_iff S f σ).mpr ⟨?_, ?_⟩⟩
  · rw [isValidStrategyIG1_iff]
    refine ⟨hP₀S, fun s Q _ hQS hQP₀ ↦ ?_⟩
    rcases s.eq_nil_or_concat with rfl | ⟨s', PPrev, rfl⟩
    · rw [List.nil_append]
      dsimp only [σ]
      rw [List.reverse_singleton]
      dsimp only [oscJumpStepRev]
      rw [dite_eq_left_of_eq_true (eq_true (hne Q hQS))]
      exact (hne Q hQS).some_mem
    · rw [List.concat_eq_append]
      exact (hjump s' PPrev Q hQS hQP₀).1
  · intro P hP hwin
    rw [winsPlayII_iff] at hwin
    obtain ⟨a, _, hfa⟩ := hwin
    rw [Metric.tendsto_atTop] at hfa
    obtain ⟨N, hN⟩ := hfa (α / 8) (by positivity)
    have hlist : (List.ofFn fun i : Fin (N + 1) ↦ P i.1) ++ [P (N + 1)] =
        (List.ofFn fun i : Fin N ↦ P i.1) ++ [P N] ++ [P (N + 1)] := by
      rw [List.ofFn_succ', List.concat_eq_append]
      rfl
    have hj : α / 4 < |f (playSeqIG1 σ P (N + 1)) - f (playSeqIG1 σ P N)| := by
      rw [playSeqIG1_apply, playSeqIG1_apply, hlist]
      exact (hjump (List.ofFn fun i : Fin N ↦ P i.1) (P N) (P (N + 1))
        (hP (N + 1)).1 (hP (N + 1)).2).2
    have h1 : |f (playSeqIG1 σ P N) - f a| < α / 8 := by
      simpa only [Real.dist_eq] using hN N le_rfl
    have h2 : |f (playSeqIG1 σ P (N + 1)) - f a| < α / 8 := by
      simpa only [Real.dist_eq] using hN (N + 1) (Nat.le_succ N)
    have htri : |f (playSeqIG1 σ P (N + 1)) - f (playSeqIG1 σ P N)| ≤
        |f (playSeqIG1 σ P (N + 1)) - f a| + |f (playSeqIG1 σ P N) - f a| := by
      simpa only [abs_sub_comm (f a) (f (playSeqIG1 σ P N))] using
        abs_sub_le (f (playSeqIG1 σ P (N + 1))) (f a) (f (playSeqIG1 σ P N))
    linarith

/-- On any topological space `X`, if every member of `S` is nonempty and Player II has a winning
strategy in `G_1(S, f)`, then `f` satisfies `HasHSOP S f`. -/
theorem HasWinningStrategyIIG1.hasHSOP {X : Type*} [TopologicalSpace X]
    {S : Set (Set X)} {f : X → ℝ} (hne : ∀ P ∈ S, P.Nonempty)
    (h : HasWinningStrategyIIG1 S f) : HasHSOP S f := by
  by_contra hnot
  exact h.not_hasWinningStrategyIG1 (not_hasHSOP_imp_hasWinningStrategyIG1 hne hnot)

/-- On any topological space `X`, if every member of `S` is nonempty and `f` fails `HasHSOP S f`,
then Player I has a winning strategy in `G_{<ω}(S, f)`. -/
theorem not_hasHSOP_imp_hasWinningStrategyIGFin {X : Type*} [TopologicalSpace X]
    {S : Set (Set X)} {f : X → ℝ} (hne : ∀ P ∈ S, P.Nonempty) (h : ¬ HasHSOP S f) :
    HasWinningStrategyIGFin S f :=
  (not_hasHSOP_imp_hasWinningStrategyIG1 hne h).hasWinningStrategyIGFin

/-- On any topological space `X`, if every member of `S` is nonempty and Player II has a winning
strategy in `G_{<ω}(S, f)`, then `f` satisfies `HasHSOP S f`. -/
theorem HasWinningStrategyIIGFin.hasHSOP {X : Type*} [TopologicalSpace X]
    {S : Set (Set X)} {f : X → ℝ} (hne : ∀ P ∈ S, P.Nonempty)
    (h : HasWinningStrategyIIGFin S f) : HasHSOP S f :=
  h.hasWinningStrategyIIG1.hasHSOP hne

/-- On a complete metric space `X`, if `S` is a dense family of nonempty closed subsets of `X` and
`HasHSOP S f` holds, then Player II has a winning strategy in `G_1(S, f)`. -/
theorem HasHSOP.hasWinningStrategyIIG1 {X : Type*} [MetricSpace X] [CompleteSpace X]
    {S : Set (Set X)} {f : X → ℝ} (hdense : IsDenseFamily S) (hne : ∀ P ∈ S, P.Nonempty)
    (hcl : ∀ P ∈ S, IsClosed P) (hf : HasHSOP S f) : HasWinningStrategyIIG1 S f := by
  let R : Set X → ℕ → Set X → X → Set X → Prop := fun _ n _ y Q' ↦
    Q' ⊆ Metric.ball y ((1 / 2 : ℝ) ^ (n + 1)) ∧
      ∀ u ∈ Q', ∀ v ∈ Q', |f u - f v| ≤ 1 / ((n : ℝ) + 1)
  refine HasWinningStrategyIIG1.of_stepRelation (fun _ _ ↦ True) R
    (fun P hP ↦ ⟨P, hP, Set.Subset.rfl, trivial⟩) (fun _ _ n Q hQS _ y hyQ ↦ ?_)
    (fun _ _ Q x _ hplay ↦ ?_)
  · have hrad : 0 < ((1 / 2 : ℝ) ^ (n + 1)) := by positivity
    obtain ⟨Q₁, hQ₁S, hQ₁sub⟩ := (isDenseFamily_iff_ball S).mp hdense Q hQS y hyQ _ hrad
    have hα : 0 < (1 / ((n : ℝ) + 1)) := by positivity
    obtain ⟨Q₂, hQ₂S, hQ₂sub, hQ₂osc⟩ := hf _ hα Q₁ hQ₁S
    obtain ⟨z, hzQ₂⟩ := hne Q₂ hQ₂S
    have hlt := hQ₂osc z hzQ₂
    rw [oscillationWithin_eq_iInf_ediam_ball, iInf_lt_iff] at hlt
    obtain ⟨r, hr_ex⟩ := hlt
    rw [iInf_lt_iff] at hr_ex
    obtain ⟨hr, hdiam⟩ := hr_ex
    obtain ⟨Q', hQ'S, hQ'sub⟩ := (isDenseFamily_iff_ball S).mp hdense Q₂ hQ₂S z hzQ₂ r hr
    have hQ'Q₁ : Q' ⊆ Q₁ := (hQ'sub.trans Set.inter_subset_left).trans hQ₂sub
    refine ⟨Q', hQ'S, hQ'Q₁.trans (hQ₁sub.trans Set.inter_subset_left),
      hQ'Q₁.trans (hQ₁sub.trans Set.inter_subset_right), fun u hu v hv ↦ ?_⟩
    have hu_im : f u ∈ f '' (Q₂ ∩ Metric.ball z r) := ⟨u, hQ'sub hu, rfl⟩
    have hv_im : f v ∈ f '' (Q₂ ∩ Metric.ball z r) := ⟨v, hQ'sub hv, rfl⟩
    have hedist : ENNReal.ofReal |f u - f v| ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      calc ENNReal.ofReal |f u - f v|
        _ = edist (f u) (f v) := by rw [edist_dist, Real.dist_eq]
        _ ≤ Metric.ediam (f '' (Q₂ ∩ Metric.ball z r)) := Metric.edist_le_ediam_of_mem hu_im hv_im
        _ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := hdiam.le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hedist
  · have hanti : Antitone Q := antitone_nat_of_succ_le fun n ↦ (hplay n).2.2.2.1
    have hdist : ∀ n, dist (x n) (x (n + 1)) ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
      intro n
      have hmem : x (n + 1) ∈ Metric.ball (x n) ((1 / 2 : ℝ) ^ (n + 1)) :=
        (hplay n).2.2.2.2.1 (hplay (n + 1)).2.2.1
      rw [Metric.mem_ball, dist_comm] at hmem
      linarith [pow_succ' (1 / 2 : ℝ) n]
    have hcau : CauchySeq x := cauchySeq_of_le_geometric (1 / 2) (1 / 2) (by norm_num) hdist
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcau
    have ha_mem : ∀ m, a ∈ Q m := by
      intro m
      refine (hcl (Q m) (hplay m).1).mem_of_tendsto ha ?_
      rw [Filter.eventually_atTop]
      exact ⟨m, fun k hk ↦ hanti hk (hplay k).2.2.1⟩
    rw [winsPlayII_iff]
    refine ⟨a, ha, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N + 1, fun k hk ↦ ?_⟩
    have hxk : x k ∈ Q (N + 1) := hanti hk (hplay k).2.2.1
    have hfbound : |f (x k) - f a| ≤ 1 / ((N : ℝ) + 1) :=
      (hplay N).2.2.2.2.2 (x k) hxk a (ha_mem (N + 1))
    rw [Real.dist_eq]
    exact hfbound.trans_lt hN

/-- On a complete metric space `X`, for a dense family `S` of nonempty closed sets, `HasHSOP S f`
is equivalent to Player II having a winning strategy in `G_1(S, f)`. -/
theorem hasHSOP_iff_hasWinningStrategyIIG1 {X : Type*} [MetricSpace X] [CompleteSpace X]
    {S : Set (Set X)} {f : X → ℝ} (hdense : IsDenseFamily S) (hne : ∀ P ∈ S, P.Nonempty)
    (hcl : ∀ P ∈ S, IsClosed P) :
    HasHSOP S f ↔ HasWinningStrategyIIG1 S f :=
  ⟨HasHSOP.hasWinningStrategyIIG1 hdense hne hcl, HasWinningStrategyIIG1.hasHSOP hne⟩

/-- On a complete metric space `X`, for a dense family `S` of nonempty closed sets, `¬ HasHSOP S f`
is equivalent to Player I having a winning strategy in `G_1(S, f)`. -/
theorem not_hasHSOP_iff_hasWinningStrategyIG1 {X : Type*} [MetricSpace X] [CompleteSpace X]
    {S : Set (Set X)} {f : X → ℝ} (hdense : IsDenseFamily S) (hne : ∀ P ∈ S, P.Nonempty)
    (hcl : ∀ P ∈ S, IsClosed P) :
    ¬ HasHSOP S f ↔ HasWinningStrategyIG1 S f :=
  ⟨not_hasHSOP_imp_hasWinningStrategyIG1 hne,
    fun hI hhsop ↦ hI.not_hasWinningStrategyIIG1 (hhsop.hasWinningStrategyIIG1 hdense hne hcl)⟩

/-- On a complete metric space `X`, the single-point game `G_1(S, f)` is determined for every dense
family `S` of nonempty closed subsets of `X` and every function `f : X → ℝ`. -/
theorem isDeterminedG1_of_isDenseFamily {X : Type*} [MetricSpace X] [CompleteSpace X]
    {S : Set (Set X)} (hdense : IsDenseFamily S) (hne : ∀ P ∈ S, P.Nonempty)
    (hcl : ∀ P ∈ S, IsClosed P) (f : X → ℝ) : IsDeterminedG1 S f := by
  rw [isDeterminedG1_iff]
  by_cases hf : HasHSOP S f
  · exact Or.inr (hf.hasWinningStrategyIIG1 hdense hne hcl)
  · exact Or.inl (not_hasHSOP_imp_hasWinningStrategyIG1 hne hf)

/-- Combined game characterization and determinacy for `HasHSOP S f` and `G_1(S, f)` when `S` is a
dense family of nonempty closed subsets of a complete metric space `X`. -/
theorem theorem_3_1 {X : Type*} [MetricSpace X] [CompleteSpace X]
    {S : Set (Set X)} {f : X → ℝ} (hdense : IsDenseFamily S) (hne : ∀ P ∈ S, P.Nonempty)
    (hcl : ∀ P ∈ S, IsClosed P) :
    (HasHSOP S f ↔ HasWinningStrategyIIG1 S f) ∧
      (¬ HasHSOP S f ↔ HasWinningStrategyIG1 S f) ∧ IsDeterminedG1 S f :=
  ⟨hasHSOP_iff_hasWinningStrategyIIG1 hdense hne hcl,
    not_hasHSOP_iff_hasWinningStrategyIG1 hdense hne hcl,
    isDeterminedG1_of_isDenseFamily hdense hne hcl f⟩

/-- On a complete metric space `X`, for a dense family `S` of nonempty closed sets, `HasHSOP S f`
is equivalent to Player II having a winning strategy in the finite-block game `G_{<ω}(S, f)`. -/
theorem hasHSOP_iff_hasWinningStrategyIIGFin {X : Type*} [MetricSpace X] [CompleteSpace X]
    {S : Set (Set X)} {f : X → ℝ} (hdense : IsDenseFamily S) (hne : ∀ P ∈ S, P.Nonempty)
    (hcl : ∀ P ∈ S, IsClosed P) :
    HasHSOP S f ↔ HasWinningStrategyIIGFin S f :=
  (hasHSOP_iff_hasWinningStrategyIIG1 hdense hne hcl).trans
    (hasWinningStrategyIIG1_iff_hasWinningStrategyIIGFin S f)

/-- On a complete metric space `X`, for a dense family `S` of nonempty closed sets, `¬ HasHSOP S f`
is equivalent to Player I having a winning strategy in the finite-block game `G_{<ω}(S, f)`. -/
theorem not_hasHSOP_iff_hasWinningStrategyIGFin {X : Type*} [MetricSpace X] [CompleteSpace X]
    {S : Set (Set X)} {f : X → ℝ} (hdense : IsDenseFamily S) (hne : ∀ P ∈ S, P.Nonempty)
    (hcl : ∀ P ∈ S, IsClosed P) :
    ¬ HasHSOP S f ↔ HasWinningStrategyIGFin S f :=
  (not_hasHSOP_iff_hasWinningStrategyIG1 hdense hne hcl).trans
    (hasWinningStrategyIG1_iff_hasWinningStrategyIGFin S f)

/-- On a complete metric space `X`, the finite-block game `G_{<ω}(S, f)` is determined for every
dense family `S` of nonempty closed subsets of `X` and every `f : X → ℝ`. -/
theorem isDeterminedGFin_of_isDenseFamily {X : Type*} [MetricSpace X] [CompleteSpace X]
    {S : Set (Set X)} (hdense : IsDenseFamily S) (hne : ∀ P ∈ S, P.Nonempty)
    (hcl : ∀ P ∈ S, IsClosed P) (f : X → ℝ) : IsDeterminedGFin S f :=
  (isDeterminedG1_iff_isDeterminedGFin S f).mp (isDeterminedG1_of_isDenseFamily hdense hne hcl f)

/-- Whenever `HasHSOP S f → HasHCRP S f` holds for a dense family `S` of nonempty closed subsets of
a complete metric space `X`, the four conditions `HasHCRP S f`, `HasHSOP S f`,
`HasWinningStrategyIIG1 S f`, and `¬ HasWinningStrategyIG1 S f` are all equivalent. -/
theorem tfae_hasHCRP_hasHSOP_winningStrategyG1 {X : Type*} [MetricSpace X] [CompleteSpace X]
    {S : Set (Set X)} {f : X → ℝ} (hdense : IsDenseFamily S) (hne : ∀ P ∈ S, P.Nonempty)
    (hcl : ∀ P ∈ S, IsClosed P) (himp : HasHSOP S f → HasHCRP S f) :
    List.TFAE [HasHCRP S f, HasHSOP S f, HasWinningStrategyIIG1 S f,
      ¬ HasWinningStrategyIG1 S f] := by
  tfae_have 1 → 2 := HasHCRP.hasHSOP
  tfae_have 2 → 3 := HasHSOP.hasWinningStrategyIIG1 hdense hne hcl
  tfae_have 3 → 4 := HasWinningStrategyIIG1.not_hasWinningStrategyIG1
  tfae_have 4 → 1 := fun hnI ↦ himp <| by
    by_contra hnot
    exact hnI ((not_hasHSOP_iff_hasWinningStrategyIG1 hdense hne hcl).mp hnot)
  tfae_finish

end GameCharacterization

/-! ### Coinitial dense closed subfamilies and completely metrizable spaces -/

section CoinitialAndCompletelyMetrizable

/-- If `S` admits a coinitial subfamily `S' ⊆ S` that is dense and consists of nonempty closed
subsets of a complete metric space `X`, then `G_1(S, f)` is determined and characterized by
`HasHSOP S f`. -/
theorem hasHSOP_and_determined_of_dense_closed_coinitial {X : Type*} [MetricSpace X]
    [CompleteSpace X] {S S' : Set (Set X)} {f : X → ℝ} (hsub : S' ⊆ S)
    (hcoinit : ∀ P ∈ S, ∃ Q ∈ S', Q ⊆ P) (hdense : IsDenseFamily S')
    (hne : ∀ Q ∈ S', Q.Nonempty) (hcl : ∀ Q ∈ S', IsClosed Q) :
    (HasHSOP S f ↔ HasWinningStrategyIIG1 S f) ∧
      (¬ HasHSOP S f ↔ HasWinningStrategyIG1 S f) ∧ IsDeterminedG1 S f := by
  have hco_hsop := hasHSOP_iff_of_coinitial_subset (f := f) hsub hcoinit
  have hco_I := hasWinningStrategyIG1_iff_of_coinitial_subset (f := f) hsub hcoinit
  have hco_II := hasWinningStrategyIIG1_iff_of_coinitial_subset (f := f) hsub hcoinit
  have hco_det := isDeterminedG1_iff_of_coinitial_subset (f := f) hsub hcoinit
  refine ⟨?_, ?_, hco_det.mp (isDeterminedG1_of_isDenseFamily hdense hne hcl f)⟩
  · exact hco_hsop.symm.trans
      ((hasHSOP_iff_hasWinningStrategyIIG1 hdense hne hcl).trans hco_II)
  · exact (not_congr hco_hsop.symm).trans
      ((not_hasHSOP_iff_hasWinningStrategyIG1 hdense hne hcl).trans hco_I)

/-- On any completely metrizable topological space `X` (in particular any Polish space), if `S`
admits a coinitial subfamily `S' ⊆ S` that is dense and consists of nonempty closed sets, then
`G_1(S, f)` is determined and characterized by `HasHSOP S f`. -/
theorem hasHSOP_and_determined_of_dense_closed_coinitial_completelyMetrizable {X : Type*}
    [TopologicalSpace X] [TopologicalSpace.IsCompletelyMetrizableSpace X]
    {S S' : Set (Set X)} {f : X → ℝ} (hsub : S' ⊆ S)
    (hcoinit : ∀ P ∈ S, ∃ Q ∈ S', Q ⊆ P) (hdense : IsDenseFamily S')
    (hne : ∀ Q ∈ S', Q.Nonempty) (hcl : ∀ Q ∈ S', IsClosed Q) :
    (HasHSOP S f ↔ HasWinningStrategyIIG1 S f) ∧
      (¬ HasHSOP S f ↔ HasWinningStrategyIG1 S f) ∧ IsDeterminedG1 S f := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  exact hasHSOP_and_determined_of_dense_closed_coinitial hsub hcoinit hdense hne hcl

/-- On any completely metrizable topological space `X`, if `S` is itself a dense family of
nonempty closed subsets of `X`, then `G_1(S, f)` is determined and characterized by
`HasHSOP S f`. -/
theorem hasHSOP_and_determined_of_isDenseFamily_completelyMetrizable {X : Type*}
    [TopologicalSpace X] [TopologicalSpace.IsCompletelyMetrizableSpace X]
    {S : Set (Set X)} {f : X → ℝ} (hdense : IsDenseFamily S) (hne : ∀ P ∈ S, P.Nonempty)
    (hcl : ∀ P ∈ S, IsClosed P) :
    (HasHSOP S f ↔ HasWinningStrategyIIG1 S f) ∧
      (¬ HasHSOP S f ↔ HasWinningStrategyIG1 S f) ∧ IsDeterminedG1 S f :=
  hasHSOP_and_determined_of_dense_closed_coinitial_completelyMetrizable Set.Subset.rfl
    (fun P hP ↦ ⟨P, hP, Set.Subset.rfl⟩) hdense hne hcl

/-- Equivalence of `HasHCRP S f`, `HasHSOP S f`, `HasWinningStrategyIIG1 S f`, and
`¬ HasWinningStrategyIG1 S f` on a completely metrizable topological space when
`HasHSOP S f → HasHCRP S f`. -/
theorem tfae_hasHCRP_hasHSOP_winningStrategyG1_completelyMetrizable {X : Type*}
    [TopologicalSpace X] [TopologicalSpace.IsCompletelyMetrizableSpace X]
    {S : Set (Set X)} {f : X → ℝ} (hdense : IsDenseFamily S) (hne : ∀ P ∈ S, P.Nonempty)
    (hcl : ∀ P ∈ S, IsClosed P) (himp : HasHSOP S f → HasHCRP S f) :
    List.TFAE [HasHCRP S f, HasHSOP S f, HasWinningStrategyIIG1 S f,
      ¬ HasWinningStrategyIG1 S f] := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  exact tfae_hasHCRP_hasHSOP_winningStrategyG1 hdense hne hcl himp

end CoinitialAndCompletelyMetrizable

/-! ### Concrete benchmarks on closed positive-length intervals in `ℝ` -/

section RealExamples

/-- The family of nondegenerate closed intervals `[a, b]` (`a < b`) in `ℝ`. -/
def closedPosIntervals : Set (Set ℝ) :=
  {I : Set ℝ | ∃ a b : ℝ, a < b ∧ I = Set.Icc a b}

theorem closedPosIntervals_def :
    closedPosIntervals = {I : Set ℝ | ∃ a b : ℝ, a < b ∧ I = Set.Icc a b} := by rfl

@[simp, grind =] theorem mem_closedPosIntervals_iff (I : Set ℝ) :
    I ∈ closedPosIntervals ↔ ∃ a b : ℝ, a < b ∧ I = Set.Icc a b := by rfl

/-- `[0, 1]` belongs to `closedPosIntervals`, witnessing that the family is nonempty. -/
theorem Icc_zero_one_mem_closedPosIntervals : Set.Icc (0 : ℝ) 1 ∈ closedPosIntervals :=
  ⟨0, 1, zero_lt_one, rfl⟩

/-- Every interval in `closedPosIntervals` is nonempty. -/
theorem nonempty_of_mem_closedPosIntervals {I : Set ℝ} (hI : I ∈ closedPosIntervals) :
    I.Nonempty := by
  rcases hI with ⟨a, b, hab, rfl⟩
  exact Set.nonempty_Icc.mpr hab.le

/-- Every interval in `closedPosIntervals` is closed in `ℝ`. -/
theorem isClosed_of_mem_closedPosIntervals {I : Set ℝ} (hI : I ∈ closedPosIntervals) :
    IsClosed I := by
  rcases hI with ⟨a, b, _, rfl⟩
  exact isClosed_Icc

/-- `closedPosIntervals` is a dense family of subsets of `ℝ`. -/
theorem isDenseFamily_closedPosIntervals : IsDenseFamily closedPosIntervals := by
  rw [isDenseFamily_iff_ball]
  rintro P ⟨a, b, hab, rfl⟩ x ⟨hax, hxb⟩ r hr
  let a' : ℝ := max a (x - r / 2)
  let b' : ℝ := min b (x + r / 2)
  have ha'b' : a' < b' := by
    simp only [a', b', max_lt_iff, lt_min_iff]
    exact ⟨⟨hab, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  refine ⟨Set.Icc a' b', ⟨a', b', ha'b', rfl⟩, fun y ⟨ha'y, hyb'⟩ ↦ ?_⟩
  have ha_le : a ≤ a' := le_max_left a (x - r / 2)
  have hsub_le : x - r / 2 ≤ a' := le_max_right a (x - r / 2)
  have hb'_le : b' ≤ b := min_le_left b (x + r / 2)
  have hb'_add : b' ≤ x + r / 2 := min_le_right b (x + r / 2)
  refine ⟨⟨ha_le.trans ha'y, hyb'.trans hb'_le⟩, ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Every continuous function `f : ℝ → ℝ` satisfies `HasHCRP`, `HasHSOP`, and gives Player II a
winning strategy in `G_1(closedPosIntervals, f)`. -/
theorem continuous_hasWinningStrategyIIG1_closedPosIntervals {f : ℝ → ℝ} (hf : Continuous f) :
    HasHCRP closedPosIntervals f ∧ HasHSOP closedPosIntervals f ∧
      HasWinningStrategyIIG1 closedPosIntervals f := by
  have hhcrp : HasHCRP closedPosIntervals f := Continuous.hasHCRP hf closedPosIntervals
  have hhsop : HasHSOP closedPosIntervals f := hhcrp.hasHSOP
  exact ⟨hhcrp, hhsop, hhsop.hasWinningStrategyIIG1 isDenseFamily_closedPosIntervals
    (fun _ ↦ nonempty_of_mem_closedPosIntervals) (fun _ ↦ isClosed_of_mem_closedPosIntervals)⟩

/-- Dirichlet indicator function on `ℝ`, equal to `0` on irrationals and `1` on rationals. -/
noncomputable def dirichletIndicator (x : ℝ) : ℝ := by
  classical
  exact if Irrational x then 0 else 1

/-- Value of `dirichletIndicator` at an irrational real number. -/
theorem dirichletIndicator_of_irrational {x : ℝ} (hx : Irrational x) :
    dirichletIndicator x = 0 := by
  dsimp only [dirichletIndicator]
  split_ifs
  rfl

/-- Value of `dirichletIndicator` at a rational number cast to `ℝ`. -/
theorem dirichletIndicator_ratCast (q : ℚ) : dirichletIndicator (q : ℝ) = 1 := by
  dsimp only [dirichletIndicator]
  split_ifs with h
  · exact absurd h (Rat.not_irrational q)
  · rfl

/-- On every interval `I ∈ closedPosIntervals` and at every point `x ∈ I`, the oscillation of
`dirichletIndicator` within `I` at `x` is at least `1`. -/
theorem one_le_oscillationWithin_dirichletIndicator {I : Set ℝ} (hI : I ∈ closedPosIntervals)
    {x : ℝ} (hx : x ∈ I) : (1 : ENNReal) ≤ oscillationWithin dirichletIndicator I x := by
  rcases hI with ⟨a, b, hab, rfl⟩
  rcases hx with ⟨hax, hxb⟩
  rw [oscillationWithin_eq_iInf_ediam_ball]
  refine le_iInf₂ fun r hr ↦ ?_
  let a' : ℝ := max a (x - r / 2)
  let b' : ℝ := min b (x + r / 2)
  have ha'b' : a' < b' := by
    simp only [a', b', max_lt_iff, lt_min_iff]
    exact ⟨⟨hab, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hIoo_sub : Set.Ioo a' b' ⊆ Set.Icc a b ∩ Metric.ball x r := by
    intro y ⟨ha'y, hyb'⟩
    have ha_le : a ≤ a' := le_max_left a (x - r / 2)
    have hsub_le : x - r / 2 ≤ a' := le_max_right a (x - r / 2)
    have hb'_le : b' ≤ b := min_le_left b (x + r / 2)
    have hb'_add : b' ≤ x + r / 2 := min_le_right b (x + r / 2)
    refine ⟨⟨ha_le.trans ha'y.le, hyb'.le.trans hb'_le⟩, ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨q, hqa', hqb'⟩ := exists_rat_btwn ha'b'
  obtain ⟨z, hzirr, hza', hzb'⟩ := exists_irrational_btwn ha'b'
  have h1_mem : (1 : ℝ) ∈ dirichletIndicator '' (Set.Icc a b ∩ Metric.ball x r) :=
    ⟨q, hIoo_sub ⟨hqa', hqb'⟩, dirichletIndicator_ratCast q⟩
  have h0_mem : (0 : ℝ) ∈ dirichletIndicator '' (Set.Icc a b ∩ Metric.ball x r) :=
    ⟨z, hIoo_sub ⟨hza', hzb'⟩, dirichletIndicator_of_irrational hzirr⟩
  calc (1 : ENNReal)
    _ = edist (1 : ℝ) 0 := by
      rw [edist_dist, Real.dist_eq]
      norm_num
    _ ≤ Metric.ediam (dirichletIndicator '' (Set.Icc a b ∩ Metric.ball x r)) :=
      Metric.edist_le_ediam_of_mem h1_mem h0_mem

/-- `dirichletIndicator` fails `HasHSOP` with respect to `closedPosIntervals`. -/
theorem not_hasHSOP_closedPosIntervals_dirichletIndicator :
    ¬ HasHSOP closedPosIntervals dirichletIndicator := by
  intro hhsop
  obtain ⟨Q, hQmem, _, hosc⟩ :=
    hhsop 1 zero_lt_one (Set.Icc 0 1) Icc_zero_one_mem_closedPosIntervals
  obtain ⟨x, hxQ⟩ := nonempty_of_mem_closedPosIntervals hQmem
  have hle : (1 : ENNReal) ≤ oscillationWithin dirichletIndicator Q x :=
    one_le_oscillationWithin_dirichletIndicator hQmem hxQ
  have hlt : oscillationWithin dirichletIndicator Q x < 1 := by
    simpa using hosc x hxQ
  exact not_lt_of_ge hle hlt

/-- Player I has a winning strategy in `G_1(closedPosIntervals, dirichletIndicator)`, and Player II
does not. -/
theorem hasWinningStrategyIG1_closedPosIntervals_dirichletIndicator :
    HasWinningStrategyIG1 closedPosIntervals dirichletIndicator ∧
      ¬ HasWinningStrategyIIG1 closedPosIntervals dirichletIndicator := by
  have hI : HasWinningStrategyIG1 closedPosIntervals dirichletIndicator :=
    not_hasHSOP_imp_hasWinningStrategyIG1 (fun _ ↦ nonempty_of_mem_closedPosIntervals)
      not_hasHSOP_closedPosIntervals_dirichletIndicator
  exact ⟨hI, hI.not_hasWinningStrategyIIG1⟩

end RealExamples

end Papers.arxiv_2405_15263

end
