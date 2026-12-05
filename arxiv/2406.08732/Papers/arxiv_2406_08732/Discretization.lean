module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Evans, Gun Ho Jang, "Relative
   belief inferences from decision theory", arXiv:2406.08732v1, https://arxiv.org/abs/2406.08732.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_08732.RelativeBelief
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.LiminfLimsup

/-!
# Regular Discretizations, Undiscretization Algebra, and Cubic-Grid Instantiations

Formalization of the regular discretization framework of Section 4 and the undiscretization
operation of Section 5 of `arXiv:2406.08732v1`, together with canonical equal-width cubic-grid
instantiations on $\mathbb{R}$ and $\mathbb{R}^k$, proved under standard Lean axioms.

## Main declarations

- **Regular discretization structure and partition API**: `RegularDiscretization`, `diamBound`,
  `DiscretizedSpace`, `toDiscretized`, `cellOf`, `discretizedPrior`, `discretizedPosterior`,
  `discretizedRBRatio`, `cellRBRatio`, `map_toDiscretized_densityMeasure`.
- **Convergence and integral bounds**: `tendsto_posterior_cell_ratio`, `tendsto_cellRBRatio`,
  `cellRBRatio_le_of_forall_le_mul`, `cellRBRatio_le_of_relativeBeliefRatio_le`.
- **Undiscretization algebra**: `undiscretize`, `mem_undiscretize_iff`,
  `undiscretize_eq_preimage`, `measurableSet_undiscretize`, `undiscretize_liminf`,
  `undiscretize_limsup`, `measureReal_undiscretize_eq`,
  `undiscretize_superlevel_discretizedRBRatio`, `rbCredibleThreshold_discretized_eq`,
  `undiscretize_rbCredibleRegion_discretized`.
- **Local finiteness and uniform schedules**: `IsLocallyFiniteDiscretization`,
  `exists_pos_le_discretizedPrior_on_closedBall`,
  `exists_tendsto_pos_eventually_le_prior_cell`.
- **Canonical cubic-grid instantiations**: `realGridCell`, `realGridRep`,
  `realGridDiscretization`, `isLocallyFinite_realGridDiscretization`,
  `euclideanGridCell`, `euclideanGridRep`, `euclideanGridDiscretization`,
  `isLocallyFinite_euclideanGridDiscretization`.

## Source correspondence

- Section 4 (lines 771–801): regular discretization $\{B_\lambda(\psi)\}$, countable
  representative space $\Psi_\lambda = \{\psi_\lambda(\psi)\}$, discretized prior
  $\pi_{\Psi,\lambda}$, and discretized posterior $\pi_{\Psi,\lambda}(\cdot \mid x)$.
- Appendix, Eq. (7b) (lines 1172–1181): integral-ratio upper bound for cell relative belief ratios
  and convergence of cell ratios as $\lambda \to 0^+$.
- Section 5 (lines 1024–1035, 1233–1265): undiscretization $S = \bigcup_{u \in S^*} B_\lambda(u)$,
  preservation of Boolean operations, limits, measurability, and posterior probability content.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_08732

/-! ### Section 4: Regular Discretizations and Discretized Probability Spaces -/

/-- A regular discretization of a parameter space `E` equipped with support measure $\nu_\Psi$ and
prior density $\pi_\Psi$, indexed by scale $\lambda > 0$. -/
structure RegularDiscretization {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (νΨ : Measure E) (πΨ : E → ℝ) where
  /-- Discretization cell $B_\lambda(\psi)$ at scale $\lambda > 0$. -/
  cell : ℝ → E → Set E
  /-- Cell representative $\psi_\lambda(\psi) \in B_\lambda(\psi)$ at scale $\lambda > 0$. -/
  rep : ℝ → E → E
  /-- Every point lies in its own cell for $\lambda > 0$. -/
  mem_cell : ∀ {lam : ℝ}, 0 < lam → ∀ ψ : E, ψ ∈ cell lam ψ
  /-- Every cell is measurable for $\lambda > 0$. -/
  measurableSet_cell : ∀ {lam : ℝ}, 0 < lam → ∀ ψ : E, MeasurableSet (cell lam ψ)
  /-- The representative map $\psi_\lambda$ is measurable for $\lambda > 0$. -/
  measurable_rep : ∀ {lam : ℝ}, 0 < lam → Measurable (rep lam)
  /-- Cells form a partition: $\psi' \in B_\lambda(\psi)$ implies
  $B_\lambda(\psi') = B_\lambda(\psi)$. -/
  cell_eq_of_mem : ∀ {lam : ℝ}, 0 < lam → ∀ {ψ ψ' : E}, ψ' ∈ cell lam ψ →
    cell lam ψ' = cell lam ψ
  /-- Every representative lies in its cell for $\lambda > 0$. -/
  rep_mem_cell : ∀ {lam : ℝ}, 0 < lam → ∀ ψ : E, rep lam ψ ∈ cell lam ψ
  /-- Representatives are constant on each cell for $\lambda > 0$. -/
  rep_eq_of_mem : ∀ {lam : ℝ}, 0 < lam → ∀ {ψ ψ' : E}, ψ' ∈ cell lam ψ →
    rep lam ψ' = rep lam ψ
  /-- The discretized image $\Psi_\lambda = \mathrm{range}(\psi_\lambda)$ is countable for
  $\lambda > 0$. -/
  countable_range_rep : ∀ {lam : ℝ}, 0 < lam → (Set.range (rep lam)).Countable
  /-- Every cell has strictly positive real prior probability for $\lambda > 0$. -/
  prior_cell_pos : ∀ {lam : ℝ}, 0 < lam → ∀ ψ : E,
    0 < (densityMeasure νΨ πΨ).real (cell lam ψ)
  /-- Every cell is metrically bounded for $\lambda > 0$. -/
  isBounded_cell : ∀ {lam : ℝ}, 0 < lam → ∀ ψ : E, Bornology.IsBounded (cell lam ψ)
  /-- The cell diameters at scale $\lambda > 0$ are uniformly bounded above. -/
  bddAbove_diam_cell : ∀ {lam : ℝ}, 0 < lam →
    BddAbove (Set.range fun ψ : E ↦ Metric.diam (cell lam ψ))
  /-- Uniform cell diameter vanishes as $\lambda \to 0^+$. -/
  tendsto_sup_diam :
    Tendsto (fun lam ↦ ⨆ ψ : E, Metric.diam (cell lam ψ)) (𝓝[>] 0) (𝓝 0)
  /-- Shrinking-cell prior density ratio convergence
  $\Pi_\Psi(B_\lambda(\psi)) / \nu_\Psi(B_\lambda(\psi)) \to \pi_\Psi(\psi)$ as
  $\lambda \to 0^+$. -/
  tendsto_prior_ratio : ∀ ψ : E,
    Tendsto (fun lam ↦ (densityMeasure νΨ πΨ).real (cell lam ψ) / νΨ.real (cell lam ψ))
      (𝓝[>] 0) (𝓝 (πΨ ψ))

namespace RegularDiscretization

section Basics

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
  {νΨ : Measure E} {πΨ : E → ℝ} (D : RegularDiscretization νΨ πΨ)

/-- Uniform cell diameter bound $\sup_{\psi \in E} \mathrm{diam}(B_\lambda(\psi))$. -/
noncomputable def diamBound (lam : ℝ) : ℝ := ⨆ ψ : E, Metric.diam (D.cell lam ψ)

/-- Definitional unfolding of `diamBound`. -/
lemma diamBound_def (lam : ℝ) :
    D.diamBound lam = ⨆ ψ : E, Metric.diam (D.cell lam ψ) := by rfl

/-- Nonnegativity of `diamBound`. -/
lemma diamBound_nonneg (lam : ℝ) : 0 ≤ D.diamBound lam :=
  Real.iSup_nonneg fun _ ↦ Metric.diam_nonneg

/-- Every cell diameter is bounded by `D.diamBound lam` for $\lambda > 0$. -/
lemma diam_cell_le_diamBound {lam : ℝ} (hlam : 0 < lam) (ψ : E) :
    Metric.diam (D.cell lam ψ) ≤ D.diamBound lam :=
  le_ciSup (D.bddAbove_diam_cell hlam) ψ

/-- Any two points sharing a cell at scale $\lambda > 0$ have distance at most
`D.diamBound lam`. -/
lemma dist_le_diamBound_of_mem_cell {lam : ℝ} (hlam : 0 < lam) {ψ ψ' : E}
    (hmem : ψ' ∈ D.cell lam ψ) : dist ψ' ψ ≤ D.diamBound lam :=
  (Metric.dist_le_diam_of_mem (D.isBounded_cell hlam ψ) hmem (D.mem_cell hlam ψ)).trans
    (D.diam_cell_le_diamBound hlam ψ)

/-- Every cell at scale $\lambda > 0$ is contained in the closed ball of radius
`D.diamBound lam` around its center point. -/
lemma cell_subset_closedBall {lam : ℝ} (hlam : 0 < lam) (ψ : E) :
    D.cell lam ψ ⊆ Metric.closedBall ψ (D.diamBound lam) :=
  fun _ hmem ↦ D.dist_le_diamBound_of_mem_cell hlam hmem

/-- `D.diamBound` tends to $0$ as $\lambda \to 0^+$. -/
lemma tendsto_diamBound : Tendsto D.diamBound (𝓝[>] 0) (𝓝 0) :=
  D.tendsto_sup_diam

/-- For every $\psi \in E$ and neighborhood $U \in \mathcal{N}(\psi)$, $B_\lambda(\psi) \subseteq U$
for all sufficiently small $\lambda > 0$. -/
lemma tendsto_cell_nhds (ψ : E) {U : Set E} (hU : U ∈ 𝓝 ψ) :
    ∀ᶠ lam in 𝓝[>] 0, D.cell lam ψ ⊆ U := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU
  have hmem : Set.Iic (r / 2) ∈ 𝓝 (0 : ℝ) := Iic_mem_nhds (half_pos hr_pos)
  filter_upwards [self_mem_nhdsWithin, D.tendsto_diamBound hmem] with lam hlam hdiam ζ hζ
  refine hr_sub ?_
  change dist ζ ψ < r
  have hdist : dist ζ ψ ≤ D.diamBound lam := D.dist_le_diamBound_of_mem_cell hlam hζ
  exact lt_of_le_of_lt (hdist.trans hdiam) (by linarith)

/-- Extended-nonnegative prior mass of every cell is strictly positive for $\lambda > 0$. -/
lemma prior_cell_measure_pos {lam : ℝ} (hlam : 0 < lam) (ψ : E) :
    0 < densityMeasure νΨ πΨ (D.cell lam ψ) :=
  (ENNReal.toReal_pos_iff.mp (D.prior_cell_pos hlam ψ)).1

/-- Extended-nonnegative prior mass of every cell is finite for $\lambda > 0$. -/
lemma prior_cell_measure_ne_top {lam : ℝ} (hlam : 0 < lam) (ψ : E) :
    densityMeasure νΨ πΨ (D.cell lam ψ) ≠ ⊤ :=
  (ENNReal.toReal_pos_iff.mp (D.prior_cell_pos hlam ψ)).2.ne

/-- Reference measure $\nu_\Psi$ of every cell is strictly positive for $\lambda > 0$. -/
lemma nu_cell_pos {lam : ℝ} (hlam : 0 < lam) (ψ : E) : 0 < νΨ (D.cell lam ψ) := by
  by_contra h
  have h0 : νΨ (D.cell lam ψ) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h)
  have hdens : densityMeasure νΨ πΨ (D.cell lam ψ) = 0 := by
    rw [densityMeasure_apply νΨ πΨ (D.measurableSet_cell hlam ψ),
      Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]
  exact (D.prior_cell_measure_pos hlam ψ).ne' hdens

/-- Whenever $\pi_\Psi(\psi) > 0$, $0 < \nu_\Psi(B_\lambda(\psi)) < \infty$ for all sufficiently
small $\lambda > 0$. -/
lemma eventually_nu_cell_pos_ne_top {ψ : E} (hπΨ : 0 < πΨ ψ) :
    ∀ᶠ lam in 𝓝[>] 0, 0 < νΨ (D.cell lam ψ) ∧ νΨ (D.cell lam ψ) ≠ ⊤ := by
  filter_upwards [(D.tendsto_prior_ratio ψ).eventually (isOpen_Ioi.mem_nhds hπΨ)] with
    lam hratio
  have hreal_pos : 0 < νΨ.real (D.cell lam ψ) := by
    by_contra hle
    have h0 : νΨ.real (D.cell lam ψ) = 0 := le_antisymm (not_lt.mp hle) measureReal_nonneg
    rw [h0, div_zero] at hratio
    exact lt_irrefl 0 hratio
  rw [measureReal_def] at hreal_pos
  have hpair := ENNReal.toReal_pos_iff.mp hreal_pos
  exact ⟨hpair.1, hpair.2.ne⟩

/-- Whenever $\pi_\Psi(\psi) > 0$, $\nu_\Psi.\mathrm{real}(B_\lambda(\psi)) > 0$ for all
sufficiently small $\lambda > 0$. -/
lemma eventually_nu_real_cell_pos {ψ : E} (hπΨ : 0 < πΨ ψ) :
    ∀ᶠ lam in 𝓝[>] 0, 0 < νΨ.real (D.cell lam ψ) := by
  filter_upwards [D.eventually_nu_cell_pos_ne_top hπΨ] with lam ⟨hpos, htop⟩
  exact ENNReal.toReal_pos hpos.ne' htop

end Basics

section DiscretizedSpaceSection

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
  {νΨ : Measure E} {πΨ : E → ℝ} (D : RegularDiscretization νΨ πΨ)

/-- Discretized parameter space $\Psi_\lambda = \{\psi_\lambda(\psi) : \psi \in E\}$ at scale
$\lambda$. -/
@[expose] def DiscretizedSpace (lam : ℝ) : Type _ := Set.range (D.rep lam)

/-- Discrete measurable space structure (`⊤`) on `D.DiscretizedSpace lam`. -/
instance instMeasurableSpaceDiscretizedSpace (lam : ℝ) :
    MeasurableSpace (D.DiscretizedSpace lam) := ⊤

/-- Every subset of `D.DiscretizedSpace lam` is measurable. -/
instance instDiscreteMeasurableSpaceDiscretizedSpace (lam : ℝ) :
    DiscreteMeasurableSpace (D.DiscretizedSpace lam) :=
  ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩

/-- Discrete topology (`⊥`) on `D.DiscretizedSpace lam`. -/
instance instTopologicalSpaceDiscretizedSpace (lam : ℝ) :
    TopologicalSpace (D.DiscretizedSpace lam) := ⊥

/-- `D.DiscretizedSpace lam` carries the discrete topology. -/
instance instDiscreteTopologyDiscretizedSpace (lam : ℝ) :
    DiscreteTopology (D.DiscretizedSpace lam) := ⟨rfl⟩

/-- Coercion from `D.DiscretizedSpace lam` to its underlying point in `E`. -/
instance instCoeOutDiscretizedSpace (lam : ℝ) :
    CoeOut (D.DiscretizedSpace lam) E := ⟨Subtype.val⟩

/-- Countability of `D.DiscretizedSpace lam` when `0 < lam`. -/
instance instCountableDiscretizedSpace (lam : ℝ) [h : Fact (0 < lam)] :
    Countable (D.DiscretizedSpace lam) :=
  (D.countable_range_rep h.out).to_subtype

/-- `D.DiscretizedSpace lam` is countable whenever $\lambda > 0$. -/
lemma countable_discretizedSpace {lam : ℝ} (hlam : 0 < lam) :
    Countable (D.DiscretizedSpace lam) :=
  (D.countable_range_rep hlam).to_subtype

/-- Extensionality for points of `D.DiscretizedSpace lam`. -/
@[ext]
lemma discretizedSpace_ext {lam : ℝ} {u v : D.DiscretizedSpace lam} (h : (u : E) = (v : E)) :
    u = v :=
  Subtype.ext h

/-- Projection map $\psi \mapsto \psi_\lambda(\psi)$ from $E$ into `D.DiscretizedSpace lam`. -/
@[expose] def toDiscretized (lam : ℝ) (ψ : E) : D.DiscretizedSpace lam :=
  ⟨D.rep lam ψ, Set.mem_range_self ψ⟩

instance instNonemptyDiscretizedSpace [Nonempty E] (lam : ℝ) :
    Nonempty (D.DiscretizedSpace lam) :=
  ⟨D.toDiscretized lam (Classical.arbitrary E)⟩

/-- Coercion of `D.toDiscretized lam ψ` to `E` is `D.rep lam ψ`. -/
@[simp, grind =]
lemma coe_toDiscretized (lam : ℝ) (ψ : E) : ((D.toDiscretized lam ψ : E)) = D.rep lam ψ := by rfl

/-- `D.toDiscretized lam` is surjective onto `D.DiscretizedSpace lam`. -/
lemma toDiscretized_surjective (lam : ℝ) : Function.Surjective (D.toDiscretized lam) := by
  rintro ⟨_, ψ, rfl⟩
  exact ⟨ψ, rfl⟩

/-- The cell $B_\lambda(u)$ associated to a discretized point $u \in \Psi_\lambda$. -/
@[expose] def cellOf {lam : ℝ} (u : D.DiscretizedSpace lam) : Set E := D.cell lam (u : E)

/-- Definitional unfolding of `cellOf`. -/
lemma cellOf_def {lam : ℝ} :
    (D.cellOf : D.DiscretizedSpace lam → Set E) =
      fun u : D.DiscretizedSpace lam ↦ D.cell lam (u : E) := by rfl

/-- Evaluation of `cellOf` at $u$. -/
lemma cellOf_apply {lam : ℝ} (u : D.DiscretizedSpace lam) :
    D.cellOf u = D.cell lam (u : E) := by rfl

/-- $B_\lambda(\psi_\lambda(\psi)) = B_\lambda(\psi)$ for $\lambda > 0$. -/
lemma cell_rep {lam : ℝ} (hlam : 0 < lam) (ψ : E) : D.cell lam (D.rep lam ψ) = D.cell lam ψ :=
  D.cell_eq_of_mem hlam (D.rep_mem_cell hlam ψ)

/-- Idempotence $\psi_\lambda(\psi_\lambda(\psi)) = \psi_\lambda(\psi)$ for $\lambda > 0$. -/
lemma rep_rep {lam : ℝ} (hlam : 0 < lam) (ψ : E) : D.rep lam (D.rep lam ψ) = D.rep lam ψ :=
  D.rep_eq_of_mem hlam (D.rep_mem_cell hlam ψ)

/-- Partition equivalence: $\psi' \in B_\lambda(\psi) \iff \psi_\lambda(\psi') =
\psi_\lambda(\psi)$ for $\lambda > 0$. -/
lemma mem_cell_iff_rep_eq {lam : ℝ} (hlam : 0 < lam) {ψ ψ' : E} :
    ψ' ∈ D.cell lam ψ ↔ D.rep lam ψ' = D.rep lam ψ := by
  refine ⟨D.rep_eq_of_mem hlam, fun heq ↦ ?_⟩
  have hcell_eq : D.cell lam ψ' = D.cell lam ψ := by
    calc D.cell lam ψ' = D.cell lam (D.rep lam ψ') := (D.cell_rep hlam ψ').symm
      _ = D.cell lam (D.rep lam ψ) := by rw [heq]
      _ = D.cell lam ψ := D.cell_rep hlam ψ
  rw [← hcell_eq]
  exact D.mem_cell hlam ψ'

/-- Symmetry of cell membership for $\lambda > 0$. -/
lemma mem_cell_symm {lam : ℝ} (hlam : 0 < lam) {ψ ψ' : E} :
    ψ' ∈ D.cell lam ψ ↔ ψ ∈ D.cell lam ψ' := by
  simp only [D.mem_cell_iff_rep_eq hlam, eq_comm]

/-- Left inverse property `D.toDiscretized lam (u : E) = u` for $\lambda > 0$. -/
lemma toDiscretized_coe {lam : ℝ} (hlam : 0 < lam) (u : D.DiscretizedSpace lam) :
    D.toDiscretized lam (u : E) = u := by
  rcases u with ⟨_, ψ, rfl⟩
  exact D.discretizedSpace_ext (D.rep_rep hlam ψ)

/-- Cell of a projected point equals the original cell: `D.cellOf (D.toDiscretized lam ψ) =
D.cell lam ψ`. -/
@[simp, grind =]
lemma cellOf_toDiscretized {lam : ℝ} (hlam : 0 < lam) (ψ : E) :
    D.cellOf (D.toDiscretized lam ψ) = D.cell lam ψ := by
  rw [cellOf_apply, coe_toDiscretized, D.cell_rep hlam ψ]

/-- Membership in `D.cellOf u` is equivalent to `D.toDiscretized lam ψ = u` for $\lambda > 0$. -/
@[simp, grind =]
lemma mem_cellOf_iff {lam : ℝ} (hlam : 0 < lam) {ψ : E} {u : D.DiscretizedSpace lam} :
    ψ ∈ D.cellOf u ↔ D.toDiscretized lam ψ = u := by
  rw [cellOf_apply, D.mem_cell_iff_rep_eq hlam]
  constructor
  · intro h
    refine D.discretizedSpace_ext ?_
    have hcoe : D.rep lam (u : E) = (u : E) :=
      congrArg (fun v : D.DiscretizedSpace lam ↦ (v : E)) (D.toDiscretized_coe hlam u)
    calc ((D.toDiscretized lam ψ : E)) = D.rep lam ψ := rfl
      _ = D.rep lam (u : E) := h
      _ = (u : E) := hcoe
  · intro h
    have hcoe : (u : E) = D.rep lam (u : E) :=
      (congrArg (fun v : D.DiscretizedSpace lam ↦ (v : E)) (D.toDiscretized_coe hlam u)).symm
    calc D.rep lam ψ = ((D.toDiscretized lam ψ : E)) := rfl
      _ = (u : E) := congrArg (fun v : D.DiscretizedSpace lam ↦ (v : E)) h
      _ = D.rep lam (u : E) := hcoe

/-- Every representative $u \in \Psi_\lambda$ belongs to its own cell $B_\lambda(u)$ for
$\lambda > 0$. -/
lemma coe_mem_cellOf {lam : ℝ} (hlam : 0 < lam) (u : D.DiscretizedSpace lam) :
    (u : E) ∈ D.cellOf u :=
  D.mem_cell hlam (u : E)

/-- Every `D.cellOf u` is measurable for $\lambda > 0$. -/
lemma measurableSet_cellOf {lam : ℝ} (hlam : 0 < lam) (u : D.DiscretizedSpace lam) :
    MeasurableSet (D.cellOf u) :=
  D.measurableSet_cell hlam (u : E)

/-- Distinct points in `D.DiscretizedSpace lam` have disjoint cells for $\lambda > 0$. -/
lemma disjoint_cellOf_of_ne {lam : ℝ} (hlam : 0 < lam) {u v : D.DiscretizedSpace lam}
    (hne : u ≠ v) : Disjoint (D.cellOf u) (D.cellOf v) :=
  Set.disjoint_left.mpr fun _ hu hv ↦
    hne ((D.mem_cellOf_iff hlam).mp hu |>.symm.trans ((D.mem_cellOf_iff hlam).mp hv))

/-- Pairwise disjointness of `{D.cellOf u}` for $\lambda > 0$. -/
lemma pairwise_disjoint_cellOf {lam : ℝ} (hlam : 0 < lam) :
    Pairwise (Function.onFun Disjoint (D.cellOf : D.DiscretizedSpace lam → Set E)) :=
  fun _ _ hne ↦ D.disjoint_cellOf_of_ne hlam hne

/-- The cells `{D.cellOf u}` cover `E` for $\lambda > 0$. -/
lemma iUnion_cellOf {lam : ℝ} (hlam : 0 < lam) :
    (⋃ u : D.DiscretizedSpace lam, D.cellOf u) = Set.univ := by
  ext ψ
  simp only [mem_iUnion, mem_univ, iff_true]
  exact ⟨D.toDiscretized lam ψ, (D.mem_cellOf_iff hlam).mpr rfl⟩

/-- `D.toDiscretized lam : E → D.DiscretizedSpace lam` is measurable for $\lambda > 0$. -/
lemma measurable_toDiscretized {lam : ℝ} (hlam : 0 < lam) : Measurable (D.toDiscretized lam) := by
  intro s _
  have hpre : D.toDiscretized lam ⁻¹' s = ⋃ u ∈ s, D.cellOf u := by
    ext ψ
    simp only [mem_preimage, mem_iUnion, D.mem_cellOf_iff hlam, exists_prop, exists_eq_right']
  rw [hpre]
  have _ : Countable (D.DiscretizedSpace lam) := D.countable_discretizedSpace hlam
  exact MeasurableSet.biUnion s.to_countable fun u _ ↦ D.measurableSet_cellOf hlam u

end DiscretizedSpaceSection

section DiscretizedMeasures

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
  {νΨ : Measure E} {πΨ : E → ℝ} (D : RegularDiscretization νΨ πΨ)

/-- Discretized prior density $\pi_{\Psi,\lambda}(u) = \Pi_\Psi(B_\lambda(u))$ on
$\Psi_\lambda$. -/
noncomputable def discretizedPrior (lam : ℝ) (u : D.DiscretizedSpace lam) : ℝ :=
  (densityMeasure νΨ πΨ).real (D.cellOf u)

/-- Definitional unfolding of `discretizedPrior`. -/
lemma discretizedPrior_def (lam : ℝ) :
    D.discretizedPrior lam = fun u ↦ (densityMeasure νΨ πΨ).real (D.cellOf u) := by rfl

/-- Evaluation of `discretizedPrior` at $u$. -/
@[simp, grind =]
lemma discretizedPrior_apply (lam : ℝ) (u : D.DiscretizedSpace lam) :
    D.discretizedPrior lam u = (densityMeasure νΨ πΨ).real (D.cellOf u) := by rfl

/-- Discretized prior at `D.toDiscretized lam ψ` equals `(densityMeasure νΨ πΨ).real (D.cell lam ψ)`
for $\lambda > 0$. -/
lemma discretizedPrior_toDiscretized {lam : ℝ} (hlam : 0 < lam) (ψ : E) :
    D.discretizedPrior lam (D.toDiscretized lam ψ) = (densityMeasure νΨ πΨ).real (D.cell lam ψ) :=
  by rw [discretizedPrior_apply, D.cellOf_toDiscretized hlam]

/-- Strict positivity of `discretizedPrior` for $\lambda > 0$. -/
lemma discretizedPrior_pos {lam : ℝ} (hlam : 0 < lam) (u : D.DiscretizedSpace lam) :
    0 < D.discretizedPrior lam u :=
  D.prior_cell_pos hlam (u : E)

/-- Discretized posterior density $\pi_{\Psi,\lambda}(u \mid x) = \Pi_\Psi(B_\lambda(u) \mid x)$
on $\Psi_\lambda$. -/
noncomputable def discretizedPosterior (πPost : E → ℝ) (lam : ℝ)
    (u : D.DiscretizedSpace lam) : ℝ :=
  (densityMeasure νΨ πPost).real (D.cellOf u)

/-- Definitional unfolding of `discretizedPosterior`. -/
lemma discretizedPosterior_def (πPost : E → ℝ) (lam : ℝ) :
    D.discretizedPosterior πPost lam = fun u ↦ (densityMeasure νΨ πPost).real (D.cellOf u) := by
  rfl

/-- Evaluation of `discretizedPosterior` at $u$. -/
@[simp, grind =]
lemma discretizedPosterior_apply (πPost : E → ℝ) (lam : ℝ) (u : D.DiscretizedSpace lam) :
    D.discretizedPosterior πPost lam u = (densityMeasure νΨ πPost).real (D.cellOf u) := by rfl

/-- Nonnegativity of `discretizedPosterior`. -/
lemma discretizedPosterior_nonneg (πPost : E → ℝ) (lam : ℝ) (u : D.DiscretizedSpace lam) :
    0 ≤ D.discretizedPosterior πPost lam u :=
  measureReal_nonneg

/-- Discretized posterior at `D.toDiscretized lam ψ` equals
`(densityMeasure νΨ πPost).real (D.cell lam ψ)` for $\lambda > 0$. -/
lemma discretizedPosterior_toDiscretized {lam : ℝ} (hlam : 0 < lam) (πPost : E → ℝ) (ψ : E) :
    D.discretizedPosterior πPost lam (D.toDiscretized lam ψ) =
      (densityMeasure νΨ πPost).real (D.cell lam ψ) := by
  rw [discretizedPosterior_apply, D.cellOf_toDiscretized hlam]

/-- Discretized relative belief ratio
$RB_{\Psi,\lambda}(u \mid x) = \pi_{\Psi,\lambda}(u \mid x) / \pi_{\Psi,\lambda}(u)$. -/
noncomputable def discretizedRBRatio (πPost : E → ℝ) (lam : ℝ)
    (u : D.DiscretizedSpace lam) : ℝ :=
  relativeBeliefRatio (D.discretizedPrior lam) (D.discretizedPosterior πPost lam) u

/-- Definitional unfolding of `discretizedRBRatio`. -/
lemma discretizedRBRatio_def (πPost : E → ℝ) (lam : ℝ) :
    D.discretizedRBRatio πPost lam =
      relativeBeliefRatio (D.discretizedPrior lam) (D.discretizedPosterior πPost lam) := by rfl

/-- Evaluation of `discretizedRBRatio` at $u$. -/
@[simp, grind =]
lemma discretizedRBRatio_apply (πPost : E → ℝ) (lam : ℝ) (u : D.DiscretizedSpace lam) :
    D.discretizedRBRatio πPost lam u =
      D.discretizedPosterior πPost lam u / D.discretizedPrior lam u := by
  rw [discretizedRBRatio, relativeBeliefRatio_apply]

/-- Nonnegativity of `discretizedRBRatio`. -/
lemma discretizedRBRatio_nonneg (πPost : E → ℝ) (lam : ℝ) (u : D.DiscretizedSpace lam) :
    0 ≤ D.discretizedRBRatio πPost lam u := by
  rw [discretizedRBRatio_apply]
  exact div_nonneg measureReal_nonneg measureReal_nonneg

/-- Cell relative belief ratio
$RB_\Psi(B_\lambda(\psi) \mid x) = \Pi_\Psi(B_\lambda(\psi) \mid x) /
\Pi_\Psi(B_\lambda(\psi))$. -/
noncomputable def cellRBRatio (πPost : E → ℝ) (lam : ℝ) (ψ : E) : ℝ :=
  (densityMeasure νΨ πPost).real (D.cell lam ψ) / (densityMeasure νΨ πΨ).real (D.cell lam ψ)

/-- Definitional unfolding of `cellRBRatio`. -/
lemma cellRBRatio_def (πPost : E → ℝ) (lam : ℝ) :
    D.cellRBRatio πPost lam = fun ψ ↦
      (densityMeasure νΨ πPost).real (D.cell lam ψ) / (densityMeasure νΨ πΨ).real (D.cell lam ψ) :=
  by rfl

/-- Evaluation of `cellRBRatio` at $\psi$. -/
@[simp, grind =]
lemma cellRBRatio_apply (πPost : E → ℝ) (lam : ℝ) (ψ : E) :
    D.cellRBRatio πPost lam ψ =
      (densityMeasure νΨ πPost).real (D.cell lam ψ) / (densityMeasure νΨ πΨ).real (D.cell lam ψ) :=
  by rfl

/-- `D.cellRBRatio πPost lam ψ` equals `setRelativeBeliefRatio` on `D.cell lam ψ`. -/
lemma cellRBRatio_eq_setRelativeBeliefRatio (πPost : E → ℝ) (lam : ℝ) (ψ : E) :
    D.cellRBRatio πPost lam ψ =
      setRelativeBeliefRatio (densityMeasure νΨ πΨ) (densityMeasure νΨ πPost) (D.cell lam ψ) := by
  rw [cellRBRatio_apply, setRelativeBeliefRatio_apply]

/-- Nonnegativity of `cellRBRatio`. -/
lemma cellRBRatio_nonneg (πPost : E → ℝ) (lam : ℝ) (ψ : E) :
    0 ≤ D.cellRBRatio πPost lam ψ :=
  div_nonneg measureReal_nonneg measureReal_nonneg

/-- Compatibility between `cellRBRatio` and `discretizedRBRatio` at `D.toDiscretized lam ψ` for
$\lambda > 0$. -/
lemma cellRBRatio_eq_discretizedRBRatio {lam : ℝ} (hlam : 0 < lam) (πPost : E → ℝ) (ψ : E) :
    D.cellRBRatio πPost lam ψ = D.discretizedRBRatio πPost lam (D.toDiscretized lam ψ) := by
  rw [cellRBRatio_apply, discretizedRBRatio_apply, D.discretizedPosterior_toDiscretized hlam,
    D.discretizedPrior_toDiscretized hlam]

/-- Evaluation of `discretizedRBRatio` in terms of `cellRBRatio` at `(u : E)`. -/
lemma discretizedRBRatio_eq_cellRBRatio (πPost : E → ℝ) (lam : ℝ)
    (u : D.DiscretizedSpace lam) :
    D.discretizedRBRatio πPost lam u = D.cellRBRatio πPost lam (u : E) := by
  rw [discretizedRBRatio_apply, cellRBRatio_apply, discretizedPosterior_apply,
    discretizedPrior_apply, cellOf_apply]

/-- `cellRBRatio` is invariant under passing to the representative `D.rep lam ψ` for
$\lambda > 0$. -/
lemma cellRBRatio_rep {lam : ℝ} (hlam : 0 < lam) (πPost : E → ℝ) (ψ : E) :
    D.cellRBRatio πPost lam (D.rep lam ψ) = D.cellRBRatio πPost lam ψ := by
  simp only [cellRBRatio_apply, D.cell_rep hlam]

/-- `cellRBRatio` is constant on each cell for $\lambda > 0$. -/
lemma cellRBRatio_eq_of_mem {lam : ℝ} (hlam : 0 < lam) (πPost : E → ℝ) {ψ ψ' : E}
    (hmem : ψ' ∈ D.cell lam ψ) : D.cellRBRatio πPost lam ψ' = D.cellRBRatio πPost lam ψ := by
  simp only [cellRBRatio_apply, D.cell_eq_of_mem hlam hmem]

private lemma summable_cellOf_real {g : E → ℝ} {lam : ℝ} (hlam : 0 < lam)
    [IsFiniteMeasure (densityMeasure νΨ g)] :
    Summable (fun u : D.DiscretizedSpace lam ↦ (densityMeasure νΨ g).real (D.cellOf u)) := by
  have _ : Countable (D.DiscretizedSpace lam) := D.countable_discretizedSpace hlam
  have hsum_enn :
      ∑' u : D.DiscretizedSpace lam, densityMeasure νΨ g (D.cellOf u) =
        densityMeasure νΨ g Set.univ := by
    rw [← measure_iUnion (D.pairwise_disjoint_cellOf hlam) (D.measurableSet_cellOf hlam),
      D.iUnion_cellOf hlam]
  have hne : ∑' u : D.DiscretizedSpace lam, densityMeasure νΨ g (D.cellOf u) ≠ ⊤ := by
    rw [hsum_enn]; exact measure_ne_top _ _
  exact ENNReal.summable_toReal hne

private lemma tsum_cellOf_real {g : E → ℝ} {lam : ℝ} (hlam : 0 < lam)
    [IsFiniteMeasure (densityMeasure νΨ g)] :
    ∑' u : D.DiscretizedSpace lam, (densityMeasure νΨ g).real (D.cellOf u) =
      (densityMeasure νΨ g).real Set.univ := by
  have _ : Countable (D.DiscretizedSpace lam) := D.countable_discretizedSpace hlam
  have hsum_enn :
      ∑' u : D.DiscretizedSpace lam, densityMeasure νΨ g (D.cellOf u) =
        densityMeasure νΨ g Set.univ := by
    rw [← measure_iUnion (D.pairwise_disjoint_cellOf hlam) (D.measurableSet_cellOf hlam),
      D.iUnion_cellOf hlam]
  have hfin : ∀ u : D.DiscretizedSpace lam, densityMeasure νΨ g (D.cellOf u) ≠ ⊤ := fun u ↦
    measure_ne_top _ _
  simp_rw [measureReal_def]
  rw [← ENNReal.tsum_toReal_eq hfin, hsum_enn]

/-- Summability of `discretizedPrior` under any finite prior measure for $\lambda > 0$. -/
lemma summable_discretizedPrior_of_isFiniteMeasure {lam : ℝ} (hlam : 0 < lam)
    [IsFiniteMeasure (densityMeasure νΨ πΨ)] : Summable (D.discretizedPrior lam) :=
  D.summable_cellOf_real hlam

/-- Total mass $1$ of `discretizedPrior` under a probability prior measure for $\lambda > 0$. -/
theorem tsum_discretizedPrior_eq_one {lam : ℝ} (hlam : 0 < lam)
    [IsProbabilityMeasure (densityMeasure νΨ πΨ)] :
    ∑' u : D.DiscretizedSpace lam, D.discretizedPrior lam u = 1 := by
  simpa [discretizedPrior_def, probReal_univ] using D.tsum_cellOf_real (g := πΨ) hlam

/-- Summability of `discretizedPosterior` under any finite posterior measure for $\lambda > 0$. -/
lemma summable_discretizedPosterior_of_isFiniteMeasure {πPost : E → ℝ} {lam : ℝ} (hlam : 0 < lam)
    [IsFiniteMeasure (densityMeasure νΨ πPost)] :
    Summable (D.discretizedPosterior πPost lam) :=
  D.summable_cellOf_real hlam

/-- Total sum of `discretizedPosterior` equals `(densityMeasure νΨ πPost).real Set.univ` for
$\lambda > 0$. -/
lemma tsum_discretizedPosterior_eq_measureReal_univ {πPost : E → ℝ} {lam : ℝ} (hlam : 0 < lam)
    [IsFiniteMeasure (densityMeasure νΨ πPost)] :
    ∑' u : D.DiscretizedSpace lam, D.discretizedPosterior πPost lam u =
      (densityMeasure νΨ πPost).real Set.univ :=
  D.tsum_cellOf_real (g := πPost) hlam

/-- Total mass $1$ of `discretizedPosterior` under a probability posterior measure for
$\lambda > 0$. -/
theorem tsum_discretizedPosterior_eq_one {πPost : E → ℝ} {lam : ℝ} (hlam : 0 < lam)
    [IsProbabilityMeasure (densityMeasure νΨ πPost)] :
    ∑' u : D.DiscretizedSpace lam, D.discretizedPosterior πPost lam u = 1 := by
  simpa [discretizedPosterior_def, probReal_univ] using D.tsum_cellOf_real (g := πPost) hlam

/-- Pushforward of a finite density measure along `D.toDiscretized lam` equals the counting-measure
density over the discretized cell masses for $\lambda > 0$. -/
theorem map_toDiscretized_densityMeasure {g : E → ℝ} {lam : ℝ} (hlam : 0 < lam)
    [IsFiniteMeasure (densityMeasure νΨ g)] :
    (densityMeasure νΨ g).map (D.toDiscretized lam) =
      densityMeasure Measure.count (fun u : D.DiscretizedSpace lam ↦
        (densityMeasure νΨ g).real (D.cellOf u)) := by
  have _ : Countable (D.DiscretizedSpace lam) := D.countable_discretizedSpace hlam
  ext s hs
  rw [Measure.map_apply (D.measurable_toDiscretized hlam) hs,
    densityMeasure_apply Measure.count _ hs, lintegral_countable _ s.to_countable]
  have hpre : D.toDiscretized lam ⁻¹' s = ⋃ u : s, D.cellOf u.1 := by
    ext ψ
    simp only [mem_preimage, mem_iUnion, Subtype.exists, D.mem_cellOf_iff hlam, exists_prop,
      exists_eq_right']
  have hdisj : Pairwise (Function.onFun Disjoint fun u : s ↦ D.cellOf u.1) := fun _ _ hne ↦
    D.disjoint_cellOf_of_ne hlam (Subtype.coe_ne_coe.mpr hne)
  rw [hpre, measure_iUnion hdisj fun u ↦ D.measurableSet_cellOf hlam u.1]
  refine tsum_congr fun u ↦ ?_
  rw [Measure.count_singleton, mul_one, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Pushforward of the prior measure along `D.toDiscretized lam` equals `densityMeasure
Measure.count (D.discretizedPrior lam)` for $\lambda > 0$. -/
theorem map_toDiscretized_priorMeasure {lam : ℝ} (hlam : 0 < lam)
    [IsFiniteMeasure (densityMeasure νΨ πΨ)] :
    (densityMeasure νΨ πΨ).map (D.toDiscretized lam) =
      densityMeasure Measure.count (D.discretizedPrior lam) :=
  D.map_toDiscretized_densityMeasure hlam

/-- Pushforward of the posterior measure along `D.toDiscretized lam` equals `densityMeasure
Measure.count (D.discretizedPosterior πPost lam)` for $\lambda > 0$. -/
theorem map_toDiscretized_posteriorMeasure {πPost : E → ℝ} {lam : ℝ} (hlam : 0 < lam)
    [IsFiniteMeasure (densityMeasure νΨ πPost)] :
    (densityMeasure νΨ πPost).map (D.toDiscretized lam) =
      densityMeasure Measure.count (D.discretizedPosterior πPost lam) :=
  D.map_toDiscretized_densityMeasure hlam

/-- Bochner integral of a function composed with `D.toDiscretized lam` against a finite density
measure equals its integral against the discretized counting-measure density for $\lambda > 0$. -/
theorem integral_comp_toDiscretized_densityMeasure {g : E → ℝ} {lam : ℝ} (hlam : 0 < lam)
    [IsFiniteMeasure (densityMeasure νΨ g)] (f : D.DiscretizedSpace lam → ℝ) :
    ∫ ψ, f (D.toDiscretized lam ψ) ∂densityMeasure νΨ g =
      ∫ u, f u ∂densityMeasure Measure.count (fun u : D.DiscretizedSpace lam ↦
        (densityMeasure νΨ g).real (D.cellOf u)) := by
  rw [← D.map_toDiscretized_densityMeasure hlam,
    integral_map (D.measurable_toDiscretized hlam).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]

/-- Lebesgue integral of a function composed with `D.toDiscretized lam` against a finite density
measure equals its integral against the discretized counting-measure density for $\lambda > 0$. -/
theorem lintegral_comp_toDiscretized_densityMeasure {g : E → ℝ} {lam : ℝ} (hlam : 0 < lam)
    [IsFiniteMeasure (densityMeasure νΨ g)] (f : D.DiscretizedSpace lam → ℝ≥0∞) :
    ∫⁻ ψ, f (D.toDiscretized lam ψ) ∂densityMeasure νΨ g =
      ∫⁻ u, f u ∂densityMeasure Measure.count (fun u : D.DiscretizedSpace lam ↦
        (densityMeasure νΨ g).real (D.cellOf u)) := by
  rw [← D.map_toDiscretized_densityMeasure hlam,
    lintegral_map Measurable.of_discrete (D.measurable_toDiscretized hlam)]

end DiscretizedMeasures

end RegularDiscretization

/-! ### Shrinking-Cell Ratio Limits and Integral Ratio Bounds -/

private lemma tendsto_cell_densityMeasure_real_div {E ι : Type*} [TopologicalSpace E]
    [MeasurableSpace E] {ν : Measure E} {g : E → ℝ} {ψ : E}
    (hg_cont : ContinuousAt g ψ) (hg_nn : ∀ ζ, 0 ≤ g ζ) {l : Filter ι} {N : ι → Set E}
    (hN_meas : ∀ᶠ i in l, MeasurableSet (N i)) (hN_nhds : ∀ U ∈ 𝓝 ψ, ∀ᶠ i in l, N i ⊆ U)
    (hN_pos : ∀ᶠ i in l, 0 < ν (N i) ∧ ν (N i) ≠ ⊤) :
    Tendsto (fun i ↦ (densityMeasure ν g).real (N i) / ν.real (N i)) l (𝓝 (g ψ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hU : g ⁻¹' Metric.ball (g ψ) (ε / 2) ∈ 𝓝 ψ :=
    hg_cont (Metric.ball_mem_nhds (g ψ) (half_pos hε))
  filter_upwards [hN_meas, hN_nhds _ hU, hN_pos] with i hi_meas hi_sub ⟨hi_pos, hi_fin⟩
  have hν_real_pos : 0 < ν.real (N i) := ENNReal.toReal_pos hi_pos.ne' hi_fin
  have hmem_abs : ∀ ζ ∈ N i, |g ζ - g ψ| < ε / 2 := fun ζ hζ ↦ by
    simpa [Metric.mem_ball, Real.dist_eq] using hi_sub hζ
  have h_lower_enn : ENNReal.ofReal (g ψ - ε / 2) * ν (N i) ≤ densityMeasure ν g (N i) := by
    rw [densityMeasure_apply _ _ hi_meas, ← setLIntegral_const]
    exact setLIntegral_mono' hi_meas fun ζ hζ ↦
      ENNReal.ofReal_le_ofReal (by linarith [(abs_lt.mp (hmem_abs ζ hζ)).1])
  have h_upper_enn : densityMeasure ν g (N i) ≤ ENNReal.ofReal (g ψ + ε / 2) * ν (N i) := by
    rw [densityMeasure_apply _ _ hi_meas, ← setLIntegral_const]
    exact setLIntegral_mono' hi_meas fun ζ hζ ↦
      ENNReal.ofReal_le_ofReal (by linarith [(abs_lt.mp (hmem_abs ζ hζ)).2])
  have h_fin_dens : densityMeasure ν g (N i) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hi_fin) h_upper_enn
  have h_upper_real : (densityMeasure ν g).real (N i) ≤ (g ψ + ε / 2) * ν.real (N i) := by
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hi_fin) h_upper_enn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [hg_nn ψ]), ← measureReal_def,
      ← measureReal_def] at htr
  have h_lower_real : (g ψ - ε / 2) * ν.real (N i) ≤ (densityMeasure ν g).real (N i) := by
    by_cases hnonneg : 0 ≤ g ψ - ε / 2
    · have htr := ENNReal.toReal_mono h_fin_dens h_lower_enn
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnonneg, ← measureReal_def,
        ← measureReal_def] at htr
    · push Not at hnonneg
      exact (mul_nonpos_of_nonpos_of_nonneg hnonneg.le hν_real_pos.le).trans measureReal_nonneg
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(le_div_iff₀ hν_real_pos).mpr h_lower_real],
    by linarith [(div_le_iff₀ hν_real_pos).mpr h_upper_real]⟩

namespace RegularDiscretization

section ConvergenceAndBounds

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
  {νΨ : Measure E} {πΨ : E → ℝ} (D : RegularDiscretization νΨ πΨ)

/-- Shrinking-cell posterior density ratio limit: if $\pi_{\mathrm{post}}$ is continuous at $\psi$
and nonnegative, and $\pi_\Psi(\psi) > 0$, then
$\Pi_\Psi(B_\lambda(\psi) \mid x) / \nu_\Psi(B_\lambda(\psi)) \to \pi_{\mathrm{post}}(\psi)$ as
$\lambda \to 0^+$. -/
theorem tendsto_posterior_cell_ratio {πPost : E → ℝ} {ψ : E} (hcont : ContinuousAt πPost ψ)
    (hnn : ∀ ζ, 0 ≤ πPost ζ) (hπΨ : 0 < πΨ ψ) :
    Tendsto (fun lam ↦ (densityMeasure νΨ πPost).real (D.cell lam ψ) / νΨ.real (D.cell lam ψ))
      (𝓝[>] 0) (𝓝 (πPost ψ)) :=
  tendsto_cell_densityMeasure_real_div hcont hnn
    (Eventually.mono self_mem_nhdsWithin fun _ hlam ↦ D.measurableSet_cell hlam ψ)
    (fun _ hU ↦ D.tendsto_cell_nhds ψ hU) (D.eventually_nu_cell_pos_ne_top hπΨ)

/-- Shrinking-cell relative belief ratio limit: if $\pi_{\mathrm{post}}$ is continuous at $\psi$ and
nonnegative, and $\pi_\Psi(\psi) > 0$, then
$RB_\Psi(B_\lambda(\psi) \mid x) \to RB_\Psi(\psi \mid x)$ as $\lambda \to 0^+$. -/
theorem tendsto_cellRBRatio {πPost : E → ℝ} {ψ : E} (hcont : ContinuousAt πPost ψ)
    (hnn : ∀ ζ, 0 ≤ πPost ζ) (hπΨ : 0 < πΨ ψ) :
    Tendsto (fun lam ↦ D.cellRBRatio πPost lam ψ) (𝓝[>] 0)
      (𝓝 (relativeBeliefRatio πΨ πPost ψ)) := by
  rw [relativeBeliefRatio_apply]
  have ht_post := D.tendsto_posterior_cell_ratio hcont hnn hπΨ
  have ht_prior := D.tendsto_prior_ratio ψ
  refine (ht_post.div ht_prior hπΨ.ne').congr' ?_
  filter_upwards [D.eventually_nu_real_cell_pos hπΨ] with lam hnu
  change (densityMeasure νΨ πPost).real (D.cell lam ψ) / νΨ.real (D.cell lam ψ) /
      ((densityMeasure νΨ πΨ).real (D.cell lam ψ) / νΨ.real (D.cell lam ψ)) =
    D.cellRBRatio πPost lam ψ
  rw [div_div_div_cancel_right₀ hnu.ne', cellRBRatio_apply]

/-- Mean-value integral-ratio upper bound on a discretization cell: if $\pi_\Psi,
\pi_{\mathrm{post}} \ge 0$ and $\pi_{\mathrm{post}}(\zeta) \le M\,\pi_\Psi(\zeta)$ for all
$\zeta \in B_\lambda(\psi)$, then $RB_\Psi(B_\lambda(\psi) \mid x) \le M$. -/
theorem cellRBRatio_le_of_forall_le_mul {πPost : E → ℝ} {lam : ℝ} (hlam : 0 < lam) {ψ : E}
    {M : ℝ} (hπΨ : ∀ ζ, 0 ≤ πΨ ζ) (hπPost : ∀ ζ, 0 ≤ πPost ζ)
    (hle : ∀ ζ ∈ D.cell lam ψ, πPost ζ ≤ M * πΨ ζ) :
    D.cellRBRatio πPost lam ψ ≤ M := by
  have hM : 0 ≤ M := by
    by_contra! hM_lt
    have hπΨ_zero : ∀ ζ ∈ D.cell lam ψ, πΨ ζ = 0 := fun ζ hζ ↦ by
      have h0 : 0 ≤ M * πΨ ζ := (hπPost ζ).trans (hle ζ hζ)
      have h1 : M * πΨ ζ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hM_lt.le (hπΨ ζ)
      exact (mul_eq_zero.mp (le_antisymm h1 h0)).resolve_left hM_lt.ne
    have hdens_zero : densityMeasure νΨ πΨ (D.cell lam ψ) = 0 := by
      rw [densityMeasure_apply νΨ πΨ (D.measurableSet_cell hlam ψ)]
      exact setLIntegral_eq_zero (D.measurableSet_cell hlam ψ) fun ζ hζ ↦ by
        simp [hπΨ_zero ζ hζ]
    exact (D.prior_cell_measure_pos hlam ψ).ne' hdens_zero
  have h_enn :
      densityMeasure νΨ πPost (D.cell lam ψ) ≤
        ENNReal.ofReal M * densityMeasure νΨ πΨ (D.cell lam ψ) := by
    rw [densityMeasure_apply νΨ πPost (D.measurableSet_cell hlam ψ),
      densityMeasure_apply νΨ πΨ (D.measurableSet_cell hlam ψ),
      ← lintegral_const_mul' (ENNReal.ofReal M) _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (D.measurableSet_cell hlam ψ) fun ζ hζ ↦ ?_
    rw [← ENNReal.ofReal_mul hM]
    exact ENNReal.ofReal_le_ofReal (hle ζ hζ)
  have hreal :
      (densityMeasure νΨ πPost).real (D.cell lam ψ) ≤
        M * (densityMeasure νΨ πΨ).real (D.cell lam ψ) := by
    have hfin : ENNReal.ofReal M * densityMeasure νΨ πΨ (D.cell lam ψ) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (D.prior_cell_measure_ne_top hlam ψ)
    have htr := ENNReal.toReal_mono hfin h_enn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM, ← measureReal_def, ← measureReal_def] at htr
  rw [cellRBRatio_apply]
  exact (div_le_iff₀ (D.prior_cell_pos hlam ψ)).mpr hreal

/-- Integral-ratio upper bound in terms of `relativeBeliefRatio`: if $\pi_\Psi > 0$ and
$RB_\Psi(\zeta \mid x) \le M$ on $B_\lambda(\psi)$, then $RB_\Psi(B_\lambda(\psi) \mid x) \le M$.
-/
theorem cellRBRatio_le_of_relativeBeliefRatio_le {πPost : E → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {ψ : E} {M : ℝ} (hπΨ : ∀ ζ ∈ D.cell lam ψ, 0 < πΨ ζ) (hπΨ_nn : ∀ ζ, 0 ≤ πΨ ζ)
    (hπPost : ∀ ζ, 0 ≤ πPost ζ) (hle : ∀ ζ ∈ D.cell lam ψ, relativeBeliefRatio πΨ πPost ζ ≤ M) :
    D.cellRBRatio πPost lam ψ ≤ M :=
  D.cellRBRatio_le_of_forall_le_mul hlam hπΨ_nn hπPost fun ζ hζ ↦ by
    have h := hle ζ hζ
    rw [relativeBeliefRatio_apply] at h
    exact (div_le_iff₀ (hπΨ ζ hζ)).mp h

/-- Mean-value integral-ratio lower bound on a discretization cell. -/
theorem le_cellRBRatio_of_forall_mul_le {πPost : E → ℝ} {lam : ℝ} (hlam : 0 < lam)
    [IsFiniteMeasure (densityMeasure νΨ πPost)] {ψ : E} {m : ℝ} (hm : 0 ≤ m)
    (hle : ∀ ζ ∈ D.cell lam ψ, m * πΨ ζ ≤ πPost ζ) :
    m ≤ D.cellRBRatio πPost lam ψ := by
  have h_enn :
      ENNReal.ofReal m * densityMeasure νΨ πΨ (D.cell lam ψ) ≤
        densityMeasure νΨ πPost (D.cell lam ψ) := by
    rw [densityMeasure_apply νΨ πΨ (D.measurableSet_cell hlam ψ),
      densityMeasure_apply νΨ πPost (D.measurableSet_cell hlam ψ),
      ← lintegral_const_mul' (ENNReal.ofReal m) _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (D.measurableSet_cell hlam ψ) fun ζ hζ ↦ ?_
    rw [← ENNReal.ofReal_mul hm]
    exact ENNReal.ofReal_le_ofReal (hle ζ hζ)
  have hreal :
      m * (densityMeasure νΨ πΨ).real (D.cell lam ψ) ≤
        (densityMeasure νΨ πPost).real (D.cell lam ψ) := by
    have htr := ENNReal.toReal_mono (measure_ne_top _ _) h_enn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hm, ← measureReal_def, ← measureReal_def] at htr
  rw [cellRBRatio_apply]
  exact (le_div_iff₀ (D.prior_cell_pos hlam ψ)).mpr hreal

end ConvergenceAndBounds

/-! ### Section 5: Undiscretization Algebra and Measure Preservation -/

section Undiscretization

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
  {νΨ : Measure E} {πΨ : E → ℝ} (D : RegularDiscretization νΨ πΨ)

/-- Undiscretization of a subset $S \subseteq \Psi_\lambda$: $S^{\mathrm{undisc}} =
\bigcup_{u \in S} B_\lambda(u) \subseteq E$. -/
def undiscretize (lam : ℝ) (S : Set (D.DiscretizedSpace lam)) : Set E :=
  ⋃ u ∈ S, D.cellOf u

/-- Definitional unfolding of `undiscretize`. -/
lemma undiscretize_def (lam : ℝ) (S : Set (D.DiscretizedSpace lam)) :
    D.undiscretize lam S = ⋃ u ∈ S, D.cellOf u := by rfl

/-- Membership characterization for `undiscretize`: for $\lambda > 0$,
$\psi \in \mathrm{undiscretize}\,\lambda\,S \iff \psi_\lambda(\psi) \in S$. -/
@[simp, grind =]
lemma mem_undiscretize_iff {lam : ℝ} (hlam : 0 < lam) {S : Set (D.DiscretizedSpace lam)}
    {ψ : E} : ψ ∈ D.undiscretize lam S ↔ D.toDiscretized lam ψ ∈ S := by
  simp only [undiscretize_def, mem_iUnion, D.mem_cellOf_iff hlam, exists_prop, exists_eq_right']

/-- Preimage identity `D.undiscretize lam S = D.toDiscretized lam ⁻¹' S` for $\lambda > 0$. -/
lemma undiscretize_eq_preimage {lam : ℝ} (hlam : 0 < lam) (S : Set (D.DiscretizedSpace lam)) :
    D.undiscretize lam S = D.toDiscretized lam ⁻¹' S := by
  ext ψ; exact D.mem_undiscretize_iff hlam

/-- Every undiscretized set is measurable for $\lambda > 0$, even for arbitrary uncountable
set-theoretic combinations of discretized sets. -/
lemma measurableSet_undiscretize {lam : ℝ} (hlam : 0 < lam) (S : Set (D.DiscretizedSpace lam)) :
    MeasurableSet (D.undiscretize lam S) := by
  rw [D.undiscretize_eq_preimage hlam S]
  exact D.measurable_toDiscretized hlam MeasurableSpace.measurableSet_top

/-- Undiscretization of the empty set is empty. -/
@[simp, grind =]
lemma undiscretize_empty (lam : ℝ) : D.undiscretize lam ∅ = ∅ := by simp [undiscretize_def]

/-- Undiscretization of `Set.univ` is `Set.univ` for $\lambda > 0$. -/
@[simp, grind =]
lemma undiscretize_univ {lam : ℝ} (hlam : 0 < lam) : D.undiscretize lam Set.univ = Set.univ := by
  ext ψ; simp [D.mem_undiscretize_iff hlam]

/-- Undiscretization of a singleton $\{u\}$ is `D.cellOf u`. -/
@[simp, grind =]
lemma undiscretize_singleton (lam : ℝ) (u : D.DiscretizedSpace lam) :
    D.undiscretize lam {u} = D.cellOf u := by simp [undiscretize_def]

/-- Monotonicity of `undiscretize`. -/
lemma undiscretize_mono (lam : ℝ) {S₁ S₂ : Set (D.DiscretizedSpace lam)} (h : S₁ ⊆ S₂) :
    D.undiscretize lam S₁ ⊆ D.undiscretize lam S₂ :=
  Set.biUnion_mono h fun _ _ ↦ le_rfl

/-- Inclusion equivalence for `undiscretize` when $\lambda > 0$. -/
lemma undiscretize_subset_iff {lam : ℝ} (hlam : 0 < lam) {S₁ S₂ : Set (D.DiscretizedSpace lam)} :
    D.undiscretize lam S₁ ⊆ D.undiscretize lam S₂ ↔ S₁ ⊆ S₂ := by
  rw [D.undiscretize_eq_preimage hlam S₁, D.undiscretize_eq_preimage hlam S₂]
  exact (D.toDiscretized_surjective lam).preimage_subset_preimage_iff

/-- `undiscretize` commutes with union. -/
lemma undiscretize_union (lam : ℝ) (S₁ S₂ : Set (D.DiscretizedSpace lam)) :
    D.undiscretize lam (S₁ ∪ S₂) = D.undiscretize lam S₁ ∪ D.undiscretize lam S₂ := by
  simp only [undiscretize_def, Set.biUnion_union]

/-- `undiscretize` commutes with intersection for $\lambda > 0$. -/
lemma undiscretize_inter {lam : ℝ} (hlam : 0 < lam) (S₁ S₂ : Set (D.DiscretizedSpace lam)) :
    D.undiscretize lam (S₁ ∩ S₂) = D.undiscretize lam S₁ ∩ D.undiscretize lam S₂ := by
  simp only [D.undiscretize_eq_preimage hlam, Set.preimage_inter]

/-- `undiscretize` commutes with complement for $\lambda > 0$. -/
lemma undiscretize_compl {lam : ℝ} (hlam : 0 < lam) (S : Set (D.DiscretizedSpace lam)) :
    D.undiscretize lam Sᶜ = (D.undiscretize lam S)ᶜ := by
  simp only [D.undiscretize_eq_preimage hlam, Set.preimage_compl]

/-- `undiscretize` commutes with set difference for $\lambda > 0$. -/
lemma undiscretize_sdiff {lam : ℝ} (hlam : 0 < lam) (S₁ S₂ : Set (D.DiscretizedSpace lam)) :
    D.undiscretize lam (S₁ \ S₂) = D.undiscretize lam S₁ \ D.undiscretize lam S₂ := by
  simp only [D.undiscretize_eq_preimage hlam, Set.preimage_sdiff]

/-- `undiscretize` commutes with symmetric difference for $\lambda > 0$. -/
lemma undiscretize_symmDiff {lam : ℝ} (hlam : 0 < lam) (S₁ S₂ : Set (D.DiscretizedSpace lam)) :
    D.undiscretize lam (symmDiff S₁ S₂) =
      symmDiff (D.undiscretize lam S₁) (D.undiscretize lam S₂) := by
  simp only [symmDiff_def, D.undiscretize_union, D.undiscretize_sdiff hlam]

/-- `undiscretize` commutes with arbitrary indexed unions. -/
lemma undiscretize_iUnion {ι : Type*} (lam : ℝ) (S : ι → Set (D.DiscretizedSpace lam)) :
    D.undiscretize lam (⋃ i, S i) = ⋃ i, D.undiscretize lam (S i) := by
  ext ψ
  simp only [undiscretize_def, mem_iUnion, exists_prop]
  exact ⟨fun ⟨u, ⟨i, hi⟩, h⟩ ↦ ⟨i, u, hi, h⟩, fun ⟨i, u, hi, h⟩ ↦ ⟨u, ⟨i, hi⟩, h⟩⟩

/-- `undiscretize` commutes with arbitrary indexed intersections for $\lambda > 0$. -/
lemma undiscretize_iInter {ι : Type*} {lam : ℝ} (hlam : 0 < lam)
    (S : ι → Set (D.DiscretizedSpace lam)) :
    D.undiscretize lam (⋂ i, S i) = ⋂ i, D.undiscretize lam (S i) := by
  simp only [D.undiscretize_eq_preimage hlam, Set.preimage_iInter]

/-- `undiscretize` commutes with `Filter.liminf` for $\lambda > 0$. -/
lemma undiscretize_liminf {ι : Type*} {lam : ℝ} (hlam : 0 < lam) (l : Filter ι)
    (S : ι → Set (D.DiscretizedSpace lam)) :
    D.undiscretize lam (Filter.liminf S l) =
      Filter.liminf (fun i ↦ D.undiscretize lam (S i)) l := by
  ext ψ; simp only [D.mem_undiscretize_iff hlam, Filter.mem_liminf_iff_eventually_mem]

/-- `undiscretize` commutes with `Filter.limsup` for $\lambda > 0$. -/
lemma undiscretize_limsup {ι : Type*} {lam : ℝ} (hlam : 0 < lam) (l : Filter ι)
    (S : ι → Set (D.DiscretizedSpace lam)) :
    D.undiscretize lam (Filter.limsup S l) =
      Filter.limsup (fun i ↦ D.undiscretize lam (S i)) l := by
  ext ψ; simp only [D.mem_undiscretize_iff hlam, Filter.mem_limsup_iff_frequently_mem]

/-- Extended-nonnegative posterior mass of an undiscretized set equals the counting-measure
posterior mass of the discretized set for $\lambda > 0$. -/
theorem measure_undiscretize_eq {πPost : E → ℝ} {lam : ℝ} (hlam : 0 < lam)
    [IsFiniteMeasure (densityMeasure νΨ πPost)] (S : Set (D.DiscretizedSpace lam)) :
    densityMeasure νΨ πPost (D.undiscretize lam S) =
      densityMeasure Measure.count (D.discretizedPosterior πPost lam) S := by
  rw [D.undiscretize_eq_preimage hlam S, ← Measure.map_apply (D.measurable_toDiscretized hlam)
    MeasurableSpace.measurableSet_top, D.map_toDiscretized_posteriorMeasure hlam]

/-- Real-valued posterior probability of an undiscretized set equals the counting-measure
posterior probability of the discretized set for $\lambda > 0$. -/
theorem measureReal_undiscretize_eq {πPost : E → ℝ} {lam : ℝ} (hlam : 0 < lam)
    [IsFiniteMeasure (densityMeasure νΨ πPost)] (S : Set (D.DiscretizedSpace lam)) :
    (densityMeasure νΨ πPost).real (D.undiscretize lam S) =
      (densityMeasure Measure.count (D.discretizedPosterior πPost lam)).real S := by
  simp only [measureReal_def, D.measure_undiscretize_eq hlam S]

/-- Real-valued prior probability of an undiscretized set equals the counting-measure prior
probability of the discretized set for $\lambda > 0$. -/
theorem measureReal_undiscretize_prior_eq {lam : ℝ} (hlam : 0 < lam)
    [IsFiniteMeasure (densityMeasure νΨ πΨ)] (S : Set (D.DiscretizedSpace lam)) :
    (densityMeasure νΨ πΨ).real (D.undiscretize lam S) =
      (densityMeasure Measure.count (D.discretizedPrior lam)).real S := by
  simp only [measureReal_def, D.undiscretize_eq_preimage hlam S,
    ← Measure.map_apply (D.measurable_toDiscretized hlam) MeasurableSpace.measurableSet_top,
    D.map_toDiscretized_priorMeasure hlam]

/-- Undiscretization of the discretized relative belief superlevel set $\{u :
RB_{\Psi,\lambda}(u \mid x) \ge c\}$ equals $\{ \psi : RB_\Psi(B_\lambda(\psi) \mid x) \ge c\}$
for $\lambda > 0$. -/
lemma undiscretize_superlevel_discretizedRBRatio {lam : ℝ} (hlam : 0 < lam) (πPost : E → ℝ)
    (c : ℝ) :
    D.undiscretize lam {u : D.DiscretizedSpace lam | c ≤ D.discretizedRBRatio πPost lam u} =
      {ψ : E | c ≤ D.cellRBRatio πPost lam ψ} := by
  ext ψ
  rw [D.mem_undiscretize_iff hlam, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    D.cellRBRatio_eq_discretizedRBRatio hlam]

/-- The discretized relative belief credible threshold `rbCredibleThreshold` equals the supremum
of thresholds $c$ for `{ψ | c ≤ D.cellRBRatio πPost lam ψ}` for $\lambda > 0$. -/
lemma rbCredibleThreshold_discretized_eq {lam : ℝ} (hlam : 0 < lam) {πPost : E → ℝ}
    [IsFiniteMeasure (densityMeasure νΨ πPost)] (γ : ℝ) :
    rbCredibleThreshold Measure.count (D.discretizedPrior lam)
        (D.discretizedPosterior πPost lam) γ =
      sSup {c : ℝ | γ ≤ (densityMeasure νΨ πPost).real
        {ψ : E | c ≤ D.cellRBRatio πPost lam ψ}} := by
  rw [rbCredibleThreshold_def]
  congr 1; ext c
  simp only [Set.mem_ofPred_eq]
  rw [← D.undiscretize_superlevel_discretizedRBRatio hlam πPost c,
    D.measureReal_undiscretize_eq hlam]
  rfl

/-- Undiscretization of the discretized relative belief $\gamma$-credible region equals
$\{\psi : c_{\lambda,\gamma}(x) \le RB_\Psi(B_\lambda(\psi) \mid x)\}$ for $\lambda > 0$. -/
lemma undiscretize_rbCredibleRegion_discretized {lam : ℝ} (hlam : 0 < lam) (πPost : E → ℝ)
    (γ : ℝ) :
    D.undiscretize lam (rbCredibleRegion Measure.count (D.discretizedPrior lam)
        (D.discretizedPosterior πPost lam) γ) =
      {ψ : E | rbCredibleThreshold Measure.count (D.discretizedPrior lam)
        (D.discretizedPosterior πPost lam) γ ≤ D.cellRBRatio πPost lam ψ} := by
  simpa [rbCredibleRegion_def, discretizedRBRatio_def] using
    D.undiscretize_superlevel_discretizedRBRatio hlam πPost
      (rbCredibleThreshold Measure.count (D.discretizedPrior lam)
        (D.discretizedPosterior πPost lam) γ)

end Undiscretization

end RegularDiscretization

/-! ### Local Finiteness and Uniform Prior-Floor Schedules -/

section LocalFiniteness

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
  {νΨ : Measure E} {πΨ : E → ℝ}

/-- A regular discretization is locally finite if at every scale $\lambda > 0$, only finitely many
discretized cells intersect any closed metric ball. -/
def IsLocallyFiniteDiscretization (D : RegularDiscretization νΨ πΨ) : Prop :=
  ∀ {lam : ℝ}, 0 < lam → ∀ (ψ₀ : E) (R : ℝ),
    {u : D.DiscretizedSpace lam | (D.cellOf u ∩ Metric.closedBall ψ₀ R).Nonempty}.Finite

/-- Definitional unfolding of `IsLocallyFiniteDiscretization`. -/
lemma isLocallyFiniteDiscretization_def (D : RegularDiscretization νΨ πΨ) :
    IsLocallyFiniteDiscretization D =
      ∀ {lam : ℝ}, 0 < lam → ∀ (ψ₀ : E) (R : ℝ),
        {u : D.DiscretizedSpace lam | (D.cellOf u ∩ Metric.closedBall ψ₀ R).Nonempty}.Finite := by
  rfl

/-- Characterization of `IsLocallyFiniteDiscretization`. -/
@[grind =]
lemma isLocallyFiniteDiscretization_iff {D : RegularDiscretization νΨ πΨ} :
    IsLocallyFiniteDiscretization D ↔
      ∀ {lam : ℝ}, 0 < lam → ∀ (ψ₀ : E) (R : ℝ),
        {u : D.DiscretizedSpace lam | (D.cellOf u ∩ Metric.closedBall ψ₀ R).Nonempty}.Finite := by
  rfl

/-- On a locally finite discretization, the discretized prior has a strictly positive uniform lower
bound across all cells meeting a given closed ball. -/
theorem exists_pos_le_discretizedPrior_on_closedBall {D : RegularDiscretization νΨ πΨ}
    (hLF : IsLocallyFiniteDiscretization D) {lam : ℝ} (hlam : 0 < lam) (ψ₀ : E) (R : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : D.DiscretizedSpace lam,
      (D.cellOf u ∩ Metric.closedBall ψ₀ R).Nonempty → c ≤ D.discretizedPrior lam u := by
  classical
  let S : Set (D.DiscretizedSpace lam) :=
    {u | (D.cellOf u ∩ Metric.closedBall ψ₀ R).Nonempty}
  have hfin : S.Finite := hLF hlam ψ₀ R
  by_cases hne : S.Nonempty
  · let Fs : Finset (D.DiscretizedSpace lam) := hfin.toFinset
    have hFs_ne : Fs.Nonempty := (Set.Finite.toFinset_nonempty hfin).mpr hne
    refine ⟨Fs.inf' hFs_ne (D.discretizedPrior lam), ?_, fun u hu ↦ ?_⟩
    · rw [Finset.lt_inf'_iff]
      exact fun u _ ↦ D.discretizedPrior_pos hlam u
    · exact Finset.inf'_le (D.discretizedPrior lam) ((Set.Finite.mem_toFinset hfin).mpr hu)
  · refine ⟨1, zero_lt_one, fun u hu ↦ absurd ⟨u, hu⟩ hne⟩

/-- Corollary of local finiteness: `(densityMeasure νΨ πΨ).real (D.cell lam ψ)` has a strictly
positive uniform lower bound over $\psi \in \overline{B}(\psi_0, R)$. -/
theorem exists_pos_le_prior_cell_on_closedBall {D : RegularDiscretization νΨ πΨ}
    (hLF : IsLocallyFiniteDiscretization D) {lam : ℝ} (hlam : 0 < lam) (ψ₀ : E) (R : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ ψ ∈ Metric.closedBall ψ₀ R,
      c ≤ (densityMeasure νΨ πΨ).real (D.cell lam ψ) := by
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_le_discretizedPrior_on_closedBall hLF hlam ψ₀ R
  refine ⟨c, hc_pos, fun ψ hψ ↦ ?_⟩
  rw [← D.discretizedPrior_toDiscretized hlam ψ]
  exact hc_le (D.toDiscretized lam ψ) ⟨ψ, (D.mem_cellOf_iff hlam).mpr rfl, hψ⟩

/-- Existence of a uniform-$x$ truncation schedule $\eta(\lambda) \to 0^+$ that eventually lies
below $\Pi_\Psi(B_\lambda(\psi))$ for every fixed $\psi \in E$. -/
theorem exists_tendsto_pos_eventually_le_prior_cell [Nonempty E]
    {D : RegularDiscretization νΨ πΨ} (hLF : IsLocallyFiniteDiscretization D) :
    ∃ η : ℝ → ℝ, (∀ {lam : ℝ}, 0 < lam → 0 < η lam) ∧ Tendsto η (𝓝[>] 0) (𝓝[>] 0) ∧
      ∀ ψ : E, ∀ᶠ lam in 𝓝[>] 0, η lam ≤ D.discretizedPrior lam (D.toDiscretized lam ψ) := by
  classical
  let ψ₀ : E := Classical.arbitrary E
  have hchoice : ∀ lam : ℝ, 0 < lam →
      ∃ c : ℝ, 0 < c ∧ ∀ u : D.DiscretizedSpace lam,
        (D.cellOf u ∩ Metric.closedBall ψ₀ (1 / lam)).Nonempty → c ≤ D.discretizedPrior lam u :=
    fun lam hlam ↦ exists_pos_le_discretizedPrior_on_closedBall hLF hlam ψ₀ (1 / lam)
  let η : ℝ → ℝ := fun lam ↦ if h : 0 < lam then min lam (hchoice lam h).choose else 0
  have hη_eq : ∀ {lam : ℝ} (hlam : 0 < lam), η lam = min lam (hchoice lam hlam).choose :=
    fun hlam ↦ by simp only [η]; split_ifs; rfl
  have hη_pos : ∀ {lam : ℝ}, 0 < lam → 0 < η lam := fun hlam ↦ by
    rw [hη_eq hlam]; exact lt_min hlam (hchoice _ hlam).choose_spec.1
  have hη_tend0 : Tendsto η (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with lam hlam using (hη_pos hlam).le
    · filter_upwards [self_mem_nhdsWithin] with lam hlam
      rw [hη_eq hlam]; exact min_le_left _ _
  have hη_tend : Tendsto η (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hη_tend0, Eventually.mono self_mem_nhdsWithin fun _ ↦ hη_pos⟩
  refine ⟨η, hη_pos, hη_tend, fun ψ ↦ ?_⟩
  have h_inv : Ioo (0 : ℝ) (1 / (dist ψ ψ₀ + 1)) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (by positivity)
  filter_upwards [h_inv] with lam hlam
  have hball : ψ ∈ Metric.closedBall ψ₀ (1 / lam) := by
    rw [Metric.mem_closedBall, one_div]
    have h2 : dist ψ ψ₀ + 1 < lam⁻¹ :=
      (lt_inv_comm₀ hlam.1 (by positivity)).mp (by simpa [one_div] using hlam.2)
    linarith [lt_add_one (dist ψ ψ₀)]
  rw [hη_eq hlam.1]
  refine (min_le_right _ _).trans ?_
  exact (hchoice lam hlam.1).choose_spec.2 (D.toDiscretized lam ψ)
    ⟨ψ, (D.mem_cellOf_iff hlam.1).mpr rfl, hball⟩

end LocalFiniteness

/-! ### Canonical Cubic-Grid Instantiations on $\mathbb{R}$ and $\mathbb{R}^k$ -/

private lemma prior_cell_pos_of_isBounded {E : Type*} [PseudoMetricSpace E] [ProperSpace E]
    [MeasurableSpace E] {νΨ : Measure E} {πΨ : E → ℝ} (hcont : Continuous πΨ)
    (hpos : ∀ ζ : E, 0 < πΨ ζ) {s : Set E} (hs_meas : MeasurableSet s)
    (hs_ne : (closure s).Nonempty) (hs_bdd : Bornology.IsBounded s)
    (hvol_pos : 0 < νΨ s) (hvol_ne_top : νΨ s ≠ ⊤) :
    0 < (densityMeasure νΨ πΨ).real s := by
  have hs_comp : IsCompact (closure s) := hs_bdd.isCompact_closure
  obtain ⟨ζmin, _, hmin⟩ := hs_comp.exists_isMinOn hs_ne hcont.continuousOn
  obtain ⟨ζmax, _, hmax⟩ := hs_comp.exists_isMaxOn hs_ne hcont.continuousOn
  have h_lower : ENNReal.ofReal (πΨ ζmin) * νΨ s ≤ densityMeasure νΨ πΨ s := by
    rw [densityMeasure_apply νΨ πΨ hs_meas, ← setLIntegral_const]
    exact setLIntegral_mono' hs_meas fun ζ hζ ↦ ENNReal.ofReal_le_ofReal (hmin (subset_closure hζ))
  have h_upper : densityMeasure νΨ πΨ s ≤ ENNReal.ofReal (πΨ ζmax) * νΨ s := by
    rw [densityMeasure_apply νΨ πΨ hs_meas, ← setLIntegral_const]
    exact setLIntegral_mono' hs_meas fun ζ hζ ↦ ENNReal.ofReal_le_ofReal (hmax (subset_closure hζ))
  have hdens_pos : 0 < densityMeasure νΨ πΨ s :=
    lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (hpos ζmin)).ne' hvol_pos.ne') h_lower
  have hdens_top : densityMeasure νΨ πΨ s ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol_ne_top) h_upper
  rw [measureReal_def]
  exact ENNReal.toReal_pos hdens_pos.ne' hdens_top

section RealGrid

/-- Canonical equal-width interval cell $[\lfloor \psi / \lambda \rfloor \lambda,
(\lfloor \psi / \lambda \rfloor + 1) \lambda)$ on $\mathbb{R}$. -/
noncomputable def realGridCell (lam ψ : ℝ) : Set ℝ :=
  Set.Ico (⌊ψ / lam⌋ * lam) ((⌊ψ / lam⌋ + 1) * lam)

/-- Definitional unfolding of `realGridCell`. -/
lemma realGridCell_def (lam ψ : ℝ) :
    realGridCell lam ψ = Set.Ico (⌊ψ / lam⌋ * lam) ((⌊ψ / lam⌋ + 1) * lam) := by rfl

/-- Evaluation of `realGridCell`. -/
@[simp, grind =]
lemma realGridCell_apply (lam ψ : ℝ) :
    realGridCell lam ψ = Set.Ico (⌊ψ / lam⌋ * lam) ((⌊ψ / lam⌋ + 1) * lam) := by rfl

/-- Canonical representative $\lfloor \psi / \lambda \rfloor \lambda$ for `realGridCell`. -/
noncomputable def realGridRep (lam ψ : ℝ) : ℝ := ⌊ψ / lam⌋ * lam

/-- Definitional unfolding of `realGridRep`. -/
lemma realGridRep_def (lam ψ : ℝ) : realGridRep lam ψ = ⌊ψ / lam⌋ * lam := by rfl

/-- Evaluation of `realGridRep`. -/
@[simp, grind =]
lemma realGridRep_apply (lam ψ : ℝ) : realGridRep lam ψ = ⌊ψ / lam⌋ * lam := by rfl

private lemma mem_realGridCell {lam : ℝ} (hlam : 0 < lam) (ψ : ℝ) : ψ ∈ realGridCell lam ψ := by
  rw [realGridCell_apply, Set.mem_Ico]
  exact ⟨(le_div_iff₀ hlam).mp (Int.floor_le (ψ / lam)),
    (div_lt_iff₀ hlam).mp (Int.lt_floor_add_one (ψ / lam))⟩

private lemma realGrid_floor_eq_of_mem {lam : ℝ} (hlam : 0 < lam) {ψ ψ' : ℝ}
    (hmem : ψ' ∈ realGridCell lam ψ) : ⌊ψ' / lam⌋ = ⌊ψ / lam⌋ := by
  rw [realGridCell_apply, Set.mem_Ico] at hmem
  exact Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hlam).mpr hmem.1, (div_lt_iff₀ hlam).mpr hmem.2⟩

/-- Canonical equal-width interval regular discretization on $\mathbb{R}$ with Lebesgue measure
for any continuous strictly positive density $\pi_\Psi : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def realGridDiscretization (πΨ : ℝ → ℝ) (hcont : Continuous πΨ)
    (hpos : ∀ ψ : ℝ, 0 < πΨ ψ) : RegularDiscretization volume πΨ where
  cell := realGridCell
  rep := realGridRep
  mem_cell hlam ψ := mem_realGridCell hlam ψ
  measurableSet_cell _ _ := measurableSet_Ico
  measurable_rep {lam} _ := by
    have hfl : Measurable fun ψ : ℝ ↦ (⌊ψ / lam⌋ : ℝ) :=
      Measurable.of_discrete.comp (Int.measurable_floor.comp (measurable_id.div_const lam))
    exact hfl.mul_const lam
  cell_eq_of_mem {lam} hlam {_ _} hmem := by
    simp only [realGridCell_apply, realGrid_floor_eq_of_mem hlam hmem]
  rep_mem_cell {lam} hlam ψ := by
    rw [realGridRep_apply, realGridCell_apply, Set.mem_Ico, add_mul, one_mul]
    exact ⟨le_rfl, lt_add_of_pos_right _ hlam⟩
  rep_eq_of_mem {lam} hlam {_ _} hmem := by
    simp only [realGridRep_apply, realGrid_floor_eq_of_mem hlam hmem]
  countable_range_rep {lam} _ := by
    refine (Set.countable_range fun z : ℤ ↦ (z : ℝ) * lam).mono ?_
    rintro _ ⟨ψ, rfl⟩
    exact ⟨⌊ψ / lam⌋, rfl⟩
  prior_cell_pos {lam} hlam ψ := by
    refine prior_cell_pos_of_isBounded hcont hpos measurableSet_Ico
      ⟨ψ, subset_closure (mem_realGridCell hlam ψ)⟩ (Metric.isBounded_Ico _ _) ?_ ?_
    · rw [realGridCell_apply, Real.volume_Ico, ENNReal.ofReal_pos, add_mul, one_mul]; linarith
    · rw [realGridCell_apply, Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  isBounded_cell _ _ := Metric.isBounded_Ico _ _
  bddAbove_diam_cell {lam} hlam := by
    refine ⟨lam, Set.forall_mem_range.mpr fun ψ ↦ ?_⟩
    rw [realGridCell_apply, Real.diam_Ico (by rw [add_mul, one_mul]; linarith [hlam]),
      add_mul, one_mul]
    linarith
  tendsto_sup_diam := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) ?_ ?_
    · filter_upwards with lam using Real.iSup_nonneg fun _ ↦ Metric.diam_nonneg
    · filter_upwards [self_mem_nhdsWithin] with lam hlam
      refine ciSup_le fun ψ ↦ ?_
      rw [realGridCell_apply, Real.diam_Ico (by rw [add_mul, one_mul]; linarith [hlam.out]),
        add_mul, one_mul]
      exact le_of_eq (by dsimp; ring)
  tendsto_prior_ratio ψ := by
    refine tendsto_cell_densityMeasure_real_div hcont.continuousAt (fun ζ ↦ (hpos ζ).le)
      (Eventually.of_forall fun _ ↦ measurableSet_Ico) (fun U hU ↦ ?_) ?_
    · obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU
      filter_upwards [Ioo_mem_nhdsGT hr_pos] with lam hlam ζ hζ
      refine hr_sub ?_
      change dist ζ ψ < r
      have h1 := mem_realGridCell hlam.1 ψ
      rw [realGridCell_apply, Set.mem_Ico] at hζ h1
      have hsub : ((⌊ψ / lam⌋ : ℝ) + 1) * lam - ⌊ψ / lam⌋ * lam = lam := by ring
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hlam.2], by linarith [hlam.2]⟩
    · filter_upwards [self_mem_nhdsWithin] with lam hlam
      rw [realGridCell_apply, Real.volume_Ico, add_mul, one_mul]
      exact ⟨ENNReal.ofReal_pos.mpr (by linarith [hlam.out]), ENNReal.ofReal_ne_top⟩

/-- The canonical equal-width interval discretization on $\mathbb{R}$ is locally finite. -/
theorem isLocallyFinite_realGridDiscretization (πΨ : ℝ → ℝ) (hcont : Continuous πΨ)
    (hpos : ∀ ψ : ℝ, 0 < πΨ ψ) :
    IsLocallyFiniteDiscretization (realGridDiscretization πΨ hcont hpos) := by
  intro lam hlam ψ₀ R
  let D := realGridDiscretization πΨ hcont hpos
  let a : ℤ := ⌈(ψ₀ - (lam + max 0 R)) / lam⌉
  let b : ℤ := ⌊(ψ₀ + (lam + max 0 R)) / lam⌋
  have hfin : (D.toDiscretized lam '' ((fun z : ℤ ↦ (z : ℝ) * lam) '' Set.Icc a b)).Finite :=
    ((Set.finite_Icc a b).image _).image _
  refine hfin.subset fun u hu ↦ ?_
  obtain ⟨ζ, hζ_cell, hζ_ball⟩ := hu
  obtain ⟨ψ, rfl⟩ := D.toDiscretized_surjective lam u
  rw [D.cellOf_toDiscretized hlam] at hζ_cell
  let z : ℤ := ⌊ψ / lam⌋
  have hζ_mem : ζ ∈ Set.Ico ((z : ℝ) * lam) (((z : ℝ) + 1) * lam) := hζ_cell
  rw [Set.mem_Ico, add_mul, one_mul] at hζ_mem
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hζ_ball
  have hmax : R ≤ max 0 R := le_max_right 0 R
  have hz_mem : z ∈ Set.Icc a b :=
    ⟨Int.ceil_le.mpr ((div_le_iff₀ hlam).mpr (by linarith [hζ_mem.1, hζ_mem.2, hζ_ball.1])),
      Int.le_floor.mpr ((le_div_iff₀ hlam).mpr (by linarith [hζ_mem.1, hζ_mem.2, hζ_ball.2]))⟩
  refine ⟨(z : ℝ) * lam, ⟨z, hz_mem, rfl⟩, D.discretizedSpace_ext ?_⟩
  change realGridRep lam ((z : ℝ) * lam) = realGridRep lam ψ
  simp [realGridRep_apply, z, mul_div_cancel_right₀ _ hlam.ne', Int.floor_intCast]

end RealGrid

section EuclideanGrid

/-- Canonical equal-volume cubic cell on `EuclideanSpace ℝ (Fin k)` at scale $\lambda > 0$. -/
noncomputable def euclideanGridCell (k : ℕ) (lam : ℝ) (ψ : EuclideanSpace ℝ (Fin k)) :
    Set (EuclideanSpace ℝ (Fin k)) :=
  {ζ | ∀ i : Fin k, ζ i ∈ Set.Ico (⌊ψ i / lam⌋ * lam) ((⌊ψ i / lam⌋ + 1) * lam)}

/-- Definitional unfolding of `euclideanGridCell`. -/
lemma euclideanGridCell_def (k : ℕ) (lam : ℝ) (ψ : EuclideanSpace ℝ (Fin k)) :
    euclideanGridCell k lam ψ =
      {ζ | ∀ i : Fin k, ζ i ∈ Set.Ico (⌊ψ i / lam⌋ * lam) ((⌊ψ i / lam⌋ + 1) * lam)} := by
  rfl

/-- Membership characterization for `euclideanGridCell`. -/
@[simp, grind =]
lemma mem_euclideanGridCell_iff {k : ℕ} {lam : ℝ} {ψ ζ : EuclideanSpace ℝ (Fin k)} :
    ζ ∈ euclideanGridCell k lam ψ ↔
      ∀ i : Fin k, ζ i ∈ Set.Ico (⌊ψ i / lam⌋ * lam) ((⌊ψ i / lam⌋ + 1) * lam) := by
  rfl

/-- Canonical corner representative of `euclideanGridCell k lam ψ`. -/
noncomputable def euclideanGridRep (k : ℕ) (lam : ℝ) (ψ : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i ↦ ⌊ψ i / lam⌋ * lam

/-- Definitional unfolding of `euclideanGridRep`. -/
lemma euclideanGridRep_def (k : ℕ) (lam : ℝ) (ψ : EuclideanSpace ℝ (Fin k)) :
    euclideanGridRep k lam ψ = WithLp.toLp 2 fun i ↦ ⌊ψ i / lam⌋ * lam := by rfl

/-- Coordinate evaluation of `euclideanGridRep`. -/
@[simp, grind =]
lemma euclideanGridRep_apply (k : ℕ) (lam : ℝ) (ψ : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    euclideanGridRep k lam ψ i = ⌊ψ i / lam⌋ * lam := by rfl

private lemma mem_euclideanGridCell {k : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (ψ : EuclideanSpace ℝ (Fin k)) : ψ ∈ euclideanGridCell k lam ψ := fun i ↦ by
  rw [Set.mem_Ico]
  exact ⟨(le_div_iff₀ hlam).mp (Int.floor_le (ψ i / lam)),
    (div_lt_iff₀ hlam).mp (Int.lt_floor_add_one (ψ i / lam))⟩

private lemma euclideanGrid_floor_eq_of_mem {k : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {ψ ψ' : EuclideanSpace ℝ (Fin k)} (hmem : ψ' ∈ euclideanGridCell k lam ψ) (i : Fin k) :
    ⌊ψ' i / lam⌋ = ⌊ψ i / lam⌋ := by
  have hi := hmem i
  rw [Set.mem_Ico] at hi
  exact Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hlam).mpr hi.1, (div_lt_iff₀ hlam).mpr hi.2⟩

private lemma measurableSet_euclideanGridCell (k : ℕ) (lam : ℝ) (ψ : EuclideanSpace ℝ (Fin k)) :
    MeasurableSet (euclideanGridCell k lam ψ) := by
  have hpre :
      euclideanGridCell k lam ψ =
        WithLp.ofLp ⁻¹' (Set.pi Set.univ fun i : Fin k ↦
          Set.Ico (⌊ψ i / lam⌋ * lam) ((⌊ψ i / lam⌋ + 1) * lam)) := by
    ext ζ; simp [mem_euclideanGridCell_iff]
  rw [hpre]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage
    (PiLp.continuous_ofLp 2 (fun _ : Fin k ↦ ℝ)).measurable

private lemma dist_euclideanGridCell_le {k : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {ψ ζ₁ ζ₂ : EuclideanSpace ℝ (Fin k)} (h₁ : ζ₁ ∈ euclideanGridCell k lam ψ)
    (h₂ : ζ₂ ∈ euclideanGridCell k lam ψ) : dist ζ₁ ζ₂ ≤ √(k : ℝ) * lam := by
  have hcoord : ∀ i : Fin k, dist (ζ₁ i) (ζ₂ i) ^ 2 ≤ lam ^ 2 := fun i ↦ by
    have hi₁ := h₁ i
    have hi₂ := h₂ i
    rw [Set.mem_Ico, add_mul, one_mul] at hi₁ hi₂
    have habs : |ζ₁ i - ζ₂ i| ≤ lam := abs_le.mpr ⟨by linarith, by linarith⟩
    simpa [Real.dist_eq, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [EuclideanSpace.dist_eq]
  calc √(∑ i : Fin k, dist (ζ₁ i) (ζ₂ i) ^ 2)
      ≤ √(∑ _ : Fin k, lam ^ 2) := Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ hcoord i)
    _ = √((k : ℝ) * lam ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = √(k : ℝ) * lam := by rw [Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_sq hlam.le]

private lemma volume_euclideanGridCell (k : ℕ) (lam : ℝ) (ψ : EuclideanSpace ℝ (Fin k)) :
    volume (euclideanGridCell k lam ψ) = (ENNReal.ofReal lam) ^ k := by
  have hpre :
      euclideanGridCell k lam ψ =
        WithLp.ofLp ⁻¹' (Set.pi Set.univ fun i : Fin k ↦
          Set.Ico (⌊ψ i / lam⌋ * lam) ((⌊ψ i / lam⌋ + 1) * lam)) := by
    ext ζ; simp [mem_euclideanGridCell_iff]
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin k)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  simp only [add_mul, one_mul, add_sub_cancel_left, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Canonical equal-volume cubic-grid regular discretization on `EuclideanSpace ℝ (Fin k)` with
Lebesgue measure for any continuous strictly positive density $\pi_\Psi$. -/
noncomputable def euclideanGridDiscretization (k : ℕ) (πΨ : EuclideanSpace ℝ (Fin k) → ℝ)
    (hcont : Continuous πΨ) (hpos : ∀ ψ : EuclideanSpace ℝ (Fin k), 0 < πΨ ψ) :
    RegularDiscretization volume πΨ where
  cell := euclideanGridCell k
  rep := euclideanGridRep k
  mem_cell hlam ψ := mem_euclideanGridCell hlam ψ
  measurableSet_cell _ ψ := measurableSet_euclideanGridCell k _ ψ
  measurable_rep {lam} _ := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).measurable.comp
      (Measurable.of_eval fun i ↦ ?_)
    have hcoord : Measurable fun ψ : EuclideanSpace ℝ (Fin k) ↦ ψ i :=
      (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) i).measurable
    exact (Measurable.of_discrete.comp (Int.measurable_floor.comp (hcoord.div_const lam))).mul_const
      lam
  cell_eq_of_mem {lam} hlam {_ _} hmem := by
    ext ζ; simp only [mem_euclideanGridCell_iff, euclideanGrid_floor_eq_of_mem hlam hmem]
  rep_mem_cell {lam} hlam ψ i := by
    rw [euclideanGridRep_apply, Set.mem_Ico, add_mul, one_mul]
    exact ⟨le_rfl, lt_add_of_pos_right _ hlam⟩
  rep_eq_of_mem {lam} hlam {_ _} hmem := by
    ext i; simp only [euclideanGridRep_apply, euclideanGrid_floor_eq_of_mem hlam hmem]
  countable_range_rep {lam} _ := by
    refine (Set.countable_range fun z : Fin k → ℤ ↦
      WithLp.toLp 2 fun i ↦ (z i : ℝ) * lam).mono ?_
    rintro _ ⟨ψ, rfl⟩
    exact ⟨fun i ↦ ⌊ψ i / lam⌋, rfl⟩
  prior_cell_pos {lam} hlam ψ := by
    have hbdd : Bornology.IsBounded (euclideanGridCell k lam ψ) :=
      Metric.isBounded_closedBall.subset fun ζ hζ ↦
        dist_euclideanGridCell_le hlam hζ (mem_euclideanGridCell hlam ψ)
    refine prior_cell_pos_of_isBounded hcont hpos (measurableSet_euclideanGridCell k lam ψ)
      ⟨ψ, subset_closure (mem_euclideanGridCell hlam ψ)⟩ hbdd ?_ ?_
    · rw [volume_euclideanGridCell k lam ψ]; exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr hlam) k
    · rw [volume_euclideanGridCell k lam ψ]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  isBounded_cell hlam ψ :=
    Metric.isBounded_closedBall.subset fun ζ hζ ↦
      dist_euclideanGridCell_le hlam hζ (mem_euclideanGridCell hlam ψ)
  bddAbove_diam_cell {lam} hlam := by
    refine ⟨√(k : ℝ) * lam, Set.forall_mem_range.mpr fun ψ ↦ ?_⟩
    exact Metric.diam_le_of_forall_dist_le (mul_nonneg (Real.sqrt_nonneg _) hlam.le)
      fun ζ₁ h₁ ζ₂ h₂ ↦ dist_euclideanGridCell_le hlam h₁ h₂
  tendsto_sup_diam := by
    have hlim : Tendsto (fun lam : ℝ ↦ √(k : ℝ) * lam) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun lam : ℝ ↦ √(k : ℝ) * lam) (𝓝[>] 0) (𝓝 (√(k : ℝ) * 0)) :=
        tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
      rwa [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards with lam using Real.iSup_nonneg fun _ ↦ Metric.diam_nonneg
    · filter_upwards [self_mem_nhdsWithin] with lam hlam
      have hlam_pos : 0 < lam := hlam
      refine ciSup_le fun ψ ↦ Metric.diam_le_of_forall_dist_le
        (mul_nonneg (Real.sqrt_nonneg _) hlam_pos.le) fun ζ₁ h₁ ζ₂ h₂ ↦
          dist_euclideanGridCell_le hlam_pos h₁ h₂
  tendsto_prior_ratio ψ := by
    refine tendsto_cell_densityMeasure_real_div hcont.continuousAt (fun ζ ↦ (hpos ζ).le)
      (Eventually.of_forall fun lam ↦ measurableSet_euclideanGridCell k lam ψ) (fun U hU ↦ ?_) ?_
    · obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU
      have h_ev : ∀ᶠ lam in 𝓝[>] (0 : ℝ), √(k : ℝ) * lam < r := by
        have hlim : Tendsto (fun lam : ℝ ↦ √(k : ℝ) * lam) (𝓝[>] 0) (𝓝 0) := by
          have h : Tendsto (fun lam : ℝ ↦ √(k : ℝ) * lam) (𝓝[>] 0) (𝓝 (√(k : ℝ) * 0)) :=
            tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
          rwa [mul_zero] at h
        exact hlim (Iio_mem_nhds hr_pos)
      filter_upwards [self_mem_nhdsWithin, h_ev] with lam hlam hlt ζ hζ
      exact hr_sub (lt_of_le_of_lt
        (dist_euclideanGridCell_le hlam hζ (mem_euclideanGridCell hlam ψ)) hlt)
    · filter_upwards [self_mem_nhdsWithin] with lam hlam
      rw [volume_euclideanGridCell k lam ψ]
      exact ⟨ENNReal.pow_pos (ENNReal.ofReal_pos.mpr hlam) k,
        ENNReal.pow_ne_top ENNReal.ofReal_ne_top⟩

/-- The canonical equal-volume cubic-grid discretization on `EuclideanSpace ℝ (Fin k)` is locally
finite. -/
theorem isLocallyFinite_euclideanGridDiscretization (k : ℕ)
    (πΨ : EuclideanSpace ℝ (Fin k) → ℝ) (hcont : Continuous πΨ)
    (hpos : ∀ ψ : EuclideanSpace ℝ (Fin k), 0 < πΨ ψ) :
    IsLocallyFiniteDiscretization (euclideanGridDiscretization k πΨ hcont hpos) := by
  intro lam hlam ψ₀ R
  let D := euclideanGridDiscretization k πΨ hcont hpos
  let a : Fin k → ℤ := fun i ↦ ⌈(ψ₀ i - (lam + max 0 R)) / lam⌉
  let b : Fin k → ℤ := fun i ↦ ⌊(ψ₀ i + (lam + max 0 R)) / lam⌋
  let box : Set (Fin k → ℤ) := Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)
  have hbox_fin : box.Finite := Set.Finite.pi fun i ↦ Set.finite_Icc (a i) (b i)
  let emb : (Fin k → ℤ) → EuclideanSpace ℝ (Fin k) := fun z ↦ WithLp.toLp 2 fun i ↦ (z i : ℝ) * lam
  have himg_fin : (D.toDiscretized lam '' (emb '' box)).Finite := (hbox_fin.image emb).image _
  refine himg_fin.subset fun u hu ↦ ?_
  obtain ⟨ζ, hζ_cell, hζ_ball⟩ := hu
  obtain ⟨ψ, rfl⟩ := D.toDiscretized_surjective lam u
  rw [D.cellOf_toDiscretized hlam] at hζ_cell
  let z : Fin k → ℤ := fun i ↦ ⌊ψ i / lam⌋
  have hζ_mem : ∀ i : Fin k, ζ i ∈ Set.Ico ((z i : ℝ) * lam) (((z i : ℝ) + 1) * lam) :=
    hζ_cell
  rw [Metric.mem_closedBall] at hζ_ball
  have hz_box : z ∈ box := fun i _ ↦ by
    have hi := hζ_mem i
    rw [Set.mem_Ico, add_mul, one_mul] at hi
    have hcoord_dist : |ζ i - ψ₀ i| ≤ R := by
      have hsq : |ζ i - ψ₀ i| ^ 2 ≤ dist ζ ψ₀ ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq]
        calc |ζ i - ψ₀ i| ^ 2 = dist (ζ i) (ψ₀ i) ^ 2 := by rw [Real.dist_eq]
          _ ≤ ∑ j : Fin k, dist (ζ j) (ψ₀ j) ^ 2 :=
              Finset.single_le_sum (f := fun j : Fin k ↦ dist (ζ j) (ψ₀ j) ^ 2)
                (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      exact (le_of_sq_le_sq hsq dist_nonneg).trans hζ_ball
    have hmax : R ≤ max 0 R := le_max_right 0 R
    have hcb := abs_le.mp hcoord_dist
    refine ⟨Int.ceil_le.mpr ((div_le_iff₀ hlam).mpr ?_),
      Int.le_floor.mpr ((le_div_iff₀ hlam).mpr ?_)⟩ <;> linarith [hi.1, hi.2, hcb.1, hcb.2]
  refine ⟨emb z, ⟨z, hz_box, rfl⟩, D.discretizedSpace_ext ?_⟩
  change euclideanGridRep k lam (emb z) = euclideanGridRep k lam ψ
  ext i
  simp [euclideanGridRep_apply, emb, z, mul_div_cancel_right₀ _ hlam.ne', Int.floor_intCast]

end EuclideanGrid

end Papers.arxiv_2406_08732
