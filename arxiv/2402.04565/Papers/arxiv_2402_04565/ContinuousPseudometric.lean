module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshito Ishiki, "Spaces of metrics are
   Baire", arXiv:2402.04565, https://arxiv.org/abs/2402.04565. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.CompatibleMetric.Defs
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.MetricSpace.Isometry

import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Spaces of Continuous Pseudometrics, Supremum Extended Metric, and Baire Category

This module formalizes the Archimedean function-space foundations of Yoshito Ishiki's paper
*Spaces of metrics are Baire* (`arXiv:2402.04565`):

- `ContinuousPseudometric X`: the space $\mathrm{CPM}(X)$ of continuous pseudometrics
  $d : X \times X \to [0, \infty)$ on a topological space $X$, together with open balls
  $U(x, r; d)$, algebraic and truncation operations, and the supremum extended metric
  $\mathcal{D}_X(d, e) = \sup_{x, y \in X} |d(x, y) - e(x, y)| \in [0, \infty]$.
- `compatibleMetricSet X` and `completeMetricSet X`: the subsets $\mathrm{Met}(X)$ and
  $\mathrm{Comp}(X)$ inside $\mathrm{CPM}(X)$, together with the canonical isometric equivalence
  `compatibleMetricEquiv X` identifying `compatibleMetricSet X` with
  `TopologicalSpace.CompatibleMetric X`.
- `baireSpace_of_mem_residual`: every comeager (`residual`) subset of a Baire space is Baire.
- `completeSpace_continuousPseudometric` and `baireSpace_continuousPseudometric`: completeness and
  Baireness of $(\mathrm{CPM}(X), \mathcal{D}_X)$.
- `IsLebesgueNumber`, `lebesgueNumberSet`, `uniformIdSet`, and
  `uniformIdSet_subset_compatibleMetricSet`: Lebesgue-number loci $\mathrm{L}(\mathcal{C})$,
  uniform-continuity loci $\mathrm{I}(w)$, and $\mathrm{I}(w) \subseteq \mathrm{Met}(X)$ for
  $w \in \mathrm{Met}(X)$.

## Main declarations

- `Papers.arxiv_2402_04565.ContinuousPseudometric`,
  `Papers.arxiv_2402_04565.ContinuousPseudometric.supEDist`,
  `Papers.arxiv_2402_04565.ContinuousPseudometric.instEMetricSpace`,
  `Papers.arxiv_2402_04565.ContinuousPseudometric.openBall`: continuous pseudometrics, open
  balls, and the supremum extended metric space structure.
- `Papers.arxiv_2402_04565.compatibleMetricSet`,
  `Papers.arxiv_2402_04565.completeMetricSet`,
  `Papers.arxiv_2402_04565.compatibleMetricEquiv`: subspaces of compatible and complete compatible
  metrics and isometric identification with `TopologicalSpace.CompatibleMetric X`.
- `Papers.arxiv_2402_04565.baireSpace_of_mem_residual`,
  `Papers.arxiv_2402_04565.completeSpace_continuousPseudometric`,
  `Papers.arxiv_2402_04565.baireSpace_continuousPseudometric`: completeness of
  $(\mathrm{CPM}(X), \mathcal{D}_X)$ and Baireness of comeager subsets.
- `Papers.arxiv_2402_04565.IsLebesgueNumber`,
  `Papers.arxiv_2402_04565.lebesgueNumberSet`,
  `Papers.arxiv_2402_04565.uniformIdSet`,
  `Papers.arxiv_2402_04565.uniformIdSet_subset_compatibleMetricSet`: Lebesgue-number and
  uniform-continuity loci.

## Source correspondence

- Source preprint: `smbaire.tex` (`arXiv:2402.04565`).
- Section 1.2: $\mathrm{CPM}(X)$, $\mathrm{Met}(X)$, $\mathcal{D}_X$,
  $U(x, r; d)$, Lebesgue numbers, $\mathrm{L}(\mathcal{C})$, $\mathrm{I}(w)$, $\mathrm{Comp}(X)$.
- Lemma 2.3: `Papers.arxiv_2402_04565.baireSpace_of_mem_residual`.
- Lemma 2.4 (Archimedean part):
  `Papers.arxiv_2402_04565.completeSpace_continuousPseudometric`,
  `Papers.arxiv_2402_04565.baireSpace_continuousPseudometric`.
- Lemma 2.5:
  `Papers.arxiv_2402_04565.uniformIdSet_subset_compatibleMetricSet`.
-/

@[expose] public section

namespace Papers.arxiv_2402_04565

open Filter Function Set TopologicalSpace Topology
open scoped ENNReal

section ContinuousPseudometricDefs

/-- A continuous pseudometric on a topological space `X`, corresponding to an element of
$\mathrm{CPM}(X)$. -/
@[ext]
structure ContinuousPseudometric (X : Type*) [TopologicalSpace X] where
  /-- Underlying distance function `dist : X → X → ℝ`. -/
  dist : X → X → ℝ
  /-- Distance from a point to itself vanishes. -/
  dist_self : ∀ x, dist x x = 0
  /-- Symmetry of `dist`. -/
  dist_comm : ∀ x y, dist x y = dist y x
  /-- Triangle inequality for `dist`. -/
  dist_triangle : ∀ x y z, dist x z ≤ dist x y + dist y z
  /-- Joint continuity of `dist` on `X × X`. -/
  continuous_dist : Continuous fun p : X × X ↦ dist p.1 p.2

namespace ContinuousPseudometric

variable {X : Type*} [TopologicalSpace X]

/-- Coercion from `ContinuousPseudometric X` to distance functions `X → X → ℝ`. -/
instance instCoeFun : CoeFun (ContinuousPseudometric X) (fun _ ↦ X → X → ℝ) where
  coe d := d.dist

/-- Evaluation of a `ContinuousPseudometric.mk` constructor via function coercion. -/
@[simp]
lemma coe_mk (dist : X → X → ℝ) (h1 h2 h3 h4) (x y : X) :
    (⟨dist, h1, h2, h3, h4⟩ : ContinuousPseudometric X) x y = dist x y :=
  rfl

/-- Pointwise extensionality for `ContinuousPseudometric X`. -/
lemma ext_iff' {d e : ContinuousPseudometric X} : d = e ↔ ∀ x y, d x y = e x y :=
  ⟨fun h _ _ ↦ h ▸ rfl, fun h ↦ ContinuousPseudometric.ext (funext₂ h)⟩

/-- Distance from a point to itself vanishes. -/
@[simp]
lemma dist_self' (d : ContinuousPseudometric X) (x : X) : d x x = 0 :=
  d.dist_self x

/-- Symmetry of a continuous pseudometric. -/
lemma dist_comm' (d : ContinuousPseudometric X) (x y : X) : d x y = d y x :=
  d.dist_comm x y

/-- Nonnegativity of a continuous pseudometric. -/
lemma dist_nonneg (d : ContinuousPseudometric X) (x y : X) : 0 ≤ d x y := by
  have h := d.dist_triangle x y x
  rw [d.dist_self x, d.dist_comm y x] at h
  linarith

/-- Continuity of the single-variable distance map `y ↦ d x y`. -/
lemma continuous_right (d : ContinuousPseudometric X) (x : X) : Continuous (fun y ↦ d x y) :=
  d.continuous_dist.comp (continuous_const.prodMk continuous_id)

/-- The `PseudoMetricSpace X` structure induced by a continuous pseudometric `d`. -/
@[instance_reducible]
noncomputable def toPseudoMetricSpace (d : ContinuousPseudometric X) : PseudoMetricSpace X where
  dist x y := d x y
  dist_self := d.dist_self
  dist_comm := d.dist_comm
  dist_triangle := d.dist_triangle

/-- The distance of `d.toPseudoMetricSpace` agrees with `d`. -/
@[simp]
lemma toPseudoMetricSpace_dist (d : ContinuousPseudometric X) (x y : X) :
    @Dist.dist X d.toPseudoMetricSpace.toDist x y = d x y :=
  rfl

/-- The open ball `U(x, r; d) = {p ∈ X | d x p < r}` centered at `x` with radius `r`. -/
def openBall (d : ContinuousPseudometric X) (x : X) (r : ℝ) : Set X :=
  {p : X | d x p < r}

/-- Definitional unfolding of `ContinuousPseudometric.openBall`. -/
lemma openBall_def (d : ContinuousPseudometric X) (x : X) (r : ℝ) :
    d.openBall x r = {p : X | d x p < r} :=
  rfl

/-- Membership characterization for `ContinuousPseudometric.openBall`. -/
@[simp, grind =]
lemma mem_openBall_iff (d : ContinuousPseudometric X) (x p : X) (r : ℝ) :
    p ∈ d.openBall x r ↔ d x p < r :=
  Iff.rfl

/-- Every open ball `d.openBall x r` of a continuous pseudometric is open in `X`. -/
lemma isOpen_openBall (d : ContinuousPseudometric X) (x : X) (r : ℝ) :
    IsOpen (d.openBall x r) :=
  isOpen_lt (d.continuous_right x) continuous_const

/-- The center `x` lies in `d.openBall x r` whenever `0 < r`. -/
lemma mem_openBall_self (d : ContinuousPseudometric X) (x : X) {r : ℝ} (hr : 0 < r) :
    x ∈ d.openBall x r := by
  simp [hr]

/-- Monotonicity of `openBall` in the radius. -/
lemma openBall_subset_openBall (d : ContinuousPseudometric X) (x : X) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    d.openBall x r₁ ⊆ d.openBall x r₂ :=
  fun _ hp ↦ lt_of_lt_of_le hp h

/-- The supremum extended distance `D_X(d, e) = ⨆ (x, y), |d x y - e x y|` in `ℝ≥0∞`. -/
noncomputable def supEDist (d e : ContinuousPseudometric X) : ℝ≥0∞ :=
  ⨆ p : X × X, ENNReal.ofReal |d p.1 p.2 - e p.1 p.2|

/-- Definitional unfolding of `ContinuousPseudometric.supEDist`. -/
lemma supEDist_def (d e : ContinuousPseudometric X) :
    supEDist d e = ⨆ p : X × X, ENNReal.ofReal |d p.1 p.2 - e p.1 p.2| :=
  rfl

/-- Triangle inequality for `ContinuousPseudometric.supEDist`. -/
theorem supEDist_triangle (d e f : ContinuousPseudometric X) :
    supEDist d f ≤ supEDist d e + supEDist e f := by
  refine iSup_le fun p ↦ ?_
  have htri : |d p.1 p.2 - f p.1 p.2| ≤ |d p.1 p.2 - e p.1 p.2| + |e p.1 p.2 - f p.1 p.2| :=
    abs_sub_le (d p.1 p.2) (e p.1 p.2) (f p.1 p.2)
  calc
    ENNReal.ofReal |d p.1 p.2 - f p.1 p.2|
        ≤ ENNReal.ofReal (|d p.1 p.2 - e p.1 p.2| + |e p.1 p.2 - f p.1 p.2|) :=
      ENNReal.ofReal_le_ofReal htri
    _ = ENNReal.ofReal |d p.1 p.2 - e p.1 p.2| + ENNReal.ofReal |e p.1 p.2 - f p.1 p.2| :=
      ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ supEDist d e + supEDist e f :=
      add_le_add (le_iSup (fun q : X × X ↦ ENNReal.ofReal |d q.1 q.2 - e q.1 q.2|) p)
        (le_iSup (fun q : X × X ↦ ENNReal.ofReal |e q.1 q.2 - f q.1 q.2|) p)

/-- Extended metric space structure on `ContinuousPseudometric X` induced by `supEDist`. -/
noncomputable instance instEMetricSpace : EMetricSpace (ContinuousPseudometric X) where
  edist := supEDist
  edist_self d := by simp [supEDist]
  edist_comm d e := by simp only [supEDist, abs_sub_comm]
  edist_triangle := supEDist_triangle
  eq_of_edist_eq_zero {d e} h := by
    rw [ext_iff']
    intro x y
    have h0 : ENNReal.ofReal |d x y - e x y| ≤ 0 :=
      (le_iSup (fun q : X × X ↦ ENNReal.ofReal |d q.1 q.2 - e q.1 q.2|) (x, y)).trans_eq h
    have hle : |d x y - e x y| ≤ 0 := ENNReal.ofReal_eq_zero.mp (le_antisymm h0 zero_le)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-- The extended distance on `ContinuousPseudometric X` equals `supEDist`. -/
@[simp]
lemma edist_eq_supEDist (d e : ContinuousPseudometric X) : edist d e = supEDist d e :=
  rfl

/-- Characterization of `edist d e ≤ ENNReal.ofReal ε` for `0 ≤ ε`. -/
theorem edist_le_ofReal_iff {d e : ContinuousPseudometric X} {ε : ℝ} (hε : 0 ≤ ε) :
    edist d e ≤ ENNReal.ofReal ε ↔ ∀ x y, |d x y - e x y| ≤ ε := by
  rw [edist_eq_supEDist, supEDist_def, iSup_le_iff, Prod.forall]
  exact forall₂_congr fun x y ↦ ENNReal.ofReal_le_ofReal_iff hε

/-- Characterization of `edist d e < ENNReal.ofReal ε` for `0 < ε`. -/
theorem edist_lt_ofReal_iff {d e : ContinuousPseudometric X} {ε : ℝ} (hε : 0 < ε) :
    edist d e < ENNReal.ofReal ε ↔ ∃ δ, 0 ≤ δ ∧ δ < ε ∧ ∀ x y, |d x y - e x y| ≤ δ := by
  refine ⟨fun h ↦ ?_, fun ⟨δ, hδ0, hδε, hle⟩ ↦ ?_⟩
  · have htop : edist d e ≠ ⊤ := ne_top_of_lt h
    refine ⟨(edist d e).toReal, ENNReal.toReal_nonneg, ?_, ?_⟩
    · rw [← ENNReal.ofReal_lt_ofReal_iff hε, ENNReal.ofReal_toReal htop]
      exact h
    · rw [← edist_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal htop]
  · exact ((edist_le_ofReal_iff hδ0).mpr hle).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hδε)

/-- Pointwise bound `|d x y - e x y| < ε` deduced from `edist d e < ENNReal.ofReal ε`. -/
theorem abs_sub_lt_of_edist_lt {d e : ContinuousPseudometric X} {ε : ℝ}
    (h : edist d e < ENNReal.ofReal ε) (x y : X) :
    |d x y - e x y| < ε := by
  have hε : 0 < ε := by
    by_contra! hle
    rw [ENNReal.ofReal_of_nonpos hle] at h
    exact not_lt_zero h
  obtain ⟨_, _, hδε, hle⟩ := (edist_lt_ofReal_iff hε).mp h
  exact (hle x y).trans_lt hδε

/-- The identically zero continuous pseudometric on `X`. -/
instance instZero : Zero (ContinuousPseudometric X) where
  zero :=
    { dist := fun _ _ ↦ 0
      dist_self := fun _ ↦ rfl
      dist_comm := fun _ _ ↦ rfl
      dist_triangle := fun _ _ _ ↦ by simp
      continuous_dist := continuous_const }

/-- Pointwise evaluation of the zero continuous pseudometric. -/
@[simp]
lemma zero_apply (x y : X) : (0 : ContinuousPseudometric X) x y = 0 :=
  rfl

/-- Pointwise sum of two continuous pseudometrics on `X`. -/
instance instAdd : Add (ContinuousPseudometric X) where
  add d e :=
    { dist := fun x y ↦ d x y + e x y
      dist_self := fun x ↦ by simp
      dist_comm := fun x y ↦ by rw [d.dist_comm x y, e.dist_comm x y]
      dist_triangle := fun x y z ↦
        (add_le_add (d.dist_triangle x y z) (e.dist_triangle x y z)).trans_eq
          (add_add_add_comm _ _ _ _)
      continuous_dist := d.continuous_dist.add e.continuous_dist }

/-- Pointwise evaluation of the sum of two continuous pseudometrics. -/
@[simp]
lemma add_apply (d e : ContinuousPseudometric X) (x y : X) : (d + e) x y = d x y + e x y :=
  rfl

/-- Nonnegative scalar multiple `c * d` (`0 ≤ c`) of a continuous pseudometric `d`. -/
def smulOfNonneg {c : ℝ} (hc : 0 ≤ c) (d : ContinuousPseudometric X) :
    ContinuousPseudometric X where
  dist x y := c * d x y
  dist_self x := by simp
  dist_comm x y := by rw [d.dist_comm x y]
  dist_triangle x y z := by
    calc
      c * d x z ≤ c * (d x y + d y z) := mul_le_mul_of_nonneg_left (d.dist_triangle x y z) hc
      _ = c * d x y + c * d y z := mul_add c (d x y) (d y z)
  continuous_dist := continuous_const.mul d.continuous_dist

/-- Pointwise evaluation of `ContinuousPseudometric.smulOfNonneg`. -/
@[simp]
lemma smulOfNonneg_apply {c : ℝ} (hc : 0 ≤ c) (d : ContinuousPseudometric X) (x y : X) :
    smulOfNonneg hc d x y = c * d x y :=
  rfl

/-- Truncation `min (d x y) c` (`0 ≤ c`) of a continuous pseudometric `d`. -/
def trunc (d : ContinuousPseudometric X) {c : ℝ} (hc : 0 ≤ c) : ContinuousPseudometric X where
  dist x y := min (d x y) c
  dist_self x := by simp [hc]
  dist_comm x y := by rw [d.dist_comm x y]
  dist_triangle x y z := by
    have hxy := d.dist_nonneg x y
    have hyz := d.dist_nonneg y z
    have htri := d.dist_triangle x y z
    rcases le_total (d x y) c with h1 | h1 <;> rcases le_total (d y z) c with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2]
      exact (min_le_left _ _).trans htri
    · rw [min_eq_left h1, min_eq_right h2]
      exact (min_le_right _ _).trans (le_add_of_nonneg_left hxy)
    · rw [min_eq_right h1, min_eq_left h2]
      exact (min_le_right _ _).trans (le_add_of_nonneg_right hyz)
    · rw [min_eq_right h1, min_eq_right h2]
      exact (min_le_right _ _).trans (le_add_of_nonneg_left hc)
  continuous_dist := d.continuous_dist.min continuous_const

/-- Pointwise evaluation of `ContinuousPseudometric.trunc`. -/
@[simp]
lemma trunc_apply (d : ContinuousPseudometric X) {c : ℝ} (hc : 0 ≤ c) (x y : X) :
    d.trunc hc x y = min (d x y) c :=
  rfl

/-- Predicate asserting that a continuous pseudometric `d` is a metric generating the ambient
topology of `X`. -/
def GeneratesTopology (d : ContinuousPseudometric X) : Prop :=
  (∀ ⦃x y : X⦄, d x y = 0 → x = y) ∧
    ∀ s : Set X, IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, d x y < ε → y ∈ s

/-- Definitional unfolding of `ContinuousPseudometric.GeneratesTopology`. -/
lemma generatesTopology_def (d : ContinuousPseudometric X) :
    d.GeneratesTopology =
      ((∀ ⦃x y : X⦄, d x y = 0 → x = y) ∧
        ∀ s : Set X, IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, d x y < ε → y ∈ s) :=
  rfl

/-- Completeness of the pseudometric space `(X, d)` induced by `d : ContinuousPseudometric X`. -/
def IsComplete (d : ContinuousPseudometric X) : Prop :=
  @CompleteSpace X d.toPseudoMetricSpace.toUniformSpace

/-- Definitional unfolding of `ContinuousPseudometric.IsComplete`. -/
lemma isComplete_def (d : ContinuousPseudometric X) :
    d.IsComplete = @CompleteSpace X d.toPseudoMetricSpace.toUniformSpace :=
  rfl

end ContinuousPseudometric

end ContinuousPseudometricDefs

section SubsetsAndCompatibleBridge

variable (X : Type*) [t : TopologicalSpace X]

/-- The set `Met(X) ⊆ CPM(X)` of metrics generating the topology of `X`. -/
def compatibleMetricSet : Set (ContinuousPseudometric X) :=
  {d | d.GeneratesTopology}

/-- Definitional unfolding of `compatibleMetricSet`. -/
lemma compatibleMetricSet_def :
    compatibleMetricSet X = {d : ContinuousPseudometric X | d.GeneratesTopology} :=
  rfl

/-- Membership characterization for `compatibleMetricSet`. -/
@[simp, grind =]
lemma mem_compatibleMetricSet_iff {d : ContinuousPseudometric X} :
    d ∈ compatibleMetricSet X ↔ d.GeneratesTopology :=
  Iff.rfl

/-- The set `Comp(X) ⊆ CPM(X)` of complete compatible metrics on `X`. -/
def completeMetricSet : Set (ContinuousPseudometric X) :=
  {d | d.GeneratesTopology ∧ d.IsComplete}

/-- Definitional unfolding of `completeMetricSet`. -/
lemma completeMetricSet_def :
    completeMetricSet X = {d : ContinuousPseudometric X | d.GeneratesTopology ∧ d.IsComplete} :=
  rfl

/-- Membership characterization for `completeMetricSet`. -/
@[simp, grind =]
lemma mem_completeMetricSet_iff {d : ContinuousPseudometric X} :
    d ∈ completeMetricSet X ↔ d.GeneratesTopology ∧ d.IsComplete :=
  Iff.rfl

/-- Every complete compatible metric is a compatible metric: `Comp(X) ⊆ Met(X)`. -/
lemma completeMetricSet_subset_compatibleMetricSet :
    completeMetricSet X ⊆ compatibleMetricSet X :=
  fun _ hd ↦ hd.1

variable {X}

/-- Forgetful map from `TopologicalSpace.CompatibleMetric X` to `ContinuousPseudometric X`. -/
def toContinuousPseudometric (m : PaperLib.TopologicalSpace.CompatibleMetric X) :
    ContinuousPseudometric X where
  dist := m.dist
  dist_self := m.dist_self
  dist_comm := m.dist_comm
  dist_triangle := m.dist_triangle
  continuous_dist := by
    let _ : MetricSpace X := m.toMetricSpace
    exact _root_.continuous_dist

/-- Pointwise evaluation of `toContinuousPseudometric`. -/
@[simp]
lemma toContinuousPseudometric_apply (m : PaperLib.TopologicalSpace.CompatibleMetric X) (x y : X) :
    toContinuousPseudometric m x y = m x y :=
  rfl

/-- The image of a `TopologicalSpace.CompatibleMetric X` lies in `compatibleMetricSet X`. -/
lemma toContinuousPseudometric_mem_compatibleMetricSet
    (m : PaperLib.TopologicalSpace.CompatibleMetric X) :
    toContinuousPseudometric m ∈ compatibleMetricSet X :=
  ⟨m.eq_of_dist_eq_zero, m.isOpen_iff⟩

/-- `toContinuousPseudometric` preserves `edist` (`supEDist`). -/
lemma isometry_toContinuousPseudometric :
    Isometry (toContinuousPseudometric (X := X)) :=
  fun _ _ ↦ rfl

/-- Completeness of `m : TopologicalSpace.CompatibleMetric X` agrees with completeness of
`toContinuousPseudometric m`. -/
lemma isComplete_toContinuousPseudometric_iff (m : PaperLib.TopologicalSpace.CompatibleMetric X) :
    (toContinuousPseudometric m).IsComplete ↔ m.IsComplete := by
  rw [ContinuousPseudometric.isComplete_def,
    PaperLib.TopologicalSpace.CompatibleMetric.isComplete_def]
  have hu : (toContinuousPseudometric m).toPseudoMetricSpace.toUniformSpace =
      m.toMetricSpace.toUniformSpace := by
    refine UniformSpace.ext ?_
    rw [@PseudoMetricSpace.uniformity_dist X (toContinuousPseudometric m).toPseudoMetricSpace,
      @PseudoMetricSpace.uniformity_dist X m.toMetricSpace.toPseudoMetricSpace]
    rfl
  rw [hu]

variable (X)

/-- Canonical isometric equivalence between `TopologicalSpace.CompatibleMetric X` and
`compatibleMetricSet X`. -/
def compatibleMetricEquiv :
    PaperLib.TopologicalSpace.CompatibleMetric X ≃ᵢ compatibleMetricSet X where
  toFun m := ⟨toContinuousPseudometric m, toContinuousPseudometric_mem_compatibleMetricSet m⟩
  invFun d :=
    { dist := d.1.dist
      dist_self := d.1.dist_self
      eq_of_dist_eq_zero := d.2.1
      dist_comm := d.1.dist_comm
      dist_triangle := d.1.dist_triangle
      isOpen_iff := d.2.2 }
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun _ _ := rfl

/-- Forward evaluation of `compatibleMetricEquiv`. -/
@[simp]
lemma compatibleMetricEquiv_apply (m : PaperLib.TopologicalSpace.CompatibleMetric X) :
    (compatibleMetricEquiv X m : ContinuousPseudometric X) = toContinuousPseudometric m :=
  rfl

/-- Canonical homeomorphism between `TopologicalSpace.CompatibleMetric X` and
`compatibleMetricSet X`. -/
noncomputable def compatibleMetricHomeomorph :
    PaperLib.TopologicalSpace.CompatibleMetric X ≃ₜ compatibleMetricSet X :=
  (compatibleMetricEquiv X).toHomeomorph

end SubsetsAndCompatibleBridge

section BaireAndCompleteness

/-- Every comeager (`residual`) subset of a Baire space is itself a Baire space. -/
theorem baireSpace_of_mem_residual {M : Type*} [TopologicalSpace M] [BaireSpace M]
    {S : Set M} (hS : S ∈ residual M) :
    BaireSpace S := by
  obtain ⟨G, hGS, hGδ, hGd⟩ := mem_residual.mp hS
  have _ : BaireSpace G := hGδ.baireSpace_of_dense hGd
  let incl : G → S := fun x ↦ ⟨x.1, hGS x.2⟩
  have hcont : Continuous incl := continuous_induced_rng.mpr continuous_subtype_val
  have hdense : DenseRange incl := by
    rw [denseRange_iff_closure_range]
    refine Subset.antisymm (subset_univ _) fun ⟨y, hyS⟩ _ ↦ ?_
    rw [mem_closure_iff]
    intro U hUo hyU
    obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hUo
    obtain ⟨z, hzG, hzV⟩ := hGd.exists_mem_open hVo ⟨y, hyU⟩
    exact ⟨⟨z, hGS hzG⟩, hzV, ⟨⟨z, hzG⟩, rfl⟩⟩
  refine ⟨fun f hfo hfd ↦ ?_⟩
  have hpre_o : ∀ n, IsOpen (incl ⁻¹' f n) := fun n ↦ (hfo n).preimage hcont
  have hpre_d : ∀ n, Dense (incl ⁻¹' f n) := by
    intro n
    rw [dense_iff_inter_open]
    intro U hUo hUne
    obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hUo
    obtain ⟨⟨x₀, hx₀G⟩, hx₀W⟩ := hUne
    have hWS_ne : ((Subtype.val : S → M) ⁻¹' W).Nonempty := ⟨⟨x₀, hGS hx₀G⟩, hx₀W⟩
    obtain ⟨⟨y, hyS⟩, hyf, hyW⟩ :=
      (hfd n).exists_mem_open (hWo.preimage continuous_subtype_val) hWS_ne
    obtain ⟨U', hU'o, hU'eq⟩ := isOpen_induced_iff.mp (hfo n)
    have hyU' : y ∈ U' := by
      have : (⟨y, hyS⟩ : S) ∈ Subtype.val ⁻¹' U' := hU'eq ▸ hyf
      exact this
    obtain ⟨z, hzG, hzW, hzU'⟩ := hGd.exists_mem_open (hWo.inter hU'o) ⟨y, hyW, hyU'⟩
    refine ⟨⟨z, hzG⟩, hzW, ?_⟩
    change (⟨z, hGS hzG⟩ : S) ∈ f n
    rw [← hU'eq]
    exact hzU'
  have hinter : Dense (⋂ n, incl ⁻¹' f n) := dense_iInter_of_isOpen_nat hpre_o hpre_d
  rw [← preimage_iInter] at hinter
  rw [dense_iff_inter_open]
  intro U hUo hUne
  obtain ⟨⟨z, hzG⟩, hzU⟩ := hdense.exists_mem_open hUo hUne
  obtain ⟨⟨w, hwG⟩, hwf, hwU⟩ := hinter.exists_mem_open (hUo.preimage hcont) ⟨⟨z, hzG⟩, hzU⟩
  exact ⟨incl ⟨w, hwG⟩, hwU, hwf⟩

/-- Helper transferring residuality in an ambient Baire space `M` to an intermediate subspace
`S ⊆ M` containing the residual set. -/
theorem mem_residual_subtype_of_mem_residual {M : Type*} [TopologicalSpace M] [BaireSpace M]
    {A S : Set M} (hAS : A ⊆ S) (hA : A ∈ residual M) :
    (Subtype.val : S → M) ⁻¹' A ∈ residual S := by
  rw [mem_residual_iff] at hA ⊢
  obtain ⟨ℱ, hℱo, hℱd, hℱc, hℱsub⟩ := hA
  refine ⟨(fun U ↦ (Subtype.val : S → M) ⁻¹' U) '' ℱ, ?_, ?_, hℱc.image _, ?_⟩
  · rintro _ ⟨U, hU, rfl⟩
    exact (hℱo U hU).preimage continuous_subtype_val
  · rintro _ ⟨U, hU, rfl⟩
    rw [dense_iff_inter_open]
    intro W hWo hWne
    obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hWo
    obtain ⟨⟨x₀, hx₀S⟩, hx₀V⟩ := hWne
    have hV_baire : BaireSpace V := hVo.baireSpace
    have h_inter_d : Dense (⋂ U' ∈ ℱ, (Subtype.val : V → M) ⁻¹' U') := by
      refine dense_biInter_of_isOpen (fun U' hU' ↦ (hℱo U' hU').preimage continuous_subtype_val)
        hℱc fun U' hU' ↦ ?_
      rw [dense_iff_inter_open]
      intro W' hW'o hW'ne
      obtain ⟨Z, hZo, rfl⟩ := isOpen_induced_iff.mp hW'o
      obtain ⟨⟨z₀, hz₀V⟩, hz₀Z⟩ := hW'ne
      obtain ⟨w, hwU', hwV, hwZ⟩ :=
        (hℱd U' hU').exists_mem_open (hVo.inter hZo) ⟨z₀, hz₀V, hz₀Z⟩
      exact ⟨⟨w, hwV⟩, hwZ, hwU'⟩
    have : Nonempty V := ⟨⟨x₀, hx₀V⟩⟩
    obtain ⟨⟨z, hzV⟩, hz_all⟩ := h_inter_d.nonempty
    have hz_sInter : z ∈ ⋂₀ ℱ := by
      rw [mem_sInter]
      intro U' hU'
      exact mem_iInter₂.mp hz_all U' hU'
    have hzA : z ∈ A := hℱsub hz_sInter
    have hzU : z ∈ U := mem_sInter.mp hz_sInter U hU
    exact ⟨⟨z, hAS hzA⟩, hzV, hzU⟩
  · intro ⟨x, hxS⟩ hx
    exact hℱsub fun U hU ↦ (mem_iInter₂.mp (by simpa using hx) U hU)

/-- For any topological space `X`, `(ContinuousPseudometric X, supEDist)` is a complete extended
metric space. -/
theorem completeSpace_continuousPseudometric (X : Type*) [TopologicalSpace X] :
    CompleteSpace (ContinuousPseudometric X) := by
  refine EMetric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt : ∀ x y : X, CauchySeq (fun n ↦ u n x y) := by
    intro x y
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.mp hu (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    exact ContinuousPseudometric.abs_sub_lt_of_edist_lt (hN m hm n hn) x y
  choose f hf using fun x y ↦ cauchySeq_tendsto_of_complete (hpt x y)
  have hf_self : ∀ x, f x x = 0 := fun x ↦ by
    have h0 : Tendsto (fun n ↦ u n x x) atTop (𝓝 0) := by simp
    exact tendsto_nhds_unique (hf x x) h0
  have hf_comm : ∀ x y, f x y = f y x := fun x y ↦ by
    have hcomm : Tendsto (fun n ↦ u n x y) atTop (𝓝 (f y x)) := by
      simpa only [(u _).dist_comm x y] using hf y x
    exact tendsto_nhds_unique (hf x y) hcomm
  have hf_tri : ∀ x y z, f x z ≤ f x y + f y z := fun x y z ↦
    le_of_tendsto_of_tendsto' (hf x z) ((hf x y).add (hf y z)) fun n ↦
      (u n).dist_triangle x y z
  have hunif : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x y : X, |u n x y - f x y| ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ :=
      EMetric.cauchySeq_iff.mp hu (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
    refine ⟨N, fun n hn x y ↦ ?_⟩
    have hle_half : ∀ m ≥ N, |u n x y - u m x y| ≤ ε / 2 := fun m hm ↦
      (ContinuousPseudometric.abs_sub_lt_of_edist_lt (hN n hn m hm) x y).le
    have hlim : Tendsto (fun m ↦ |u n x y - u m x y|) atTop (𝓝 |u n x y - f x y|) :=
      (tendsto_const_nhds.sub (hf x y)).abs
    have hle : |u n x y - f x y| ≤ ε / 2 :=
      le_of_tendsto hlim ((eventually_ge_atTop N).mono fun m hm ↦ hle_half m hm)
    linarith
  have hf_cont : Continuous (fun p : X × X ↦ f p.1 p.2) := by
    rw [continuous_iff_continuousAt]
    intro ⟨x₀, y₀⟩
    rw [ContinuousAt, Metric.nhds_basis_ball.tendsto_right_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hunif (ε / 3) (by positivity)
    have hcontN : Tendsto (fun p : X × X ↦ u N p.1 p.2) (𝓝 (x₀, y₀)) (𝓝 (u N x₀ y₀)) :=
      (u N).continuous_dist.continuousAt
    have hball : {p : X × X | dist (u N p.1 p.2) (u N x₀ y₀) < ε / 3} ∈ 𝓝 (x₀, y₀) :=
      hcontN (Metric.ball_mem_nhds (u N x₀ y₀) (by positivity))
    refine mem_of_superset hball fun p hp ↦ ?_
    rw [mem_ofPred_eq, Real.dist_eq] at hp
    rw [mem_ofPred_eq, Metric.mem_ball, Real.dist_eq]
    have h1 : |f p.1 p.2 - u N p.1 p.2| ≤ ε / 3 := by
      rw [abs_sub_comm]
      exact hN N le_rfl p.1 p.2
    have h3 : |u N x₀ y₀ - f x₀ y₀| ≤ ε / 3 := hN N le_rfl x₀ y₀
    have htri : |f p.1 p.2 - f x₀ y₀| ≤
        |f p.1 p.2 - u N p.1 p.2| + |u N p.1 p.2 - u N x₀ y₀| + |u N x₀ y₀ - f x₀ y₀| := by
      calc
        |f p.1 p.2 - f x₀ y₀|
            ≤ |f p.1 p.2 - u N p.1 p.2| + |u N p.1 p.2 - f x₀ y₀| := abs_sub_le _ _ _
        _ ≤ |f p.1 p.2 - u N p.1 p.2| +
              (|u N p.1 p.2 - u N x₀ y₀| + |u N x₀ y₀ - f x₀ y₀|) := by
          gcongr
          exact abs_sub_le _ _ _
        _ = _ := by ring
    linarith
  let d : ContinuousPseudometric X :=
    { dist := f
      dist_self := hf_self
      dist_comm := hf_comm
      dist_triangle := hf_tri
      continuous_dist := hf_cont }
  refine ⟨d, ?_⟩
  rw [EMetric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr0, hrε⟩ := (ENNReal.lt_iff_exists_add_pos_lt (a := 0) (b := ε)).mp hε
  rw [zero_add] at hrε
  obtain ⟨N, hN⟩ := hunif r hr0
  refine (eventually_ge_atTop N).mono fun n hn ↦ ?_
  exact ((ContinuousPseudometric.edist_le_ofReal_iff (NNReal.coe_nonneg r)).mpr
    (hN n hn)).trans_lt (by simpa using hrε)

/-- For any topological space `X`, `(ContinuousPseudometric X, supEDist)` is a Baire space. -/
theorem baireSpace_continuousPseudometric (X : Type*) [TopologicalSpace X] :
    BaireSpace (ContinuousPseudometric X) := by
  have _ : CompleteSpace (ContinuousPseudometric X) := completeSpace_continuousPseudometric X
  exact BaireSpace.of_completelyPseudoMetrizable

end BaireAndCompleteness

section LebesgueAndUniformId

variable {X : Type*} [TopologicalSpace X]

/-- A positive real number `r` is a Lebesgue number of a family `C : I → Set X` with respect to
`d : ContinuousPseudometric X` if every open ball `d.openBall x r` is contained in some `C i`. -/
def IsLebesgueNumber {I : Type*} (C : I → Set X) (d : ContinuousPseudometric X) (r : ℝ) : Prop :=
  0 < r ∧ ∀ x : X, ∃ i : I, d.openBall x r ⊆ C i

/-- Definitional unfolding of `IsLebesgueNumber`. -/
lemma isLebesgueNumber_def {I : Type*} (C : I → Set X) (d : ContinuousPseudometric X) (r : ℝ) :
    IsLebesgueNumber C d r = (0 < r ∧ ∀ x : X, ∃ i : I, d.openBall x r ⊆ C i) :=
  rfl

/-- The set `L(C)` of continuous pseudometrics `d` on `X` for which `C` admits a positive Lebesgue
number with respect to `d`. -/
def lebesgueNumberSet {I : Type*} (C : I → Set X) : Set (ContinuousPseudometric X) :=
  {d | ∃ r : ℝ, IsLebesgueNumber C d r}

/-- Definitional unfolding of `lebesgueNumberSet`. -/
lemma lebesgueNumberSet_def {I : Type*} (C : I → Set X) :
    lebesgueNumberSet C = {d : ContinuousPseudometric X | ∃ r : ℝ, IsLebesgueNumber C d r} :=
  rfl

/-- Membership characterization for `lebesgueNumberSet`. -/
@[simp, grind =]
lemma mem_lebesgueNumberSet_iff {I : Type*} {C : I → Set X} {d : ContinuousPseudometric X} :
    d ∈ lebesgueNumberSet C ↔ ∃ r : ℝ, IsLebesgueNumber C d r :=
  Iff.rfl

/-- The set `I(w)` of continuous pseudometrics `d` on `X` for which the identity map
`1_X : (X, d) → (X, w)` is uniformly continuous. -/
def uniformIdSet (w : ContinuousPseudometric X) : Set (ContinuousPseudometric X) :=
  {d | ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x y : X, d x y < δ → w x y < ε}

/-- Definitional unfolding of `uniformIdSet`. -/
lemma uniformIdSet_def (w : ContinuousPseudometric X) :
    uniformIdSet w =
      {d : ContinuousPseudometric X |
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x y : X, d x y < δ → w x y < ε} :=
  rfl

/-- Membership characterization for `uniformIdSet`. -/
@[simp, grind =]
lemma mem_uniformIdSet_iff {w d : ContinuousPseudometric X} :
    d ∈ uniformIdSet w ↔ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x y : X, d x y < δ → w x y < ε :=
  Iff.rfl

/-- `d ∈ I(w)` if and only if `id : (X, d) → (X, w)` is uniformly continuous. -/
theorem mem_uniformIdSet_iff_uniformContinuous {w d : ContinuousPseudometric X} :
    d ∈ uniformIdSet w ↔
      @UniformContinuous X X d.toPseudoMetricSpace.toUniformSpace
        w.toPseudoMetricSpace.toUniformSpace id := by
  rw [@Metric.uniformContinuous_iff X X d.toPseudoMetricSpace w.toPseudoMetricSpace]
  rfl

/-- If `w ∈ Met(X)` is a compatible metric on `X`, then every `d ∈ I(w)` also generates the
topology of `X`, i.e., `I(w) ⊆ Met(X)`. -/
theorem uniformIdSet_subset_compatibleMetricSet {w : ContinuousPseudometric X}
    (hw : w ∈ compatibleMetricSet X) :
    uniformIdSet w ⊆ compatibleMetricSet X := by
  intro d hd
  rw [mem_uniformIdSet_iff] at hd
  rw [mem_compatibleMetricSet_iff] at hw ⊢
  refine ⟨fun x y hxy0 ↦ hw.1 ?_, fun s ↦ ⟨fun hs x hx ↦ ?_, fun hs ↦ ?_⟩⟩
  · refine le_antisymm ?_ (w.dist_nonneg x y)
    by_contra! hwpos
    obtain ⟨δ, hδ, himp⟩ := hd (w x y) hwpos
    exact (himp x y (hxy0 ▸ hδ)).false
  · obtain ⟨ε, hε, hεs⟩ := (hw.2 s).mp hs x hx
    obtain ⟨δ, hδ, himp⟩ := hd ε hε
    exact ⟨δ, hδ, fun y hy ↦ hεs y (himp x y hy)⟩
  · have heq : s = ⋃ (x : s) (ε : {ε : ℝ // 0 < ε ∧ ∀ y, d x.1 y < ε → y ∈ s}),
        d.openBall x.1 ε.1 := by
      ext y
      simp only [mem_iUnion, ContinuousPseudometric.mem_openBall_iff]
      refine ⟨fun hy ↦ ?_, fun ⟨x, ε, hxy⟩ ↦ ε.2.2 y hxy⟩
      obtain ⟨ε, hε, hsub⟩ := hs y hy
      exact ⟨⟨y, hy⟩, ⟨ε, hε, hsub⟩, by simpa using hε⟩
    rw [heq]
    exact isOpen_iUnion fun x ↦ isOpen_iUnion fun ε ↦ d.isOpen_openBall x.1 ε.1

end LebesgueAndUniformId

end Papers.arxiv_2402_04565
