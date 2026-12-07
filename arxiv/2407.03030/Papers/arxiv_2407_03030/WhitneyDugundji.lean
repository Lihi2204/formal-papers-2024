module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshito Ishiki, "An isometric extensor of
   metrics", arXiv:2407.03030, https://arxiv.org/abs/2407.03030. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.CompatibleMetric.Defs
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Data.Int.Log
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.PartitionOfUnity

/-!
# The Whitney–Dugundji Decomposition and Sup-Partition Maps

This module formalizes the finite-support supremum space $\mathbf{L}_{\mathrm{fin}}^\infty(T)$,
the Whitney–Dugundji decomposition of the complement of a closed subset in a metrizable space, and
the supremum partition of unity maps used to build isometric metric extensors.

## Main declarations

- `Papers.arxiv_2407_03030.distToSet` and its basic API (`distToSet_def`, `distToSet_nonneg`,
  `distToSet_le_of_mem`, `abs_distToSet_sub_le`, `continuous_distToSet`,
  `distToSet_eq_zero_of_mem`, `distToSet_pos_of_isClosed_notMem`,
  `exists_mem_dist_le_mul_distToSet`).
- `Papers.arxiv_2407_03030.FinSuppLInf` with its supremum `MetricSpace` instance,
  `abs_sub_le_dist`, `dist_le_iff`, `dist_lt_iff`, and `exists_mem_dist_eq`.
- `Papers.arxiv_2407_03030.WDCollection`, `WDCollection.IsStrong`,
  `WDCollection.dist_aPt_le`, and `exists_strong_wdCollection`.
- `Papers.arxiv_2407_03030.WDCollection.exists_supPartition` (repaired on `Aᶜ`),
  `not_exists_supPartition_forall_univ_real_Icc`, `cutoffGamma`, `cutoffXi`, `hrMap`,
  `continuous_hrMap`, `distToSet_le_of_dist_hrMap_zero_lt_one`, and
  `exists_mem_cover_and_dist_le_of_dist_hrMap_lt_one`.

## Source correspondence

- Source preprint: Yoshito Ishiki, *An isometric extensor of metrics*, `arXiv:2407.03030v4`.
- Subsection 2.3: `FinSuppLInf` and its supremum metric.
- Section 3: `WDCollection`, `WDCollection.dist_aPt_le`, and `exists_strong_wdCollection`.
- Section 4, first part: `WDCollection.exists_supPartition`, `cutoffGamma`,
  `cutoffXi`, `hrMap`, and Lemma 4.2.

## Formalization Notes

- In Lemma 4.1 of `arXiv:2407.03030v4`, item (3) quantifies over all `x ∈ X`,
  whereas item (2) forces `σ O x = 0` on `A` since `supp(φ O) ⊆ O ⊆ Aᶜ`. Theorem
  `not_exists_supPartition_forall_univ_real_Icc` gives a Lean counterexample on `ℝ` with
  `A = [0, 1]`, and `WDCollection.exists_supPartition` proves the sharp statement on `Aᶜ`.
- In Lemma 4.2(3), `arXiv:2407.03030v4` writes `ξ_N(y) = ξ_N(y) = 1`;
  `exists_mem_cover_and_dist_le_of_dist_hrMap_lt_one` establishes the conclusion already from the
  single hypothesis `cutoffXi w A N y = 1`, with a symmetric two-point corollary immediately below.
-/

@[expose] public section

open Filter Function PaperLib.TopologicalSpace Set Topology TopologicalSpace
open scoped NNReal

namespace Papers.arxiv_2407_03030

universe u

section DistToSet

variable {X : Type*} [TopologicalSpace X]

/-- Infimum distance `w(x, A)` from `x : X` to `A : Set X` with respect to `w`. -/
noncomputable def distToSet (w : CompatibleMetric X) (x : X) (A : Set X) : ℝ :=
  @Metric.infDist X w.toMetricSpace.toPseudoMetricSpace x A

/-- Definitional unfolding of `distToSet`. -/
lemma distToSet_def (w : CompatibleMetric X) (x : X) (A : Set X) :
    distToSet w x A = @Metric.infDist X w.toMetricSpace.toPseudoMetricSpace x A := rfl

/-- Subset distance `distToSet w x A` is nonnegative. -/
lemma distToSet_nonneg (w : CompatibleMetric X) (x : X) (A : Set X) : 0 ≤ distToSet w x A := by
  let _ : MetricSpace X := w.toMetricSpace; exact Metric.infDist_nonneg

/-- Subset distance `distToSet w x A` is bounded above by the distance to any `a ∈ A`. -/
lemma distToSet_le_of_mem (w : CompatibleMetric X) {x a : X} {A : Set X} (ha : a ∈ A) :
    distToSet w x A ≤ w x a := by
  let _ : MetricSpace X := w.toMetricSpace; exact Metric.infDist_le_dist_of_mem ha

/-- The subset distance function `x ↦ distToSet w x A` is `1`-Lipschitz with respect to `w`. -/
theorem abs_distToSet_sub_le (w : CompatibleMetric X) (x y : X) (A : Set X) :
    |distToSet w x A - distToSet w y A| ≤ w x y := by
  let _ : MetricSpace X := w.toMetricSpace
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have h := Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := A)
    have hd : @Dist.dist X w.toMetricSpace.toDist x y = w x y := w.toMetricSpace_dist x y
    rw [← distToSet_def w x A, ← distToSet_def w y A, hd] at h; linarith
  · have h := Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := A)
    have hd : @Dist.dist X w.toMetricSpace.toDist y x = w x y := by
      rw [w.toMetricSpace_dist, w.dist_comm]
    rw [← distToSet_def w y A, ← distToSet_def w x A, hd] at h; linarith

/-- The subset distance function `x ↦ distToSet w x A` is continuous on `X`. -/
@[continuity, fun_prop]
theorem continuous_distToSet (w : CompatibleMetric X) (A : Set X) :
    Continuous (fun x : X ↦ distToSet w x A) := by
  let _ : MetricSpace X := w.toMetricSpace
  have heq : (fun x : X ↦ distToSet w x A) = fun x : X ↦ Metric.infDist x A := rfl
  rw [heq]; convert Metric.continuous_infDist_pt A

/-- The distance from a member `x ∈ A` to `A` is zero. -/
lemma distToSet_eq_zero_of_mem (w : CompatibleMetric X) {x : X} {A : Set X} (hx : x ∈ A) :
    distToSet w x A = 0 := by
  let _ : MetricSpace X := w.toMetricSpace; exact Metric.infDist_zero_of_mem hx

/-- For a nonempty closed subset `A` and `x ∉ A`, `distToSet w x A` is strictly positive. -/
theorem distToSet_pos_of_isClosed_notMem (w : CompatibleMetric X) {A : Set X}
    (hA : IsClosed A) (hAne : A.Nonempty) {x : X} (hx : x ∉ A) : 0 < distToSet w x A := by
  let _ : MetricSpace X := w.toMetricSpace
  have hA' : @IsClosed X w.toMetricSpace.toUniformSpace.toTopologicalSpace A := by convert hA
  exact (hA'.notMem_iff_infDist_pos hAne).mp hx

/-- Given a nonempty closed `A`, `x ∉ A`, and `1 < c`, there exists `a ∈ A` with
`w x a ≤ c * distToSet w x A`. -/
theorem exists_mem_dist_le_mul_distToSet (w : CompatibleMetric X) {c : ℝ}
    (hc : 1 < c) {A : Set X} (hA : IsClosed A) (hAne : A.Nonempty) {x : X} (hx : x ∉ A) :
    ∃ a ∈ A, w x a ≤ c * distToSet w x A := by
  let _ : MetricSpace X := w.toMetricSpace
  have hpos' : 0 < @Metric.infDist X w.toMetricSpace.toPseudoMetricSpace x A :=
    distToSet_pos_of_isClosed_notMem w hA hAne hx
  obtain ⟨a, ha, hwa⟩ := (Metric.infDist_lt_iff hAne).mp (lt_mul_of_one_lt_left hpos' hc)
  exact ⟨a, ha, hwa.le⟩

end DistToSet

section FinSuppLInf

/-- The space of finitely supported real-valued functions on `T`, equipped with the supremum
metric. -/
@[ext]
structure FinSuppLInf (T : Type u) : Type u where
  /-- Underlying finitely supported function `T →₀ ℝ`. -/
  toFinsupp : T →₀ ℝ

namespace FinSuppLInf

variable {T : Type u}

instance instZero : Zero (FinSuppLInf T) where zero := ⟨0⟩
instance instInhabited : Inhabited (FinSuppLInf T) where default := 0
instance instCoeFun : CoeFun (FinSuppLInf T) (fun _ ↦ T → ℝ) where coe f := f.toFinsupp

/-- Evaluation of the zero element of `FinSuppLInf T` at any `s : T`. -/
@[simp, grind =] lemma zero_apply (s : T) : (0 : FinSuppLInf T) s = 0 := rfl

/-- Evaluation of `FinSuppLInf.mk` via function coercion. -/
@[simp, grind =] lemma coe_mk (f : T →₀ ℝ) (s : T) : (⟨f⟩ : FinSuppLInf T) s = f s := rfl

/-- Function-extensionality characterization for `FinSuppLInf T`. -/
theorem ext_iff_apply {f g : FinSuppLInf T} : f = g ↔ ∀ s : T, f s = g s :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦ FinSuppLInf.ext (Finsupp.ext h)⟩

/-- Construct a `FinSuppLInf T` from a function with finite support. -/
noncomputable def ofSupportFinite (f : T → ℝ) (hf : (Function.support f).Finite) :
    FinSuppLInf T :=
  ⟨Finsupp.ofSupportFinite f hf⟩

/-- Pointwise evaluation of `FinSuppLInf.ofSupportFinite`. -/
@[simp, grind =]
lemma ofSupportFinite_apply (f : T → ℝ) (hf : (Function.support f).Finite) (s : T) :
    ofSupportFinite f hf s = f s := rfl

/-- Finite support of `f : FinSuppLInf T`. -/
def support (f : FinSuppLInf T) : Finset T := f.toFinsupp.support

/-- Membership in the finite support of `f : FinSuppLInf T`. -/
@[simp, grind =]
lemma mem_support_iff (f : FinSuppLInf T) {s : T} : s ∈ f.support ↔ f s ≠ 0 :=
  Finsupp.mem_support_iff

private lemma abs_sub_le_sup (f g : FinSuppLInf T) (s : T) :
    |f s - g s| ≤ (((f.toFinsupp - g.toFinsupp).support.sup fun t ↦ ‖f t - g t‖₊ : ℝ≥0) : ℝ) := by
  by_cases hs : s ∈ (f.toFinsupp - g.toFinsupp).support
  · exact le_trans (by simp [Real.norm_eq_abs])
      (NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun t ↦ ‖f t - g t‖₊) hs))
  · have hzero : (f.toFinsupp - g.toFinsupp) s = 0 := Finsupp.notMem_support_iff.mp hs
    have hsub : f s - g s = 0 := by simpa [Finsupp.sub_apply] using hzero
    rw [hsub, abs_zero]; exact NNReal.coe_nonneg _

private lemma sup_le_iff_forall {f g : FinSuppLInf T} {r : ℝ} (hr : 0 ≤ r) :
    (((f.toFinsupp - g.toFinsupp).support.sup fun t ↦ ‖f t - g t‖₊ : ℝ≥0) : ℝ) ≤ r ↔
      ∀ s : T, |f s - g s| ≤ r := by
  refine ⟨fun h s ↦ (abs_sub_le_sup f g s).trans h, fun h ↦ ?_⟩
  have hnn : (f.toFinsupp - g.toFinsupp).support.sup (fun s ↦ ‖f s - g s‖₊) ≤
      Real.toNNReal r := Finset.sup_le fun s _ ↦ by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr]
    simpa [Real.norm_eq_abs] using h s
  simpa [Real.coe_toNNReal r hr] using NNReal.coe_le_coe.mpr hnn

noncomputable instance instMetricSpace : MetricSpace (FinSuppLInf T) where
  dist f g := (((f.toFinsupp - g.toFinsupp).support.sup fun s ↦ ‖f s - g s‖₊ : ℝ≥0) : ℝ)
  dist_self := by intro f; simp [sub_self]
  dist_comm := by
    intro f g
    have hsup : (f.toFinsupp - g.toFinsupp).support = (g.toFinsupp - f.toFinsupp).support := by
      rw [← neg_sub g.toFinsupp f.toFinsupp, Finsupp.support_neg]
    simp only [hsup]
    congr 1
    refine Finset.sup_congr rfl fun s _ ↦ NNReal.eq ?_
    simpa [Real.norm_eq_abs] using abs_sub_comm (f s) (g s)
  dist_triangle := by
    intro f g h
    have hr : 0 ≤ (((f.toFinsupp - g.toFinsupp).support.sup fun s ↦ ‖f s - g s‖₊ : ℝ≥0) : ℝ) +
        (((g.toFinsupp - h.toFinsupp).support.sup fun s ↦ ‖g s - h s‖₊ : ℝ≥0) : ℝ) :=
      add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    refine (sup_le_iff_forall hr).mpr fun s ↦ ?_
    exact (abs_sub_le (f s) (g s) (h s)).trans
      (add_le_add (abs_sub_le_sup f g s) (abs_sub_le_sup g h s))
  eq_of_dist_eq_zero := by
    intro f g h
    exact ext_iff_apply.mpr fun s ↦
      sub_eq_zero.mp (abs_nonpos_iff.mp ((abs_sub_le_sup f g s).trans_eq h))

/-- Definitional expression for the supremum distance on `FinSuppLInf T`. -/
lemma dist_def (f g : FinSuppLInf T) :
    dist f g = (((f.toFinsupp - g.toFinsupp).support.sup fun s ↦ ‖f s - g s‖₊ : ℝ≥0) : ℝ) := rfl

/-- Every coordinate difference `|f s - g s|` is bounded by `dist f g`. -/
theorem abs_sub_le_dist (f g : FinSuppLInf T) (s : T) : |f s - g s| ≤ dist f g :=
  abs_sub_le_sup f g s

/-- Supremum characterization of closed-ball inequalities in `FinSuppLInf T`. -/
theorem dist_le_iff {f g : FinSuppLInf T} {r : ℝ} (hr : 0 ≤ r) :
    dist f g ≤ r ↔ ∀ s : T, |f s - g s| ≤ r := sup_le_iff_forall hr

/-- Supremum characterization of strict distance inequalities in `FinSuppLInf T`. -/
theorem dist_lt_iff {f g : FinSuppLInf T} {r : ℝ} (hr : 0 < r) :
    dist f g < r ↔ ∀ s : T, |f s - g s| < r := by
  refine ⟨fun h s ↦ (abs_sub_le_dist f g s).trans_lt h, fun h ↦ ?_⟩
  rcases (f.toFinsupp - g.toFinsupp).support.eq_empty_or_nonempty with hem | hne
  · simp [dist_def, hem, hr]
  · obtain ⟨s, _, hs⟩ :=
      Finset.exists_mem_eq_sup (f.toFinsupp - g.toFinsupp).support hne fun s ↦ ‖f s - g s‖₊
    have hdist : dist f g = |f s - g s| := by simp [dist_def, hs, Real.norm_eq_abs]
    exact hdist.symm ▸ h s

/-- Whenever `T` is nonempty, the supremum distance in `FinSuppLInf T` is attained at some
`s : T`. -/
theorem exists_mem_dist_eq [Nonempty T] (f g : FinSuppLInf T) :
    ∃ s : T, dist f g = |f s - g s| := by
  rcases (f.toFinsupp - g.toFinsupp).support.eq_empty_or_nonempty with hem | hne
  · obtain ⟨s⟩ := ‹Nonempty T›
    have hnot : s ∉ (f.toFinsupp - g.toFinsupp).support := by simp [hem]
    have hzero : (f.toFinsupp - g.toFinsupp) s = 0 := Finsupp.notMem_support_iff.mp hnot
    have hsub : f s - g s = 0 := by simpa [Finsupp.sub_apply] using hzero
    exact ⟨s, by simp [dist_def, hem, hsub]⟩
  · obtain ⟨s, _, hs⟩ :=
      Finset.exists_mem_eq_sup (f.toFinsupp - g.toFinsupp).support hne fun s ↦ ‖f s - g s‖₊
    exact ⟨s, by simp [dist_def, hs, Real.norm_eq_abs]⟩

end FinSuppLInf

end FinSuppLInf

section WhitneyDugundji

/-- A `(k, w)`-Whitney–Dugundji collection for a subset `A ⊆ X` with respect to a compatible
metric `w`. -/
structure WDCollection (X : Type u) [TopologicalSpace X] (A : Set X) (k : ℕ)
    (w : CompatibleMetric X) : Type u where
  /-- Locally finite open covering of `X \ A`. -/
  cover : Set (Set X)
  /-- Each member of `cover` is open in `X`. -/
  isOpen_mem : ∀ O ∈ cover, IsOpen O
  /-- Each member of `cover` is contained in `Aᶜ`. -/
  subset_compl : ∀ O ∈ cover, O ⊆ Aᶜ
  /-- The covering `cover` has union `Aᶜ`. -/
  sUnion_cover : ⋃₀ cover = Aᶜ
  /-- The trace of `cover` on `Aᶜ` is locally finite. -/
  locallyFinite_on_compl : LocallyFinite (fun O : cover ↦ ((↑) : ↥Aᶜ → X) ⁻¹' O.1)
  /-- Center point `y_O ∈ Aᶜ` attached to each `O ∈ cover`. -/
  yPt : cover → X
  /-- Each center `y_O` lies in `Aᶜ`. -/
  yPt_mem : ∀ O : cover, yPt O ∈ Aᶜ
  /-- Anchor point `a_O ∈ A` attached to each `O ∈ cover`. -/
  aPt : cover → X
  /-- Each anchor `a_O` lies in `A`. -/
  aPt_mem : ∀ O : cover, aPt O ∈ A
  /-- Continuous partition of unity functions `φ_O : C(X, ℝ)`. -/
  partFun : cover → C(X, ℝ)
  /-- Nonnegativity of `φ_O`. -/
  partFun_nonneg : ∀ O x, 0 ≤ partFun O x
  /-- Upper bound `φ_O x ≤ 1`. -/
  partFun_le_one : ∀ O x, partFun O x ≤ 1
  /-- Open-ball containment for `O` around `y_O`. -/
  subset_ball :
    ∀ O : cover, ∀ z ∈ O.1, w (yPt O) z < distToSet w (yPt O) A / (4 : ℝ) ^ (k + 1)
  /-- Near-best approximation property of `a_O` to `y_O`. -/
  dist_yPt_aPt_le :
    ∀ O : cover, w (yPt O) (aPt O) ≤
      ((4 : ℝ) ^ (k + 1) + 1) / (4 : ℝ) ^ (k + 1) * distToSet w (yPt O) A
  /-- Each `φ_O` has support contained in `O`. -/
  support_partFun_subset : ∀ O : cover, Function.support (partFun O) ⊆ O.1
  /-- Partition of unity identity on `X \ A` and vanishing on `A`. -/
  finsum_partFun :
    ∀ x : X, (∑ᶠ O : cover, partFun O x) = @ite ℝ (x ∈ A) (Classical.propDecidable _) 0 1

namespace WDCollection

section Properties

variable {X : Type u} [TopologicalSpace X] {A : Set X} {k : ℕ}
variable {w : CompatibleMetric X} (D : WDCollection X A k w)

/-- Strongness condition for a Whitney–Dugundji collection: whenever `0 < φ_O x` with `x ∈ Aᶜ`,
the `w`-diameter of `O` is bounded by `16 * distToSet w x A / 4 ^ (k + 1)`. -/
def IsStrong : Prop :=
  ∀ x ∈ Aᶜ, ∀ O : D.cover, 0 < D.partFun O x →
    w.diam O.1 ≤ 16 * (distToSet w x A / (4 : ℝ) ^ (k + 1))

/-- Definitional unfolding of `WDCollection.IsStrong`. -/
lemma isStrong_def :
    D.IsStrong = (∀ x ∈ Aᶜ, ∀ O : D.cover, 0 < D.partFun O x →
      w.diam O.1 ≤ 16 * (distToSet w x A / (4 : ℝ) ^ (k + 1))) :=
  rfl

/-- Characterization of `WDCollection.IsStrong`. -/
@[grind =]
lemma isStrong_iff :
    D.IsStrong ↔ ∀ x ∈ Aᶜ, ∀ O : D.cover, 0 < D.partFun O x →
      w.diam O.1 ≤ 16 * (distToSet w x A / (4 : ℝ) ^ (k + 1)) :=
  Iff.rfl

/-- Every set `O ∈ D.cover` is bounded with respect to `w`. -/
theorem isBounded_mem (O : D.cover) : w.IsBounded O.1 := by
  rw [w.isBounded_iff]
  refine ⟨2 * (distToSet w (D.yPt O) A / (4 : ℝ) ^ (k + 1)), fun x hx y hy ↦ ?_⟩
  have hx' := D.subset_ball O x hx
  have hy' := D.subset_ball O y hy
  have htri := w.dist_triangle x (D.yPt O) y
  rw [w.dist_comm x (D.yPt O)] at htri
  linarith

/-- Bound on the `w`-diameter of any `O ∈ D.cover` in terms of `distToSet w (D.yPt O) A`. -/
theorem diam_le (O : D.cover) :
    w.diam O.1 ≤ 2 * (distToSet w (D.yPt O) A / (4 : ℝ) ^ (k + 1)) := by
  have hnonneg : 0 ≤ 2 * (distToSet w (D.yPt O) A / (4 : ℝ) ^ (k + 1)) :=
    mul_nonneg zero_le_two (div_nonneg (distToSet_nonneg w _ _) (by positivity))
  refine w.diam_le_of_forall_dist_le hnonneg fun x hx y hy ↦ ?_
  have hx' := D.subset_ball O x hx
  have hy' := D.subset_ball O y hy
  have htri := w.dist_triangle x (D.yPt O) y
  rw [w.dist_comm x (D.yPt O)] at htri
  linarith

/-- Every partition function `φ_O` vanishes at points of `A`. -/
lemma partFun_eq_zero_of_mem {x : X} (hx : x ∈ A) (O : D.cover) : D.partFun O x = 0 := by
  by_contra hne
  exact (D.subset_compl O.1 O.2 (D.support_partFun_subset O hne)) hx

/-- At every point `x : X`, only finitely many `O : D.cover` have `φ_O x ≠ 0`. -/
theorem finite_support_at (x : X) : {O : D.cover | D.partFun O x ≠ 0}.Finite := by
  by_cases hx : x ∈ A
  · have hem : {O : D.cover | D.partFun O x ≠ 0} = ∅ := by
      ext O
      simp [D.partFun_eq_zero_of_mem hx O]
    rw [hem]
    exact Set.finite_empty
  · refine (D.locallyFinite_on_compl.point_finite ⟨x, hx⟩).subset fun O hO ↦ ?_
    exact D.support_partFun_subset O hO

/-- Every member `O : D.cover` stays at distance at least `3 / 4 * distToSet w (D.yPt O) A`
from every point of `A`. -/
theorem disjoint_nhds_of_mem_A (hA : IsClosed A) (hAne : A.Nonempty) (O : D.cover) :
    ∀ p ∈ A, ∀ z ∈ O.1, 3 / 4 * distToSet w (D.yPt O) A ≤ w p z := by
  intro p hp z hz
  have hd_pos : 0 < distToSet w (D.yPt O) A :=
    distToSet_pos_of_isClosed_notMem w hA hAne (D.yPt_mem O)
  have hd_le : distToSet w (D.yPt O) A ≤ w (D.yPt O) p := distToSet_le_of_mem w hp
  have htri : w (D.yPt O) p ≤ w (D.yPt O) z + w z p := w.dist_triangle (D.yPt O) z p
  have hball : w (D.yPt O) z < distToSet w (D.yPt O) A / (4 : ℝ) ^ (k + 1) :=
    D.subset_ball O z hz
  have hpow : (4 : ℝ) ≤ (4 : ℝ) ^ (k + 1) := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.le_add_left 1 k))
  have hdiv : distToSet w (D.yPt O) A / (4 : ℝ) ^ (k + 1) ≤ distToSet w (D.yPt O) A / 4 :=
    div_le_div_of_nonneg_left hd_pos.le (by norm_num) hpow
  rw [w.dist_comm z p] at htri
  linarith

/-- Whenever `0 < φ_O x` and `a ∈ A`, the anchor point `a_O` satisfies
`w a (a_O) ≤ 4 * w a x`. -/
theorem dist_aPt_le {a x : X} (ha : a ∈ A) (O : D.cover) (hx : 0 < D.partFun O x) :
    w a (D.aPt O) ≤ 4 * w a x := by
  have hxO : x ∈ O.1 := D.support_partFun_subset O hx.ne'
  have hd_nonneg : 0 ≤ distToSet w (D.yPt O) A := distToSet_nonneg w _ _
  have hpow : (4 : ℝ) ≤ (4 : ℝ) ^ (k + 1) := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.le_add_left 1 k))
  have hpow_pos : (0 : ℝ) < (4 : ℝ) ^ (k + 1) := by positivity
  have hball : w (D.yPt O) x ≤ distToSet w (D.yPt O) A / 4 :=
    (D.subset_ball O x hxO).le.trans (div_le_div_of_nonneg_left hd_nonneg (by norm_num) hpow)
  have hya : w (D.yPt O) (D.aPt O) ≤ 5 / 4 * distToSet w (D.yPt O) A := by
    have hfrac : ((4 : ℝ) ^ (k + 1) + 1) / (4 : ℝ) ^ (k + 1) ≤ 5 / 4 := by
      rw [div_le_div_iff₀ hpow_pos (by norm_num)]
      linarith
    exact (D.dist_yPt_aPt_le O).trans (mul_le_mul_of_nonneg_right hfrac hd_nonneg)
  have hd_le : distToSet w (D.yPt O) A ≤ distToSet w (D.yPt O) A / 4 + w a x := by
    have h1 : distToSet w (D.yPt O) A ≤ w (D.yPt O) a := distToSet_le_of_mem w ha
    have h2 := w.dist_triangle (D.yPt O) x a
    rw [w.dist_comm x a] at h2
    linarith
  have htri : w a (D.aPt O) ≤ w a x + w (D.yPt O) x + w (D.yPt O) (D.aPt O) := by
    have h1 := w.dist_triangle a x (D.yPt O)
    have h2 := w.dist_triangle a (D.yPt O) (D.aPt O)
    rw [w.dist_comm x (D.yPt O)] at h1
    linarith
  have hw_nonneg : 0 ≤ w a x := w.dist_nonneg a x
  linarith

end Properties

end WDCollection

/-- Every nonempty closed subset `A` of a topological space `X` with compatible metric `w` admits
a strong `(k, w)`-Whitney–Dugundji collection for every `k : ℕ`. -/
theorem exists_strong_wdCollection {X : Type u} [TopologicalSpace X]
    {A : Set X} (hA : IsClosed A) (hAne : A.Nonempty) (w : CompatibleMetric X) (k : ℕ) :
    ∃ D : WDCollection X A k w, D.IsStrong := by
  classical
  let _ : MetricSpace X := w.toMetricSpace
  let V : ℤ → Set X := fun i ↦
    {x : X | x ∈ Aᶜ ∧ (2 : ℝ) ^ (i - 1) < distToSet w x A ∧ distToSet w x A < (2 : ℝ) ^ (i + 1)}
  have hV_open (i : ℤ) : IsOpen (V i) := by
    have heq : V i = Aᶜ ∩ (fun x : X ↦ distToSet w x A) ⁻¹'
        Set.Ioo ((2 : ℝ) ^ (i - 1)) ((2 : ℝ) ^ (i + 1)) := by
      ext x; simp [V, Set.mem_Ioo]
    rw [heq]
    exact hA.isOpen_compl.inter (isOpen_Ioo.preimage (continuous_distToSet w A))
  have hV_cov {x : X} (hx : x ∈ Aᶜ) : ∃ i : ℤ, x ∈ V i := by
    have hxpos : 0 < distToSet w x A := distToSet_pos_of_isClosed_notMem w hA hAne hx
    let i : ℤ := Int.log 2 (distToSet w x A)
    have h1 : (2 : ℝ) ^ i ≤ distToSet w x A := by
      simpa using Int.zpow_log_le_self (by norm_num : 1 < 2) hxpos
    have h2 : distToSet w x A < (2 : ℝ) ^ (i + 1) := by
      simpa using Int.lt_zpow_succ_log_self (by norm_num : 1 < 2) (distToSet w x A)
    exact ⟨i, hx, (zpow_lt_zpow_right₀ (by norm_num) (by lia)).trans_le h1, h2⟩
  let Idx : Type u := Σ i : ℤ, {x : X // x ∈ V i}
  let W : Idx → Set ↥Aᶜ := fun idx ↦
    ((↑) : ↥Aᶜ → X) ⁻¹'
      (V idx.1 ∩ {z : X | w idx.2.1 z < distToSet w idx.2.1 A / (4 : ℝ) ^ (k + 1)})
  have hW_open (idx : Idx) : IsOpen (W idx) := by
    have hc : Continuous (fun z : X ↦ w idx.2.1 z) := by
      change Continuous (fun z : X ↦ dist idx.2.1 z)
      exact continuous_const.dist continuous_id
    exact ((hV_open idx.1).inter (isOpen_lt hc continuous_const)).preimage continuous_subtype_val
  have hW_cov : (Set.univ : Set ↥Aᶜ) ⊆ ⋃ idx : Idx, W idx := by
    rintro u -
    obtain ⟨i, hi⟩ := hV_cov u.2
    refine Set.mem_iUnion.mpr ⟨⟨i, ⟨u.1, hi⟩⟩, hi, ?_⟩
    simpa [w.dist_self] using div_pos (distToSet_pos_of_isClosed_notMem w hA hAne u.2)
      (by positivity : (0 : ℝ) < (4 : ℝ) ^ (k + 1))
  obtain ⟨ρ, hρ_sub⟩ :=
    PartitionOfUnity.exists_isSubordinate (isClosed_univ : IsClosed (Set.univ : Set ↥Aᶜ))
      W hW_open hW_cov
  let ψFun : Idx → X → ℝ := fun idx x ↦ if hx : x ∈ Aᶜ then ρ idx ⟨x, hx⟩ else 0
  have hψFun_compl (idx : Idx) {z : X} (hz : z ∈ Aᶜ) : ψFun idx z = ρ idx ⟨z, hz⟩ := by
    dsimp only [ψFun]; split_ifs; rfl
  have hψFun_mem (idx : Idx) {z : X} (hz : z ∈ A) : ψFun idx z = 0 := by
    dsimp only [ψFun]
    split_ifs with h
    · exact (h hz).elim
    · rfl
  have hψ_supp_sub (idx : Idx) {z : X} (hz : ψFun idx z ≠ 0) :
      ∃ hzc : z ∈ Aᶜ, ⟨z, hzc⟩ ∈ W idx := by
    by_cases hzc : z ∈ Aᶜ
    · rw [hψFun_compl idx hzc] at hz
      exact ⟨hzc, hρ_sub idx (subset_closure hz)⟩
    · have hzA : z ∈ A := by simpa using hzc
      exact (hz (hψFun_mem idx hzA)).elim
  have hψ_cont (idx : Idx) : Continuous (ψFun idx) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ Aᶜ
    · have hopen : IsOpenEmbedding ((↑) : ↥Aᶜ → X) := hA.isOpen_compl.isOpenEmbedding_subtypeVal
      have hcomp : ψFun idx ∘ ((↑) : ↥Aᶜ → X) = ρ idx := by
        ext u; exact hψFun_compl idx u.2
      have hc : ContinuousAt (ψFun idx ∘ ((↑) : ↥Aᶜ → X)) ⟨x, hx⟩ := by
        rw [hcomp]; exact (ρ idx).continuous.continuousAt
      exact hopen.continuousAt_iff.mp hc
    · have hxA : x ∈ A := by simpa using hx
      have hd_pos : 0 < distToSet w idx.2.1 A :=
        distToSet_pos_of_isClosed_notMem w hA hAne idx.2.2.1
      have hr_pos : 0 < 3 / 4 * distToSet w idx.2.1 A := by positivity
      have hball_nhds : Metric.ball x (3 / 4 * distToSet w idx.2.1 A) ∈ 𝓝 x := by
        convert Metric.ball_mem_nhds x hr_pos
      have hev : ψFun idx =ᶠ[𝓝 x] 0 := by
        refine Filter.eventually_of_mem hball_nhds fun z hz ↦ ?_
        by_contra hne
        obtain ⟨_, hzW⟩ := hψ_supp_sub idx hne
        have hball : w idx.2.1 z < distToSet w idx.2.1 A / (4 : ℝ) ^ (k + 1) := hzW.2
        have hpow : (4 : ℝ) ≤ (4 : ℝ) ^ (k + 1) := by
          simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.le_add_left 1 k))
        have hdiv : distToSet w idx.2.1 A / (4 : ℝ) ^ (k + 1) ≤ distToSet w idx.2.1 A / 4 :=
          div_le_div_of_nonneg_left hd_pos.le (by norm_num) hpow
        have hd_le : distToSet w idx.2.1 A ≤ w idx.2.1 x := distToSet_le_of_mem w hxA
        have htri := w.dist_triangle idx.2.1 z x
        have hzx : w z x < 3 / 4 * distToSet w idx.2.1 A := by
          simpa [w.toMetricSpace_dist] using Metric.mem_ball.mp hz
        linarith
      exact continuousAt_const.congr hev.symm
  let ψ : Idx → C(X, ℝ) := fun idx ↦ ⟨ψFun idx, hψ_cont idx⟩
  have hψ_compl (idx : Idx) {z : X} (hz : z ∈ Aᶜ) : ψ idx z = ρ idx ⟨z, hz⟩ :=
    hψFun_compl idx hz
  have hψ_mem (idx : Idx) {z : X} (hz : z ∈ A) : ψ idx z = 0 := hψFun_mem idx hz
  have hsupp_sub (idx : Idx) {z : X} (hz : z ∈ Function.support (ψ idx)) :
      ∃ hzc : z ∈ Aᶜ, ⟨z, hzc⟩ ∈ W idx :=
    hψ_supp_sub idx hz
  let cover : Set (Set X) :=
    {O : Set X | ∃ idx : Idx, (Function.support (ψ idx)).Nonempty ∧ Function.support (ψ idx) = O}
  have hfiber_fin (O : cover) : {idx : Idx | Function.support (ψ idx) = O.1}.Finite := by
    obtain ⟨idx₀, ⟨z₀, hz₀⟩, hsupp₀⟩ := O.2
    have hz₀O : z₀ ∈ O.1 := hsupp₀ ▸ hz₀
    have hz₀c : z₀ ∈ Aᶜ := (hsupp_sub idx₀ hz₀).1
    refine (ρ.locallyFinite.point_finite ⟨z₀, hz₀c⟩).subset fun idx hidx ↦ ?_
    have hz₀_supp : z₀ ∈ Function.support (ψ idx) := hidx.symm ▸ hz₀O
    change (ψ idx) z₀ ≠ 0 at hz₀_supp
    rwa [hψ_compl idx hz₀c] at hz₀_supp
  let fiberFin (O : cover) : Finset Idx := (hfiber_fin O).toFinset
  have hmem_fiberFin (O : cover) (idx : Idx) :
      idx ∈ fiberFin O ↔ Function.support (ψ idx) = O.1 :=
    Set.Finite.mem_toFinset _
  have hfiberFin_ne (O : cover) : (fiberFin O).Nonempty := by
    obtain ⟨idx₀, _, hsupp₀⟩ := O.2
    exact ⟨idx₀, (hmem_fiberFin O idx₀).mpr hsupp₀⟩
  let partFun : cover → C(X, ℝ) := fun O ↦ ∑ idx ∈ fiberFin O, ψ idx
  have hpartFun_apply (O : cover) (x : X) :
      partFun O x = ∑ idx ∈ fiberFin O, ψ idx x := by simp [partFun]
  have hψ_nonneg (idx : Idx) (x : X) : 0 ≤ ψ idx x := by
    by_cases hx : x ∈ Aᶜ
    · rw [hψ_compl idx hx]; exact ρ.nonneg idx ⟨x, hx⟩
    · rw [hψ_mem idx (by simpa using hx)]
  have hpartFun_supp (O : cover) : Function.support (partFun O) = O.1 := by
    ext x
    rw [Function.mem_support, hpartFun_apply, ne_eq,
      Finset.sum_eq_zero_iff_of_nonneg fun idx _ ↦ hψ_nonneg idx x]
    push Not
    refine ⟨fun ⟨idx, hidx, hne⟩ ↦ ?_, fun hxO ↦ ?_⟩
    · rwa [← (hmem_fiberFin O idx).mp hidx]
    · obtain ⟨idx, hidx⟩ := hfiberFin_ne O
      refine ⟨idx, hidx, ?_⟩
      change x ∈ Function.support (ψ idx)
      rwa [(hmem_fiberFin O idx).mp hidx]
  let idxRep : cover → Idx := fun O ↦ O.2.choose
  have hidxRep_supp (O : cover) : Function.support (ψ (idxRep O)) = O.1 := O.2.choose_spec.2
  let yPt : cover → X := fun O ↦ (idxRep O).2.1
  have hyPt_mem (O : cover) : yPt O ∈ Aᶜ := (idxRep O).2.2.1
  have haPt_ex (O : cover) :
      ∃ a ∈ A, w (yPt O) a ≤
        ((4 : ℝ) ^ (k + 1) + 1) / (4 : ℝ) ^ (k + 1) * distToSet w (yPt O) A := by
    have hc : 1 < ((4 : ℝ) ^ (k + 1) + 1) / (4 : ℝ) ^ (k + 1) := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ (k + 1))]
      linarith
    exact exists_mem_dist_le_mul_distToSet w hc hA hAne (hyPt_mem O)
  let aPt : cover → X := fun O ↦ (haPt_ex O).choose
  have hinj_idxRep : Function.Injective idxRep := fun O₁ O₂ heq ↦
    Subtype.ext (by rw [← hidxRep_supp O₁, ← hidxRep_supp O₂, heq])
  refine ⟨{
    cover := cover
    isOpen_mem := fun O ⟨idx, _, h⟩ ↦ h ▸ isOpen_ne.preimage (ψ idx).continuous
    subset_compl := fun O ⟨idx, _, h⟩ z hz ↦ (hsupp_sub idx (h.symm ▸ hz)).1
    sUnion_cover := by
      ext x
      refine ⟨fun ⟨O, ⟨idx, _, h⟩, hxO⟩ ↦ (hsupp_sub idx (h.symm ▸ hxO)).1, fun hx ↦ ?_⟩
      obtain ⟨idx, hpos⟩ := ρ.exists_pos (Set.mem_univ (⟨x, hx⟩ : ↥Aᶜ))
      have hxsupp : x ∈ Function.support (ψ idx) := by
        change ψ idx x ≠ 0
        rw [hψ_compl idx hx]
        exact hpos.ne'
      exact ⟨Function.support (ψ idx), ⟨idx, ⟨x, hxsupp⟩, rfl⟩, hxsupp⟩
    locallyFinite_on_compl := fun u ↦ by
      obtain ⟨t, ht, hfin⟩ := ρ.locallyFinite u
      refine ⟨t, ht, (hfin.preimage hinj_idxRep.injOn).subset ?_⟩
      rintro O ⟨v, hvO, hvt⟩
      have hv_supp : v.1 ∈ Function.support (ψ (idxRep O)) := (hidxRep_supp O).symm ▸ hvO
      change ψ (idxRep O) v.1 ≠ 0 at hv_supp
      rw [hψ_compl (idxRep O) v.2] at hv_supp
      exact ⟨v, hv_supp, hvt⟩
    yPt := yPt
    yPt_mem := hyPt_mem
    aPt := aPt
    aPt_mem := fun O ↦ (haPt_ex O).choose_spec.1
    partFun := partFun
    partFun_nonneg := fun O x ↦ by
      rw [hpartFun_apply]
      exact Finset.sum_nonneg fun idx _ ↦ hψ_nonneg idx x
    partFun_le_one := fun O x ↦ by
      rw [hpartFun_apply]
      by_cases hx : x ∈ Aᶜ
      · rw [Finset.sum_congr rfl fun idx _ ↦ hψ_compl idx hx]
        have hsub := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_union_left : fiberFin O ⊆ fiberFin O ∪ ρ.finsupport ⟨x, hx⟩)
          fun idx _ _ ↦ ρ.nonneg idx ⟨x, hx⟩
        have hzero : ∀ idx ∈ fiberFin O ∪ ρ.finsupport ⟨x, hx⟩,
            idx ∉ ρ.finsupport ⟨x, hx⟩ → ρ idx ⟨x, hx⟩ = 0 := fun idx _ hnot ↦ by
          simpa [PartitionOfUnity.mem_finsupport] using hnot
        have hsum_eq : ∑ idx ∈ fiberFin O ∪ ρ.finsupport ⟨x, hx⟩, ρ idx ⟨x, hx⟩ = 1 := by
          rw [← Finset.sum_subset Finset.subset_union_right hzero]
          exact ρ.sum_finsupport (Set.mem_univ _)
        exact hsub.trans_eq hsum_eq
      · have hxA : x ∈ A := by simpa using hx
        rw [Finset.sum_congr rfl fun idx _ ↦ hψ_mem idx hxA]
        simp
    subset_ball := fun O z hz ↦ (hsupp_sub (idxRep O) ((hidxRep_supp O).symm ▸ hz)).2.2
    dist_yPt_aPt_le := fun O ↦ (haPt_ex O).choose_spec.2
    support_partFun_subset := fun O ↦ (hpartFun_supp O).subset
    finsum_partFun := fun x ↦ by
      by_cases hx : x ∈ A
      · split_ifs
        exact finsum_eq_zero_of_forall_eq_zero fun O ↦ by
          rw [hpartFun_apply]
          exact Finset.sum_eq_zero fun idx _ ↦ hψ_mem idx hx
      · have hxc : x ∈ Aᶜ := hx
        split_ifs
        have hfin_supp : (Function.support fun O : cover ↦ partFun O x).Finite := by
          refine ((ρ.locallyFinite.point_finite ⟨x, hxc⟩).preimage hinj_idxRep.injOn).subset
            fun O hO ↦ ?_
          have hxO : x ∈ O.1 := by
            change x ∈ Function.support (partFun O) at hO
            rwa [hpartFun_supp O] at hO
          have hx_supp : x ∈ Function.support (ψ (idxRep O)) := (hidxRep_supp O).symm ▸ hxO
          change ψ (idxRep O) x ≠ 0 at hx_supp
          rwa [hψ_compl (idxRep O) hxc] at hx_supp
        let G : Finset cover := hfin_supp.toFinset
        have hsum_G : ∑ O ∈ G, partFun O x = ∑ O ∈ G, ∑ idx ∈ fiberFin O, ρ idx ⟨x, hxc⟩ :=
          Finset.sum_congr rfl fun O _ ↦
            (hpartFun_apply O x).trans (Finset.sum_congr rfl fun idx _ ↦ hψ_compl idx hxc)
        rw [finsum_eq_sum_of_support_subset _ (Set.Finite.coe_toFinset hfin_supp).superset, hsum_G]
        have hdisj : (G : Set cover).PairwiseDisjoint fiberFin := by
          intro O₁ _ O₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro idx h1 h2
          exact hne (Subtype.ext
            (by rw [← (hmem_fiberFin O₁ idx).mp h1, ← (hmem_fiberFin O₂ idx).mp h2]))
        rw [← Finset.sum_biUnion hdisj]
        have hsub : ρ.finsupport ⟨x, hxc⟩ ⊆ G.biUnion fiberFin := by
          intro idx hidx
          have hne : ρ idx ⟨x, hxc⟩ ≠ 0 := by simpa [PartitionOfUnity.mem_finsupport] using hidx
          have hxsupp : x ∈ Function.support (ψ idx) := by
            change ψ idx x ≠ 0; rwa [hψ_compl idx hxc]
          let O : cover := ⟨Function.support (ψ idx), ⟨idx, ⟨x, hxsupp⟩, rfl⟩⟩
          refine Finset.mem_biUnion.mpr ⟨O, ?_, (hmem_fiberFin O idx).mpr rfl⟩
          rw [Set.Finite.mem_toFinset]
          change x ∈ Function.support (partFun O)
          rwa [hpartFun_supp O]
        rw [← Finset.sum_subset hsub fun idx _ hnot ↦ by
          simpa [PartitionOfUnity.mem_finsupport] using hnot]
        exact ρ.sum_finsupport (Set.mem_univ _)
  }, ?_⟩
  intro x _ O hpos
  have hxO : x ∈ O.1 := (hpartFun_supp O) ▸ hpos.ne'
  have hxV : x ∈ V (idxRep O).1 := (hsupp_sub (idxRep O) ((hidxRep_supp O).symm ▸ hxO)).2.1
  have hyV : (idxRep O).2.1 ∈ V (idxRep O).1 := (idxRep O).2.2
  have hdiam : w.diam O.1 ≤ 2 * (distToSet w (idxRep O).2.1 A / (4 : ℝ) ^ (k + 1)) := by
    have hnonneg : 0 ≤ 2 * (distToSet w (idxRep O).2.1 A / (4 : ℝ) ^ (k + 1)) :=
      mul_nonneg zero_le_two (div_nonneg (distToSet_nonneg w _ _) (by positivity))
    refine w.diam_le_of_forall_dist_le hnonneg fun p hp q hq ↦ ?_
    have hp' : w (idxRep O).2.1 p < distToSet w (idxRep O).2.1 A / (4 : ℝ) ^ (k + 1) :=
      (hsupp_sub (idxRep O) ((hidxRep_supp O).symm ▸ hp)).2.2
    have hq' : w (idxRep O).2.1 q < distToSet w (idxRep O).2.1 A / (4 : ℝ) ^ (k + 1) :=
      (hsupp_sub (idxRep O) ((hidxRep_supp O).symm ▸ hq)).2.2
    have htri := w.dist_triangle p (idxRep O).2.1 q
    rw [w.dist_comm p (idxRep O).2.1] at htri
    linarith
  have hpow4 : (2 : ℝ) ^ ((idxRep O).1 + 1) = 4 * (2 : ℝ) ^ ((idxRep O).1 - 1) := by
    rw [show (idxRep O).1 + 1 = ((idxRep O).1 - 1) + 2 by ring, zpow_add₀ (by norm_num)]
    norm_num
    ring
  have hpow_pos : (0 : ℝ) < (4 : ℝ) ^ (k + 1) := by positivity
  calc
    w.diam O.1 ≤ 2 * (distToSet w (idxRep O).2.1 A / (4 : ℝ) ^ (k + 1)) := hdiam
    _ ≤ 2 * ((2 : ℝ) ^ ((idxRep O).1 + 1) / (4 : ℝ) ^ (k + 1)) := by gcongr; exact hyV.2.2.le
    _ = 8 * ((2 : ℝ) ^ ((idxRep O).1 - 1) / (4 : ℝ) ^ (k + 1)) := by rw [hpow4]; ring
    _ ≤ 8 * (distToSet w x A / (4 : ℝ) ^ (k + 1)) := by gcongr; exact hxV.2.1.le
    _ ≤ 16 * (distToSet w x A / (4 : ℝ) ^ (k + 1)) := by
      have hnonneg : 0 ≤ distToSet w x A / (4 : ℝ) ^ (k + 1) :=
        div_nonneg (distToSet_nonneg w x A) hpow_pos.le
      linarith

end WhitneyDugundji

private lemma continuous_finset_sup' {ι Y : Type*} [TopologicalSpace Y]
    {S : Finset ι} (hS : S.Nonempty) (f : ι → Y → ℝ) (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous (fun x ↦ S.sup' hS (fun i ↦ f i x)) := by
  classical
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a T haT hT ih =>
    have hfn : (fun x ↦ (Finset.cons a T haT).sup' ⟨a, Finset.mem_cons_self a T⟩
        (fun i ↦ f i x)) = fun x ↦ max (f a x) (T.sup' hT (fun i ↦ f i x)) := by
      ext x; exact Finset.sup'_cons hT _
    rw [hfn]
    exact (hf a (Finset.mem_cons_self a T)).max (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

section SupPartitionAndHRMap

section SupPartition

variable {X : Type u} [TopologicalSpace X] {A : Set X} {s : ℕ}
variable {w : CompatibleMetric X}

/-- From a Whitney–Dugundji collection `D` for a closed subset `A`, one obtains a continuous
supremum-partition of unity `σ : D.cover → C(X, ℝ)` with identical supports to `D.partFun` and
attaining `1` at every point of `Aᶜ`. -/
theorem WDCollection.exists_supPartition (D : WDCollection X A s w) (hA : IsClosed A) :
    ∃ σ : D.cover → C(X, ℝ),
      (∀ O x, σ O x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ O, Function.support (σ O) = Function.support (D.partFun O)) ∧
      (∀ x ∈ Aᶜ, ∃ O : D.cover, σ O x = 1) := by
  classical
  rcases isEmpty_or_nonempty D.cover with hem | hne
  · refine ⟨isEmptyElim, fun O ↦ (IsEmpty.false O).elim, fun O ↦ (IsEmpty.false O).elim, ?_⟩
    intro x hx
    obtain ⟨O, hO, _⟩ := D.sUnion_cover.symm ▸ hx
    exact (IsEmpty.false (⟨O, hO⟩ : D.cover)).elim
  · let _ : Nonempty D.cover := hne
    obtain ⟨O₀⟩ := hne
    have hAne : A.Nonempty := ⟨D.aPt O₀, D.aPt_mem O₀⟩
    let Φ : X → ℝ := fun x ↦ ⨆ O : D.cover, D.partFun O x
    have hbdd (x : X) : BddAbove (Set.range fun O : D.cover ↦ D.partFun O x) :=
      ⟨1, by rintro y ⟨O, rfl⟩; exact D.partFun_le_one O x⟩
    have hle_Φ (O : D.cover) (x : X) : D.partFun O x ≤ Φ x := le_ciSup (hbdd x) O
    have hΦ_attained {x : X} (hx : x ∈ Aᶜ) :
        ∃ O : D.cover, D.partFun O x = Φ x ∧ 0 < Φ x := by
      let S : Finset D.cover := (D.finite_support_at x).toFinset
      have hS_ne : S.Nonempty := by
        by_contra hSem
        rw [Finset.not_nonempty_iff_eq_empty] at hSem
        have hzero : ∀ O : D.cover, D.partFun O x = 0 := fun O ↦ by
          by_contra hne0
          have hmem : O ∈ S := (Set.Finite.mem_toFinset _).mpr hne0
          simp [hSem] at hmem
        have hsum := D.finsum_partFun x
        split_ifs at hsum with hA_mem
        · exact (hx hA_mem).elim
        · simp [finsum_eq_zero_of_forall_eq_zero hzero] at hsum
      obtain ⟨O_max, hO_mem, hO_max⟩ := Finset.exists_max_image S (fun O ↦ D.partFun O x) hS_ne
      have hmax_all : ∀ O : D.cover, D.partFun O x ≤ D.partFun O_max x := fun O ↦ by
        by_cases hOS : O ∈ S
        · exact hO_max O hOS
        · have h0 : D.partFun O x = 0 := by
            by_contra hne0; exact hOS ((Set.Finite.mem_toFinset _).mpr hne0)
          rw [h0]; exact D.partFun_nonneg O_max x
      have hΦ_eq : D.partFun O_max x = Φ x := le_antisymm (hle_Φ O_max x) (ciSup_le hmax_all)
      have hpos : 0 < D.partFun O_max x :=
        lt_of_le_of_ne (D.partFun_nonneg O_max x) (Ne.symm ((Set.Finite.mem_toFinset _).mp hO_mem))
      exact ⟨O_max, hΦ_eq, hΦ_eq ▸ hpos⟩
    have hΦ_contAt {x : X} (hx : x ∈ Aᶜ) : ContinuousAt Φ x := by
      obtain ⟨t, ht_nhds, ht_fin⟩ := D.locallyFinite_on_compl ⟨x, hx⟩
      rw [mem_nhds_subtype] at ht_nhds
      obtain ⟨U_raw, hU_nhds, hU_sub⟩ := ht_nhds
      obtain ⟨U, hU_sub_raw, hU_open, hxU⟩ := mem_nhds_iff.mp hU_nhds
      let W : Set X := U ∩ Aᶜ
      have hfin_W : {O : D.cover | (O.1 ∩ W).Nonempty}.Finite :=
        ht_fin.subset fun O ⟨z, hzO, hzU, hzc⟩ ↦ ⟨⟨z, hzc⟩, hzO, hU_sub (hU_sub_raw hzU)⟩
      let S₀ : Finset D.cover := hfin_W.toFinset ∪ {O₀}
      have hS₀_ne : S₀.Nonempty := ⟨O₀, Finset.mem_union_right _ (Finset.mem_singleton_self O₀)⟩
      have hΦ_eq_W : ∀ z ∈ W, Φ z = S₀.sup' hS₀_ne (fun O ↦ D.partFun O z) := fun z hzW ↦ by
        refine le_antisymm (ciSup_le fun O ↦ ?_) (Finset.sup'_le hS₀_ne _ fun O _ ↦ hle_Φ O z)
        by_cases hOS : O ∈ S₀
        · exact Finset.le_sup' (fun P ↦ D.partFun P z) hOS
        · have hzO : z ∉ O.1 := fun hzO ↦
            hOS (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr ⟨z, hzO, hzW⟩))
          have h0 : D.partFun O z = 0 := by
            by_contra hne0; exact hzO (D.support_partFun_subset O hne0)
          rw [h0]
          exact le_trans (D.partFun_nonneg O₀ z)
            (Finset.le_sup' (fun P ↦ D.partFun P z)
              (Finset.mem_union_right _ (Finset.mem_singleton_self O₀)))
      have hcont_sup := continuous_finset_sup' hS₀_ne (fun O z ↦ D.partFun O z)
        fun O _ ↦ (D.partFun O).continuous
      exact hcont_sup.continuousAt.congr <|
        Filter.eventually_of_mem ((hU_open.inter hA.isOpen_compl).mem_nhds ⟨hxU, hx⟩)
          fun z hzW ↦ (hΦ_eq_W z hzW).symm
    let σFun : D.cover → X → ℝ := fun O x ↦
      if x ∈ A then 0 else min 1 (2 * D.partFun O x / Φ x)
    have hσ_cont (O : D.cover) : Continuous (σFun O) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ A
      · have hd_pos : 0 < distToSet w (D.yPt O) A :=
          distToSet_pos_of_isClosed_notMem w hA hAne (D.yPt_mem O)
        have hr_pos : 0 < 3 / 4 * distToSet w (D.yPt O) A := by positivity
        let _ : MetricSpace X := w.toMetricSpace
        have hball_nhds : Metric.ball x (3 / 4 * distToSet w (D.yPt O) A) ∈ 𝓝 x := by
          convert Metric.ball_mem_nhds x hr_pos
        have hev : σFun O =ᶠ[𝓝 x] 0 := by
          refine Filter.eventually_of_mem hball_nhds fun z hz ↦ ?_
          have hxz : w x z < 3 / 4 * distToSet w (D.yPt O) A := by
            simpa [w.toMetricSpace_dist, w.dist_comm] using Metric.mem_ball.mp hz
          have hzO : z ∉ O.1 := fun hzO ↦
            (D.disjoint_nhds_of_mem_A hA hAne O x hx z hzO).not_gt hxz
          have hz0 : D.partFun O z = 0 := by
            by_contra hne0; exact hzO (D.support_partFun_subset O hne0)
          by_cases hzA : z ∈ A <;> simp [σFun, hzA, hz0]
        exact continuousAt_const.congr hev.symm
      · have hxc : x ∈ Aᶜ := hx
        obtain ⟨_, _, hΦ_pos⟩ := hΦ_attained hxc
        have hcont_quot : ContinuousAt (fun z : X ↦ min 1 (2 * D.partFun O z / Φ z)) x :=
          continuousAt_const.min ((continuousAt_const.mul (D.partFun O).continuous.continuousAt).div
            (hΦ_contAt hxc) hΦ_pos.ne')
        exact hcont_quot.congr <|
          Filter.eventually_of_mem (hA.isOpen_compl.mem_nhds hxc) fun z hzc ↦ by
            simp [σFun, show z ∉ A from hzc]
    let σ : D.cover → C(X, ℝ) := fun O ↦ ⟨σFun O, hσ_cont O⟩
    refine ⟨σ, fun O x ↦ ?_, fun O ↦ ?_, fun x hx ↦ ?_⟩
    · by_cases hx : x ∈ A
      · simp [σ, σFun, hx]
      · obtain ⟨_, _, hΦ_pos⟩ := hΦ_attained hx
        have hnonneg : 0 ≤ 2 * D.partFun O x / Φ x :=
          div_nonneg (mul_nonneg zero_le_two (D.partFun_nonneg O x)) hΦ_pos.le
        simp [σ, σFun, hx, le_min zero_le_one hnonneg]
    · ext x
      simp only [Function.mem_support, ne_eq]
      by_cases hx : x ∈ A
      · simp [σ, σFun, hx, D.partFun_eq_zero_of_mem hx O]
      · obtain ⟨_, _, hΦ_pos⟩ := hΦ_attained hx
        have hnonneg := D.partFun_nonneg O x
        simp only [σ, σFun, hx, ↓reduceIte, ContinuousMap.coe_mk]
        refine ⟨fun hne hzero ↦ by simp [hzero] at hne, fun hne ↦ ?_⟩
        exact (lt_min zero_lt_one (div_pos (by positivity) hΦ_pos)).ne'
    · obtain ⟨O_max, hO_eq, hΦ_pos⟩ := hΦ_attained hx
      refine ⟨O_max, ?_⟩
      have hge1 : 1 ≤ 2 * D.partFun O_max x / Φ x := by
        rw [hO_eq, mul_div_cancel_right₀ _ hΦ_pos.ne']; norm_num
      simp [σ, σFun, show x ∉ A from hx, min_eq_left hge1]

/-- Counterexample showing that a supremum partition of unity subordinate to `D.partFun` cannot
attain `1` on all of `X` when `A ≠ ∅`: for `X = ℝ` and `A = [0, 1]`, no `σ : D.cover → ℝ → ℝ` with
the same supports as `D.partFun` can attain `1` at `0 ∈ [0, 1]`. -/
theorem not_exists_supPartition_forall_univ_real_Icc
    (D : WDCollection ℝ (Set.Icc (0 : ℝ) 1) 0 (CompatibleMetric.ofSelf ℝ)) :
    ¬ ∃ σ : D.cover → ℝ → ℝ,
      (∀ O, Function.support (σ O) = Function.support (D.partFun O)) ∧
      (∀ x : ℝ, ∃ O : D.cover, σ O x = 1) := by
  rintro ⟨σ, hsupp, hone⟩
  obtain ⟨O, hO⟩ := hone 0
  have hpart0 : D.partFun O 0 = 0 := D.partFun_eq_zero_of_mem (by simp) O
  have hnot : (0 : ℝ) ∉ Function.support (D.partFun O) := by simp [hpart0]
  rw [← hsupp O] at hnot
  have hσ0 : σ O 0 = 0 := Function.notMem_support.mp hnot
  linarith

/-- Non-vacuity witness for `not_exists_supPartition_forall_univ_real_Icc`: a genuine strong
Whitney–Dugundji collection exists for `(ℝ, [0, 1])` and falsifies the `∀ x : ℝ` claim. -/
theorem exists_wdCollection_real_Icc_counterexample :
    ∃ D : WDCollection ℝ (Set.Icc (0 : ℝ) 1) 0 (CompatibleMetric.ofSelf ℝ),
      ¬ ∃ σ : D.cover → ℝ → ℝ,
        (∀ O, Function.support (σ O) = Function.support (D.partFun O)) ∧
        (∀ x : ℝ, ∃ O : D.cover, σ O x = 1) := by
  obtain ⟨D, _⟩ := exists_strong_wdCollection (X := ℝ) (A := Set.Icc (0 : ℝ) 1)
    isClosed_Icc ⟨0, by norm_num⟩ (CompatibleMetric.ofSelf ℝ) 0
  exact ⟨D, not_exists_supPartition_forall_univ_real_Icc D⟩

end SupPartition

section Cutoff

/-- Explicit continuous cutoff `γ_s : C(ℝ, ℝ)` vanishing on `(-∞, 2^(-s)]`, mapping
`(2^(-s), 2^(-s+1))` into `(0, 1)`, and equal to `1` on `[2^(-s+1), ∞)`. -/
noncomputable def cutoffGamma (s : ℕ) : C(ℝ, ℝ) where
  toFun t := min 1 (max 0 ((t - (2 : ℝ) ^ (-(s : ℤ))) / (2 : ℝ) ^ (-(s : ℤ))))
  continuous_toFun := by fun_prop

/-- Pointwise formula for `cutoffGamma`. -/
lemma cutoffGamma_apply (s : ℕ) (t : ℝ) :
    cutoffGamma s t = min 1 (max 0 ((t - (2 : ℝ) ^ (-(s : ℤ))) / (2 : ℝ) ^ (-(s : ℤ)))) := rfl

/-- Values of `cutoffGamma s` lie in `[0, 1]`. -/
lemma cutoffGamma_mem_Icc (s : ℕ) (t : ℝ) : cutoffGamma s t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [cutoffGamma_apply]; exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

/-- Nonnegativity of `cutoffGamma s`. -/
lemma cutoffGamma_nonneg (s : ℕ) (t : ℝ) : 0 ≤ cutoffGamma s t := (cutoffGamma_mem_Icc s t).1

/-- Upper bound `cutoffGamma s t ≤ 1`. -/
lemma cutoffGamma_le_one (s : ℕ) (t : ℝ) : cutoffGamma s t ≤ 1 := (cutoffGamma_mem_Icc s t).2

/-- `cutoffGamma s t = 0` for `t ≤ 2 ^ (-s)`. -/
lemma cutoffGamma_eq_zero_of_le (s : ℕ) {t : ℝ} (ht : t ≤ (2 : ℝ) ^ (-(s : ℤ))) :
    cutoffGamma s t = 0 := by
  have hr_pos : (0 : ℝ) < (2 : ℝ) ^ (-(s : ℤ)) := zpow_pos (by norm_num) _
  have hle : (t - (2 : ℝ) ^ (-(s : ℤ))) / (2 : ℝ) ^ (-(s : ℤ)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hr_pos.le
  rw [cutoffGamma_apply, max_eq_left hle, min_eq_right zero_le_one]

/-- `cutoffGamma s t ∈ (0, 1)` for `t ∈ (2 ^ (-s), 2 ^ (-s + 1))`. -/
lemma cutoffGamma_mem_Ioo (s : ℕ) {t : ℝ} (ht1 : (2 : ℝ) ^ (-(s : ℤ)) < t)
    (ht2 : t < (2 : ℝ) ^ (-(s : ℤ) + 1)) : cutoffGamma s t ∈ Set.Ioo (0 : ℝ) 1 := by
  have hr_pos : (0 : ℝ) < (2 : ℝ) ^ (-(s : ℤ)) := zpow_pos (by norm_num) _
  have h2r : (2 : ℝ) ^ (-(s : ℤ) + 1) = 2 * (2 : ℝ) ^ (-(s : ℤ)) := by
    rw [zpow_add₀ (by norm_num)]; norm_num; ring
  have hpos : 0 < (t - (2 : ℝ) ^ (-(s : ℤ))) / (2 : ℝ) ^ (-(s : ℤ)) :=
    div_pos (sub_pos.mpr ht1) hr_pos
  have hlt1 : (t - (2 : ℝ) ^ (-(s : ℤ))) / (2 : ℝ) ^ (-(s : ℤ)) < 1 :=
    (div_lt_one hr_pos).mpr (by linarith)
  rw [cutoffGamma_apply, max_eq_right hpos.le, min_eq_right hlt1.le]
  exact ⟨hpos, hlt1⟩

/-- `cutoffGamma s t = 1` for `2 ^ (-s + 1) ≤ t`. -/
lemma cutoffGamma_eq_one_of_le (s : ℕ) {t : ℝ} (ht : (2 : ℝ) ^ (-(s : ℤ) + 1) ≤ t) :
    cutoffGamma s t = 1 := by
  have hr_pos : (0 : ℝ) < (2 : ℝ) ^ (-(s : ℤ)) := zpow_pos (by norm_num) _
  have h2r : (2 : ℝ) ^ (-(s : ℤ) + 1) = 2 * (2 : ℝ) ^ (-(s : ℤ)) := by
    rw [zpow_add₀ (by norm_num)]; norm_num; ring
  have hge1 : 1 ≤ (t - (2 : ℝ) ^ (-(s : ℤ))) / (2 : ℝ) ^ (-(s : ℤ)) :=
    (le_div_iff₀ hr_pos).mpr (by linarith)
  rw [cutoffGamma_apply, max_eq_right (zero_le_one.trans hge1), min_eq_left hge1]

/-- If `cutoffGamma s t < 1`, then `t < 2 ^ (-s + 1)`. -/
lemma lt_of_cutoffGamma_lt_one {s : ℕ} {t : ℝ} (ht : cutoffGamma s t < 1) :
    t < (2 : ℝ) ^ (-(s : ℤ) + 1) := by
  by_contra! hle; linarith [cutoffGamma_eq_one_of_le s hle]

/-- If `0 < cutoffGamma s t`, then `2 ^ (-s) < t`. -/
lemma lt_of_cutoffGamma_pos {s : ℕ} {t : ℝ} (ht : 0 < cutoffGamma s t) :
    (2 : ℝ) ^ (-(s : ℤ)) < t := by
  by_contra! hle; linarith [cutoffGamma_eq_zero_of_le s hle]

variable {X : Type*} [TopologicalSpace X]

/-- Spatial cutoff function `ξ_s(x) = γ_s(w(x, A))`. -/
noncomputable def cutoffXi (w : CompatibleMetric X) (A : Set X) (s : ℕ) (x : X) : ℝ :=
  cutoffGamma s (distToSet w x A)

/-- Definitional unfolding of `cutoffXi`. -/
lemma cutoffXi_def (w : CompatibleMetric X) (A : Set X) (s : ℕ) (x : X) :
    cutoffXi w A s x = cutoffGamma s (distToSet w x A) := rfl

/-- Continuity of `cutoffXi w A s`. -/
@[continuity, fun_prop]
theorem continuous_cutoffXi (w : CompatibleMetric X) (A : Set X) (s : ℕ) :
    Continuous (cutoffXi w A s) :=
  (cutoffGamma s).continuous.comp (continuous_distToSet w A)

/-- Values of `cutoffXi w A s` lie in `[0, 1]`. -/
lemma cutoffXi_mem_Icc (w : CompatibleMetric X) (A : Set X) (s : ℕ) (x : X) :
    cutoffXi w A s x ∈ Set.Icc (0 : ℝ) 1 := cutoffGamma_mem_Icc s (distToSet w x A)

/-- Nonnegativity of `cutoffXi w A s`. -/
lemma cutoffXi_nonneg (w : CompatibleMetric X) (A : Set X) (s : ℕ) (x : X) :
    0 ≤ cutoffXi w A s x := (cutoffXi_mem_Icc w A s x).1

/-- Upper bound `cutoffXi w A s x ≤ 1`. -/
lemma cutoffXi_le_one (w : CompatibleMetric X) (A : Set X) (s : ℕ) (x : X) :
    cutoffXi w A s x ≤ 1 := (cutoffXi_mem_Icc w A s x).2

/-- `cutoffXi w A s x = 0` whenever `distToSet w x A ≤ 2 ^ (-s)`. -/
lemma cutoffXi_eq_zero_of_le (w : CompatibleMetric X) (A : Set X) (s : ℕ)
    {x : X} (hx : distToSet w x A ≤ (2 : ℝ) ^ (-(s : ℤ))) : cutoffXi w A s x = 0 :=
  cutoffGamma_eq_zero_of_le s hx

/-- `cutoffXi w A s x = 0` at every point `x ∈ A`. -/
lemma cutoffXi_eq_zero_of_mem (w : CompatibleMetric X) {A : Set X} (s : ℕ) {x : X} (hx : x ∈ A) :
    cutoffXi w A s x = 0 :=
  cutoffXi_eq_zero_of_le w A s
    (by rw [distToSet_eq_zero_of_mem w hx]; exact zpow_nonneg (by norm_num) _)

/-- `cutoffXi w A s x = 1` whenever `2 ^ (-s + 1) ≤ distToSet w x A`. -/
lemma cutoffXi_eq_one_of_le (w : CompatibleMetric X) (A : Set X) (s : ℕ)
    {x : X} (hx : (2 : ℝ) ^ (-(s : ℤ) + 1) ≤ distToSet w x A) : cutoffXi w A s x = 1 :=
  cutoffGamma_eq_one_of_le s hx

/-- If `cutoffXi w A s x < 1`, then `distToSet w x A < 2 ^ (-s + 1)`. -/
lemma distToSet_lt_of_cutoffXi_lt_one {w : CompatibleMetric X} {A : Set X} {s : ℕ} {x : X}
    (hx : cutoffXi w A s x < 1) : distToSet w x A < (2 : ℝ) ^ (-(s : ℤ) + 1) :=
  lt_of_cutoffGamma_lt_one hx

/-- If `0 < cutoffXi w A s x`, then `x ∉ A`. -/
lemma notMem_of_cutoffXi_pos {w : CompatibleMetric X} {A : Set X} {s : ℕ} {x : X}
    (hx : 0 < cutoffXi w A s x) : x ∉ A :=
  fun hxA ↦ by linarith [cutoffXi_eq_zero_of_mem w s hxA]

end Cutoff

section HRMap

variable {X : Type u} [TopologicalSpace X] {A : Set X} {w : CompatibleMetric X}

/-- The map `h(x, s) ∈ FinSuppLInf (Σ i : ℕ, (D i).cover)` defined by
`h(x, s) ⟨i, O⟩ = ξ_s(x) * σ_{O, s}(x)` for `i = s` and `0` for `i ≠ s`. -/
noncomputable def hrMap (D : ∀ s : ℕ, WDCollection X A s w)
    (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    (x : X) (s : ℕ) : FinSuppLInf (Σ i : ℕ, (D i).cover) :=
  FinSuppLInf.ofSupportFinite
    (fun p : Σ i : ℕ, (D i).cover ↦
      if h : p.1 = s then cutoffXi w A s x * σ s (h ▸ p.2) x else 0)
    (by
      let f : (D s).cover → Σ i : ℕ, (D i).cover := fun O ↦ ⟨s, O⟩
      refine ((D s).finite_support_at x).image f |>.subset ?_
      rintro ⟨i, O⟩ hi
      simp only [Function.mem_support, ne_eq] at hi
      split_ifs at hi with h
      · obtain rfl : i = s := h
        refine ⟨O, ?_, rfl⟩
        change x ∈ Function.support ((D i).partFun O)
        rw [← hσ_supp i O]
        exact right_ne_zero_of_mul hi
      · exact False.elim (hi rfl))

/-- Evaluation of `hrMap` at an index `⟨s, O⟩` on the same level `s`. -/
@[simp, grind =]
lemma hrMap_apply_same (D : ∀ s : ℕ, WDCollection X A s w)
    (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    (x : X) (s : ℕ) (O : (D s).cover) :
    hrMap D σ hσ_supp x s ⟨s, O⟩ = cutoffXi w A s x * σ s O x := by simp [hrMap]

/-- Evaluation of `hrMap` at an index `⟨i, O⟩` with `i ≠ s`. -/
@[simp, grind =]
lemma hrMap_apply_ne (D : ∀ s : ℕ, WDCollection X A s w)
    (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    (x : X) {s i : ℕ} (hi : i ≠ s) (O : (D i).cover) :
    hrMap D σ hσ_supp x s ⟨i, O⟩ = 0 := by simp [hrMap, hi]

/-- General pointwise formula for `hrMap`. -/
lemma hrMap_apply (D : ∀ s : ℕ, WDCollection X A s w) (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    (x : X) (s : ℕ) (p : Σ i : ℕ, (D i).cover) :
    hrMap D σ hσ_supp x s p = if h : p.1 = s then cutoffXi w A s x * σ s (h ▸ p.2) x else 0 :=
  rfl

/-- Every coordinate of `hrMap D σ hσ_supp x s` lies in `[0, 1]`, hence pairwise distances are
at most `1`. -/
theorem dist_hrMap_le_one (D : ∀ s : ℕ, WDCollection X A s w)
    (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_range : ∀ s O x, σ s O x ∈ Set.Icc (0 : ℝ) 1)
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    (x y : X) (s : ℕ) :
    dist (hrMap D σ hσ_supp x s) (hrMap D σ hσ_supp y s) ≤ 1 := by
  rw [FinSuppLInf.dist_le_iff zero_le_one]
  rintro ⟨i, O⟩
  by_cases hi : i = s
  · subst hi; simp only [hrMap_apply_same]
    have hbd (z : X) : 0 ≤ cutoffXi w A i z * σ i O z ∧ cutoffXi w A i z * σ i O z ≤ 1 :=
      ⟨mul_nonneg (cutoffXi_nonneg w A i z) (hσ_range i O z).1,
        (mul_le_mul_of_nonneg_left (hσ_range i O z).2 (cutoffXi_nonneg w A i z)).trans
          (by simpa using cutoffXi_le_one w A i z)⟩
    rw [abs_le]; constructor <;> linarith [hbd x, hbd y]
  · simp [hi]

/-- At any point `x ∈ A`, `hrMap D σ hσ_supp x s = 0`. -/
theorem hrMap_eq_zero_of_mem_A (D : ∀ s : ℕ, WDCollection X A s w)
    (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    {x : X} (hx : x ∈ A) (s : ℕ) : hrMap D σ hσ_supp x s = 0 := by
  rw [FinSuppLInf.ext_iff_apply]
  rintro ⟨i, O⟩
  by_cases hi : i = s
  · subst hi; simp [cutoffXi_eq_zero_of_mem w i hx]
  · simp [hi]

/-- For each fixed `s : ℕ`, the map `x ↦ hrMap D σ hσ_supp x s` is continuous on `X`. -/
theorem continuous_hrMap (D : ∀ s : ℕ, WDCollection X A s w)
    (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    (s : ℕ) : Continuous (fun x : X ↦ hrMap D σ hσ_supp x s) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p ∈ A
  · have hopen : IsOpen {z : X | distToSet w z A < (2 : ℝ) ^ (-(s : ℤ))} :=
      isOpen_lt (continuous_distToSet w A) continuous_const
    have hp_mem : p ∈ {z : X | distToSet w z A < (2 : ℝ) ^ (-(s : ℤ))} := by
      simp [distToSet_eq_zero_of_mem w hp]
    have hev : (fun z : X ↦ hrMap D σ hσ_supp z s) =ᶠ[𝓝 p] 0 := by
      refine Filter.eventually_of_mem (hopen.mem_nhds hp_mem) fun z hz ↦ ?_
      rw [FinSuppLInf.ext_iff_apply]; rintro ⟨i, O⟩
      by_cases hi : i = s
      · subst hi; simp [cutoffXi_eq_zero_of_le w A i (le_of_lt hz)]
      · simp [hi]
    exact continuousAt_const.congr hev.symm
  · have hpc : p ∈ Aᶜ := hp
    obtain ⟨t, ht_nhds, ht_fin⟩ := (D s).locallyFinite_on_compl ⟨p, hpc⟩
    rw [mem_nhds_subtype] at ht_nhds
    obtain ⟨U, hU_nhds, hU_sub⟩ := ht_nhds
    let F : Finset (D s).cover := ht_fin.toFinset
    have hvanish : ∀ z ∈ U, ∀ O ∉ F, hrMap D σ hσ_supp z s ⟨s, O⟩ = 0 := fun z hzU O hOF ↦ by
      simp only [hrMap_apply_same]
      by_cases hzA : z ∈ A
      · simp [cutoffXi_eq_zero_of_mem w s hzA]
      · have hz_not_O : z ∉ O.1 := fun hzO ↦
          hOF ((Set.Finite.mem_toFinset _).mpr ⟨⟨z, hzA⟩, hzO, hU_sub hzU⟩)
        have hpart0 : (D s).partFun O z = 0 := by
          by_contra hne; exact hz_not_O ((D s).support_partFun_subset O hne)
        have hσ0 : σ s O z = 0 := by
          by_contra hne
          have hz_supp : z ∈ Function.support (σ s O) := hne
          rw [hσ_supp s O] at hz_supp; exact hz_supp hpart0
        simp [hσ0]
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    have hcoord (O : (D s).cover) :
        ∀ᶠ z in 𝓝 p, |hrMap D σ hσ_supp z s ⟨s, O⟩ - hrMap D σ hσ_supp p s ⟨s, O⟩| < ε / 2 := by
      have hcont_O : ContinuousAt (fun z : X ↦ hrMap D σ hσ_supp z s ⟨s, O⟩) p := by
        simp only [hrMap_apply_same]
        exact (continuous_cutoffXi w A s).continuousAt.mul (σ s O).continuous.continuousAt
      exact (Metric.tendsto_nhds.mp hcont_O (ε / 2) hε2).mono fun z hz ↦ by
        simpa [Real.dist_eq] using hz
    have hF_nhds : ∀ᶠ z in 𝓝 p,
        ∀ O ∈ F, |hrMap D σ hσ_supp z s ⟨s, O⟩ - hrMap D σ hσ_supp p s ⟨s, O⟩| < ε / 2 :=
      F.eventually_all.mpr fun O _ ↦ hcoord O
    have hU_nhds' : U ∈ 𝓝 p := hU_nhds
    have hpU : p ∈ U := mem_of_mem_nhds hU_nhds'
    have hU_ev : ∀ᶠ z in 𝓝 p, z ∈ U := hU_nhds'
    refine (hU_ev.and hF_nhds).mono fun z ⟨hzU, hzF⟩ ↦
      lt_of_le_of_lt ((FinSuppLInf.dist_le_iff hε2.le).mpr fun ⟨i, O⟩ ↦ ?_) (half_lt_self hε)
    by_cases hi : i = s
    · subst hi
      by_cases hOF : O ∈ F
      · exact (hzF O hOF).le
      · rw [hvanish z hzU O hOF, hvanish p hpU O hOF, sub_self, abs_zero]; exact hε2.le
    · simp [hi, hε2.le]

/-- If `dist (hrMap D σ hσ_supp x N) 0 < 1`, then `distToSet w x A ≤ 2 ^ (-N + 1)`. -/
theorem distToSet_le_of_dist_hrMap_zero_lt_one (D : ∀ s : ℕ, WDCollection X A s w)
    (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    (hσ_one : ∀ s, ∀ x ∈ Aᶜ, ∃ O : (D s).cover, σ s O x = 1)
    {x : X} {N : ℕ} (hdist : dist (hrMap D σ hσ_supp x N) 0 < 1) :
    distToSet w x A ≤ (2 : ℝ) ^ (-(N : ℤ) + 1) := by
  by_cases hx : x ∈ A
  · rw [distToSet_eq_zero_of_mem w hx]; exact zpow_nonneg (by norm_num) _
  · obtain ⟨O, hO⟩ := hσ_one N x hx
    have hle := FinSuppLInf.abs_sub_le_dist (hrMap D σ hσ_supp x N) 0 ⟨N, O⟩
    have hlt : |cutoffXi w A N x| < 1 := by
      have heval : hrMap D σ hσ_supp x N ⟨N, O⟩ = cutoffXi w A N x := by simp [hO]
      simpa [heval] using hle.trans_lt hdist
    exact (distToSet_lt_of_cutoffXi_lt_one (abs_lt.mp hlt).2).le

/-- Single-point cutoff separation bound: if `cutoffXi w A N y = 1` and
`dist (hrMap D σ hσ_supp x N) (hrMap D σ hσ_supp y N) < 1`, then there is a cover element
`O : (D N).cover` with `0 < σ N O x`, `0 < σ N O y`, `x, y ∈ O`, and `w x y` bounded by
`16 * 4 ^ (-N - 1) * distToSet w x A` and `16 * 4 ^ (-N - 1) * distToSet w y A`. -/
theorem exists_mem_cover_and_dist_le_of_dist_hrMap_lt_one
    (D : ∀ s : ℕ, WDCollection X A s w) {N : ℕ} (hstrong : (D N).IsStrong)
    (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_range : ∀ s O x, σ s O x ∈ Set.Icc (0 : ℝ) 1)
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    (hσ_one : ∀ s, ∀ x ∈ Aᶜ, ∃ O : (D s).cover, σ s O x = 1)
    {x y : X} (hξ : cutoffXi w A N y = 1)
    (hdist : dist (hrMap D σ hσ_supp x N) (hrMap D σ hσ_supp y N) < 1) :
    ∃ O : (D N).cover,
      0 < σ N O x ∧ 0 < σ N O y ∧ x ∈ O.1 ∧ y ∈ O.1 ∧
      w x y ≤ 16 * (4 : ℝ) ^ (-(N : ℤ) - 1) * distToSet w x A ∧
      w x y ≤ 16 * (4 : ℝ) ^ (-(N : ℤ) - 1) * distToSet w y A := by
  have hy_compl : y ∈ Aᶜ := notMem_of_cutoffXi_pos (by linarith)
  obtain ⟨O, hOy⟩ := hσ_one N y hy_compl
  have hle := FinSuppLInf.abs_sub_le_dist (hrMap D σ hσ_supp x N) (hrMap D σ hσ_supp y N) ⟨N, O⟩
  have hlt : |cutoffXi w A N x * σ N O x - 1| < 1 := by simpa [hξ, hOy] using hle.trans_lt hdist
  have hmul_pos : 0 < cutoffXi w A N x * σ N O x := by linarith [(abs_lt.mp hlt).1]
  have hξx_pos : 0 < cutoffXi w A N x := by
    by_contra! hle0
    simp [le_antisymm hle0 (cutoffXi_nonneg w A N x)] at hmul_pos
  have hσx_pos : 0 < σ N O x := by
    by_contra! hle0
    simp [le_antisymm hle0 (hσ_range N O x).1] at hmul_pos
  have hσy_pos : 0 < σ N O y := by linarith
  have hx_compl : x ∈ Aᶜ := notMem_of_cutoffXi_pos hξx_pos
  have hpart_pos (z : X) (hz : 0 < σ N O z) : 0 < (D N).partFun O z := by
    have hmem : z ∈ Function.support (σ N O) := hz.ne'
    rw [hσ_supp N O] at hmem
    exact lt_of_le_of_ne ((D N).partFun_nonneg O z) (Ne.symm hmem)
  have hx_part_pos := hpart_pos x hσx_pos
  have hy_part_pos := hpart_pos y hσy_pos
  have hxO : x ∈ O.1 := (D N).support_partFun_subset O hx_part_pos.ne'
  have hyO : y ∈ O.1 := (D N).support_partFun_subset O hy_part_pos.ne'
  have hxy_diam : w x y ≤ w.diam O.1 := w.dist_le_diam_of_mem ((D N).isBounded_mem O) hxO hyO
  have hpow_eq (z : X) : (16 : ℝ) * (distToSet w z A / (4 : ℝ) ^ (N + 1)) =
      16 * (4 : ℝ) ^ (-(N : ℤ) - 1) * distToSet w z A := by
    rw [show -(N : ℤ) - 1 = -((N + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, div_eq_mul_inv]; ring
  exact ⟨O, hσx_pos, hσy_pos, hxO, hyO,
    hxy_diam.trans ((hstrong x hx_compl O hx_part_pos).trans_eq (hpow_eq x)),
    hxy_diam.trans ((hstrong y hy_compl O hy_part_pos).trans_eq (hpow_eq y))⟩

/-- Symmetric two-point corollary of `exists_mem_cover_and_dist_le_of_dist_hrMap_lt_one`
assuming `cutoffXi w A N x = 1` and `cutoffXi w A N y = 1`. -/
theorem exists_mem_cover_and_dist_le_of_dist_hrMap_lt_one_of_eq_one
    (D : ∀ s : ℕ, WDCollection X A s w) {N : ℕ} (hstrong : (D N).IsStrong)
    (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_range : ∀ s O x, σ s O x ∈ Set.Icc (0 : ℝ) 1)
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    (hσ_one : ∀ s, ∀ x ∈ Aᶜ, ∃ O : (D s).cover, σ s O x = 1)
    {x y : X} (hξ : cutoffXi w A N x = 1 ∧ cutoffXi w A N y = 1)
    (hdist : dist (hrMap D σ hσ_supp x N) (hrMap D σ hσ_supp y N) < 1) :
    ∃ O : (D N).cover,
      0 < σ N O x ∧ 0 < σ N O y ∧ x ∈ O.1 ∧ y ∈ O.1 ∧
      w x y ≤ 16 * (4 : ℝ) ^ (-(N : ℤ) - 1) * distToSet w x A ∧
      w x y ≤ 16 * (4 : ℝ) ^ (-(N : ℤ) - 1) * distToSet w y A :=
  exists_mem_cover_and_dist_le_of_dist_hrMap_lt_one D hstrong σ hσ_range hσ_supp hσ_one hξ.2 hdist

end HRMap

end SupPartitionAndHRMap

end Papers.arxiv_2407_03030
