module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. N. Mikhailov, "Gromov-Hausdorff
   distances between normed spaces", arXiv:2407.01388, https://arxiv.org/abs/2407.01388v1. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2407_01388/README.md.
-/

public import PaperLib.Analysis.Normed.EquilateralSet.Basic
public import PaperLib.Geometry.Metric.GromovHausdorffCloud.Basic
public import PaperLib.Topology.MetricSpace.SeparatedSet
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.ENat.Basic

import PaperLib.Analysis.BanachLocalTheory.Dvoretzky
import PaperLib.Analysis.Normed.Mankiewicz
import PaperLib.Geometry.Metric.GromovHausdorff.Precompactness
import PaperLib.Topology.FixedPoint.AcuteAngleZero
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Closeds
import TauCeti.Topology.MetricSpace.Isometry.Group

/-!
# Preliminaries on Gromov–Hausdorff Geometry, Hyperspaces, and Equilateral Dimension

This module formalizes Section 2 ("Main definitions and preliminary results") of I. N. Mikhailov,
*"Gromov--Hausdorff distances between normed spaces"* (`arXiv:2407.01388`), in Lean with standard
axioms.

## Main declarations

- Open neighborhoods, simple distances, and Hausdorff distances:
  `Papers.arxiv_2407_01388.openNeighborhood`, `Papers.arxiv_2407_01388.simpleDist`,
  `Papers.arxiv_2407_01388.hausdorffEDist_eq_iInf_openNeighborhood`,
  `Papers.arxiv_2407_01388.hausdorffDist_eq_sInf_openNeighborhood`.
- Metric realizations, Gromov–Hausdorff distances, correspondences, and distortion:
  `Papers.arxiv_2407_01388.MetricRealization`, `Papers.arxiv_2407_01388.ghEDist`,
  `Papers.arxiv_2407_01388.ghDist`,
  `Papers.arxiv_2407_01388.ghEDist_eq_iInf_pos_realization`,
  `Papers.arxiv_2407_01388.two_mul_ghEDist_eq_iInf_edistortion`.
- Hyperspaces and compactness:
  `Papers.arxiv_2407_01388.Hyperspace`,
  `Papers.arxiv_2407_01388.compactSpace_iff_compactSpace_hyperspace`,
  `Papers.arxiv_2407_01388.nonempty_isometryEquiv_of_ghEDist_eq_zero`.
- Equilateral sets, equilateral dimension, Soltan's upper bound, and infinite-dimensional
  equilateral sets:
  `Papers.arxiv_2407_01388.IsEquilateral`, `Papers.arxiv_2407_01388.equilateralDim`,
  `Papers.arxiv_2407_01388.natEquilateralDim`,
  `Papers.arxiv_2407_01388.equilateralDim_le_two_pow_finrank`,
  `Papers.arxiv_2407_01388.exists_equilateralFamily_of_not_finiteDimensional`,
  `Papers.arxiv_2407_01388.exists_equilateral_finset_of_not_finiteDimensional`,
  `Papers.arxiv_2407_01388.equilateralDim_eq_top_of_not_finiteDimensional`.
- Separated sets, separation radii, compact self-isometries, and Mankiewicz's theorem:
  `Papers.arxiv_2407_01388.sepRadius`,
  `Papers.arxiv_2407_01388.surjective_of_isometry_compact`,
  `Papers.arxiv_2407_01388.nonempty_isometryEquiv_iff_closedUnitBall`.

## Source correspondence

In `main.tex` (Section 2, lines 115–183):
- Basic notation (line 119): `openNeighborhood`, `simpleDist`.
- Definition 1 (`hausdorffEDist` / `hausdorffDist`):
  `hausdorffEDist_eq_iInf_openNeighborhood`, `hausdorffDist_eq_sInf_openNeighborhood`.
- Definitions 2 & 3 (`GHRealization` / Gromov–Hausdorff distance):
  `MetricRealization`, `ghEDist`, `ghDist`, `ghEDist_eq_iInf_pos_realization`.
- Definitions 4, 5, 6 & Claim `\label{claim: distGHformula}`:
  `two_mul_ghEDist_eq_iInf_edistortion`, `two_mul_ghDist_eq_sInf_distortion`.
- Definition 7 & Theorem `\label{theorem: theorem1}`:
  `Hyperspace`, `compactSpace_iff_compactSpace_hyperspace`.
- Theorem `\label{theorem: theorem2}`: `nonempty_isometryEquiv_of_ghEDist_eq_zero`.
- Definition 8 & Theorem `\label{theorem: Soltan}`:
  `IsEquilateral`, `equilateralDim`, `natEquilateralDim`, `equilateralDim_le_two_pow_finrank`.
- Theorem `\label{theorem: infEd}`:
  `exists_equilateralFamily_of_not_finiteDimensional`,
  `exists_equilateral_finset_of_not_finiteDimensional`,
  `equilateralDim_eq_top_of_not_finiteDimensional`.
- Definitions 9 & 10: `Metric.IsSeparatedBy`, `sepRadius`.
- Theorem `\label{theorem: theorem3}`: `surjective_of_isometry_compact`.
- Theorem `\label{theorem: theorem6}`: `nonempty_isometryEquiv_iff_closedUnitBall`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter PaperLib Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2407_01388

universe u v w

/-! ### Open Neighborhoods, Simple Distance, and Hausdorff Distance -/

section HausdorffDistance

variable {X : Type*} [PseudoMetricSpace X]

/-- The open `r`-neighborhood $U_r(A) = \bigcup_{a \in A} U_r(a)$ of a subset $A \subseteq X$. -/
def openNeighborhood (r : ℝ) (A : Set X) : Set X :=
  ⋃ a ∈ A, Metric.ball a r

/-- Equational unfolding of `openNeighborhood`. -/
theorem openNeighborhood_def (r : ℝ) (A : Set X) :
    openNeighborhood r A = ⋃ a ∈ A, Metric.ball a r :=
  rfl

/-- Membership characterization for `openNeighborhood`. -/
@[simp, grind =]
theorem mem_openNeighborhood_iff {r : ℝ} {A : Set X} {x : X} :
    x ∈ openNeighborhood r A ↔ ∃ a ∈ A, dist x a < r := by
  simp [openNeighborhood_def, Metric.mem_ball]

/-- The open `r`-neighborhood coincides with `Metric.thickening r A`. -/
theorem openNeighborhood_eq_thickening (r : ℝ) (A : Set X) :
    openNeighborhood r A = Metric.thickening r A := by
  ext x
  rcases le_or_gt r 0 with hr | hr
  · simp only [mem_openNeighborhood_iff, Metric.thickening_of_nonpos hr, Set.mem_empty_iff_false,
      iff_false, not_exists, not_and, not_lt]
    exact fun a _ ↦ hr.trans dist_nonneg
  · rw [mem_openNeighborhood_iff, Metric.mem_thickening_iff_exists_edist_lt]
    simp only [edist_dist, ENNReal.ofReal_lt_ofReal_iff hr]

/-- The simple distance $\inf\{\mathrm{dist}(a, b) : a \in A,\, b \in B\}$ between subsets
$A, B \subseteq X$. -/
noncomputable def simpleDist (A B : Set X) : ℝ :=
  sInf {d : ℝ | ∃ a ∈ A, ∃ b ∈ B, dist a b = d}

/-- Equational unfolding of `simpleDist`. -/
theorem simpleDist_def (A B : Set X) :
    simpleDist A B = sInf {d : ℝ | ∃ a ∈ A, ∃ b ∈ B, dist a b = d} :=
  rfl

/-- The simple distance between two sets is always nonnegative. -/
theorem simpleDist_nonneg (A B : Set X) : 0 ≤ simpleDist A B := by
  rw [simpleDist_def]
  refine Real.sInf_nonneg ?_
  rintro d ⟨a, _, b, _, rfl⟩
  exact dist_nonneg

/-- The simple distance is symmetric in `A` and `B`. -/
theorem simpleDist_comm (A B : Set X) : simpleDist A B = simpleDist B A := by
  simp only [simpleDist_def]
  congr 1
  ext d
  constructor <;> rintro ⟨a, ha, b, hb, rfl⟩ <;> exact ⟨b, hb, a, ha, dist_comm _ _⟩

/-- The simple distance is bounded above by the distance between any pair of points in `A` and
`B`. -/
theorem simpleDist_le_dist {A B : Set X} {a b : X} (ha : a ∈ A) (hb : b ∈ B) :
    simpleDist A B ≤ dist a b := by
  rw [simpleDist_def]
  refine csInf_le ⟨0, ?_⟩ ⟨a, ha, b, hb, rfl⟩
  rintro d ⟨_, _, _, _, rfl⟩
  exact dist_nonneg

/-- Characterization of `Metric.hausdorffEDist` via `openNeighborhood`. -/
theorem hausdorffEDist_eq_iInf_openNeighborhood (A B : Set X) :
    Metric.hausdorffEDist A B =
      ⨅ (r : ℝ) (_ : 0 < r) (_ : A ⊆ openNeighborhood r B ∧ B ⊆ openNeighborhood r A),
        ENNReal.ofReal r := by
  simpa only [openNeighborhood_eq_thickening] using Metric.hausdorffEDist_eq_iInf_thickening A B

/-- Characterization of the real Hausdorff distance `Metric.hausdorffDist` via `Metric.thickening`
when the extended Hausdorff distance is finite. -/
theorem hausdorffDist_eq_sInf_thickening {A B : Set X}
    (hfin : Metric.hausdorffEDist A B ≠ ⊤) :
    Metric.hausdorffDist A B =
      sInf {r : ℝ | 0 < r ∧ A ⊆ Metric.thickening r B ∧ B ⊆ Metric.thickening r A} := by
  let S : Set ℝ := {r : ℝ | 0 < r ∧ A ⊆ Metric.thickening r B ∧ B ⊆ Metric.thickening r A}
  set d : ℝ := Metric.hausdorffDist A B
  have hd_nonneg : 0 ≤ d := Metric.hausdorffDist_nonneg
  have hd_eq : ENNReal.ofReal d = Metric.hausdorffEDist A B := ENNReal.ofReal_toReal hfin
  have hmem : ∀ ε : ℝ, 0 < ε → d + ε ∈ S := fun ε hε ↦ by
    have hr_pos : 0 < d + ε := add_pos_of_nonneg_of_pos hd_nonneg hε
    have hlt : Metric.hausdorffEDist A B < ENNReal.ofReal (d + ε) :=
      hd_eq ▸ (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (lt_add_of_pos_right d hε)
    refine ⟨hr_pos,
      fun _ ha ↦ Metric.mem_thickening_iff_infEDist_lt.mpr
        ((Metric.infEDist_le_hausdorffEDist_of_mem ha).trans_lt hlt),
      fun _ hb ↦ Metric.mem_thickening_iff_infEDist_lt.mpr
        ((Metric.hausdorffEDist_comm (s := A) (t := B) ▸
          Metric.infEDist_le_hausdorffEDist_of_mem hb).trans_lt hlt)⟩
  have hS_ne : S.Nonempty := ⟨d + 1, hmem 1 zero_lt_one⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hr ↦ hr.1.le⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hS_ne fun r hr ↦ ?_
    have hle : Metric.hausdorffEDist A B ≤ ENNReal.ofReal r := by
      rw [Metric.hausdorffEDist_eq_iInf_thickening]
      exact iInf₂_le_of_le r hr.1 (iInf_le _ ⟨hr.2.1, hr.2.2⟩)
    exact ENNReal.toReal_le_of_le_ofReal hr.1.le hle
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    exact csInf_le hS_bdd (hmem ε hε)

/-- Characterization of the real Hausdorff distance `Metric.hausdorffDist` via `openNeighborhood`
when the extended Hausdorff distance is finite. -/
theorem hausdorffDist_eq_sInf_openNeighborhood {A B : Set X}
    (hfin : Metric.hausdorffEDist A B ≠ ⊤) :
    Metric.hausdorffDist A B =
      sInf {r : ℝ | 0 < r ∧ A ⊆ openNeighborhood r B ∧ B ⊆ openNeighborhood r A} := by
  simpa only [openNeighborhood_eq_thickening] using hausdorffDist_eq_sInf_thickening hfin

end HausdorffDistance

/-! ### Metric Realizations, Gromov–Hausdorff Distance, and Correspondences -/

section GromovHausdorff

/-- A metric realization $(X', Y', Z)$ of a pair of metric spaces $(X, Y)$ consists of an ambient
metric space $Z$ hosting isometric copies $X', Y' \subseteq Z$ of $X$ and $Y$. -/
abbrev MetricRealization (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] :
    Type (max u v + 1) :=
  Metric.GHRealization X Y

/-- The extended Gromov–Hausdorff distance $\mathrm{ed}_{\mathrm{GH}}(X, Y) \in [0, \infty]$
between pseudometric spaces `X` and `Y`. -/
noncomputable def ghEDist (X : Type u) (Y : Type v) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    ℝ≥0∞ :=
  Metric.correspondenceEGHDist X Y

/-- The real-valued Gromov–Hausdorff distance $\mathrm{d}_{\mathrm{GH}}(X, Y) \in [0, \infty)$
between pseudometric spaces `X` and `Y` (taking value `0` when `ghEDist X Y = ⊤`). -/
noncomputable def ghDist (X : Type u) (Y : Type v) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    ℝ :=
  (ghEDist X Y).toReal

/-- Equational unfolding of `ghEDist`. -/
theorem ghEDist_def (X : Type u) (Y : Type v) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    ghEDist X Y = Metric.correspondenceEGHDist X Y :=
  rfl

/-- Equational unfolding of `ghDist`. -/
theorem ghDist_def (X : Type u) (Y : Type v) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    ghDist X Y = (ghEDist X Y).toReal :=
  rfl

/-- `ghDist` is always nonnegative. -/
theorem ghDist_nonneg (X : Type u) (Y : Type v) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    0 ≤ ghDist X Y :=
  ENNReal.toReal_nonneg

/-- `ghEDist X X = 0` for any pseudometric space `X`. -/
@[simp]
theorem ghEDist_self (X : Type u) [PseudoMetricSpace X] : ghEDist X X = 0 :=
  Metric.correspondenceEGHDist_self X

/-- `ghDist X X = 0` for any pseudometric space `X`. -/
@[simp]
theorem ghDist_self (X : Type u) [PseudoMetricSpace X] : ghDist X X = 0 := by
  simp [ghDist_def]

/-- Symmetry of `ghEDist`. -/
theorem ghEDist_comm (X : Type u) (Y : Type v) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    ghEDist X Y = ghEDist Y X :=
  Metric.correspondenceEGHDist_comm X Y

/-- Symmetry of `ghDist`. -/
theorem ghDist_comm (X : Type u) (Y : Type v) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    ghDist X Y = ghDist Y X := by
  rw [ghDist_def, ghEDist_comm, ← ghDist_def]

/-- Triangle inequality for `ghEDist`. -/
theorem ghEDist_triangle (X : Type u) (Y : Type v) (Z : Type w) [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [PseudoMetricSpace Z] :
    ghEDist X Z ≤ ghEDist X Y + ghEDist Y Z :=
  Metric.correspondenceEGHDist_triangle X Y Z

/-- Triangle inequality for `ghDist` when the intermediate distances are finite. -/
theorem ghDist_triangle {X : Type u} {Y : Type v} {Z : Type w} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    (hXY : ghEDist X Y ≠ ⊤) (hYZ : ghEDist Y Z ≠ ⊤) :
    ghDist X Z ≤ ghDist X Y + ghDist Y Z :=
  ENNReal.toReal_le_add (ghEDist_triangle X Y Z) hXY hYZ

/-- On metric spaces, `ghEDist X Y` coincides with `Metric.realizationEGHDist X Y`. -/
@[simp]
theorem ghEDist_eq_realizationEGHDist (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] :
    ghEDist X Y = Metric.realizationEGHDist X Y :=
  (Metric.realizationEGHDist_eq_correspondenceEGHDist X Y).symm

/-- Realization formula for `ghEDist X Y` as the infimum over strictly positive radii `r > 0`
admitting a metric realization of Hausdorff distance at most `r`. -/
theorem ghEDist_eq_iInf_pos_realization (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] :
    ghEDist X Y =
      ⨅ (r : ℝ) (_ : 0 < r)
        (_ : ∃ M : MetricRealization X Y, Metric.hausdorffEDist M.X' M.Y' ≤ ENNReal.ofReal r),
        ENNReal.ofReal r := by
  rw [ghEDist_eq_realizationEGHDist, Metric.realizationEGHDist_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun r hr ↦ le_iInf fun hM ↦ ?_
    exact iInf₂_le_of_le r hr.le (iInf_le _ hM)
  · refine le_iInf₂ fun r hr ↦ le_iInf fun ⟨M, hM⟩ ↦ ?_
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · rw [ENNReal.ofReal_zero]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hε_pos : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
      have hM' : Metric.hausdorffEDist M.X' M.Y' ≤ ENNReal.ofReal (ε : ℝ) :=
        hM.trans (by simp)
      refine (iInf₂_le_of_le (ε : ℝ) hε_pos (iInf_le _ ⟨M, hM'⟩)).trans ?_
      simp
    · exact iInf₂_le_of_le r hr_pos (iInf_le _ ⟨M, hM⟩)

/-- Real-valued realization formula for `ghDist X Y` when `ghEDist X Y ≠ ⊤`. -/
theorem ghDist_eq_sInf_pos_realization {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (hfin : ghEDist X Y ≠ ⊤) :
    ghDist X Y =
      sInf {r : ℝ | 0 < r ∧ ∃ M : MetricRealization X Y,
        Metric.hausdorffEDist M.X' M.Y' ≠ ⊤ ∧ Metric.hausdorffDist M.X' M.Y' ≤ r} := by
  let S : Set ℝ :=
    {r : ℝ | 0 < r ∧ ∃ M : MetricRealization X Y,
      Metric.hausdorffEDist M.X' M.Y' ≠ ⊤ ∧ Metric.hausdorffDist M.X' M.Y' ≤ r}
  have hS_bdd : BddBelow S := ⟨0, fun _ hr ↦ hr.1.le⟩
  have hmem : ∀ ε : ℝ, 0 < ε → ghDist X Y + ε ∈ S := fun ε hε ↦ by
    have hr_pos : 0 < ghDist X Y + ε := add_pos_of_nonneg_of_pos (ghDist_nonneg X Y) hε
    have h_eq : ghEDist X Y = ENNReal.ofReal (ghDist X Y) := (ENNReal.ofReal_toReal hfin).symm
    have hlt : ghEDist X Y < ENNReal.ofReal (ghDist X Y + ε) := by
      rw [h_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (lt_add_of_pos_right _ hε)
    rw [ghEDist_eq_iInf_pos_realization] at hlt
    obtain ⟨r, hlt⟩ := iInf_lt_iff.mp hlt
    obtain ⟨hr, hlt⟩ := iInf_lt_iff.mp hlt
    obtain ⟨⟨M, hMr⟩, hlt_r⟩ := iInf_lt_iff.mp hlt
    have hdist_le : Metric.hausdorffDist M.X' M.Y' ≤ ghDist X Y + ε :=
      (ENNReal.toReal_le_of_le_ofReal hr.le hMr).trans
        ((ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hlt_r).le
    exact ⟨hr_pos, M, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hMr, hdist_le⟩
  have hS_ne : S.Nonempty := ⟨ghDist X Y + 1, hmem 1 zero_lt_one⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hS_ne fun r ⟨hr, M, hMfin, hMr⟩ ↦ ?_
    have hle : ghEDist X Y ≤ ENNReal.ofReal r := by
      rw [ghEDist_eq_iInf_pos_realization]
      exact iInf₂_le_of_le r hr
        (iInf_le _ ⟨M, (ENNReal.ofReal_toReal hMfin).symm ▸ ENNReal.ofReal_le_ofReal hMr⟩)
    exact ENNReal.toReal_le_of_le_ofReal hr.le hle
  · exact le_of_forall_pos_le_add fun ε hε ↦ csInf_le hS_bdd (hmem ε hε)

/-- For any isometric embeddings of `X` and `Y` into an ambient pseudometric space `Z`,
`ghEDist X Y` is at most the extended Hausdorff distance between their ranges. -/
theorem ghEDist_le_hausdorffEDist_of_isometry {X : Type u} {Y : Type v} {Z : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {f : X → Z} {g : Y → Z} (hf : Isometry f) (hg : Isometry g) :
    ghEDist X Y ≤ Metric.hausdorffEDist (Set.range f) (Set.range g) :=
  Metric.correspondenceEGHDist_le_hausdorffEDist_of_isometry hf hg

/-- Real-valued upper bound for `ghDist X Y` from isometric embeddings into `Z` whose ranges are
at finite Hausdorff distance. -/
theorem ghDist_le_hausdorffDist_of_isometry {X : Type u} {Y : Type v} {Z : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {f : X → Z} {g : Y → Z} (hf : Isometry f) (hg : Isometry g)
    (hfin : Metric.hausdorffEDist (Set.range f) (Set.range g) ≠ ⊤) :
    ghDist X Y ≤ Metric.hausdorffDist (Set.range f) (Set.range g) :=
  ENNReal.toReal_mono hfin (ghEDist_le_hausdorffEDist_of_isometry hf hg)

/-- Isometric spaces have zero `ghEDist`. -/
theorem ghEDist_eq_zero_of_isometryEquiv {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (e : X ≃ᵢ Y) : ghEDist X Y = 0 :=
  Metric.correspondenceEGHDist_eq_zero_of_isometryEquiv e

/-- Isometric spaces have zero `ghDist`. -/
theorem ghDist_eq_zero_of_isometryEquiv {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (e : X ≃ᵢ Y) : ghDist X Y = 0 := by
  simp [ghDist_def, ghEDist_eq_zero_of_isometryEquiv e]

/-- Left isometry invariance of `ghEDist`. -/
theorem ghEDist_isometryEquiv_left {A : Type u} {A' : Type v} {B : Type w}
    [PseudoMetricSpace A] [PseudoMetricSpace A'] [PseudoMetricSpace B] (e : A ≃ᵢ A') :
    ghEDist A B = ghEDist A' B :=
  Metric.correspondenceEGHDist_isometryEquiv_left e

/-- Right isometry invariance of `ghEDist`. -/
theorem ghEDist_isometryEquiv_right {A : Type u} {B : Type v} {B' : Type w}
    [PseudoMetricSpace A] [PseudoMetricSpace B] [PseudoMetricSpace B'] (e : B ≃ᵢ B') :
    ghEDist A B = ghEDist A B' :=
  Metric.correspondenceEGHDist_isometryEquiv_right e

/-- Every subset of a pseudometric space has zero `ghEDist` from its closure. -/
theorem ghEDist_closure_eq_zero {X : Type u} [PseudoMetricSpace X] (s : Set X) :
    ghEDist s (closure s) = 0 := by
  refine le_antisymm ?_ bot_le
  have hle := ghEDist_le_hausdorffEDist_of_isometry
    (isometry_subtype_coe : Isometry (Subtype.val : s → X))
    (isometry_subtype_coe : Isometry (Subtype.val : closure s → X))
  simpa only [Subtype.range_coe, Metric.hausdorffEDist_self_closure] using hle

/-- Every isometry `f : X → Y` places `X` at zero `ghEDist` from `Set.range f`. -/
theorem ghEDist_range_eq_zero {X : Type u} {Y : Type v} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f) :
    ghEDist X (Set.range f) = 0 := by
  refine le_antisymm ?_ bot_le
  have hle := ghEDist_le_hausdorffEDist_of_isometry hf
    (isometry_subtype_coe : Isometry (Subtype.val : Set.range f → Y))
  simpa only [Subtype.range_coe, Metric.hausdorffEDist_self] using hle

/-- Correspondence distortion formula: $2 \cdot \mathrm{ed}_{\mathrm{GH}}(X, Y)$ equals the infimum
of `Metric.edistortion R` over all correspondences $R \subseteq X \times Y$. -/
theorem two_mul_ghEDist_eq_iInf_edistortion (X : Type u) (Y : Type v)
    [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    2 * ghEDist X Y =
      ⨅ (R : Set (X × Y)) (_ : Metric.IsCorrespondence R), Metric.edistortion R := by
  rw [ghEDist_def, Metric.correspondenceEGHDist_def, mul_comm,
    ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- Upper bound on `ghEDist X Y` in terms of any correspondence `R`. -/
theorem ghEDist_le_half_edistortion {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {R : Set (X × Y)} (hR : Metric.IsCorrespondence R) :
    ghEDist X Y ≤ Metric.edistortion R / 2 := by
  rw [ghEDist_def, Metric.correspondenceEGHDist_def]
  gcongr
  exact iInf₂_le R hR

/-- Real-valued upper bound on `ghDist X Y` in terms of any correspondence `R` of finite
distortion. -/
theorem ghDist_le_half_distortion {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {R : Set (X × Y)} (hR : Metric.IsCorrespondence R) (hfin : Metric.edistortion R ≠ ⊤) :
    ghDist X Y ≤ Metric.distortion R / 2 := by
  have h1 := ghEDist_le_half_edistortion hR
  have hdiv : Metric.edistortion R / 2 = ENNReal.ofReal (Metric.distortion R / 2) := by
    rw [Metric.distortion_def, ENNReal.ofReal_div_of_pos zero_lt_two,
      ENNReal.ofReal_toReal hfin, ENNReal.ofReal_ofNat]
  rw [hdiv] at h1
  exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (Metric.distortion_nonneg R) zero_le_two) h1

/-- If `ghEDist X Y < c`, there exists a correspondence `R` with `Metric.edistortion R < 2 * c`. -/
theorem exists_isCorrespondence_edistortion_lt {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {c : ℝ≥0∞} (hc : ghEDist X Y < c) :
    ∃ R : Set (X × Y), Metric.IsCorrespondence R ∧ Metric.edistortion R < 2 * c := by
  have h2 : 2 * ghEDist X Y < 2 * c :=
    (ENNReal.mul_lt_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mpr hc
  rw [two_mul_ghEDist_eq_iInf_edistortion] at h2
  simpa only [iInf_lt_iff, exists_prop] using h2

/-- If `ghEDist X Y ≠ ⊤` and `ghDist X Y < r`, there exists a correspondence `R` with finite
extended distortion and `Metric.distortion R < 2 * r`. -/
theorem exists_isCorrespondence_distortion_lt {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (hfin : ghEDist X Y ≠ ⊤) {r : ℝ} (hr : ghDist X Y < r) :
    ∃ R : Set (X × Y),
      Metric.IsCorrespondence R ∧ Metric.edistortion R ≠ ⊤ ∧ Metric.distortion R < 2 * r := by
  have hr_pos : 0 < r := (ghDist_nonneg X Y).trans_lt hr
  have h_eq : ghEDist X Y = ENNReal.ofReal (ghDist X Y) := (ENNReal.ofReal_toReal hfin).symm
  have hlt : ghEDist X Y < ENNReal.ofReal r := by
    rw [h_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hr
  obtain ⟨R, hR, hRlt⟩ := exists_isCorrespondence_edistortion_lt hlt
  have h2r : 2 * ENNReal.ofReal r = ENNReal.ofReal (2 * r) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
  rw [h2r] at hRlt
  have hRfin : Metric.edistortion R ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hRlt.le
  refine ⟨R, hR, hRfin, ?_⟩
  rw [← Metric.ofReal_distortion hRfin] at hRlt
  exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos zero_lt_two hr_pos)).mp hRlt

/-- Real-valued correspondence distortion formula when `ghEDist X Y ≠ ⊤`. -/
theorem two_mul_ghDist_eq_sInf_distortion {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (hfin : ghEDist X Y ≠ ⊤) :
    2 * ghDist X Y =
      sInf {d : ℝ | ∃ R : Set (X × Y),
        Metric.IsCorrespondence R ∧ Metric.edistortion R ≠ ⊤ ∧ Metric.distortion R = d} := by
  let S : Set ℝ :=
    {d : ℝ | ∃ R : Set (X × Y),
      Metric.IsCorrespondence R ∧ Metric.edistortion R ≠ ⊤ ∧ Metric.distortion R = d}
  have hmem : ∀ ε : ℝ, 0 < ε → ∃ d ∈ S, d < 2 * ghDist X Y + ε := fun ε hε ↦ by
    obtain ⟨R, hR, hRfin, hRlt⟩ :=
      exists_isCorrespondence_distortion_lt hfin (lt_add_of_pos_right (ghDist X Y) (half_pos hε))
    exact ⟨Metric.distortion R, ⟨R, hR, hRfin, rfl⟩, by linarith⟩
  obtain ⟨d₀, hd₀, _⟩ := hmem 1 zero_lt_one
  have hS_ne : S.Nonempty := ⟨d₀, hd₀⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨R, _, _, rfl⟩; exact Metric.distortion_nonneg R⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hS_ne ?_
    rintro _ ⟨R, hR, hRfin, rfl⟩
    linarith [ghDist_le_half_distortion hR hRfin]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨d, hd, hd_lt⟩ := hmem ε hε
    exact (csInf_le hS_bdd hd).trans hd_lt.le

/-- Bridge between `ghEDist` and Mathlib's `GromovHausdorff.ghDist` on nonempty compact metric
spaces. -/
theorem ghEDist_eq_ofReal_ghDist_mathlib (X : Type u) (Y : Type v)
    [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    ghEDist X Y = ENNReal.ofReal (GromovHausdorff.ghDist X Y) :=
  GromovHausdorff.correspondenceEGHDist_eq_ofReal_ghDist X Y

/-- Bridge between `ghDist` and Mathlib's `GromovHausdorff.ghDist` on nonempty compact metric
spaces. -/
theorem ghDist_eq_ghDist_mathlib (X : Type u) (Y : Type v)
    [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    ghDist X Y = GromovHausdorff.ghDist X Y :=
  (GromovHausdorff.ghDist_eq_toReal_correspondenceEGHDist X Y).symm

end GromovHausdorff

/-! ### Hyperspaces and Compactness -/

section Hyperspace

/-- The hyperspace $\mathcal{H}(X)$ of nonempty closed bounded subsets of a metric space `X`. -/
structure Hyperspace (X : Type*) [MetricSpace X] where
  /-- Underlying subset of `X`. -/
  carrier : Set X
  /-- Nonemptiness of the subset. -/
  nonempty' : carrier.Nonempty
  /-- Closedness of the subset. -/
  isClosed' : IsClosed carrier
  /-- Boundedness of the subset. -/
  isBounded' : Bornology.IsBounded carrier

namespace Hyperspace

variable {X : Type*} [MetricSpace X]

/-- Membership in a hyperspace element via its underlying subset of `X`. -/
instance : SetLike (Hyperspace X) X where
  coe A := A.carrier
  coe_injective A B h := by
    cases A
    cases B
    congr

/-- Extensionality for `Hyperspace X`: two elements are equal iff their underlying sets agree. -/
@[ext]
protected theorem ext {A B : Hyperspace X} (h : (A : Set X) = B) : A = B :=
  SetLike.ext' h

@[simp]
theorem coe_mk (s : Set X) (hne : s.Nonempty) (hcl : IsClosed s) (hb : Bornology.IsBounded s) :
    ((mk s hne hcl hb : Hyperspace X) : Set X) = s :=
  rfl

/-- Every element of `Hyperspace X` is nonempty as a subset of `X`. -/
protected theorem nonempty (A : Hyperspace X) : (A : Set X).Nonempty :=
  A.nonempty'

/-- Every element of `Hyperspace X` is closed in `X`. -/
protected theorem isClosed (A : Hyperspace X) : IsClosed (A : Set X) :=
  A.isClosed'

/-- Every element of `Hyperspace X` is bounded in `X`. -/
protected theorem isBounded (A : Hyperspace X) : Bornology.IsBounded (A : Set X) :=
  A.isBounded'

/-- Singleton subsets as elements of `Hyperspace X`. -/
instance : Singleton X (Hyperspace X) where
  singleton x := ⟨{x}, Set.singleton_nonempty x, isClosed_singleton, Bornology.isBounded_singleton⟩

@[simp]
theorem coe_singleton (x : X) : (({x} : Hyperspace X) : Set X) = {x} :=
  rfl

@[simp]
theorem mem_singleton {x y : X} : x ∈ ({y} : Hyperspace X) ↔ x = y :=
  Iff.rfl

/-- Metric space structure on `Hyperspace X` induced by the Hausdorff distance. -/
noncomputable instance : MetricSpace (Hyperspace X) where
  dist A B := Metric.hausdorffDist (A : Set X) (B : Set X)
  edist A B := Metric.hausdorffEDist (A : Set X) (B : Set X)
  dist_self _ := Metric.hausdorffDist_self_zero
  dist_comm _ _ := Metric.hausdorffDist_comm
  dist_triangle A B _ :=
    Metric.hausdorffDist_triangle
      (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        A.nonempty B.nonempty A.isBounded B.isBounded)
  edist_dist A B := by
    rw [Metric.hausdorffDist,
      ENNReal.ofReal_toReal (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        A.nonempty B.nonempty A.isBounded B.isBounded)]
  eq_of_dist_eq_zero {A B} h :=
    Hyperspace.ext <|
      (A.isClosed.hausdorffDist_zero_iff_eq B.isClosed
        (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
          A.nonempty B.nonempty A.isBounded B.isBounded)).1 h

/-- Distance on `Hyperspace X` equals the Hausdorff distance between underlying sets. -/
@[simp, grind =]
theorem dist_eq (A B : Hyperspace X) :
    dist A B = Metric.hausdorffDist (A : Set X) (B : Set X) :=
  rfl

/-- Extended distance on `Hyperspace X` equals the extended Hausdorff distance between underlying
sets. -/
@[simp, grind =]
theorem edist_eq (A B : Hyperspace X) :
    edist A B = Metric.hausdorffEDist (A : Set X) (B : Set X) :=
  rfl

/-- Embedding a metric space `X` into its hyperspace via singletons `x ↦ {x}` is an isometry. -/
theorem isometry_singleton : Isometry ({·} : X → Hyperspace X) :=
  Isometry.of_dist_eq fun x y ↦ by simp

/-- On a compact metric space `X`, the hyperspace `Hyperspace X` is compact. -/
instance instCompactSpace [CompactSpace X] : CompactSpace (Hyperspace X) := by
  let e : Hyperspace X ≃ᵢ TopologicalSpace.NonemptyCompacts X :=
    { toFun := fun A ↦ ⟨⟨A, A.isClosed.isCompact⟩, A.nonempty⟩
      invFun := fun K ↦ ⟨K, K.nonempty, K.isCompact.isClosed, K.isCompact.isBounded⟩
      left_inv := fun _ ↦ Hyperspace.ext rfl
      right_inv := fun _ ↦ TopologicalSpace.NonemptyCompacts.ext rfl
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
  have hclosed_emb :
      Topology.IsClosedEmbedding (TopologicalSpace.NonemptyCompacts.toCloseds (α := X)) :=
    TopologicalSpace.NonemptyCompacts.isClosedEmbedding_toCloseds
  have hcomp_nc : CompactSpace (TopologicalSpace.NonemptyCompacts X) :=
    ⟨hclosed_emb.isCompact_preimage isCompact_univ |>.of_isClosed_subset isClosed_univ
      (fun _ _ ↦ Set.mem_univ _)⟩
  exact e.symm.toHomeomorph.compactSpace

end Hyperspace

/-- A metric space `X` is compact if and only if its hyperspace `Hyperspace X` is compact. -/
theorem compactSpace_iff_compactSpace_hyperspace (X : Type*) [MetricSpace X] :
    CompactSpace X ↔ CompactSpace (Hyperspace X) := by
  refine ⟨fun _ ↦ inferInstance, fun _ ↦ ?_⟩
  let s : X → Hyperspace X := ({·})
  have hs_isom : Isometry s := Hyperspace.isometry_singleton
  have hs_closed : IsClosed (Set.range s) := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro A hA
    have hnot_sub : ¬ (A : Set X).Subsingleton := by
      intro hsub
      obtain ⟨x, hx⟩ := A.nonempty
      exact hA ⟨x, Hyperspace.ext (hsub.eq_singleton_of_mem hx).symm⟩
    rw [Set.not_subsingleton_iff] at hnot_sub
    obtain ⟨a, ha, b, hb, hab⟩ := hnot_sub
    refine ⟨dist a b / 2, half_pos (dist_pos.mpr hab), fun B hB hBr ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hBr
    rw [Metric.mem_ball, dist_comm, Hyperspace.dist_eq] at hB
    have hfin : Metric.hausdorffEDist (A : Set X) ({x} : Set X) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded A.nonempty (Set.singleton_nonempty x)
        A.isBounded Bornology.isBounded_singleton
    obtain ⟨y₁, hy₁, hdy₁⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt ha hB hfin
    obtain ⟨y₂, hy₂, hdy₂⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hb hB hfin
    change y₁ ∈ ({x} : Set X) at hy₁
    change y₂ ∈ ({x} : Set X) at hy₂
    rw [Set.mem_singleton_iff] at hy₁ hy₂
    rw [hy₁] at hdy₁
    rw [hy₂] at hdy₂
    have htri := dist_triangle a x b
    rw [dist_comm x b] at htri
    linarith
  have hcomp_range : IsCompact (Set.range s) := hs_closed.isCompact
  refine ⟨hs_isom.isEmbedding.isCompact_iff.mpr ?_⟩
  simpa only [Set.image_univ] using hcomp_range

end Hyperspace

/-! ### Zero Gromov–Hausdorff Distance Implies Isometry -/

section ZeroGHDistance

/-- If `X` is a compact metric space, `Y` is a complete metric space, and `ghEDist X Y = 0`, then
`X` and `Y` are isometric. -/
theorem nonempty_isometryEquiv_of_ghEDist_eq_zero {X : Type u} {Y : Type v}
    [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompleteSpace Y]
    (h : ghEDist X Y = 0) : Nonempty (X ≃ᵢ Y) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · rcases isEmpty_or_nonempty Y with hY | hY
    · exact ⟨{
        toEquiv := Equiv.equivOfIsEmpty X Y
        isometry_toFun := Isometry.of_dist_eq fun x ↦ (hX.false x).elim }⟩
    · exfalso
      obtain ⟨R, hR, -⟩ :=
        exists_isCorrespondence_edistortion_lt (c := 1) (by rw [h]; exact zero_lt_one)
      obtain ⟨y⟩ := hY
      obtain ⟨x, _⟩ := hR.2 y
      exact hX.false x
  · obtain ⟨x₀⟩ := hX
    have _ : Nonempty X := ⟨x₀⟩
    have hY_ne : Nonempty Y := by
      obtain ⟨R, hR, -⟩ :=
        exists_isCorrespondence_edistortion_lt (c := 1) (by rw [h]; exact zero_lt_one)
      obtain ⟨y, _⟩ := hR.1 x₀
      exact ⟨y⟩
    have hY_tb : TotallyBounded (Set.univ : Set Y) := by
      rw [Metric.totallyBounded_iff]
      intro ε hε
      have hfin : ghEDist X Y ≠ ⊤ := by rw [h]; exact ENNReal.zero_ne_top
      obtain ⟨R, hR, hRfin, hRlt⟩ :=
        exists_isCorrespondence_distortion_lt hfin (r := ε / 4) (by
          rw [ghDist_def, h, ENNReal.toReal_zero]; linarith)
      obtain ⟨F, hFcov⟩ :=
        Metric.totallyBounded_iff.mp (isCompact_univ (X := X)).totallyBounded (ε / 2) (half_pos hε)
      classical
      let g : X → Y := fun x ↦ (hR.1 x).choose
      have hg : ∀ x : X, (x, g x) ∈ R := fun x ↦ (hR.1 x).choose_spec
      refine ⟨g '' F, hFcov.1.image g, fun y _ ↦ ?_⟩
      obtain ⟨x, hxy⟩ := hR.2 y
      have hx_mem : x ∈ ⋃ x' ∈ F, Metric.ball x' (ε / 2) := hFcov.2 (Set.mem_univ x)
      simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop] at hx_mem
      obtain ⟨x', hx'F, hxx'⟩ := hx_mem
      refine Set.mem_iUnion₂.mpr ⟨g x', Set.mem_image_of_mem g hx'F, ?_⟩
      rw [Metric.mem_ball]
      have hd := Metric.abs_dist_sub_le_distortion hRfin hxy (hg x')
      linarith [(abs_sub_le_iff.mp hd).2]
    have hY_comp : CompactSpace Y :=
      ⟨isCompact_iff_totallyBounded_isComplete.mpr ⟨hY_tb, isComplete_univ⟩⟩
    have hgh : GromovHausdorff.ghDist X Y = 0 := by
      rw [← ghDist_eq_ghDist_mathlib X Y, ghDist_def, h, ENNReal.toReal_zero]
    exact GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp (dist_eq_zero.mp hgh)

/-- Real-valued formulation: if `X` is compact, `Y` is complete, `ghEDist X Y ≠ ⊤`, and
`ghDist X Y = 0`, then `X` and `Y` are isometric. -/
theorem nonempty_isometryEquiv_of_ghDist_eq_zero {X : Type u} {Y : Type v}
    [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompleteSpace Y]
    (hfin : ghEDist X Y ≠ ⊤) (h : ghDist X Y = 0) : Nonempty (X ≃ᵢ Y) := by
  apply nonempty_isometryEquiv_of_ghEDist_eq_zero
  rwa [ghDist_def, ENNReal.toReal_eq_zero_iff, or_iff_left hfin] at h

end ZeroGHDistance

/-! ### Equilateral Dimension, Soltan's Theorem, and Infinite-Dimensional Spaces -/

section EquilateralDimension

/-- A subset `S` of a pseudometric space `X` is equilateral if all distances between distinct
points of `S` are pairwise equal. -/
def IsEquilateral {X : Type*} [PseudoMetricSpace X] (S : Set X) : Prop :=
  ∃ r : ℝ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = r

/-- Equational unfolding of `IsEquilateral`. -/
theorem isEquilateral_def {X : Type*} [PseudoMetricSpace X] (S : Set X) :
    IsEquilateral S = ∃ r : ℝ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = r :=
  rfl

/-- Characterization of `IsEquilateral`. -/
@[grind =]
theorem isEquilateral_iff {X : Type*} [PseudoMetricSpace X] {S : Set X} :
    IsEquilateral S ↔ ∃ r : ℝ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = r :=
  Iff.rfl

/-- The empty set is equilateral. -/
@[simp]
theorem isEquilateral_empty {X : Type*} [PseudoMetricSpace X] :
    IsEquilateral (∅ : Set X) :=
  ⟨0, fun _ hx ↦ hx.elim⟩

/-- Every singleton set is equilateral. -/
@[simp]
theorem isEquilateral_singleton {X : Type*} [PseudoMetricSpace X] (x : X) :
    IsEquilateral ({x} : Set X) :=
  ⟨0, fun _ ha _ hb hab ↦ absurd (by simp_all) hab⟩

/-- Any subset of an equilateral set is equilateral. -/
theorem IsEquilateral.subset {X : Type*} [PseudoMetricSpace X] {S T : Set X}
    (hT : IsEquilateral T) (hST : S ⊆ T) : IsEquilateral S :=
  let ⟨r, hr⟩ := hT
  ⟨r, fun _ hx _ hy hne ↦ hr _ (hST hx) _ (hST hy) hne⟩

/-- Isometries preserve `IsEquilateral` on images. -/
theorem IsEquilateral.image_isometry {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) {S : Set X} (hS : IsEquilateral S) :
    IsEquilateral (f '' S) := by
  obtain ⟨r, hr⟩ := hS
  refine ⟨r, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  rw [hf.dist_eq]
  exact hr x hx y hy fun hxy ↦ hne (congrArg f hxy)

/-- An `r`-equilateral set in the sense of `Metric.IsEquilateralSet` is equilateral. -/
theorem isEquilateral_of_isEquilateralSet {X : Type*} [PseudoMetricSpace X] {r : ℝ} {S : Set X}
    (hS : Metric.IsEquilateralSet r S) : IsEquilateral S :=
  ⟨r, fun _ hx _ hy hne ↦ hS.dist_eq hx hy hne⟩

/-- In a metric space, a subset is equilateral if and only if it is `Metric.IsEquilateralSet r`
for some `r : ℝ`. -/
theorem isEquilateral_iff_exists_isEquilateralSet {X : Type*} [MetricSpace X] {S : Set X} :
    IsEquilateral S ↔ ∃ r : ℝ, Metric.IsEquilateralSet r S := by
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ isEquilateral_of_isEquilateralSet hr⟩
  by_cases hnt : S.Nontrivial
  · obtain ⟨x, hx, y, hy, hxy⟩ := hnt
    exact ⟨r, Metric.isEquilateralSet_iff.mpr ⟨(hr x hx y hy hxy) ▸ dist_pos.mpr hxy,
      fun a ha b hb hab ↦ hr a ha b hb hab⟩⟩
  · rw [Set.not_nontrivial_iff] at hnt
    exact ⟨1, Metric.isEquilateralSet_iff.mpr ⟨one_pos, hnt.pairwise _⟩⟩

/-- The equilateral dimension $\mathrm{ed}(X) \in \mathbb{N} \cup \{\infty\}$ of a pseudometric
space `X`, defined as the supremum of cardinalities of equilateral subsets of `X`. -/
noncomputable def equilateralDim (X : Type*) [PseudoMetricSpace X] : ℕ∞ :=
  ⨆ (S : Set X) (_ : IsEquilateral S), S.encard

/-- Equational unfolding of `equilateralDim`. -/
theorem equilateralDim_def (X : Type*) [PseudoMetricSpace X] :
    equilateralDim X = ⨆ (S : Set X) (_ : IsEquilateral S), S.encard :=
  rfl

/-- The natural-number equilateral dimension `natEquilateralDim X = (equilateralDim X).toNat`,
useful when `equilateralDim X < ⊤` (in particular for finite-dimensional normed spaces). -/
noncomputable def natEquilateralDim (X : Type*) [PseudoMetricSpace X] : ℕ :=
  (equilateralDim X).toNat

/-- Equational unfolding of `natEquilateralDim`. -/
theorem natEquilateralDim_def (X : Type*) [PseudoMetricSpace X] :
    natEquilateralDim X = (equilateralDim X).toNat :=
  rfl

/-- Every equilateral subset `S` has cardinality at most `equilateralDim X`. -/
theorem encard_le_equilateralDim {X : Type*} [PseudoMetricSpace X] {S : Set X}
    (hS : IsEquilateral S) : S.encard ≤ equilateralDim X :=
  le_iSup₂ (f := fun T _ ↦ T.encard) S hS

/-- Any finite equilateral `Finset` has cardinality at most `natEquilateralDim X` whenever
`equilateralDim X < ⊤`. -/
theorem card_le_natEquilateralDim_of_lt_top {X : Type*} [PseudoMetricSpace X]
    (hlt : equilateralDim X < ⊤) {F : Finset X} (hF : IsEquilateral (F : Set X)) :
    F.card ≤ natEquilateralDim X := by
  have h1 : (F.card : ℕ∞) ≤ equilateralDim X := by
    simpa only [Set.encard_coe_eq_coe_finsetCard] using encard_le_equilateralDim hF
  rw [← ENat.natCast_toNat hlt.ne] at h1
  exact Nat.cast_le.mp h1

/-- If `X` is nonempty, `1 ≤ equilateralDim X`. -/
theorem one_le_equilateralDim_of_nonempty (X : Type*) [PseudoMetricSpace X] [Nonempty X] :
    1 ≤ equilateralDim X := by
  obtain ⟨x⟩ := ‹Nonempty X›
  simpa using encard_le_equilateralDim (isEquilateral_singleton x)

/-- If `equilateralDim X < ⊤`, there exists a finite equilateral subset of `X` achieving
cardinality `natEquilateralDim X`. -/
theorem exists_isEquilateral_finset_card_eq_natEquilateralDim {X : Type*} [PseudoMetricSpace X]
    (hlt : equilateralDim X < ⊤) :
    ∃ F : Finset X, F.card = natEquilateralDim X ∧ IsEquilateral (F : Set X) := by
  set n : ℕ := natEquilateralDim X
  have heq : equilateralDim X = n := (ENat.natCast_toNat hlt.ne).symm
  rcases eq_or_ne n 0 with hn0 | hn0
  · exact ⟨∅, hn0.symm, by simp⟩
  · have hex : ∃ S : Set X, IsEquilateral S ∧ S.encard = n := by
      by_contra hnot
      push Not at hnot
      have hle : equilateralDim X ≤ ((n - 1 : ℕ) : ℕ∞) := by
        refine iSup₂_le fun S hS ↦ ?_
        have hlt_S : S.encard < (n : ℕ∞) :=
          lt_of_le_of_ne (heq ▸ encard_le_equilateralDim hS) (hnot S hS)
        obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hlt_S.ne_top
        rw [← hk] at hlt_S ⊢
        exact Nat.cast_le.mpr (Nat.le_pred_of_lt (Nat.cast_lt.mp hlt_S))
      rw [heq] at hle
      have hle' : n ≤ n - 1 := Nat.cast_le.mp hle
      omega
    obtain ⟨S, hS, hScard⟩ := hex
    have hfin : S.Finite := Set.finite_of_encard_eq_coe hScard
    refine ⟨hfin.toFinset, ?_, ?_⟩
    · have hc : (hfin.toFinset.card : ℕ∞) = n := by
        rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset, hScard]
      exact Nat.cast_injective hc
    · simpa [Set.Finite.coe_toFinset] using hS

section SoltanTheorem

/-- **Soltan's theorem (finite-set form)**: every finite equilateral subset of an `n`-dimensional
real normed space has cardinality at most `2 ^ n`. -/
theorem card_finset_le_two_pow_finrank_of_isEquilateral {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {F : Finset V} (hF : IsEquilateral (F : Set V)) :
    F.card ≤ 2 ^ Module.finrank ℝ V := by
  classical
  by_cases hcard : F.card ≤ 1
  · exact hcard.trans Nat.one_le_two_pow
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_le hcard)
    obtain ⟨r, hr⟩ := hF
    have hr_pos : 0 < r := (hr a ha b hb hab) ▸ dist_pos.mpr hab
    let F₀ : Finset V := F.image (fun x ↦ x - a)
    have hF₀_card : F₀.card = F.card :=
      Finset.card_image_of_injective F (fun _ _ hxy ↦ sub_left_inj.mp hxy)
    have h0_mem : (0 : V) ∈ F₀ := Finset.mem_image.mpr ⟨a, ha, sub_self a⟩
    have hF₀_eq : ∀ x ∈ F₀, ∀ y ∈ F₀, x ≠ y → dist x y = r := by
      intro x hx y hy hxy
      rw [Finset.mem_image] at hx hy
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      rw [dist_eq_norm, sub_sub_sub_cancel_right, ← dist_eq_norm]
      exact hr x' hx' y' hy' fun h ↦ hxy (by rw [h])
    let W : Submodule ℝ V := Submodule.span ℝ (F₀ : Set V)
    have hW_dim : Module.finrank ℝ W ≤ Module.finrank ℝ V := Submodule.finrank_le W
    let _ : MeasurableSpace W := borel W
    have _ : BorelSpace W := ⟨rfl⟩
    let μ : MeasureTheory.Measure W := MeasureTheory.Measure.addHaar
    let liftW : {v : V // v ∈ F₀} → W := fun v ↦ ⟨v.1, Submodule.subset_span v.2⟩
    have h_liftW_inj : Function.Injective liftW := fun _ _ huv ↦
      Subtype.ext (congrArg (Subtype.val : W → V) huv)
    let S : Finset W := F₀.attach.image liftW
    have hS_card : S.card = F₀.card := by
      rw [Finset.card_image_of_injective _ h_liftW_inj, Finset.card_attach]
    have h0S : (0 : W) ∈ S :=
      Finset.mem_image.mpr ⟨⟨0, h0_mem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
    have hS_eq : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = r := by
      rintro x hx y hy hxy
      obtain ⟨⟨vx, hvx⟩, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨⟨vy, hvy⟩, -, rfl⟩ := Finset.mem_image.mp hy
      exact hF₀_eq vx hvx vy hvy fun h ↦ hxy (Subtype.ext h)
    have hS_val : (W.subtype '' (S : Set W)) = (F₀ : Set V) := by
      ext v
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [Finset.mem_coe, Finset.mem_image] at hw
        obtain ⟨⟨u, hu⟩, -, rfl⟩ := hw
        exact hu
      · intro hv
        exact ⟨⟨v, Submodule.subset_span hv⟩,
          Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩), rfl⟩
    have hW_span : Submodule.span ℝ (S : Set W) = ⊤ := by
      rw [eq_top_iff]
      intro w _
      have hw : (w : V) ∈ Submodule.span ℝ (F₀ : Set V) := w.2
      rw [← hS_val, ← Submodule.map_span] at hw
      obtain ⟨w', hw', hww'⟩ := hw
      exact (Subtype.ext hww') ▸ hw'
    have hS_aff : affineSpan ℝ (S : Set W) = ⊤ := by
      rw [eq_top_iff]
      intro w _
      have hw_span : w ∈ Submodule.span ℝ (S : Set W) := hW_span ▸ trivial
      have hdir : w -ᵥ (0 : W) ∈ (affineSpan ℝ (S : Set W)).direction := by
        rw [direction_affineSpan, vsub_eq_sub, sub_zero, vectorSpan_eq_span_vsub_set_right ℝ h0S]
        refine Submodule.span_le.mpr (fun x hx ↦ ?_) hw_span
        exact Submodule.subset_span ⟨x, hx, by simp⟩
      simpa only [vsub_vadd] using
        AffineSubspace.vadd_mem_of_mem_direction hdir (subset_affineSpan ℝ _ h0S)
    let C : Set W := convexHull ℝ (S : Set W)
    have hC_conv : Convex ℝ C := convex_convexHull ℝ (S : Set W)
    have hC_comp : IsCompact C := S.finite_toSet.isCompact_convexHull ℝ
    have hC_int_ne : (interior C).Nonempty :=
      interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hS_aff
    have hC_diam : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ r := by
      have hSC : ∀ x ∈ C, ∀ y ∈ S, dist x y ≤ r := by
        intro x hx y hy
        have hsub : (S : Set W) ⊆ Metric.closedBall y r := fun z hz ↦ by
          rw [Metric.mem_closedBall]
          rcases eq_or_ne z y with rfl | hne
          · simpa using hr_pos.le
          · exact (hS_eq z hz y hy hne).le
        exact Metric.mem_closedBall.mp (convexHull_min hsub (convex_closedBall y r) hx)
      intro x hx y hy
      have hsub : (S : Set W) ⊆ Metric.closedBall x r := fun z hz ↦ by
        rw [Metric.mem_closedBall, dist_comm]
        exact hSC x hx z hz
      rw [dist_comm]
      exact Metric.mem_closedBall.mp (convexHull_min hsub (convex_closedBall x r) hy)
    let U : W → Set W := fun x ↦ ((1 / 2 : ℝ) • x) +ᵥ ((1 / 2 : ℝ) • interior C)
    have hU_open : ∀ x : W, IsOpen (U x) := fun _ ↦
      (isOpen_interior.smul₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)).vadd _
    have hU_sub : ∀ x ∈ S, U x ⊆ C := by
      rintro x hx _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact hC_conv (subset_convexHull ℝ _ hx) (interior_subset hu)
        (by norm_num) (by norm_num) (by norm_num)
    have hU_disj : (S : Set W).PairwiseDisjoint U := by
      intro x hx y hy hxy
      change Disjoint (U x) (U y)
      rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ ⟨_, ⟨v, hv, rfl⟩, hsum⟩
      have hvu : v - u = x - y := by
        have h1 : (2 : ℝ) • ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • v) =
            (2 : ℝ) • ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • u) := congrArg ((2 : ℝ) • ·) hsum
        simp only [smul_add, smul_smul] at h1
        norm_num at h1
        calc
          v - u = (y + v) - u - y := by abel
          _ = (x + u) - u - y := by rw [h1]
          _ = x - y := by abel
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp isOpen_interior u hu
      let ε : ℝ := δ / (2 * r)
      have hε_pos : 0 < ε := div_pos hδ_pos (mul_pos zero_lt_two hr_pos)
      let u' : W := u - ε • (x - y)
      have hu'_ball : u' ∈ Metric.ball u δ := by
        rw [Metric.mem_ball, dist_eq_norm, show u' - u = -(ε • (x - y)) by dsimp [u']; abel,
          norm_neg, norm_smul, Real.norm_of_nonneg hε_pos.le, ← dist_eq_norm,
          hS_eq x hx y hy hxy]
        have heq : δ / (2 * r) * r = δ / 2 := by field_simp [hr_pos.ne']
        dsimp only [ε]; linarith
      have hdist_le : dist v u' ≤ r := hC_diam v (interior_subset hv) u'
        (interior_subset (hδ_ball hu'_ball))
      have hvu'_eq : v - u' = (1 + ε) • (x - y) := by
        dsimp only [u']; rw [sub_sub_eq_add_sub, add_sub_right_comm, hvu, add_smul, one_smul]
      have hdist_gt : r < dist v u' := by
        rw [dist_eq_norm, hvu'_eq, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm,
          hS_eq x hx y hy hxy]
        nlinarith
      linarith
    have hμ_int_pos : 0 < μ (interior C) := isOpen_interior.measure_pos μ hC_int_ne
    have hμ_int_lt : μ (interior C) < ⊤ :=
      (MeasureTheory.measure_mono interior_subset).trans_lt hC_comp.measure_lt_top
    have hμ_C_le : μ C ≤ μ (interior C) := by
      have hsub_cl : C ⊆ interior C ∪ frontier C := by
        rw [← closure_eq_interior_union_frontier]
        exact subset_closure
      calc
        μ C ≤ μ (interior C ∪ frontier C) := MeasureTheory.measure_mono hsub_cl
        _ ≤ μ (interior C) + μ (frontier C) := MeasureTheory.measure_union_le _ _
        _ = μ (interior C) := by rw [hC_conv.addHaar_frontier μ, add_zero]
    have hμ_Ux : ∀ x : W, μ (U x) = (2 : ℝ≥0∞)⁻¹ ^ Module.finrank ℝ W * μ (interior C) := by
      intro x
      dsimp only [U]
      rw [MeasureTheory.measure_vadd, MeasureTheory.Measure.addHaar_smul_of_nonneg _ (by norm_num)]
      congr 1
      rw [one_div, inv_pow, ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ENNReal.inv_pow]
    have hsum_le : (S.card : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ Module.finrank ℝ W * μ (interior C)) ≤
        μ (interior C) := calc
      (S.card : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ Module.finrank ℝ W * μ (interior C))
        = ∑ x ∈ S, μ (U x) := by simp only [hμ_Ux, Finset.sum_const, nsmul_eq_mul]
      _ = μ (⋃ x ∈ S, U x) :=
          (MeasureTheory.measure_biUnion_finset hU_disj fun x _ ↦ (hU_open x).measurableSet).symm
      _ ≤ μ C := MeasureTheory.measure_mono (Set.iUnion₂_subset hU_sub)
      _ ≤ μ (interior C) := hμ_C_le
    have hmul : (S.card : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ Module.finrank ℝ W ≤ 1 := by
      have h1 : ((S.card : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ Module.finrank ℝ W) * μ (interior C) ≤
          1 * μ (interior C) := by
        simpa only [mul_assoc, one_mul] using hsum_le
      exact (ENNReal.mul_le_mul_iff_left hμ_int_pos.ne' hμ_int_lt.ne).mp h1
    have hpow_ne0 : ((2 : ℝ≥0∞) ^ Module.finrank ℝ W) ≠ 0 := by positivity
    have hpow_top : ((2 : ℝ≥0∞) ^ Module.finrank ℝ W) ≠ ⊤ := by finiteness
    have hcard_ennreal : (S.card : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ Module.finrank ℝ W := calc
      (S.card : ℝ≥0∞) = ((S.card : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ Module.finrank ℝ W) *
          (2 : ℝ≥0∞) ^ Module.finrank ℝ W := by
        rw [mul_assoc, ← ENNReal.inv_pow, ENNReal.inv_mul_cancel hpow_ne0 hpow_top, mul_one]
      _ ≤ 1 * (2 : ℝ≥0∞) ^ Module.finrank ℝ W := by gcongr
      _ = (2 : ℝ≥0∞) ^ Module.finrank ℝ W := one_mul _
    have hS_le_pow : S.card ≤ 2 ^ Module.finrank ℝ W := by exact_mod_cast hcard_ennreal
    calc
      F.card = F₀.card := hF₀_card.symm
      _ = S.card := hS_card.symm
      _ ≤ 2 ^ Module.finrank ℝ W := hS_le_pow
      _ ≤ 2 ^ Module.finrank ℝ V := Nat.pow_le_pow_right (by norm_num) hW_dim

/-- **Soltan's theorem**: the equilateral dimension of an `n`-dimensional real normed space is at
most `2 ^ n`. -/
theorem equilateralDim_le_two_pow_finrank (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : equilateralDim V ≤ (2 ^ Module.finrank ℝ V : ℕ) := by
  rw [equilateralDim_def]
  refine iSup₂_le fun S hS ↦ ?_
  by_cases hfin : S.Finite
  · have hS_finset : IsEquilateral (hfin.toFinset : Set V) := by
      simpa [Set.Finite.coe_toFinset] using hS
    have hle := card_finset_le_two_pow_finrank_of_isEquilateral hS_finset
    have hencard : S.encard = hfin.toFinset.card := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
    rw [hencard]
    exact Nat.cast_le.mpr hle
  · exfalso
    obtain ⟨F, hFS, hFcard⟩ :=
      Set.Infinite.exists_subset_card_eq hfin (2 ^ Module.finrank ℝ V + 1)
    have hF_le := card_finset_le_two_pow_finrank_of_isEquilateral (hS.subset hFS)
    omega

/-- Natural-number form of Soltan's theorem for finite-dimensional real normed spaces. -/
theorem natEquilateralDim_le_two_pow_finrank (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : natEquilateralDim V ≤ 2 ^ Module.finrank ℝ V := by
  rw [natEquilateralDim_def]
  exact_mod_cast ENat.toNat_le_of_le_natCast (equilateralDim_le_two_pow_finrank V)

/-- Every finite-dimensional real normed space has finite equilateral dimension. -/
theorem equilateralDim_lt_top_of_finiteDimensional (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] : equilateralDim V < ⊤ :=
  (equilateralDim_le_two_pow_finrank V).trans_lt (ENat.natCast_lt_top _)

/-- Coercion of `natEquilateralDim V` to `ℕ∞` equals `equilateralDim V` in finite dimensions. -/
@[simp]
theorem coe_natEquilateralDim_eq_equilateralDim (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    (natEquilateralDim V : ℕ∞) = equilateralDim V :=
  ENat.natCast_toNat (equilateralDim_lt_top_of_finiteDimensional V).ne

/-- Every finite-dimensional real normed space has `1 ≤ natEquilateralDim V`. -/
theorem one_le_natEquilateralDim_of_finiteDimensional (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] : 1 ≤ natEquilateralDim V := by
  have h1 : (1 : ℕ∞) ≤ equilateralDim V := one_le_equilateralDim_of_nonempty V
  rw [← coe_natEquilateralDim_eq_equilateralDim V] at h1
  exact Nat.cast_le.mp h1

end SoltanTheorem

section InfiniteEquilateral

/-- Perturbed simplex family in `EuclideanSpace ℝ (Fin (k + 1))` parameterized by edge coordinates
`t : {p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2} → ℝ`. -/
private noncomputable def brassSimplex (k : ℕ) (δ : ℝ)
    (t : {p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2} → ℝ) :
    Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 1)) :=
  fun c ↦ (WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm fun j ↦
    (if j = c then (1 : ℝ) else 0) -
      (if h : j < c then δ * t ⟨(j, c), h⟩ else 0)

private lemma brassSimplex_apply (k : ℕ) (δ : ℝ)
    (t : {p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2} → ℝ) (c j : Fin (k + 1)) :
    brassSimplex k δ t c j =
      (if j = c then (1 : ℝ) else 0) - (if h : j < c then δ * t ⟨(j, c), h⟩ else 0) :=
  rfl

private lemma brassSimplex_continuous (k : ℕ) (δ : ℝ) (c : Fin (k + 1)) :
    Continuous (fun t ↦ brassSimplex k δ t c) := by
  have heq : (fun t ↦ brassSimplex k δ t c) =
      (WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm ∘ fun t j ↦
        (if j = c then (1 : ℝ) else 0) -
          (if h : j < c then δ * t ⟨(j, c), h⟩ else 0) := rfl
  rw [heq]
  refine (EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm.continuous.comp (continuous_pi fun j ↦ ?_)
  by_cases hj : j < c
  · simp only [hj, ↓reduceDIte]
    exact continuous_const.sub (continuous_const.mul (continuous_apply _))
  · simp only [hj, ↓reduceDIte]
    exact continuous_const

private lemma brassSimplex_dist_sq_bounds {k : ℕ} {δ : ℝ} (hδ_pos : 0 < δ)
    (t : {p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2} → ℝ)
    (ht : ∀ e, -1 ≤ t e ∧ t e ≤ 1) {a b : Fin (k + 1)} (hab : a < b) :
    ‖brassSimplex k δ t b - brassSimplex k δ t a‖ ^ 2 ≥
      1 + (1 + δ * t ⟨(a, b), hab⟩) ^ 2 ∧
    ‖brassSimplex k δ t b - brassSimplex k δ t a‖ ^ 2 ≤
      1 + (1 + δ * t ⟨(a, b), hab⟩) ^ 2 + 4 * (k + 1 : ℝ) * δ ^ 2 := by
  have hnorm_sq : ‖brassSimplex k δ t b - brassSimplex k δ t a‖ ^ 2 =
      ∑ j : Fin (k + 1), (brassSimplex k δ t b j - brassSimplex k δ t a j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hjb_val : brassSimplex k δ t b b - brassSimplex k δ t a b = 1 := by
    simp [brassSimplex_apply, hab.ne', hab.not_gt]
  have hja_val : brassSimplex k δ t b a - brassSimplex k δ t a a =
      -(1 + δ * t ⟨(a, b), hab⟩) := by
    simp [brassSimplex_apply, hab.ne, hab]
    ring
  have hother : ∀ j : Fin (k + 1), j ≠ a → j ≠ b →
      (brassSimplex k δ t b j - brassSimplex k δ t a j) ^ 2 ≤ 4 * δ ^ 2 := by
    intro j hja hjb
    have hterm : ∀ c : Fin (k + 1), j ≠ c → |brassSimplex k δ t c j| ≤ δ := by
      intro c hjc
      rw [brassSimplex_apply]
      split_ifs with h1 h2
      · exact absurd h1 hjc
      · exact absurd h1 hjc
      · rw [zero_sub, abs_neg, abs_mul, abs_of_pos hδ_pos]
        exact mul_le_of_le_one_right hδ_pos.le (abs_le.mpr (ht _))
      · simpa using hδ_pos.le
    have habs : |brassSimplex k δ t b j - brassSimplex k δ t a j| ≤ 2 * δ :=
      (abs_sub _ _).trans (by linarith [hterm b hjb, hterm a hja])
    nlinarith [abs_nonneg (brassSimplex k δ t b j - brassSimplex k δ t a j),
      sq_abs (brassSimplex k δ t b j - brassSimplex k δ t a j)]
  let f : Fin (k + 1) → ℝ := fun j ↦ (brassSimplex k δ t b j - brassSimplex k δ t a j) ^ 2
  have hf_sum : ∑ j : Fin (k + 1), f j =
      f b + f a + ∑ j ∈ (Finset.univ.erase b).erase a, f j := by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ b)]
    have ha_mem : a ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hab.ne, Finset.mem_univ a⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase b) f ha_mem, add_assoc]
  have hfb : f b = 1 := by simp [f, hjb_val]
  have hfa : f a = (1 + δ * t ⟨(a, b), hab⟩) ^ 2 := by dsimp [f]; rw [hja_val]; ring
  have hrem_nonneg : 0 ≤ ∑ j ∈ (Finset.univ.erase b).erase a, f j :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hrem_le : ∑ j ∈ (Finset.univ.erase b).erase a, f j ≤ 4 * (k + 1 : ℝ) * δ ^ 2 := by
    calc
      ∑ j ∈ (Finset.univ.erase b).erase a, f j
        ≤ ∑ _j ∈ (Finset.univ.erase b).erase a, (4 * δ ^ 2) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_erase, Finset.mem_erase] at hj
          exact hother j hj.1 hj.2.1
      _ = (((Finset.univ.erase b).erase a).card : ℝ) * (4 * δ ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k + 1 : ℝ) * (4 * δ ^ 2) := by
          gcongr
          exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin (k + 1))
      _ = 4 * (k + 1 : ℝ) * δ ^ 2 := by ring
  rw [hnorm_sq]
  change _ ≤ ∑ j, f j ∧ ∑ j, f j ≤ _
  rw [hf_sum, hfb, hfa]
  constructor <;> linarith

/-- **Brass's theorem (indexed family form)**: every infinite-dimensional real normed space
contains a `1`-equilateral family of `m` points for every `m : ℕ`. -/
theorem exists_equilateralFamily_of_not_finiteDimensional {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (hX : ¬FiniteDimensional ℝ X) (m : ℕ) :
    ∃ a : Fin m → X, Metric.IsEquilateralFamily 1 a := by
  rcases m with _ | k
  · exact ⟨Fin.elim0, Metric.isEquilateralFamily_iff.mpr ⟨one_pos, fun i ↦ i.elim0⟩⟩
  · rcases k with _ | k
    · exact ⟨fun _ ↦ 0, Metric.isEquilateralFamily_iff.mpr
        ⟨one_pos, fun i j hij ↦ absurd (Fin.ext (by omega)) hij⟩⟩
    · let EIdx := {p : Fin (k + 2) × Fin (k + 2) // p.1 < p.2}
      let D : ℕ := Fintype.card EIdx
      let e : EIdx ≃ Fin D := Fintype.equivFin EIdx
      let δ : ℝ := 1 / (8 * (k + 3 : ℝ))
      have hδ_pos : 0 < δ := by positivity
      have hδ_le_one : δ ≤ 1 / 24 := by
        dsimp only [δ]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      let ε : ℝ := δ / 8
      have hε_pos : 0 < ε := by positivity
      obtain ⟨T, hT⟩ :=
        TauCeti.exists_almost_euclidean_embedding_of_not_finiteDimensional hX (k + 2) hε_pos
      let F : (Fin D → ℝ) → (Fin D → ℝ) := fun y i ↦
        let p := e.symm i
        ‖T (brassSimplex (k + 1) δ (y ∘ e) p.1.2 - brassSimplex (k + 1) δ (y ∘ e) p.1.1)‖ ^ 2 - 2
      have hF_cont : Continuous F := by
        refine continuous_pi fun i ↦ ?_
        have hsub : Continuous (fun y : Fin D → ℝ ↦
            brassSimplex (k + 1) δ (y ∘ e) (e.symm i).1.2 -
            brassSimplex (k + 1) δ (y ∘ e) (e.symm i).1.1) :=
          ((brassSimplex_continuous (k + 1) δ _).comp
            (continuous_pi fun j ↦ continuous_apply (e j))).sub
            ((brassSimplex_continuous (k + 1) δ _).comp
              (continuous_pi fun j ↦ continuous_apply (e j)))
        exact ((continuous_norm.comp (T.continuous.comp hsub)).pow 2).sub continuous_const
      have hlo : ∀ y ∈ unitCube D, ∀ i : Fin D, y i = -1 → F y i ≤ 0 := by
        intro y hy i hyi
        let v := brassSimplex (k + 1) δ (y ∘ e) (e.symm i).1.2 -
          brassSimplex (k + 1) δ (y ∘ e) (e.symm i).1.1
        have hupper := (brassSimplex_dist_sq_bounds hδ_pos (y ∘ e) (fun p ↦ hy (e p))
          (e.symm i).2).2
        have hte : (y ∘ e) (e.symm i) = -1 := by simp [hyi]
        rw [hte] at hupper
        have hnorm_le : ‖v‖ ^ 2 ≤ 2 - (3 / 2 : ℝ) * δ := by
          have h1 : (4 * (k + 2 : ℝ) + 1) * δ ≤ 1 / 2 := by
            dsimp only [δ]
            have hpos : 0 < 8 * (k + 3 : ℝ) := by positivity
            rw [mul_one_div, div_le_div_iff₀ hpos zero_lt_two]
            linarith
          have h2 : (4 * (k + 2 : ℝ) + 1) * δ ^ 2 ≤ (1 / 2 : ℝ) * δ := by nlinarith
          have hcast : (↑(k + 1) + 1 : ℝ) = (k + 2 : ℝ) := by push_cast; ring
          rw [hcast] at hupper
          change ‖v‖ ^ 2 ≤ _ at hupper
          linarith
        have hT_sq : ‖T v‖ ^ 2 ≤ (1 + ε) ^ 2 * (2 - (3 / 2 : ℝ) * δ) := by
          have hTv := (hT v).2
          have h1 : 0 ≤ ‖T v‖ := norm_nonneg _
          have h2 : 0 ≤ (1 + ε) * ‖v‖ := by positivity
          calc
            ‖T v‖ ^ 2 ≤ ((1 + ε) * ‖v‖) ^ 2 := by nlinarith
            _ = (1 + ε) ^ 2 * ‖v‖ ^ 2 := by ring
            _ ≤ (1 + ε) ^ 2 * (2 - (3 / 2 : ℝ) * δ) :=
              mul_le_mul_of_nonneg_left hnorm_le (sq_nonneg _)
        have hpoly : (1 + ε) ^ 2 * (2 - (3 / 2 : ℝ) * δ) ≤ 2 := by
          have hε_eq : (1 + ε) ^ 2 = 1 + δ / 4 + δ ^ 2 / 64 := by dsimp [ε]; ring
          rw [hε_eq]
          nlinarith [sq_nonneg δ]
        dsimp only [F]
        change ‖T v‖ ^ 2 - 2 ≤ 0
        linarith
      have hhi : ∀ y ∈ unitCube D, ∀ i : Fin D, y i = 1 → 0 ≤ F y i := by
        intro y hy i hyi
        let v := brassSimplex (k + 1) δ (y ∘ e) (e.symm i).1.2 -
          brassSimplex (k + 1) δ (y ∘ e) (e.symm i).1.1
        have hlower := (brassSimplex_dist_sq_bounds hδ_pos (y ∘ e) (fun p ↦ hy (e p))
          (e.symm i).2).1
        have hte : (y ∘ e) (e.symm i) = 1 := by simp [hyi]
        rw [hte] at hlower
        have hnorm_ge : 2 + 2 * δ ≤ ‖v‖ ^ 2 := by
          change _ ≤ ‖v‖ ^ 2 at hlower
          nlinarith [sq_nonneg δ]
        have h1mε_nonneg : 0 ≤ 1 - ε := by dsimp [ε]; linarith
        have hT_sq : (1 - ε) ^ 2 * (2 + 2 * δ) ≤ ‖T v‖ ^ 2 := by
          have hTv := (hT v).1
          have h2 : 0 ≤ (1 - ε) * ‖v‖ := by positivity
          calc
            (1 - ε) ^ 2 * (2 + 2 * δ) ≤ (1 - ε) ^ 2 * ‖v‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hnorm_ge (sq_nonneg _)
            _ = ((1 - ε) * ‖v‖) ^ 2 := by ring
            _ ≤ ‖T v‖ ^ 2 := by nlinarith
        have hpoly : 2 ≤ (1 - ε) ^ 2 * (2 + 2 * δ) := by
          have hε_eq : (1 - ε) ^ 2 = 1 - δ / 4 + δ ^ 2 / 64 := by dsimp [ε]; ring
          rw [hε_eq]
          nlinarith [sq_nonneg δ]
        dsimp only [F]
        change 0 ≤ ‖T v‖ ^ 2 - 2
        linarith
      obtain ⟨yStar, -, hFyStar⟩ :=
        exists_zero_poincare_miranda_unitCube hF_cont.continuousOn hlo hhi
      let a₀ : Fin (k + 2) → X := fun c ↦ T (brassSimplex (k + 1) δ (yStar ∘ e) c)
      have ha₀_dist : ∀ {c₁ c₂ : Fin (k + 2)}, c₁ < c₂ → dist (a₀ c₁) (a₀ c₂) = Real.sqrt 2 := by
        intro c₁ c₂ hc
        have hi := congrFun hFyStar (e ⟨(c₁, c₂), hc⟩)
        dsimp only [F] at hi
        simp only [Equiv.symm_apply_apply, Pi.zero_apply] at hi
        have hsq : ‖a₀ c₂ - a₀ c₁‖ ^ 2 = 2 := by
          change ‖T (brassSimplex (k + 1) δ (yStar ∘ e) c₂) -
            T (brassSimplex (k + 1) δ (yStar ∘ e) c₁)‖ ^ 2 = 2
          rw [← map_sub]
          linarith
        rw [dist_comm, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (a₀ c₂ - a₀ c₁)), hsq]
      have ha₀ : Metric.IsEquilateralFamily (Real.sqrt 2) a₀ := by
        refine Metric.isEquilateralFamily_iff.mpr
          ⟨Real.sqrt_pos.mpr zero_lt_two, fun c₁ c₂ hne ↦ ?_⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ha₀_dist hlt
        · rw [dist_comm]; exact ha₀_dist hgt
      let c : ℝ := (Real.sqrt 2)⁻¹
      have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)
      have hfam := ha₀.of_homothety hc_pos (f := fun x : X ↦ c • x) fun x y ↦ by
        rw [dist_smul₀, Real.norm_of_nonneg hc_pos.le]
      exact ⟨_, by simpa only [c, inv_mul_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne'] using hfam⟩

/-- **Brass's theorem (finite-set form)**: every infinite-dimensional real normed space contains an
equilateral `Finset` of cardinality `m` for every `m : ℕ`. -/
theorem exists_equilateral_finset_of_not_finiteDimensional {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (hX : ¬FiniteDimensional ℝ X) (m : ℕ) :
    ∃ S : Finset X, S.card = m ∧ IsEquilateral (S : Set X) := by
  classical
  obtain ⟨a, ha⟩ := exists_equilateralFamily_of_not_finiteDimensional hX m
  refine ⟨Finset.univ.image a, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ ha.injective, Finset.card_fin]
  · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact isEquilateral_of_isEquilateralSet ha.isEquilateralSet_range

/-- Every infinite-dimensional real normed space has infinite equilateral dimension `⊤`. -/
theorem equilateralDim_eq_top_of_not_finiteDimensional {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (hX : ¬FiniteDimensional ℝ X) :
    equilateralDim X = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt fun k hk ↦ ?_
  lift k to ℕ using hk.ne
  obtain ⟨S, hScard, hS⟩ := exists_equilateral_finset_of_not_finiteDimensional hX (k + 1)
  have hle : ((S.card : ℕ) : ℕ∞) ≤ equilateralDim X := by
    simpa only [Set.encard_coe_eq_coe_finsetCard] using encard_le_equilateralDim hS
  rw [hScard] at hle
  exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self k)) hle

end InfiniteEquilateral

end EquilateralDimension

/-! ### Separation Radii, Compact Self-Isometries, and Mankiewicz's Theorem -/

section SeparatedAndClassical

/-- The separation radius $R_m(V)$ of a normed space $V$ for $m \in \mathbb{N}$, defined as the
infimum of positive radii $r > 0$ such that the closed ball $\overline{B}_r(0)$ contains a
$1$-separated `Finset` of cardinality $m$. -/
noncomputable def sepRadius (V : Type*) [SeminormedAddCommGroup V] (m : ℕ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ∃ P : Finset V, P.card = m ∧
    (P : Set V) ⊆ Metric.closedBall (0 : V) r ∧ Metric.IsSeparatedBy 1 (P : Set V)}

/-- Equational unfolding of `sepRadius`. -/
theorem sepRadius_def (V : Type*) [SeminormedAddCommGroup V] (m : ℕ) :
    sepRadius V m = sInf {r : ℝ | 0 < r ∧ ∃ P : Finset V, P.card = m ∧
      (P : Set V) ⊆ Metric.closedBall (0 : V) r ∧ Metric.IsSeparatedBy 1 (P : Set V)} :=
  rfl

/-- `sepRadius V m` is always nonnegative. -/
theorem sepRadius_nonneg (V : Type*) [SeminormedAddCommGroup V] (m : ℕ) : 0 ≤ sepRadius V m :=
  Real.sInf_nonneg fun _ hr ↦ hr.1.le

/-- The defining set of `sepRadius V m` is bounded below by `0`. -/
theorem bddBelow_sepRadiusSet (V : Type*) [SeminormedAddCommGroup V] (m : ℕ) :
    BddBelow {r : ℝ | 0 < r ∧ ∃ P : Finset V, P.card = m ∧
      (P : Set V) ⊆ Metric.closedBall (0 : V) r ∧ Metric.IsSeparatedBy 1 (P : Set V)} :=
  ⟨0, fun _ hr ↦ hr.1.le⟩

/-- For `m = 1`, `sepRadius V 1 = 0`. -/
@[simp]
theorem sepRadius_one (V : Type*) [SeminormedAddCommGroup V] : sepRadius V 1 = 0 := by
  refine le_antisymm ?_ (sepRadius_nonneg V 1)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hmem : ε ∈ {r : ℝ | 0 < r ∧ ∃ P : Finset V, P.card = 1 ∧
      (P : Set V) ⊆ Metric.closedBall (0 : V) r ∧ Metric.IsSeparatedBy 1 (P : Set V)} := by
    refine ⟨hε, {0}, Finset.card_singleton 0, ?_, ?_⟩
    · simp [Metric.mem_closedBall, hε.le]
    · rw [Finset.coe_singleton]
      exact Metric.IsSeparatedBy.singleton
  exact (csInf_le (bddBelow_sepRadiusSet V 1) hmem).trans (by linarith)

/-- In any nontrivial real normed space, the defining set of `sepRadius V m` is nonempty for
every `m : ℕ`. -/
theorem nonempty_sepRadiusSet (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
    (m : ℕ) :
    {r : ℝ | 0 < r ∧ ∃ P : Finset V, P.card = m ∧
      (P : Set V) ⊆ Metric.closedBall (0 : V) r ∧ Metric.IsSeparatedBy 1 (P : Set V)}.Nonempty := by
  classical
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  let v : V := ‖u‖⁻¹ • u
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  let f : ℕ → V := fun k ↦ (k : ℝ) • v
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have hnorm : ‖(i : ℝ) • v - (j : ℝ) • v‖ = 0 := by
      change ‖f i - f j‖ = 0
      rw [hij, sub_self, norm_zero]
    rw [← sub_smul, norm_smul, hv_norm, mul_one, norm_eq_zero, sub_eq_zero] at hnorm
    exact Nat.cast_injective hnorm
  let P : Finset V := (Finset.range m).image f
  refine ⟨(m : ℝ) + 1, by positivity, P, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k),
      hv_norm, mul_one]
    have hk_lt : (k : ℝ) < m := Nat.cast_lt.mpr (Finset.mem_range.mp hk)
    linarith
  · intro x hx y hy hne
    rw [Finset.mem_coe, Finset.mem_image] at hx hy
    obtain ⟨i, _, rfl⟩ := hx
    obtain ⟨j, _, rfl⟩ := hy
    have hij_nat : i ≠ j := fun h ↦ hne (by rw [h])
    have hij : (i : ℤ) ≠ (j : ℤ) := fun h ↦ hij_nat (Int.ofNat.inj h)
    rw [dist_eq_norm, ← sub_smul, norm_smul, hv_norm, mul_one, Real.norm_eq_abs]
    have h1 : (1 : ℤ) ≤ |(i : ℤ) - j| := Int.one_le_abs (sub_ne_zero.mpr hij)
    exact_mod_cast h1

/-- Monotonicity of `sepRadius V` in `m` on nontrivial real normed spaces. -/
theorem sepRadius_mono {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) : sepRadius V m₁ ≤ sepRadius V m₂ := by
  refine le_csInf (nonempty_sepRadiusSet V m₂) ?_
  rintro r ⟨hr, P, hPcard, hPball, hPsep⟩
  obtain ⟨Q, hQP, hQcard⟩ := Finset.exists_subset_card_eq (hPcard ▸ hm)
  exact csInf_le (bddBelow_sepRadiusSet V m₁) ⟨hr, Q, hQcard,
    Set.Subset.trans (Finset.coe_subset.mpr hQP) hPball, hPsep.subset (Finset.coe_subset.mpr hQP)⟩

/-- Lower bound for `sepRadius V m` when no `1`-separated `Finset` of cardinality `m` fits inside
`Metric.closedBall 0 r`. -/
theorem le_sepRadius_of_forall {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
    {m : ℕ} {r : ℝ}
    (h : ∀ P : Finset V, P.card = m → (P : Set V) ⊆ Metric.closedBall (0 : V) r →
      ¬ Metric.IsSeparatedBy 1 (P : Set V)) :
    r ≤ sepRadius V m := by
  refine le_csInf (nonempty_sepRadiusSet V m) ?_
  rintro s ⟨_, P, hPcard, hPball, hPsep⟩
  by_contra hsr
  push Not at hsr
  exact h P hPcard (hPball.trans (Metric.closedBall_subset_closedBall hsr.le)) hPsep

/-- For any `r > sepRadius V m`, in a nontrivial real normed space there exists a `1`-separated
`Finset` of cardinality `m` inside `Metric.closedBall 0 r`. -/
theorem exists_isSeparatedBy_subset_closedBall_of_lt {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [Nontrivial V] (m : ℕ) {r : ℝ} (hr : sepRadius V m < r) :
    ∃ P : Finset V, P.card = m ∧ (P : Set V) ⊆ Metric.closedBall (0 : V) r ∧
      Metric.IsSeparatedBy 1 (P : Set V) := by
  obtain ⟨s, ⟨_, P, hPcard, hPball, hPsep⟩, hsr⟩ :=
    exists_lt_of_csInf_lt (nonempty_sepRadiusSet V m) hr
  exact ⟨P, hPcard, hPball.trans (Metric.closedBall_subset_closedBall hsr.le), hPsep⟩

/-- Every isometric self-map of a compact metric space is surjective. -/
theorem surjective_of_isometry_compact {K : Type*} [MetricSpace K] [CompactSpace K]
    {f : K → K} (hf : Isometry f) : Function.Surjective f :=
  hf.surjective_of_compactSpace

/-- Every isometric self-map of a compact metric space yields an isometric equivalence `K ≃ᵢ K`. -/
noncomputable def isometryEquivOfIsometryCompact {K : Type*} [MetricSpace K] [CompactSpace K]
    {f : K → K} (hf : Isometry f) : K ≃ᵢ K :=
  { toEquiv := Equiv.ofBijective f ⟨hf.injective, surjective_of_isometry_compact hf⟩
    isometry_toFun := hf }

/-- **Mankiewicz's theorem**: two real normed spaces are isometric if and only if their closed unit
balls are isometric. -/
theorem nonempty_isometryEquiv_iff_closedUnitBall {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Nonempty (E ≃ᵢ F) ↔
      Nonempty (Metric.closedBall (0 : E) 1 ≃ᵢ Metric.closedBall (0 : F) 1) := by
  constructor
  · rintro ⟨f⟩
    let f₀ : E ≃ᵢ F := f.trans (IsometryEquiv.addRight (-f 0))
    have hf₀_zero : f₀ 0 = 0 := by simp [f₀]
    have hmem : ∀ x ∈ Metric.closedBall (0 : E) 1, f₀ x ∈ Metric.closedBall (0 : F) 1 := by
      intro x hx
      rw [Metric.mem_closedBall] at hx ⊢
      rwa [← hf₀_zero, f₀.dist_eq x 0]
    have hmem_symm :
        ∀ y ∈ Metric.closedBall (0 : F) 1, f₀.symm y ∈ Metric.closedBall (0 : E) 1 := by
      intro y hy
      rw [Metric.mem_closedBall] at hy ⊢
      have h0 : f₀.symm 0 = 0 := f₀.symm_apply_eq.mpr hf₀_zero.symm
      rwa [← h0, f₀.symm.dist_eq y 0]
    refine ⟨{
      toFun := fun x ↦ ⟨f₀ x.1, hmem x.1 x.2⟩
      invFun := fun y ↦ ⟨f₀.symm y.1, hmem_symm y.1 y.2⟩
      left_inv := fun x ↦ Subtype.ext (f₀.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (f₀.apply_symm_apply y.1)
      isometry_toFun := fun x₁ x₂ ↦ f₀.isometry x₁.1 x₂.1 }⟩
  · rintro ⟨G⟩
    exact ⟨G.extendOfClosedUnitBall.toIsometryEquiv⟩

end SeparatedAndClassical

end Papers.arxiv_2407_01388
