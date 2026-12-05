module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan M. Fraser, "On variants of the
   Furstenberg set problem", arXiv:2409.03678v1, https://arxiv.org/abs/2409.03678v1, DOI:
   https://doi.org/10.1090/proc/17521. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AffineGrassmannian.Basic
public import PaperLib.MeasureTheory.Geometric.PackingBox

import PaperLib.Geometry.Euclidean.AffineGrassmannian.Chart
import PaperLib.MeasureTheory.Geometric.CantorRealization
import Papers.arxiv_2409_03678.Defs
import Papers.arxiv_2409_03678.PackingBounds
import Papers.arxiv_2409_03678.PackingLowerDim

/-!
# Sharpness for Packing-Dimension Furstenberg Sets (`arXiv:2409.03678v1`, Section 5)

Formalizes Theorem 1.4 of Jonathan M. Fraser, *On variants of the
Furstenberg set problem* (`arXiv:2409.03678v1`), constructing for every $d \ge 2$, $s \in [0, 1]$,
and $t \in [0, 2(d - 1)]$ a compact set $X \subseteq \mathbb{R}^d$ with
$\dim_{\mathrm{P}}(X) = \max\{s, t / 2\}$ and a nonempty collection of lines
$\mathcal{L} \subseteq \mathcal{A}(d, 1)$ with $\dim_{\mathrm{P}}(\mathcal{L}) = t$ such that
every $L \in \mathcal{L}$ intersects $X$ in a nonempty set of packing dimension at least $s$.

## Main declarations

- `exists_compact_set_packingDim_eq_max`: Theorem 1.4, sharpness construction for packing dimension.

## Source correspondence

- `main.tex`: Theorem 1.4 and
  Section 5.

## Formalization notes

None.
-/

public section

open Bornology Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_03678

open EuclideanGeometry

noncomputable section

private lemma packingSharpness_positive {d : ℕ} (hd : 2 ≤ d) {s_eff t : ℝ}
    (hs0 : 0 < s_eff) (hs1 : s_eff ≤ 1)
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ)) :
    let X := limitSet d hd t (stageTargetExp s_eff)
    let Lset := limitLines d hd t (stageTargetExp s_eff)
    IsCompact X ∧
      Lset.Nonempty ∧
      Metric.packingDim X = ENNReal.ofReal (max s_eff (t / 2)) ∧
      Metric.packingDim Lset = ENNReal.ofReal t ∧
      ∀ L ∈ Lset, ((L : Set (EuclideanSpace ℝ (Fin d))) ∩ X).Nonempty ∧
        ENNReal.ofReal s_eff ≤ Metric.packingDim ((L : Set (EuclideanSpace ℝ (Fin d))) ∩ X) := by
  let s_seq := stageTargetExp s_eff
  have hs_pos : ∀ k, 0 < s_seq k := stageTargetExp_pos hs0
  have hs_le : ∀ k, s_seq k ≤ 1 := fun k ↦ (stageTargetExp_lt_one s_eff k).le
  let X := limitSet d hd t s_seq
  let Lset := limitLines d hd t s_seq
  have hX_comp : IsCompact X := (limitSet_nonempty_and_isCompact hd ht0 ht_le hs_pos hs_le).2
  have hL_ne : Lset.Nonempty := (limitLines_nonempty_and_isCompact hd ht0 ht_le hs_pos hs_le).1
  have hL_dim : Metric.packingDim Lset = ENNReal.ofReal t :=
    le_antisymm
      ((Metric.packingDim_le_upperBoxDim Lset).trans
        (upperBoxDim_limitLines_le hd ht0 ht_le hs_pos hs_le))
      (packingDim_limitLines_ge hd ht0 ht_le hs_pos hs_le)
  have hinter : ∀ L ∈ Lset, ((L : Set (EuclideanSpace ℝ (Fin d))) ∩ X).Nonempty ∧
      ENNReal.ofReal s_eff ≤ Metric.packingDim ((L : Set (EuclideanSpace ℝ (Fin d))) ∩ X) := by
    intro L hL
    have hsub : branchPointSet d hd t s_seq L ⊆ (L : Set (EuclideanSpace ℝ (Fin d))) ∩ X :=
      branchPointSet_subset_inter hd ht0 ht_le hs_pos hs_le hL
    refine ⟨(branchPointSet_nonempty hd ht0 ht_le hs_pos hs_le hL).mono hsub, ?_⟩
    exact (packingDim_branchPointSet_ge hd hs0 hs1 ht0 ht_le hL).trans
      (Metric.packingDim_mono hsub)
  have hX_dim : Metric.packingDim X = ENNReal.ofReal (max s_eff (t / 2)) :=
    le_antisymm
      ((Metric.packingDim_le_upperBoxDim X).trans (upperBoxDim_limitSet_le hd hs0 hs1 ht0 ht_le))
      (packingDim_ge_max_of_line_cover hs0 hL_ne hL_dim fun L hL ↦ (hinter L hL).2)
  exact ⟨hX_comp, hL_ne, hX_dim, hL_dim, hinter⟩

/-- Sharpness construction for packing-dimension Furstenberg sets:
for every `d ≥ 2`, `s ∈ [0, 1]`, and `t ∈ [0, 2(d - 1)]`, there exist a compact set `X ⊆ ℝ^d`
and a nonempty line family `Lset ⊆ AffineGrassmannian d 1` such that
`packingDim X = max s (t / 2)`, `packingDim Lset = t`, and every line `L ∈ Lset` intersects `X`
in a nonempty set of packing dimension at least `s`. -/
theorem exists_compact_set_packingDim_eq_max {d : ℕ} (hd : 2 ≤ d) {s t : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht_le : t ≤ 2 * (d - 1 : ℝ)) :
    ∃ (X : Set (EuclideanSpace ℝ (Fin d))) (Lset : Set (AffineGrassmannian d 1)),
      IsCompact X ∧
      Lset.Nonempty ∧
      Metric.packingDim X = ENNReal.ofReal (max s (t / 2)) ∧
      Metric.packingDim Lset = ENNReal.ofReal t ∧
      ∀ L ∈ Lset, ((L : Set (EuclideanSpace ℝ (Fin d))) ∩ X).Nonempty ∧
        ENNReal.ofReal s ≤ Metric.packingDim ((L : Set (EuclideanSpace ℝ (Fin d))) ∩ X) := by
  have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have ht_le' : t ≤ 2 * ((d - 1 : ℕ) : ℝ) := by linarith
  let L₀ : AffineGrassmannian d 1 := graphAffineLine d (by omega) 0 0
  have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ L₀ := by
    simp [graphAffineLine_def, L₀]
  have hdir_mem : coordHeadVec d (by omega) ∈ L₀.direction := by
    have hgu : graphUnitVec d (by omega) 0 = coordHeadVec d (by omega) := by
      simp [graphUnitVec_def]
    rw [show L₀.direction = graphDirSubmodule d (by omega) 0 from
        direction_graphAffineLine d (by omega) 0 0,
      graphDirSubmodule_def, hgu]
    exact Submodule.subset_span (Set.mem_singleton _)
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · refine ⟨{0}, {L₀}, isCompact_singleton, Set.singleton_nonempty L₀, ?_, ?_, ?_⟩
      · simp [(Set.countable_singleton _).packingDim_eq_zero]
      · simp [(Set.countable_singleton _).packingDim_eq_zero]
      · rintro L rfl
        exact ⟨⟨0, h0_mem, rfl⟩, by simp⟩
    · obtain ⟨E, hE_comp, hE_ne, _, hE_dimH, hE_scale⟩ :=
        Metric.exists_compact_subset_Icc_dimH_and_hasBoxScaling hs_pos hs1
      let φ : ℝ → EuclideanSpace ℝ (Fin d) := lineParam 0 (coordHeadVec d (by omega))
      have hφ_iso : Isometry φ := isometry_lineParam (norm_coordHeadVec d (by omega))
      let X : Set (EuclideanSpace ℝ (Fin d)) := φ '' E
      have hX_sub : X ⊆ (L₀ : Set (EuclideanSpace ℝ (Fin d))) := by
        rintro _ ⟨r, _, rfl⟩
        exact lineParam_mem h0_mem hdir_mem r
      have hX_ub : Metric.upperBoxDim X ≤ ENNReal.ofReal s := by
        dsimp [X]
        rw [hφ_iso.biLipschitzOnWith.upperBoxDim_image]
        refine (Metric.upperBoxDim_le_of_hasBoxScaling hE_scale).trans_eq ?_
        exact (@ENNReal.ofReal_coe_nnreal ⟨s, hs_pos.le⟩).symm
      have hX_dimH : ENNReal.ofReal s ≤ _root_.dimH X := by
        dsimp [X]
        rw [hφ_iso.dimH_image, hE_dimH]
      have hmax : max s ((0 : ℝ) / 2) = s := max_eq_left (by linarith)
      have hX_dim : Metric.packingDim X = ENNReal.ofReal s :=
        le_antisymm ((Metric.packingDim_le_upperBoxDim X).trans hX_ub)
          (hX_dimH.trans (Metric.dimH_le_packingDim X))
      refine ⟨X, {L₀}, hE_comp.image hφ_iso.continuous, Set.singleton_nonempty L₀,
        by rw [hmax, hX_dim], by simp [(Set.countable_singleton _).packingDim_eq_zero], ?_⟩
      rintro L rfl
      rw [Set.inter_eq_right.mpr hX_sub, hX_dim]
      exact ⟨hE_ne.image φ, le_rfl⟩
  · rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · let s_eff : ℝ := min (t / 2) 1
      have hs_eff_pos : 0 < s_eff := lt_min (by linarith) zero_lt_one
      have hs_eff_le1 : s_eff ≤ 1 := min_le_right (t / 2) 1
      obtain ⟨hX_comp, hL_ne, hX_dim, hL_dim, hinter⟩ :=
        packingSharpness_positive hd hs_eff_pos hs_eff_le1 ht_pos ht_le'
      have hmax₁ : max s_eff (t / 2) = t / 2 := max_eq_right (min_le_left (t / 2) 1)
      have hmax₂ : max (0 : ℝ) (t / 2) = t / 2 := max_eq_right (by linarith)
      refine ⟨_, _, hX_comp, hL_ne, hX_dim.trans (by rw [hmax₁, hmax₂]), hL_dim, fun L hL ↦ ?_⟩
      exact ⟨(hinter L hL).1, by simp⟩
    · exact ⟨_, _, packingSharpness_positive hd hs_pos hs1 ht_pos ht_le'⟩

end

end Papers.arxiv_2409_03678
