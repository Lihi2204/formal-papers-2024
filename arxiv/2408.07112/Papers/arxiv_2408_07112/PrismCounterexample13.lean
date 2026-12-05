module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kristian Haugland, "A generalization of
   the hexastix arrangement to higher dimensions", arXiv:2408.07112 (v1),
   https://arxiv.org/abs/2408.07112. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.PermutohedralLattice.Basic
public import PaperLib.Geometry.Euclidean.PermutohedralLattice.Voronoi
public import PaperLib.NumberTheory.GeometryOfNumbers.VoronoiCovering
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2408_07112.DiscreteLogMatrix
public import Papers.arxiv_2408_07112.LineArrangement
public import Papers.arxiv_2408_07112.PrimePowerFamily
public import Papers.arxiv_2408_07112.PrismDefs

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Compactness of Unclipped Cross-Sections and the `n = 13` Counterexample

Formalization of the compactness bound $\Vert x \Vert^2 \le n / 12$ ($n \ge 3$) for
`unclippedPrismCrossSection` together with the explicit `n = 13` refutation of the Section 4
claim that keeping only skew-line competitors yields pairwise non-overlapping generalized prisms
(Jan Kristian Haugland, *"A generalization of the hexastix arrangement to higher dimensions"*,
`arXiv:2408.07112v1`, verified under standard Lean axioms).

## Main declarations

* `Papers.arxiv_2408_07112.isCompact_unclippedPrismCrossSection`
* `Papers.arxiv_2408_07112.finEquivZMod13`,
  `Papers.arxiv_2408_07112.zmodThirteenPrimitiveRoot`,
  `Papers.arxiv_2408_07112.zmodThirteenPrimitiveRoot_zpowers`,
  `Papers.arxiv_2408_07112.thirteenAnchor`,
  `Papers.arxiv_2408_07112.thirteenAnchor_standing_hypotheses`
* `Papers.arxiv_2408_07112.thirteen_skewCompetitor_norm_sq_ge`,
  `Papers.arxiv_2408_07112.ball_subset_unclippedPrismCrossSection_13`
* `Papers.arxiv_2408_07112.unclippedPrismCrossSection_13_not_subset_voronoiCell`,
  `Papers.arxiv_2408_07112.unclippedPrismCrossSection_13_overlap_volume_pos`,
  `Papers.arxiv_2408_07112.volume_prismCrossSection_13_lt_unclipped`,
  `Papers.arxiv_2408_07112.unclippedGeneralizedPrism`,
  `Papers.arxiv_2408_07112.unclippedGeneralizedPrism_13_overlap_volume_pos`

## Source correspondence

* `main.tex` (`arXiv:2408.07112v1`):
  - Section 2 ("Preliminaries"), $n \ge 13$ remark (line 63): minimal parallel-line distance
    $\sqrt{1 - 1 / n}$ is strictly less than maximal skew-line distance
    $\sqrt{n(n - 2) / (12(n - 1))}$ when $n \ge 13$.
  - Section 3 ("A family of optimal solutions") and Section 4 ("Generalized prisms", lines 97--108):
    construction for $F = \mathbb{Z} / 13\mathbb{Z}$ (`thirteenAnchor`), compactness of
    `unclippedPrismCrossSection`, and the `n = 13` refutation of skew-only Voronoi cells.
-/

public section

namespace Papers.arxiv_2408_07112

open Finset MeasureTheory Module Submodule
open scoped EuclideanSpace Pointwise RealInnerProductSpace

/-! ### 1. General compactness of `unclippedPrismCrossSection` for `n ≥ 3` -/

section UnclippedCompactness

/-- For `n ≥ 3` and anchor vectors satisfying `hdiag` and `hlast_col`, the skew-only Voronoi
cross-section `unclippedPrismCrossSection n _ u` is bounded by `‖x‖ ≤ √(n / 12)` and hence
compact in `Euclidean.zeroSumHyperplane (n - 1)`. -/
theorem isCompact_unclippedPrismCrossSection (n : ℕ) (hn : 3 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n)
    (hdiag : ∀ i : Fin (n + 1), (u i : EuclideanSpace ℝ (Fin (n + 1))) i = 0)
    (hlast_col : ∀ i : Fin (n + 1), (u i : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) = 0) :
    IsCompact (unclippedPrismCrossSection n (by omega) u) := by
  have hn2 : 2 ≤ n := by omega
  have h1 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega : 1 ≤ n)
  have h2 : n - 2 + 1 = n - 1 := by omega
  have _instN1 : NeZero (n - 1) := ⟨by omega⟩
  have hsub : unclippedPrismCrossSection n hn2 u ⊆
      Metric.closedBall (0 : Euclidean.zeroSumHyperplane (n - 1))
        (Real.sqrt ((n : ℝ) / 12)) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [mem_unclippedPrismCrossSection_iff] at hx
    have hcoord_sq : ∀ i : Fin n,
        ‖x‖ ^ 2 - (n : ℝ) / ((n : ℝ) - 1) *
            ((x : EuclideanSpace ℝ (Fin (n - 1 + 1))) (i.cast h1.symm)) ^ 2 ≤
          (n : ℝ) * ((n : ℝ) - 2) / (12 * ((n : ℝ) - 1)) := fun i ↦ by
      let i' : Fin (n - 1 + 1) := i.cast h1.symm
      let hij : i.castSucc ≠ Fin.last n := Fin.ne_of_lt (Fin.castSucc_lt_last i)
      let w : Fin (n - 2 + 1) → ℝ := fun r ↦
        doubleDelete hn2 hij (u i.castSucc : EuclideanSpace ℝ (Fin (n + 1))) r
      have hw_sum : ∑ r : Fin (n - 2 + 1), w r = 0 := by
        simp only [w, doubleDelete_apply]
        rw [sum_doubleDeleteEmb hn2 hij, Euclidean.sum_coe_zeroSumHyperplane,
          hdiag i.castSucc, hlast_col i.castSucc, sub_zero, sub_zero]
      let w₀ : Euclidean.zeroSumHyperplane (n - 2) :=
        ⟨WithLp.toLp 2 w, (Euclidean.mem_zeroSumHyperplane_iff).2 hw_sum⟩
      let πi := Euclidean.projectAlongShortestVec (n - 1) i'
      obtain ⟨Q, hQ⟩ :=
        Euclidean.exists_mem_permutohedralLattice_norm_sub_eq (n - 2) (πi x - w₀)
      let yTail : Fin (n - 1) → ℝ := fun s ↦
        (Q : EuclideanSpace ℝ (Fin (n - 2 + 1))) (s.cast h2.symm) + w (s.cast h2.symm)
      let yVec : EuclideanSpace ℝ (Fin (n - 1 + 1)) :=
        WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i' 0 yTail)
      have hy_sum : yVec ∈ Euclidean.zeroSumHyperplane (n - 1) := by
        rw [Euclidean.mem_zeroSumHyperplane_iff]
        change ∑ k : Fin (n - 1 + 1), Fin.insertNth (α := fun _ ↦ ℝ) i' 0 yTail k = 0
        rw [Fin.sum_insertNth, zero_add]
        have heq : ∑ s : Fin (n - 1), yTail s =
            ∑ r : Fin (n - 2 + 1),
              ((Q : EuclideanSpace ℝ (Fin (n - 2 + 1))) r + w r) :=
          Fintype.sum_equiv (finCongr h2.symm) _ _ fun _ ↦ rfl
        rw [heq, Finset.sum_add_distrib, Euclidean.sum_coe_zeroSumHyperplane, hw_sum, add_zero]
      let y : Euclidean.zeroSumHyperplane (n - 1) := ⟨yVec, hy_sum⟩
      have hy_i : (y : EuclideanSpace ℝ (Fin (n - 1 + 1))) i' = 0 :=
        Fin.insertNth_apply_same (α := fun _ ↦ ℝ) i' 0 yTail
      have hy_mem : y ∈ skewCompetitorUnion n hn2 u := by
        rw [mem_skewCompetitorUnion_iff]
        refine ⟨i, mem_skewCompetitorSlice_iff_coords.2 ⟨hy_i, Q, Q.2, fun r ↦ ?_⟩⟩
        rw [Euclidean.deleteCoord_apply]
        change Fin.insertNth (α := fun _ ↦ ℝ) i' 0 yTail (i'.succAbove (r.cast h2)) = _
        rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ)]; simp [yTail, w]
      have hπy : πi y = Q + w₀ := by
        ext r
        rw [Euclidean.coe_projectAlongShortestVec_apply, hy_i, zero_div, add_zero,
          Submodule.coe_add, PiLp.add_apply]
        change Fin.insertNth (α := fun _ ↦ ℝ) i' 0 yTail (i'.succAbove (r.cast h2)) = _
        rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ)]; simp [yTail, w₀]
      have hnorm_sq : ‖x‖ ^ 2 ≤ ‖x - y‖ ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (hx y hy_mem)
      have hproj_x := Euclidean.norm_sq_projectAlongShortestVec (n - 1) i' x
      have hproj_xy := Euclidean.norm_sq_projectAlongShortestVec (n - 1) i' (x - y)
      have hxy_i : ((x - y : Euclidean.zeroSumHyperplane (n - 1)) :
          EuclideanSpace ℝ (Fin (n - 1 + 1))) i' =
          (x : EuclideanSpace ℝ (Fin (n - 1 + 1))) i' := by simp [hy_i]
      rw [hxy_i] at hproj_xy
      have hproj_le : ‖πi x‖ ^ 2 ≤ ‖πi (x - y)‖ ^ 2 := by linarith
      have hπxy : πi (x - y) = (πi x - w₀) - (Q : Euclidean.zeroSumHyperplane (n - 2)) := by
        rw [map_sub, hπy]; abel
      rw [hπxy, hQ] at hproj_le
      have hdist_le := Euclidean.permutohedralLatticeDist_sq_le (n - 2) (πi x - w₀)
      have hn1R : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast h1
      have hn1R' : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by linarith
      have hn2R : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        have : ((n - 2 : ℕ) : ℝ) + 2 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn2
        linarith
      rw [hn1R, hn1R'] at hproj_x; rw [hn2R] at hdist_le
      rw [show ((n : ℝ) - 2) * ((n : ℝ) - 2 + 2) / (12 * ((n : ℝ) - 2 + 1)) =
        (n : ℝ) * ((n : ℝ) - 2) / (12 * ((n : ℝ) - 1)) by ring] at hdist_le
      linarith
    have hsum_le : ∑ i : Fin n,
        (‖x‖ ^ 2 - (n : ℝ) / ((n : ℝ) - 1) *
          ((x : EuclideanSpace ℝ (Fin (n - 1 + 1))) (i.cast h1.symm)) ^ 2) ≤
        ∑ _ : Fin n, (n : ℝ) * ((n : ℝ) - 2) / (12 * ((n : ℝ) - 1)) :=
      Finset.sum_le_sum fun i _ ↦ hcoord_sq i
    have hsum_coords : ∑ i : Fin n,
        ((x : EuclideanSpace ℝ (Fin (n - 1 + 1))) (i.cast h1.symm)) ^ 2 = ‖x‖ ^ 2 := by
      rw [Fintype.sum_equiv (finCongr h1.symm)
        (fun i : Fin n ↦ ((x : EuclideanSpace ℝ (Fin (n - 1 + 1))) (i.cast h1.symm)) ^ 2)
        (fun k : Fin (n - 1 + 1) ↦ ((x : EuclideanSpace ℝ (Fin (n - 1 + 1))) k) ^ 2)
        fun _ ↦ rfl]
      exact (EuclideanSpace.real_norm_sq_eq _).symm
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, hsum_coords, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum_le
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
    have hn2_pos : 0 < (n : ℝ) - 2 := by linarith
    have hcoeff_pos : 0 < (n : ℝ) * ((n : ℝ) - 2) / ((n : ℝ) - 1) := by positivity
    have hcoeff_eq : (n : ℝ) * ‖x‖ ^ 2 - (n : ℝ) / ((n : ℝ) - 1) * ‖x‖ ^ 2 =
        ((n : ℝ) * ((n : ℝ) - 2) / ((n : ℝ) - 1)) * ‖x‖ ^ 2 := by field_simp; ring
    have hrhs_eq : (n : ℝ) * ((n : ℝ) * ((n : ℝ) - 2) / (12 * ((n : ℝ) - 1))) =
        ((n : ℝ) * ((n : ℝ) - 2) / ((n : ℝ) - 1)) * ((n : ℝ) / 12) := by field_simp
    rw [hcoeff_eq, hrhs_eq] at hsum_le
    have hsq_le : ‖x‖ ^ 2 ≤ (n : ℝ) / 12 := le_of_mul_le_mul_left hsum_le hcoeff_pos
    refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 ?_
    rwa [Real.sq_sqrt (by positivity)]
  exact IsCompact.of_isClosed_subset
    (isCompact_closedBall (0 : Euclidean.zeroSumHyperplane (n - 1)) (Real.sqrt ((n : ℝ) / 12)))
    (isClosed_unclippedPrismCrossSection n hn2 u) hsub

end UnclippedCompactness

/-! ### 2. Concrete `n = 13` prime-power anchor family and skew lower bound -/

section ThirteenCounterexample

local instance instFactPrimeThirteen : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- Canonical enumeration `0 ↦ 0, ..., 12 ↦ 12` of `ZMod 13`. -/
def finEquivZMod13 : Fin (Fintype.card (ZMod 13)) ≃ ZMod 13 := finCongr (ZMod.card 13)

/-- Definitional unfolding of `finEquivZMod13`. -/
theorem finEquivZMod13_def : (finEquivZMod13 : Fin (Fintype.card (ZMod 13)) → ZMod 13) =
    fun i : Fin (Fintype.card (ZMod 13)) ↦ ((i : ℕ) : ZMod 13) := by
  ext i; exact (ZMod.natCast_zmod_val (finEquivZMod13 i)).symm

/-- Evaluation of `finEquivZMod13` as a natural-number cast into `ZMod 13`. -/
@[simp, grind =] theorem finEquivZMod13_apply (i : Fin (Fintype.card (ZMod 13))) :
    finEquivZMod13 i = ((i : ℕ) : ZMod 13) := congrFun finEquivZMod13_def i

/-- Primitive root `2 ∈ (ZMod 13)ˣ` generating `(ZMod 13)ˣ`. -/
def zmodThirteenPrimitiveRoot : (ZMod 13)ˣ := Units.mk0 (2 : ZMod 13) (by decide)

/-- Definitional unfolding of `zmodThirteenPrimitiveRoot`. -/
theorem zmodThirteenPrimitiveRoot_def :
    zmodThirteenPrimitiveRoot = Units.mk0 (2 : ZMod 13) (by decide) := by rfl

/-- Underlying value of `zmodThirteenPrimitiveRoot` in `ZMod 13`. -/
@[simp, grind =]
theorem val_zmodThirteenPrimitiveRoot : (zmodThirteenPrimitiveRoot : ZMod 13) = 2 := by rfl

/-- `zmodThirteenPrimitiveRoot` generates `(ZMod 13)ˣ`. -/
theorem zmodThirteenPrimitiveRoot_zpowers : Subgroup.zpowers zmodThirteenPrimitiveRoot = ⊤ := by
  have hu : ∀ u : (ZMod 13)ˣ, ∃ k : Fin 12, zmodThirteenPrimitiveRoot ^ (k : ℕ) = u := by decide
  rw [eq_top_iff]; intro u _; obtain ⟨k, hk⟩ := hu u; exact ⟨(k : ℕ), by simpa using hk⟩

/-- The `13`-dimensional optimal prime-power anchor family over `ZMod 13`. -/
noncomputable def thirteenAnchor : Fin 14 → Euclidean.zeroSumHyperplane 13 :=
  primePowerAnchor finEquivZMod13 zmodThirteenPrimitiveRoot zmodThirteenPrimitiveRoot_zpowers

/-- Definitional unfolding of `thirteenAnchor`. -/
theorem thirteenAnchor_def : thirteenAnchor =
    primePowerAnchor finEquivZMod13 zmodThirteenPrimitiveRoot
      zmodThirteenPrimitiveRoot_zpowers := by rfl

/-- Diagonal entries of `thirteenAnchor` vanish. -/
@[simp, grind =] theorem thirteenAnchor_diag_eq_zero (i : Fin 14) :
    (thirteenAnchor i : EuclideanSpace ℝ (Fin 14)) i = 0 :=
  primePowerAnchor_diag_eq_zero finEquivZMod13 zmodThirteenPrimitiveRoot
    zmodThirteenPrimitiveRoot_zpowers i

/-- Last-column entries of `thirteenAnchor` vanish. -/
@[simp, grind =] theorem coe_thirteenAnchor_last_right (i : Fin 14) :
    (thirteenAnchor i : EuclideanSpace ℝ (Fin 14)) (Fin.last 13) = 0 :=
  coe_primePowerAnchor_last_right finEquivZMod13 zmodThirteenPrimitiveRoot
    zmodThirteenPrimitiveRoot_zpowers i

/-- The last anchor vector `thirteenAnchor (Fin.last 13)` equals `0`. -/
@[simp, grind =] theorem thirteenAnchor_last_eq_zero : thirteenAnchor (Fin.last 13) = 0 :=
  primePowerAnchor_last_eq_zero finEquivZMod13 zmodThirteenPrimitiveRoot
    zmodThirteenPrimitiveRoot_zpowers

/-- Bundled standing-hypothesis non-vacuity witness for `thirteenAnchor`: zero diagonal entries,
vanishing last row and column, and maximal minimal skew-line distance `√(143 / 144)` between every
pair of distinct directions. -/
theorem thirteenAnchor_standing_hypotheses :
    (∀ i : Fin 14, (thirteenAnchor i : EuclideanSpace ℝ (Fin 14)) i = 0) ∧
    (∀ i : Fin 14, (thirteenAnchor i : EuclideanSpace ℝ (Fin 14)) (Fin.last 13) = 0) ∧
    thirteenAnchor (Fin.last 13) = 0 ∧
    (∀ {i j : Fin 14} (hij : i ≠ j),
      skewLineMinDist 13 (by decide) thirteenAnchor i j hij = Real.sqrt (143 / 144)) := by
  refine ⟨thirteenAnchor_diag_eq_zero, coe_thirteenAnchor_last_right,
    thirteenAnchor_last_eq_zero, fun {i j} hij ↦ ?_⟩
  have h := primePowerAnchor_skewLineMinDist_eq finEquivZMod13
    zmodThirteenPrimitiveRoot zmodThirteenPrimitiveRoot_zpowers i j hij
  have hcard : (Fintype.card (ZMod 13) : ℝ) = 13 := by exact_mod_cast ZMod.card 13
  rw [hcard, show (13 : ℝ) * (13 - 2) / (12 * (13 - 1)) = 143 / 144 by norm_num] at h
  exact h

/-- Every skew-line competitor `y ∈ skewCompetitorUnion 13 _ thirteenAnchor` has squared Euclidean
norm at least `143 / 144`. -/
theorem thirteen_skewCompetitor_norm_sq_ge {y : Euclidean.zeroSumHyperplane 12}
    (hy : y ∈ skewCompetitorUnion 13 (by decide) thirteenAnchor) :
    (143 : ℝ) / 144 ≤ ‖y‖ ^ 2 := by
  rw [mem_skewCompetitorUnion_iff] at hy; obtain ⟨i, hyi⟩ := hy
  rw [mem_skewCompetitorSlice_iff] at hyi; obtain ⟨hy0, P, hP, hslice⟩ := hyi
  let i' : Fin 13 := i.cast rfl
  let hij : i.castSucc ≠ Fin.last 13 := Fin.ne_of_lt (Fin.castSucc_lt_last i)
  have hy_proj : ‖Euclidean.projectAlongShortestVec 12 i' y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [Euclidean.norm_sq_projectAlongShortestVec 12 i' y]
    have hy0' : (y : EuclideanSpace ℝ (Fin 13)) i' = 0 := hy0
    rw [hy0']; ring
  let w : EuclideanSpace ℝ (Fin 12) :=
    doubleDelete (by decide : 2 ≤ 13) hij
      ((thirteenAnchor i.castSucc : EuclideanSpace ℝ (Fin 14)) -
       (thirteenAnchor (Fin.last 13) : EuclideanSpace ℝ (Fin 14)))
  have hw_eq : w = doubleDelete (by decide : 2 ≤ 13) hij
      (thirteenAnchor i.castSucc : EuclideanSpace ℝ (Fin 14)) := by
    dsimp only [w]
    rw [thirteenAnchor_last_eq_zero, ZeroMemClass.coe_zero, sub_zero]
  have hmean : Euclidean.projectAlongShortestVec 12 i' y =
      (P : Euclidean.zeroSumHyperplane 11) + Euclidean.meanCenterProj 11 w := by
    have h1 := congrArg (Euclidean.meanCenterProj 11) hslice
    have hLHS : Euclidean.meanCenterProj 11
        (WithLp.toLp 2 fun r : Fin 12 ↦
          Euclidean.deleteCoord 12 i' (y : EuclideanSpace ℝ (Fin 13)) (r.cast rfl)) =
        Euclidean.projectAlongShortestVec 12 i' y := by
      rw [Euclidean.projectAlongShortestVec_def]; congr 1
    rw [hLHS, map_add, Euclidean.meanCenterProj_coe, ← hw_eq] at h1
    exact h1
  let P' : Euclidean.permutohedralLattice 11 := ⟨P, hP⟩
  have hnorm_ge_dist :
      Euclidean.permutohedralLatticeDist 11 (Euclidean.meanCenterProj 11 w) ≤
        ‖Euclidean.projectAlongShortestVec 12 i' y‖ := by
    rw [hmean, show (P : Euclidean.zeroSumHyperplane 11) + Euclidean.meanCenterProj 11 w =
      Euclidean.meanCenterProj 11 w - ((-P' : Euclidean.permutohedralLattice 11) :
        Euclidean.zeroSumHyperplane 11) by
      change (P' : Euclidean.zeroSumHyperplane 11) + _ = _; rw [Submodule.coe_neg]; abel]
    exact Euclidean.permutohedralLatticeDist_le_norm_sub 11 _ (-P')
  have hdist_eq : Euclidean.permutohedralLatticeDist 11 (Euclidean.meanCenterProj 11 w) =
      Real.sqrt (143 / 144) := by
    have hprime := primePowerAnchor_permutohedralLatticeDist_eq finEquivZMod13
      zmodThirteenPrimitiveRoot zmodThirteenPrimitiveRoot_zpowers (i := i.castSucc)
      (j := Fin.last 13) hij
    have hcard : (Fintype.card (ZMod 13) : ℝ) = 13 := by exact_mod_cast ZMod.card 13
    rw [hcard, show (13 : ℝ) * (13 - 2) / (12 * (13 - 1)) = 143 / 144 by norm_num] at hprime
    exact hprime
  rw [hdist_eq] at hnorm_ge_dist
  have hsq : (Real.sqrt (143 / 144)) ^ 2 ≤ ‖Euclidean.projectAlongShortestVec 12 i' y‖ ^ 2 :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).2 hnorm_ge_dist
  rw [Real.sq_sqrt (by norm_num), hy_proj] at hsq
  exact hsq

/-- The closed ball of radius `√(143 / 144) / 2` around `0` in `H_12` lies completely inside
`unclippedPrismCrossSection 13 _ thirteenAnchor`. -/
theorem ball_subset_unclippedPrismCrossSection_13 :
    Metric.closedBall (0 : Euclidean.zeroSumHyperplane 12) (Real.sqrt (143 / 144) / 2) ⊆
      unclippedPrismCrossSection 13 (by decide) thirteenAnchor := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  rw [mem_unclippedPrismCrossSection_iff]
  intro y hy
  have hy_sq : (143 : ℝ) / 144 ≤ ‖y‖ ^ 2 := thirteen_skewCompetitor_norm_sq_ge hy
  have hy_norm : Real.sqrt (143 / 144) ≤ ‖y‖ := by
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg y)).1 ?_
    rwa [Real.sq_sqrt (by norm_num)]
  have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
    have := norm_sub_le x (x - y)
    rwa [sub_sub_cancel] at this
  linarith

private noncomputable def witnessVec13 : Euclidean.zeroSumHyperplane 12 :=
  (Euclidean.permutohedralLatticeShortestVec 12 0 : Euclidean.zeroSumHyperplane 12)

private lemma norm_witnessVec13_sq : ‖witnessVec13‖ ^ 2 = (12 : ℝ) / 13 := by
  rw [witnessVec13, Euclidean.norm_coe_permutohedralLatticeShortestVec_sq]; norm_num

private lemma norm_witnessVec13_lt : ‖witnessVec13‖ < 49 / 50 := by
  refine (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
  rw [norm_witnessVec13_sq]; norm_num

private lemma bound_4959_lt : (4959 : ℝ) / 10000 < Real.sqrt (143 / 144) / 2 := by
  rw [lt_div_iff₀ (by norm_num), ← sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _),
    Real.sq_sqrt (by norm_num)]
  norm_num

private noncomputable def witnessBall13 : Set (Euclidean.zeroSumHyperplane 12) :=
  Metric.ball ((101 / 200 : ℝ) • witnessVec13) (1 / 1000)

private lemma witnessBall13_subset_unclipped :
    witnessBall13 ⊆ unclippedPrismCrossSection 13 (by decide) thirteenAnchor := by
  intro z hz
  refine ball_subset_unclippedPrismCrossSection_13 ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [witnessBall13, Metric.mem_ball, dist_eq_norm] at hz
  have hz_norm : ‖z‖ < 4959 / 10000 := by
    have htri : ‖z‖ ≤ ‖z - (101 / 200 : ℝ) • witnessVec13‖ + ‖(101 / 200 : ℝ) • witnessVec13‖ :=
      calc ‖z‖ = ‖(z - (101 / 200 : ℝ) • witnessVec13) + (101 / 200 : ℝ) • witnessVec13‖ := by
            rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at htri
    linarith [norm_witnessVec13_lt]
  exact (hz_norm.trans bound_4959_lt).le

private lemma witnessBall13_subset_vadd_unclipped :
    witnessBall13 ⊆ witnessVec13 +ᵥ unclippedPrismCrossSection 13 (by decide) thirteenAnchor := by
  intro z hz
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
  refine ball_subset_unclippedPrismCrossSection_13 ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [witnessBall13, Metric.mem_ball, dist_eq_norm] at hz
  have hdiff : z - witnessVec13 =
      (z - (101 / 200 : ℝ) • witnessVec13) - (99 / 200 : ℝ) • witnessVec13 := by module
  have hz_norm : ‖z - witnessVec13‖ < 4959 / 10000 := by
    rw [hdiff]
    have htri := norm_sub_le (z - (101 / 200 : ℝ) • witnessVec13) ((99 / 200 : ℝ) • witnessVec13)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at htri
    linarith [norm_witnessVec13_lt]
  exact (hz_norm.trans bound_4959_lt).le

private lemma witnessBall13_subset_compl_voronoiCell :
    witnessBall13 ⊆ (ZLattice.voronoiCell (Euclidean.permutohedralLattice 12))ᶜ := by
  intro z hz hmem
  rw [ZLattice.mem_voronoiCell_iff] at hmem
  have hle := hmem witnessVec13 (Euclidean.permutohedralLatticeShortestVec 12 0).2
  have hsq : ‖z‖ ^ 2 ≤ ‖z - witnessVec13‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hle
  rw [norm_sub_sq_real] at hsq
  have hinner_le : 2 * ⟪z, witnessVec13⟫ ≤ ‖witnessVec13‖ ^ 2 := by linarith
  rw [witnessBall13, Metric.mem_ball, dist_eq_norm] at hz
  let e : Euclidean.zeroSumHyperplane 12 := z - (101 / 200 : ℝ) • witnessVec13
  have hz_eq : z = (101 / 200 : ℝ) • witnessVec13 + e := by simp only [e]; module
  have he_inner : |⟪e, witnessVec13⟫| < 1 / 1000 := by
    have hcs := abs_real_inner_le_norm e witnessVec13
    have hw1 : ‖witnessVec13‖ < 1 := norm_witnessVec13_lt.trans (by norm_num)
    have he1 : ‖e‖ * ‖witnessVec13‖ < (1 / 1000 : ℝ) * 1 := by nlinarith [norm_nonneg e]
    linarith
  have he_lower : -(1 / 1000 : ℝ) < ⟪e, witnessVec13⟫ := (abs_lt.1 he_inner).1
  have hinner_calc : 2 * ⟪z, witnessVec13⟫ =
      (101 / 100 : ℝ) * ‖witnessVec13‖ ^ 2 + 2 * ⟪e, witnessVec13⟫ := by
    rw [hz_eq, inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    ring
  rw [hinner_calc, norm_witnessVec13_sq] at hinner_le
  linarith

/-- **Refutation of Section 4 skew-only Voronoi containment at `n = 13`**: for `thirteenAnchor`,
`unclippedPrismCrossSection` is NOT contained in `ZLattice.voronoiCell (A*_{12})`. -/
theorem unclippedPrismCrossSection_13_not_subset_voronoiCell :
    ¬ (unclippedPrismCrossSection 13 (by decide) thirteenAnchor ⊆
        ZLattice.voronoiCell (Euclidean.permutohedralLattice 12)) := by
  intro hsub
  have hc : (101 / 200 : ℝ) • witnessVec13 ∈ witnessBall13 := Metric.mem_ball_self (by norm_num)
  exact witnessBall13_subset_compl_voronoiCell hc (hsub (witnessBall13_subset_unclipped hc))

/-- Parallel translates of `unclippedPrismCrossSection 13 _ thirteenAnchor` by nonzero vectors of
`A*_{12}` overlap with strictly positive `12`-dimensional Lebesgue measure. -/
theorem unclippedPrismCrossSection_13_overlap_volume_pos :
    ∃ v ∈ Euclidean.permutohedralLattice 12, v ≠ 0 ∧
      0 < volume (unclippedPrismCrossSection 13 (by decide) thirteenAnchor ∩
        (v +ᵥ unclippedPrismCrossSection 13 (by decide) thirteenAnchor)) ∧
      0 < volume.real (unclippedPrismCrossSection 13 (by decide) thirteenAnchor ∩
        (v +ᵥ unclippedPrismCrossSection 13 (by decide) thirteenAnchor)) := by
  refine ⟨witnessVec13, (Euclidean.permutohedralLatticeShortestVec 12 0).2,
    Euclidean.permutohedralLatticeShortestVec_ne_zero 12 0, ?_⟩
  have hsub : witnessBall13 ⊆ unclippedPrismCrossSection 13 (by decide) thirteenAnchor ∩
      (witnessVec13 +ᵥ unclippedPrismCrossSection 13 (by decide) thirteenAnchor) :=
    Set.subset_inter witnessBall13_subset_unclipped witnessBall13_subset_vadd_unclipped
  have hpos : 0 < volume (unclippedPrismCrossSection 13 (by decide) thirteenAnchor ∩
      (witnessVec13 +ᵥ unclippedPrismCrossSection 13 (by decide) thirteenAnchor)) :=
    (Metric.measure_ball_pos volume ((101 / 200 : ℝ) • witnessVec13) (by norm_num)).trans_le
      (measure_mono hsub)
  have hcompact : IsCompact (unclippedPrismCrossSection 13 (by decide) thirteenAnchor) :=
    isCompact_unclippedPrismCrossSection 13 (by decide) thirteenAnchor
      thirteenAnchor_diag_eq_zero coe_thirteenAnchor_last_right
  have hne_top : volume (unclippedPrismCrossSection 13 (by decide) thirteenAnchor ∩
      (witnessVec13 +ᵥ unclippedPrismCrossSection 13 (by decide) thirteenAnchor)) ≠ ⊤ :=
    (hcompact.measure_lt_top.trans_le' (measure_mono Set.inter_subset_left)).ne
  exact ⟨hpos, ENNReal.toReal_pos hpos.ne' hne_top⟩

/-- At `n = 13`, the true clipped cross-section `prismCrossSection` has strictly smaller
`12`-dimensional volume than the skew-only cross-section `unclippedPrismCrossSection`. -/
theorem volume_prismCrossSection_13_lt_unclipped :
    volume (prismCrossSection 13 (by decide) thirteenAnchor) <
        volume (unclippedPrismCrossSection 13 (by decide) thirteenAnchor) ∧
      volume.real (prismCrossSection 13 (by decide) thirteenAnchor) <
        volume.real (unclippedPrismCrossSection 13 (by decide) thirteenAnchor) := by
  set V := prismCrossSection 13 (by decide) thirteenAnchor
  set U := unclippedPrismCrossSection 13 (by decide) thirteenAnchor
  have hdisj : Disjoint V witnessBall13 := Set.disjoint_left.2 fun _ hxV hxB ↦
    witnessBall13_subset_compl_voronoiCell hxB (mem_prismCrossSection_iff.1 hxV).2
  have hunion_sub : V ∪ witnessBall13 ⊆ U := by
    refine Set.union_subset ?_ witnessBall13_subset_unclipped
    rw [show V = prismCrossSection 13 (by decide) thirteenAnchor from rfl, prismCrossSection_def]
    exact Set.inter_subset_left
  have hadd : volume V + volume witnessBall13 ≤ volume U := by
    calc volume V + volume witnessBall13
        = volume (V ∪ witnessBall13) := (measure_union hdisj measurableSet_ball).symm
      _ ≤ volume U := measure_mono hunion_sub
  have hB_pos : 0 < volume witnessBall13 :=
    Metric.measure_ball_pos volume ((101 / 200 : ℝ) • witnessVec13) (by norm_num)
  have hU_lt : volume U < ⊤ :=
    (isCompact_unclippedPrismCrossSection 13 (by decide) thirteenAnchor
      thirteenAnchor_diag_eq_zero coe_thirteenAnchor_last_right).measure_lt_top
  have hV_lt : volume V < volume U := by
    have hV_ne : volume V ≠ ⊤ := ((measure_mono (Set.subset_union_left (t := witnessBall13))).trans
      (measure_mono hunion_sub) |>.trans_lt hU_lt).ne
    calc volume V = volume V + 0 := (add_zero _).symm
      _ < volume V + volume witnessBall13 := ENNReal.add_lt_add_left hV_ne hB_pos
      _ ≤ volume U := hadd
  exact ⟨hV_lt, ENNReal.toReal_strict_mono hU_lt.ne hV_lt⟩

/-- The unclipped skew-only generalized prism in `H_n` around `prismLine n (u (Fin.last n))
(Fin.last n) a`, omitting parallel-line competitors from `A*_{n-1}`. -/
noncomputable def unclippedGeneralizedPrism (n : ℕ) (hn : 2 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n)
    (a : Euclidean.rootLatticeA n) : Set (Euclidean.zeroSumHyperplane n) :=
  {x : Euclidean.zeroSumHyperplane n |
    ∀ y ∈ skewCompetitorUnion n hn u,
      ‖@Euclidean.projectAlongShortestVec n ⟨by omega⟩ (Fin.last n)
          (x - (u (Fin.last n) + (a : Euclidean.zeroSumHyperplane n)))‖ ≤
        ‖@Euclidean.projectAlongShortestVec n ⟨by omega⟩ (Fin.last n)
          (x - (u (Fin.last n) + (a : Euclidean.zeroSumHyperplane n))) - y‖}

/-- Definitional unfolding of `unclippedGeneralizedPrism`. -/
theorem unclippedGeneralizedPrism_def (n : ℕ) (hn : 2 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n)
    (a : Euclidean.rootLatticeA n) :
    unclippedGeneralizedPrism n hn u a =
      {x : Euclidean.zeroSumHyperplane n |
        ∀ y ∈ skewCompetitorUnion n hn u,
          ‖@Euclidean.projectAlongShortestVec n ⟨by omega⟩ (Fin.last n)
              (x - (u (Fin.last n) + (a : Euclidean.zeroSumHyperplane n)))‖ ≤
            ‖@Euclidean.projectAlongShortestVec n ⟨by omega⟩ (Fin.last n)
              (x - (u (Fin.last n) + (a : Euclidean.zeroSumHyperplane n))) - y‖} := by
  rfl

/-- Membership characterization for `unclippedGeneralizedPrism`. -/
@[simp, grind =]
theorem mem_unclippedGeneralizedPrism_iff {n : ℕ} {hn : 2 ≤ n}
    {u : Fin (n + 1) → Euclidean.zeroSumHyperplane n}
    {a : Euclidean.rootLatticeA n} {x : Euclidean.zeroSumHyperplane n} :
    x ∈ unclippedGeneralizedPrism n hn u a ↔
      ∀ y ∈ skewCompetitorUnion n hn u,
        ‖@Euclidean.projectAlongShortestVec n ⟨by omega⟩ (Fin.last n)
            (x - (u (Fin.last n) + (a : Euclidean.zeroSumHyperplane n)))‖ ≤
          ‖@Euclidean.projectAlongShortestVec n ⟨by omega⟩ (Fin.last n)
            (x - (u (Fin.last n) + (a : Euclidean.zeroSumHyperplane n))) - y‖ := by
  rfl

/-- **Section 4 `n = 13` overlap theorem in `H_{13}`**: there exists a nonzero root-lattice offset
`a ∈ A_{13}` defining a strictly distinct parallel central line
(`prismLine ... 0 ≠ prismLine ... a`) such that the unclipped skew-only generalized prisms around
`prismLine 13 (thirteenAnchor (Fin.last 13)) (Fin.last 13) 0` and
`prismLine 13 (thirteenAnchor (Fin.last 13)) (Fin.last 13) a` overlap in strictly positive
`13`-dimensional volume (both in total measure and inside a closed ball). -/
theorem unclippedGeneralizedPrism_13_overlap_volume_pos :
    ∃ a : Euclidean.rootLatticeA 13, a ≠ 0 ∧
      prismLine 13 (thirteenAnchor (Fin.last 13)) (Fin.last 13) 0 ≠
        prismLine 13 (thirteenAnchor (Fin.last 13)) (Fin.last 13) a ∧
      0 < volume (unclippedGeneralizedPrism 13 (by decide) thirteenAnchor 0 ∩
        unclippedGeneralizedPrism 13 (by decide) thirteenAnchor a) ∧
      ∃ R : ℝ, 0 < R ∧
        0 < volume.real ((unclippedGeneralizedPrism 13 (by decide) thirteenAnchor 0 ∩
          unclippedGeneralizedPrism 13 (by decide) thirteenAnchor a) ∩
          Metric.closedBall (0 : Euclidean.zeroSumHyperplane 13) R) := by
  have ha_mem : witnessVec13 ∈ Submodule.map
      ((Euclidean.projectAlongShortestVec 13 (Fin.last 13)).restrictScalars ℤ)
      (Euclidean.rootLatticeA 13) := by
    rw [Euclidean.map_rootLatticeA_projectAlongShortestVec 13 (Fin.last 13)]
    exact (Euclidean.permutohedralLatticeShortestVec 12 0).2
  obtain ⟨a_vec, ha_root, ha_proj⟩ := ha_mem
  let a : Euclidean.rootLatticeA 13 := ⟨a_vec, ha_root⟩
  have ha_proj_ne : Euclidean.projectAlongShortestVec 13 (Fin.last 13) a_vec ≠ 0 := by
    change (Euclidean.projectAlongShortestVec 13 (Fin.last 13)).restrictScalars ℤ a_vec ≠ 0
    rw [ha_proj]
    exact Euclidean.permutohedralLatticeShortestVec_ne_zero 12 0
  have ha_ne : a ≠ 0 := by
    intro h
    rw [show a_vec = 0 from congrArg Subtype.val h, map_zero] at ha_proj_ne
    exact ha_proj_ne rfl
  have ha_line_ne :
      prismLine 13 (thirteenAnchor (Fin.last 13)) (Fin.last 13) 0 ≠
        prismLine 13 (thirteenAnchor (Fin.last 13)) (Fin.last 13) a := by
    rw [prismLine_ne_iff_projectAlongShortestVec_ne, ZeroMemClass.coe_zero, zero_sub,
      map_neg, neg_ne_zero]
    exact ha_proj_ne
  let π := Euclidean.projectAlongShortestVec 13 (Fin.last 13)
  have hlast : thirteenAnchor (Fin.last 13) = 0 := thirteenAnchor_last_eq_zero
  have hpre : π ⁻¹' witnessBall13 ⊆
      unclippedGeneralizedPrism 13 (by decide) thirteenAnchor 0 ∩
        unclippedGeneralizedPrism 13 (by decide) thirteenAnchor a := fun x hx ↦ by
    rw [Set.mem_preimage] at hx
    refine ⟨?_, ?_⟩
    · rw [mem_unclippedGeneralizedPrism_iff, hlast, ZeroMemClass.coe_zero, add_zero, sub_zero]
      exact mem_unclippedPrismCrossSection_iff.1 (witnessBall13_subset_unclipped hx)
    · rw [mem_unclippedGeneralizedPrism_iff, hlast, zero_add, map_sub]
      have hx' := witnessBall13_subset_vadd_unclipped hx
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub,
        ← show π a_vec = witnessVec13 from ha_proj] at hx'
      exact mem_unclippedPrismCrossSection_iff.1 hx'
  have hopen : IsOpen (π ⁻¹' witnessBall13) :=
    Metric.isOpen_ball.preimage (LinearMap.continuous_of_finiteDimensional π)
  let x₀ : Euclidean.zeroSumHyperplane 13 :=
    ((Euclidean.projectAlongShortestVecEquiv 13 (Fin.last 13)).symm
      ((101 / 200 : ℝ) • witnessVec13) : Euclidean.zeroSumHyperplane 13)
  have hx₀ : x₀ ∈ π ⁻¹' witnessBall13 := by
    rw [Set.mem_preimage, witnessBall13, show π x₀ = (101 / 200 : ℝ) • witnessVec13 from
      (Euclidean.projectAlongShortestVecEquiv_apply 13 (Fin.last 13) _).symm.trans
        (LinearIsometryEquiv.apply_symm_apply _ _)]
    exact Metric.mem_ball_self (by norm_num)
  have hpos_cyl : 0 < volume (unclippedGeneralizedPrism 13 (by decide) thirteenAnchor 0 ∩
      unclippedGeneralizedPrism 13 (by decide) thirteenAnchor a) :=
    (hopen.measure_pos volume ⟨x₀, hx₀⟩).trans_le (measure_mono hpre)
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.1 hopen x₀ hx₀
  let R : ℝ := ‖x₀‖ + r
  have hR_pos : 0 < R := by have := norm_nonneg x₀; linarith
  have hball_sub : Metric.ball x₀ r ⊆
      (unclippedGeneralizedPrism 13 (by decide) thirteenAnchor 0 ∩
        unclippedGeneralizedPrism 13 (by decide) thirteenAnchor a) ∩
        Metric.closedBall (0 : Euclidean.zeroSumHyperplane 13) R := by
    refine Set.subset_inter (hr_sub.trans hpre) fun z hz ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]; rw [Metric.mem_ball, dist_eq_norm] at hz
    have htri : ‖z‖ ≤ ‖z - x₀‖ + ‖x₀‖ :=
      calc ‖z‖ = ‖(z - x₀) + x₀‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    linarith
  have hpos_ball : 0 < volume ((unclippedGeneralizedPrism 13 (by decide) thirteenAnchor 0 ∩
      unclippedGeneralizedPrism 13 (by decide) thirteenAnchor a) ∩
      Metric.closedBall (0 : Euclidean.zeroSumHyperplane 13) R) :=
    (Metric.measure_ball_pos volume x₀ hr).trans_le (measure_mono hball_sub)
  have hne_top : volume ((unclippedGeneralizedPrism 13 (by decide) thirteenAnchor 0 ∩
      unclippedGeneralizedPrism 13 (by decide) thirteenAnchor a) ∩
      Metric.closedBall (0 : Euclidean.zeroSumHyperplane 13) R) ≠ ⊤ :=
    ((isCompact_closedBall (0 : Euclidean.zeroSumHyperplane 13) R).measure_lt_top.trans_le'
      (measure_mono Set.inter_subset_right)).ne
  exact ⟨a, ha_ne, ha_line_ne, hpos_cyl, R, hR_pos, ENNReal.toReal_pos hpos_ball.ne' hne_top⟩

end ThirteenCounterexample

end Papers.arxiv_2408_07112

end
