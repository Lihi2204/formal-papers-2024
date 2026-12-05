module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander R. Klotz, Caleb J. Anderson,
   Michael S. Dimitriyev, "Chirality Effects in Molecular Chainmail", arXiv:2406.13590 (v1),
   https://arxiv.org/abs/2406.13590, DOI: https://doi.org/10.1039/D4SM00729H. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.MixedVolume.PlanarPerimeter
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Ropelength Lower Bounds for Square-Lattice Chainmail and Polycatenanes

This module formalizes the lattice-valence decomposition and ropelength lower bounds for
$L \times L$ square-lattice chainmail networks and twisted circular polycatenanes, bridging the
combinatorial formulas directly to `ConvexBody.planarPerimeter`, Steiner's parallel-body formula,
and `1`-dimensional Euclidean Hausdorff measure `μHE[1]` from
`PaperLib.Geometry.Convex.MixedVolume.PlanarPerimeter`.

## Main declarations

- `axisValence`, `squareGridValence`, `squareGridValence_bounds`: lattice-neighbor valence on
  an `L × L` square grid (`2 ≤ valence ≤ 4` for `2 ≤ L`).
- `card_valence_two`, `card_valence_three`, `card_valence_four`, `card_valence_partition`:
  exact counts of `4` divalent corners, `4 * (L - 2)` trivalent edges, and `(L - 2)^2`
  tetravalent interior links summing to `L^2`.
- `outerParallelConvexLength`, `idealLinkRopelength`,
  `outerParallelConvexLength_eq_planarPerimeter`,
  `idealLinkRopelength_le_planarPerimeter_add_two_unitBall`,
  `idealLinkRopelength_le_hausdorffMeasure_frontier_add_two_unitBall`: outer parallel curve length
  `2π(r + d) + P`, ideal `Q`-valent link ropelength `4π + 2Q`, and rigorous lower bounds on the
  perimeter and `1`-dimensional Hausdorff frontier measure of outer radius-`2` parallel bodies.
- `idealLinkRopelength_two_attained`, `idealLinkRopelength_three_attained`,
  `idealLinkRopelength_four_attained`: exact geometric attainment of `4π + 4` (stadium),
  `4π + 6` (rounded triangle), and `4π + 8` (rounded square) by explicit convex hulls of tangent
  unit-disk centers.
- `squareGridRopelengthBound`, `squareGridRopelengthBound_eq_decomposition`,
  `squareGridRopelengthBound_eq`, `squareGridRopelengthBound_le_sum`,
  `squareGridRopelengthBound_le_sum_planarPerimeter`,
  `squareGridRopelengthBound_le_sum_hausdorffMeasure`, `squareGridRopelengthBound_attained`:
  exact algebraic formulas, lattice-wide geometric lower bounds and attainment, and numerical
  bounds for `L = 3, 4, 5` (`~161.1`, `~297.1`, `~474.2`).
- `untwistedPolycatenaneRopelength`, `untwistedPolycatenaneRopelength_attained`,
  `polycatenaneTwistFraction`, `polycatenaneExcessAsymptotic`: polycatenane ropelength and
  twist-ratio formulas.

## Source correspondence

Formalizes Section "Constrained Gradient Optimization" (line 263) and Appendix "Tight Twisted
Polycatenanes and Bonus Networks" (lines 397-401) of `main.tex`
(`arXiv:2406.13590v1`).
-/

public section

namespace Papers.arxiv_2406_13590

open Finset MeasureTheory WithLp

noncomputable section

/-! ### Square-Lattice Valence Partition -/

/-- One-dimensional neighbor count (`1` at endpoints, `2` in the interior) on `Fin L`. -/
def axisValence (L : ℕ) (k : Fin L) : ℕ :=
  (if 0 < (k : ℕ) then 1 else 0) + (if (k : ℕ) + 1 < L then 1 else 0)

/-- Number of linked square-lattice neighbors of ring `(i, j)` in an `L × L` network. -/
def squareGridValence (L : ℕ) (i j : Fin L) : ℕ :=
  axisValence L i + axisValence L j

@[simp]
theorem axisValence_def (L : ℕ) (k : Fin L) :
    axisValence L k =
      (if 0 < (k : ℕ) then 1 else 0) + (if (k : ℕ) + 1 < L then 1 else 0) := by rfl

@[simp]
theorem squareGridValence_def (L : ℕ) (i j : Fin L) :
    squareGridValence L i j = axisValence L i + axisValence L j := by rfl

private lemma axisValence_eq_one_iff {L : ℕ} (hL : 2 ≤ L) (k : Fin L) :
    axisValence L k = 1 ↔ (k : ℕ) = 0 ∨ (k : ℕ) + 1 = L := by
  have hk : (k : ℕ) < L := k.isLt
  simp only [axisValence_def]
  split_ifs <;> omega

private lemma axisValence_eq_two_iff {L : ℕ} (hL : 2 ≤ L) (k : Fin L) :
    axisValence L k = 2 ↔ 0 < (k : ℕ) ∧ (k : ℕ) + 1 < L := by
  have hk : (k : ℕ) < L := k.isLt
  simp only [axisValence_def]
  split_ifs <;> omega

/-- For `2 ≤ L`, every `1D` coordinate has `axisValence` equal to `1` or `2`. -/
theorem axisValence_bounds {L : ℕ} (hL : 2 ≤ L) (k : Fin L) :
    axisValence L k = 1 ∨ axisValence L k = 2 := by
  have hk : (k : ℕ) < L := k.isLt
  simp only [axisValence_def]
  split_ifs <;> omega

/-- For `2 ≤ L`, every ring in an `L × L` square lattice has valence `2`, `3`, or `4`. -/
theorem squareGridValence_bounds {L : ℕ} (hL : 2 ≤ L) (i j : Fin L) :
    2 ≤ squareGridValence L i j ∧ squareGridValence L i j ≤ 4 := by
  rcases axisValence_bounds hL i with hi | hi <;>
    rcases axisValence_bounds hL j with hj | hj <;>
    rw [squareGridValence_def, hi, hj] <;> exact ⟨by decide, by decide⟩

private lemma card_axisValence_one {L : ℕ} (hL : 2 ≤ L) :
    (Finset.univ.filter fun k : Fin L ↦ axisValence L k = 1).card = 2 := by
  have hset : (Finset.univ.filter fun k : Fin L ↦ axisValence L k = 1) =
      {⟨0, by omega⟩, ⟨L - 1, by omega⟩} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, axisValence_eq_one_iff hL]
    omega
  rw [hset, Finset.card_pair]
  simp [Fin.ext_iff]
  omega

private lemma card_axisValence_two {L : ℕ} (hL : 2 ≤ L) :
    (Finset.univ.filter fun k : Fin L ↦ axisValence L k = 2).card = L - 2 := by
  have hpart :
      (Finset.univ.filter fun k : Fin L ↦ axisValence L k = 1) ∪
      (Finset.univ.filter fun k : Fin L ↦ axisValence L k = 2) = Finset.univ := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact axisValence_bounds hL k
  have hdisj : Disjoint
      (Finset.univ.filter fun k : Fin L ↦ axisValence L k = 1)
      (Finset.univ.filter fun k : Fin L ↦ axisValence L k = 2) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter] at hk1 hk2
    omega
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hpart, Finset.card_fin, card_axisValence_one hL] at hsum
  omega

private lemma sum_axisValence {L : ℕ} (hL : 2 ≤ L) :
    ∑ k : Fin L, axisValence L k = 2 * (L - 1) := by
  let s1 := Finset.univ.filter fun k : Fin L ↦ axisValence L k = 1
  let s2 := Finset.univ.filter fun k : Fin L ↦ axisValence L k = 2
  have hpart : s1 ∪ s2 = Finset.univ := by
    ext k
    simp only [s1, s2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact axisValence_bounds hL k
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [s1, s2, Finset.mem_filter] at hk1 hk2
    omega
  rw [← hpart, Finset.sum_union hdisj]
  have hs1 : ∑ k ∈ s1, axisValence L k = s1.card * 1 := by
    refine Finset.sum_eq_card_nsmul fun k hk ↦ ?_
    exact (Finset.mem_filter.mp hk).2
  have hs2 : ∑ k ∈ s2, axisValence L k = s2.card * 2 := by
    refine Finset.sum_eq_card_nsmul fun k hk ↦ ?_
    exact (Finset.mem_filter.mp hk).2
  rw [hs1, hs2, card_axisValence_one hL, card_axisValence_two hL]
  omega

/-- An `L × L` square lattice (`2 ≤ L`) has exactly `4` divalent corner links. -/
theorem card_valence_two {L : ℕ} (hL : 2 ≤ L) :
    (Finset.univ.filter fun p : Fin L × Fin L ↦ squareGridValence L p.1 p.2 = 2).card = 4 := by
  let s1 := Finset.univ.filter fun k : Fin L ↦ axisValence L k = 1
  have hset : (Finset.univ.filter fun p : Fin L × Fin L ↦ squareGridValence L p.1 p.2 = 2) =
      s1 ×ˢ s1 := by
    ext p
    simp only [s1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      squareGridValence_def]
    rcases axisValence_bounds hL p.1 with h1 | h1 <;>
      rcases axisValence_bounds hL p.2 with h2 | h2 <;> omega
  rw [hset, Finset.card_product, card_axisValence_one hL]

/-- An `L × L` square lattice (`2 ≤ L`) has exactly `4 * (L - 2)` trivalent edge links. -/
theorem card_valence_three {L : ℕ} (hL : 2 ≤ L) :
    (Finset.univ.filter fun p : Fin L × Fin L ↦ squareGridValence L p.1 p.2 = 3).card =
      4 * (L - 2) := by
  let s1 := Finset.univ.filter fun k : Fin L ↦ axisValence L k = 1
  let s2 := Finset.univ.filter fun k : Fin L ↦ axisValence L k = 2
  have hset : (Finset.univ.filter fun p : Fin L × Fin L ↦ squareGridValence L p.1 p.2 = 3) =
      (s1 ×ˢ s2) ∪ (s2 ×ˢ s1) := by
    ext p
    simp only [s1, s2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_product, squareGridValence_def]
    rcases axisValence_bounds hL p.1 with h1 | h1 <;>
      rcases axisValence_bounds hL p.2 with h2 | h2 <;> omega
  have hdisj : Disjoint (s1 ×ˢ s2) (s2 ×ˢ s1) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [s1, s2, Finset.mem_product, Finset.mem_filter] at hp1 hp2
    omega
  rw [hset, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
    card_axisValence_one hL, card_axisValence_two hL]
  ring

/-- An `L × L` square lattice (`2 ≤ L`) has exactly `(L - 2) ^ 2` tetravalent interior links. -/
theorem card_valence_four {L : ℕ} (hL : 2 ≤ L) :
    (Finset.univ.filter fun p : Fin L × Fin L ↦ squareGridValence L p.1 p.2 = 4).card =
      (L - 2) ^ 2 := by
  let s2 := Finset.univ.filter fun k : Fin L ↦ axisValence L k = 2
  have hset : (Finset.univ.filter fun p : Fin L × Fin L ↦ squareGridValence L p.1 p.2 = 4) =
      s2 ×ˢ s2 := by
    ext p
    simp only [s2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      squareGridValence_def]
    rcases axisValence_bounds hL p.1 with h1 | h1 <;>
      rcases axisValence_bounds hL p.2 with h2 | h2 <;> omega
  rw [hset, Finset.card_product, card_axisValence_two hL, sq]

/-- The divalent, trivalent, and tetravalent link counts sum to `L ^ 2`. -/
theorem card_valence_partition {L : ℕ} (hL : 2 ≤ L) :
    4 + 4 * (L - 2) + (L - 2) ^ 2 = L ^ 2 := by
  zify [hL]
  ring

/-! ### Ideal Link Parallel-Curve Length and Square-Grid Ropelength Lower Bounds -/

/-- Length of the outer parallel curve at distance `d` outside a convex body bounded by circular
arcs of radius `r` and total straight-segment boundary length `P`. -/
def outerParallelConvexLength (r d P : ℝ) : ℝ :=
  2 * Real.pi * (r + d) + P

/-- Ideal ropelength lower bound `4π + 2Q` for a `Q`-valent link parallel (`d = 1`) to the
convex hull around `Q` tangent unit-radius (`r = 1`) disks (`P = 2Q`). -/
def idealLinkRopelength (Q : ℕ) : ℝ :=
  4 * Real.pi + 2 * (Q : ℝ)

theorem idealLinkRopelength_eq_outerParallel (Q : ℕ) :
    idealLinkRopelength Q = outerParallelConvexLength 1 1 (2 * (Q : ℝ)) := by
  simp only [idealLinkRopelength, outerParallelConvexLength]
  ring

@[simp]
theorem idealLinkRopelength_two : idealLinkRopelength 2 = 4 * Real.pi + 4 := by
  simp only [idealLinkRopelength]; norm_num

@[simp]
theorem idealLinkRopelength_three : idealLinkRopelength 3 = 4 * Real.pi + 6 := by
  simp only [idealLinkRopelength]; norm_num

@[simp]
theorem idealLinkRopelength_four : idealLinkRopelength 4 = 4 * Real.pi + 8 := by
  simp only [idealLinkRopelength]; norm_num

/-- Total ropelength lower bound for an `L × L` square-lattice chainmail network obtained by
summing `idealLinkRopelength` over all `L^2` links. -/
def squareGridRopelengthBound (L : ℕ) : ℝ :=
  ∑ p : Fin L × Fin L, idealLinkRopelength (squareGridValence L p.1 p.2)

/-- Closed-form ropelength lower bound `4π L² + 8 L(L - 1)` for `2 ≤ L`. -/
theorem squareGridRopelengthBound_eq {L : ℕ} (hL : 2 ≤ L) :
    squareGridRopelengthBound L =
      4 * Real.pi * (L : ℝ) ^ 2 + 8 * (L : ℝ) * ((L : ℝ) - 1) := by
  simp only [squareGridRopelengthBound, idealLinkRopelength, squareGridValence_def, Nat.cast_add]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hsum : ∑ x : Fin L × Fin L, ((axisValence L x.1 : ℝ) + (axisValence L x.2 : ℝ)) =
      2 * (L : ℝ) * (2 * ((L : ℝ) - 1)) := by
    have h1 : ∀ a : Fin L, ∑ b : Fin L, ((axisValence L a : ℝ) + (axisValence L b : ℝ)) =
        (L : ℝ) * (axisValence L a : ℝ) + ∑ b : Fin L, (axisValence L b : ℝ) := by
      intro a
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [Fintype.sum_prod_type]
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    have hax : ∑ k : Fin L, (axisValence L k : ℝ) = 2 * ((L : ℝ) - 1) := by
      have hnat := sum_axisValence hL
      have hcast := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast [Nat.cast_sub (by omega : 1 ≤ L)] at hcast
      exact hcast
    rw [hax]
    ring
  rw [hsum]
  push_cast
  ring

/-- Valence-decomposition formula `(L - 2)² (4π + 8) + 4(L - 2)(4π + 6) + 4(4π + 4)`. -/
theorem squareGridRopelengthBound_eq_decomposition {L : ℕ} (hL : 2 ≤ L) :
    squareGridRopelengthBound L =
      ((L : ℝ) - 2) ^ 2 * (4 * Real.pi + 8) +
      4 * ((L : ℝ) - 2) * (4 * Real.pi + 6) +
      4 * (4 * Real.pi + 4) := by
  rw [squareGridRopelengthBound_eq hL]
  ring

/-- Summing per-link ropelength lower bounds across the `L × L` lattice yields the total lower
bound `squareGridRopelengthBound L`. -/
theorem squareGridRopelengthBound_le_sum {L : ℕ} (ropelength : Fin L × Fin L → ℝ)
    (hbound : ∀ p : Fin L × Fin L,
      idealLinkRopelength (squareGridValence L p.1 p.2) ≤ ropelength p) :
    squareGridRopelengthBound L ≤ ∑ p : Fin L × Fin L, ropelength p :=
  Finset.sum_le_sum fun p _ ↦ hbound p

/-- Numerical check for `L = 3` (`3 × 3 = 9` links): lower bound is `36π + 48 ≈ 161.1`. -/
theorem squareGridRopelengthBound_three_bounds :
    161.0 < squareGridRopelengthBound 3 ∧ squareGridRopelengthBound 3 < 161.2 := by
  rw [squareGridRopelengthBound_eq (by decide : 2 ≤ 3)]
  have hpi1 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi2 : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  norm_num at *
  constructor <;> linarith

/-- Numerical check for `L = 4` (`4 × 4 = 16` links): lower bound is `64π + 96 ≈ 297.1`. -/
theorem squareGridRopelengthBound_four_bounds :
    297.0 < squareGridRopelengthBound 4 ∧ squareGridRopelengthBound 4 < 297.2 := by
  rw [squareGridRopelengthBound_eq (by decide : 2 ≤ 4)]
  have hpi1 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi2 : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  norm_num at *
  constructor <;> linarith

/-- Numerical check for `L = 5` (`5 × 5 = 25` links): lower bound is `100π + 160 ≈ 474.2`. -/
theorem squareGridRopelengthBound_five_bounds :
    474.1 < squareGridRopelengthBound 5 ∧ squareGridRopelengthBound 5 < 474.3 := by
  rw [squareGridRopelengthBound_eq (by decide : 2 ≤ 5)]
  have hpi1 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi2 : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  norm_num at *
  constructor <;> linarith

/-! ### Geometric Convex-Hull Bridge and Exact Attainment (`Q = 2, 3, 4`) -/

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private noncomputable def hullBody {m : ℕ} [NeZero m] (v : Fin m → ℝ²) : ConvexBody ℝ² :=
  ⟨convexHull ℝ (Set.range v), convex_convexHull ℝ (Set.range v),
    (Set.finite_range v).isCompact.convexHull, (Set.range_nonempty v).convexHull⟩

private lemma mem_hullBody {m : ℕ} [NeZero m] (v : Fin m → ℝ²) (i : Fin m) :
    v i ∈ hullBody v :=
  subset_convexHull ℝ (Set.range v) ⟨i, rfl⟩

private lemma hullBody_add_two_unitBall_perim_eq {m : ℕ} [NeZero m] (v : Fin m → ℝ²)
    (hperim : (hullBody v).planarPerimeter = (2 : ℝ) * m) :
    (hullBody v + (2 : ℝ) • ConvexBody.unitBall 2).planarPerimeter =
      idealLinkRopelength m ∧
    (μHE[1] (frontier ((hullBody v + (2 : ℝ) • ConvexBody.unitBall 2 :
      ConvexBody ℝ²) : Set ℝ²))).toReal = idealLinkRopelength m := by
  have h1 : (hullBody v + (2 : ℝ) • ConvexBody.unitBall 2).planarPerimeter =
      idealLinkRopelength m := by
    rw [ConvexBody.planarPerimeter_add_smul_unitBall _ (by norm_num), hperim, idealLinkRopelength]
    ring
  have h2 : (μHE[1] (frontier ((hullBody v + (2 : ℝ) • ConvexBody.unitBall 2 :
      ConvexBody ℝ²) : Set ℝ²))).toReal = idealLinkRopelength m := by
    rw [← ConvexBody.planarPerimeter_eq_hausdorffMeasure_frontier_toReal _
      (ConvexBody.interior_add_smul_unitBall_nonempty _ (by norm_num))]
    exact h1
  exact ⟨h1, h2⟩

private noncomputable def pt2 (x y : ℝ) : ℝ² := toLp 2 ![x, y]

private lemma dist_pt2_sq (x₁ y₁ x₂ y₂ : ℝ) :
    dist (pt2 x₁ y₁) (pt2 x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [pt2, Real.norm_eq_abs, sq_abs]

private lemma dist_pt2_eq {x₁ y₁ x₂ y₂ d : ℝ} (_hd : 0 ≤ d)
    (h : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = d ^ 2) : dist (pt2 x₁ y₁) (pt2 x₂ y₂) = d := by
  have hsq : dist (pt2 x₁ y₁) (pt2 x₂ y₂) ^ 2 = d ^ 2 := by rw [dist_pt2_sq, h]
  nlinarith [dist_nonneg (x := pt2 x₁ y₁) (y := pt2 x₂ y₂)]

private lemma dist_pt2_ge {x₁ y₁ x₂ y₂ d : ℝ} (_hd : 0 ≤ d)
    (h : d ^ 2 ≤ (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) : d ≤ dist (pt2 x₁ y₁) (pt2 x₂ y₂) := by
  have hsq : d ^ 2 ≤ dist (pt2 x₁ y₁) (pt2 x₂ y₂) ^ 2 := by rw [dist_pt2_sq]; exact h
  nlinarith [dist_nonneg (x := pt2 x₁ y₁) (y := pt2 x₂ y₂)]

private noncomputable def centersTwo : Fin 2 → ℝ² :=
  ![pt2 0 0, pt2 2 0]

private noncomputable def centersThree : Fin 3 → ℝ² :=
  ![pt2 0 0, pt2 2 0, pt2 1 (Real.sqrt 3)]

private noncomputable def centersFour : Fin 4 → ℝ² :=
  ![pt2 0 0, pt2 2 0, pt2 2 2, pt2 0 2]

private lemma centersTwo_pairwise :
    Pairwise (fun i j ↦ 2 ≤ dist (centersTwo i) (centersTwo j)) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact dist_pt2_ge (by norm_num) (by norm_num)
  · exact dist_pt2_ge (by norm_num) (by norm_num)
  · exact absurd rfl hij

private lemma centersThree_pairwise :
    Pairwise (fun i j ↦ 2 ≤ dist (centersThree i) (centersThree j)) := by
  intro i j hij
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : (0 - 1 : ℝ) ^ 2 + (0 - Real.sqrt 3) ^ 2 = 2 ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt 3)]
  have hsq' : (1 - 0 : ℝ) ^ 2 + (Real.sqrt 3 - 0) ^ 2 = 2 ^ 2 := by linarith
  have hsq2 : (2 - 1 : ℝ) ^ 2 + (0 - Real.sqrt 3) ^ 2 = 2 ^ 2 := by linarith
  have hsq2' : (1 - 2 : ℝ) ^ 2 + (Real.sqrt 3 - 0) ^ 2 = 2 ^ 2 := by linarith
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  · exact dist_pt2_ge (by norm_num) (by norm_num)
  · exact dist_pt2_ge (by norm_num) hsq.ge
  · exact dist_pt2_ge (by norm_num) (by norm_num)
  · exact dist_pt2_ge (by norm_num) hsq2.ge
  · exact dist_pt2_ge (by norm_num) hsq'.ge
  · exact dist_pt2_ge (by norm_num) hsq2'.ge

private lemma centersFour_pairwise :
    Pairwise (fun i j ↦ 2 ≤ dist (centersFour i) (centersFour j)) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals exact dist_pt2_ge (by norm_num) (by norm_num)

/-- Steiner's parallel-body perimeter `(K + 2 B²).planarPerimeter` equals
`outerParallelConvexLength 1 1 K.planarPerimeter` (`r = 1` disk radius, `d = 1` tube radius). -/
theorem outerParallelConvexLength_eq_planarPerimeter (K : ConvexBody ℝ²) :
    outerParallelConvexLength 1 1 K.planarPerimeter =
      (K + (2 : ℝ) • ConvexBody.unitBall 2).planarPerimeter := by
  rw [outerParallelConvexLength, ConvexBody.planarPerimeter_add_smul_unitBall K (by norm_num)]
  ring

/-- Every outer radius-`2` parallel body of a planar convex body `K` enclosing `2 ≤ Q ≤ 4`
unit-disk centers at pairwise distance `≥ 2` has planar perimeter at least `idealLinkRopelength Q =
4π + 2Q`. -/
theorem idealLinkRopelength_le_planarPerimeter_add_two_unitBall
    {K : ConvexBody ℝ²} {Q : ℕ} (hQ2 : 2 ≤ Q) (hQ4 : Q ≤ 4) (p : Fin Q → ℝ²)
    (hdist : Pairwise (fun i j ↦ 2 ≤ dist (p i) (p j))) (hp : ∀ i, p i ∈ K) :
    idealLinkRopelength Q ≤ (K + (2 : ℝ) • ConvexBody.unitBall 2).planarPerimeter := by
  rw [idealLinkRopelength]
  exact ConvexBody.four_pi_add_two_mul_le_planarPerimeter_add_two_unitBall hQ2 hQ4 p hdist hp

/-- Same lower bound `idealLinkRopelength Q ≤ (μHE[1] (frontier (K + 2 B²))).toReal` in terms of
`1`-dimensional Euclidean Hausdorff measure. -/
theorem idealLinkRopelength_le_hausdorffMeasure_frontier_add_two_unitBall
    {K : ConvexBody ℝ²} {Q : ℕ} (hQ2 : 2 ≤ Q) (hQ4 : Q ≤ 4) (p : Fin Q → ℝ²)
    (hdist : Pairwise (fun i j ↦ 2 ≤ dist (p i) (p j))) (hp : ∀ i, p i ∈ K) :
    idealLinkRopelength Q ≤
      (μHE[1] (frontier ((K + (2 : ℝ) • ConvexBody.unitBall 2 :
        ConvexBody ℝ²) : Set ℝ²))).toReal := by
  rw [idealLinkRopelength]
  exact ConvexBody.four_pi_add_two_mul_le_hausdorffMeasure_frontier_add_two_unitBall
    hQ2 hQ4 p hdist hp

/-- **Exact attainment for `Q = 2` (stadium curve, length `4π + 4`)**: the outer radius-`2`
parallel body of two tangent unit-disk centers at distance `2` attains `idealLinkRopelength 2`
for both planar perimeter and `1`-dimensional boundary Hausdorff measure. -/
theorem idealLinkRopelength_two_attained :
    ∃ (K : ConvexBody ℝ²) (p : Fin 2 → ℝ²),
      Pairwise (fun i j ↦ 2 ≤ dist (p i) (p j)) ∧ (∀ i, p i ∈ K) ∧
        (K + (2 : ℝ) • ConvexBody.unitBall 2).planarPerimeter = idealLinkRopelength 2 ∧
        (μHE[1] (frontier ((K + (2 : ℝ) • ConvexBody.unitBall 2 :
          ConvexBody ℝ²) : Set ℝ²))).toReal = idealLinkRopelength 2 := by
  refine ⟨hullBody centersTwo, centersTwo, centersTwo_pairwise, mem_hullBody centersTwo, ?_⟩
  have hle : (hullBody centersTwo).planarPerimeter ≤ (2 : ℝ) * (2 : ℕ) := by
    have hpoly := ConvexBody.planarPerimeter_convexHull_le_sum centersTwo
    have hsum : ∑ i : Fin 2, dist (centersTwo i) (centersTwo (i + 1)) = 4 := by
      rw [Fin.sum_univ_two]
      have h01 : dist (centersTwo 0) (centersTwo 1) = 2 :=
        dist_pt2_eq (by norm_num) (by norm_num)
      have h10 : dist (centersTwo 1) (centersTwo 0) = 2 := by rw [dist_comm, h01]
      change dist (centersTwo 0) (centersTwo 1) + dist (centersTwo 1) (centersTwo 0) = 4
      linarith
    have hperim : (hullBody centersTwo).planarPerimeter ≤ 4 := hpoly.trans_eq hsum
    norm_num; exact hperim
  have hge : (2 : ℝ) * (2 : ℕ) ≤ (hullBody centersTwo).planarPerimeter := by
    have h := ConvexBody.two_mul_le_planarPerimeter_of_fin_two
      centersTwo centersTwo_pairwise (mem_hullBody centersTwo)
    norm_num at h ⊢; exact h
  exact hullBody_add_two_unitBall_perim_eq centersTwo (le_antisymm hle hge)

/-- **Exact attainment for `Q = 3` (rounded equilateral triangle, length `4π + 6`)**: the outer
radius-`2` parallel body of three mutually tangent unit-disk centers attains `idealLinkRopelength 3`
for both planar perimeter and `1`-dimensional boundary Hausdorff measure. -/
theorem idealLinkRopelength_three_attained :
    ∃ (K : ConvexBody ℝ²) (p : Fin 3 → ℝ²),
      Pairwise (fun i j ↦ 2 ≤ dist (p i) (p j)) ∧ (∀ i, p i ∈ K) ∧
        (K + (2 : ℝ) • ConvexBody.unitBall 2).planarPerimeter = idealLinkRopelength 3 ∧
        (μHE[1] (frontier ((K + (2 : ℝ) • ConvexBody.unitBall 2 :
          ConvexBody ℝ²) : Set ℝ²))).toReal = idealLinkRopelength 3 := by
  refine ⟨hullBody centersThree, centersThree, centersThree_pairwise,
    mem_hullBody centersThree, ?_⟩
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hle : (hullBody centersThree).planarPerimeter ≤ (2 : ℝ) * (3 : ℕ) := by
    have hpoly := ConvexBody.planarPerimeter_convexHull_le_sum centersThree
    have h01 : dist (centersThree 0) (centersThree 1) = 2 :=
      dist_pt2_eq (by norm_num) (by norm_num)
    have h12 : dist (centersThree 1) (centersThree 2) = 2 :=
      dist_pt2_eq (by norm_num) (by linarith)
    have h20 : dist (centersThree 2) (centersThree 0) = 2 :=
      dist_pt2_eq (by norm_num) (by linarith)
    have hsum : ∑ i : Fin 3, dist (centersThree i) (centersThree (i + 1)) = 6 := by
      rw [Fin.sum_univ_three]
      change dist (centersThree 0) (centersThree 1) +
        dist (centersThree 1) (centersThree 2) +
        dist (centersThree 2) (centersThree 0) = 6
      linarith
    have hperim : (hullBody centersThree).planarPerimeter ≤ 6 := hpoly.trans_eq hsum
    norm_num; exact hperim
  have hge : (2 : ℝ) * (3 : ℕ) ≤ (hullBody centersThree).planarPerimeter := by
    have h := ConvexBody.three_mul_le_planarPerimeter_of_fin_three
      centersThree centersThree_pairwise (mem_hullBody centersThree)
    norm_num at h ⊢; exact h
  exact hullBody_add_two_unitBall_perim_eq centersThree (le_antisymm hle hge)

/-- **Exact attainment for `Q = 4` (rounded square, length `4π + 8`)**: the outer radius-`2`
parallel body of four square-arranged unit-disk centers attains `idealLinkRopelength 4` for both
planar perimeter and `1`-dimensional boundary Hausdorff measure. -/
theorem idealLinkRopelength_four_attained :
    ∃ (K : ConvexBody ℝ²) (p : Fin 4 → ℝ²),
      Pairwise (fun i j ↦ 2 ≤ dist (p i) (p j)) ∧ (∀ i, p i ∈ K) ∧
        (K + (2 : ℝ) • ConvexBody.unitBall 2).planarPerimeter = idealLinkRopelength 4 ∧
        (μHE[1] (frontier ((K + (2 : ℝ) • ConvexBody.unitBall 2 :
          ConvexBody ℝ²) : Set ℝ²))).toReal = idealLinkRopelength 4 := by
  refine ⟨hullBody centersFour, centersFour, centersFour_pairwise, mem_hullBody centersFour, ?_⟩
  have hle : (hullBody centersFour).planarPerimeter ≤ (2 : ℝ) * (4 : ℕ) := by
    have hpoly := ConvexBody.planarPerimeter_convexHull_le_sum centersFour
    have h01 : dist (centersFour 0) (centersFour 1) = 2 :=
      dist_pt2_eq (by norm_num) (by norm_num)
    have h12 : dist (centersFour 1) (centersFour 2) = 2 :=
      dist_pt2_eq (by norm_num) (by norm_num)
    have h23 : dist (centersFour 2) (centersFour 3) = 2 :=
      dist_pt2_eq (by norm_num) (by norm_num)
    have h30 : dist (centersFour 3) (centersFour 0) = 2 :=
      dist_pt2_eq (by norm_num) (by norm_num)
    have hsum : ∑ i : Fin 4, dist (centersFour i) (centersFour (i + 1)) = 8 := by
      rw [Fin.sum_univ_four]
      change dist (centersFour 0) (centersFour 1) +
        dist (centersFour 1) (centersFour 2) +
        dist (centersFour 2) (centersFour 3) +
        dist (centersFour 3) (centersFour 0) = 8
      linarith
    have hperim : (hullBody centersFour).planarPerimeter ≤ 8 := hpoly.trans_eq hsum
    norm_num; exact hperim
  have hge : (2 : ℝ) * (4 : ℕ) ≤ (hullBody centersFour).planarPerimeter := by
    have h := ConvexBody.four_mul_le_planarPerimeter_of_fin_four
      centersFour centersFour_pairwise (mem_hullBody centersFour)
    norm_num at h ⊢; exact h
  exact hullBody_add_two_unitBall_perim_eq centersFour (le_antisymm hle hge)

/-- Total planar-perimeter lower bound for an `L × L` (`2 ≤ L`) square-lattice chainmail
network where each link `(i, j)` encloses `squareGridValence L i j` unit-disk neighbor centers at
pairwise distance `≥ 2`. -/
theorem squareGridRopelengthBound_le_sum_planarPerimeter {L : ℕ} (hL : 2 ≤ L)
    (K : Fin L × Fin L → ConvexBody ℝ²)
    (centers : ∀ p : Fin L × Fin L, Fin (squareGridValence L p.1 p.2) → ℝ²)
    (hdist : ∀ p, Pairwise (fun i j ↦ 2 ≤ dist (centers p i) (centers p j)))
    (hmem : ∀ p i, centers p i ∈ K p) :
    squareGridRopelengthBound L ≤
      ∑ p : Fin L × Fin L, (K p + (2 : ℝ) • ConvexBody.unitBall 2).planarPerimeter := by
  refine squareGridRopelengthBound_le_sum _ fun p ↦ ?_
  have hb := squareGridValence_bounds hL p.1 p.2
  exact idealLinkRopelength_le_planarPerimeter_add_two_unitBall
    hb.1 hb.2 (centers p) (hdist p) (hmem p)

/-- Same lattice-wide lower bound expressed directly in terms of `1`-dimensional Euclidean
Hausdorff measure `μHE[1]` on the boundary of each outer parallel body `K p + 2 • unitBall 2`. -/
theorem squareGridRopelengthBound_le_sum_hausdorffMeasure {L : ℕ} (hL : 2 ≤ L)
    (K : Fin L × Fin L → ConvexBody ℝ²)
    (centers : ∀ p : Fin L × Fin L, Fin (squareGridValence L p.1 p.2) → ℝ²)
    (hdist : ∀ p, Pairwise (fun i j ↦ 2 ≤ dist (centers p i) (centers p j)))
    (hmem : ∀ p i, centers p i ∈ K p) :
    squareGridRopelengthBound L ≤
      ∑ p : Fin L × Fin L,
        (μHE[1] (frontier ((K p + (2 : ℝ) • ConvexBody.unitBall 2 :
          ConvexBody ℝ²) : Set ℝ²))).toReal := by
  refine squareGridRopelengthBound_le_sum _ fun p ↦ ?_
  have hb := squareGridValence_bounds hL p.1 p.2
  exact idealLinkRopelength_le_hausdorffMeasure_frontier_add_two_unitBall
    hb.1 hb.2 (centers p) (hdist p) (hmem p)

/-- For every `2 ≤ L`, the `L × L` lattice lower bound `squareGridRopelengthBound L` is
simultaneously attained by assigning the optimal `Q`-center convex hull (`Q ∈ {2, 3, 4}`) to
each lattice site. -/
theorem squareGridRopelengthBound_attained {L : ℕ} (hL : 2 ≤ L) :
    ∃ (K : Fin L × Fin L → ConvexBody ℝ²)
      (centers : ∀ p : Fin L × Fin L, Fin (squareGridValence L p.1 p.2) → ℝ²),
      (∀ p, Pairwise (fun i j ↦ 2 ≤ dist (centers p i) (centers p j))) ∧
      (∀ p i, centers p i ∈ K p) ∧
      (∑ p : Fin L × Fin L, (K p + (2 : ℝ) • ConvexBody.unitBall 2).planarPerimeter =
        squareGridRopelengthBound L) ∧
      (∑ p : Fin L × Fin L,
        (μHE[1] (frontier ((K p + (2 : ℝ) • ConvexBody.unitBall 2 :
          ConvexBody ℝ²) : Set ℝ²))).toReal = squareGridRopelengthBound L) := by
  classical
  have hsite : ∀ p : Fin L × Fin L, ∃ (Kp : ConvexBody ℝ²)
      (cp : Fin (squareGridValence L p.1 p.2) → ℝ²),
      Pairwise (fun i j ↦ 2 ≤ dist (cp i) (cp j)) ∧ (∀ i, cp i ∈ Kp) ∧
        (Kp + (2 : ℝ) • ConvexBody.unitBall 2).planarPerimeter =
          idealLinkRopelength (squareGridValence L p.1 p.2) ∧
        (μHE[1] (frontier ((Kp + (2 : ℝ) • ConvexBody.unitBall 2 :
          ConvexBody ℝ²) : Set ℝ²))).toReal =
          idealLinkRopelength (squareGridValence L p.1 p.2) := by
    intro p
    have hb := squareGridValence_bounds hL p.1 p.2
    rcases (by omega : squareGridValence L p.1 p.2 = 2 ∨ squareGridValence L p.1 p.2 = 3 ∨
        squareGridValence L p.1 p.2 = 4) with hq | hq | hq <;>
      rw [hq]
    · exact idealLinkRopelength_two_attained
    · exact idealLinkRopelength_three_attained
    · exact idealLinkRopelength_four_attained
  choose K centers hdist hmem hp1 hp2 using hsite
  refine ⟨K, centers, hdist, hmem, ?_, ?_⟩
  · simp_rw [hp1]; rfl
  · simp_rw [hp2]; rfl

/-! ### Appendix: Untwisted Polycatenane Ropelength and Twist Degree -/

/-- Ideal untwisted `M`-loop circular polycatenane ropelength `M(4π + 4)`. -/
def untwistedPolycatenaneRopelength (M : ℕ) : ℝ :=
  (M : ℝ) * idealLinkRopelength 2

theorem untwistedPolycatenaneRopelength_eq (M : ℕ) :
    untwistedPolycatenaneRopelength M = (M : ℝ) * (4 * Real.pi + 4) := by
  simp [untwistedPolycatenaneRopelength]

/-- `M` copies of the optimal stadium parallel body around two tangent unit-disk centers realize
the untwisted polycatenane total ropelength `M(4π + 4)`. -/
theorem untwistedPolycatenaneRopelength_attained (M : ℕ) :
    ∃ K : ConvexBody ℝ²,
      (M : ℝ) * (K + (2 : ℝ) • ConvexBody.unitBall 2).planarPerimeter =
        untwistedPolycatenaneRopelength M ∧
      (M : ℝ) * (μHE[1] (frontier ((K + (2 : ℝ) • ConvexBody.unitBall 2 :
        ConvexBody ℝ²) : Set ℝ²))).toReal = untwistedPolycatenaneRopelength M := by
  obtain ⟨K, _, _, _, h1, h2⟩ := idealLinkRopelength_two_attained
  exact ⟨K, by rw [h1, untwistedPolycatenaneRopelength],
    by rw [h2, untwistedPolycatenaneRopelength]⟩

/-- Degree of twist `N_tw / (M / 2)` for an `M`-loop polycatenane with `N_tw` twisted pairs. -/
def polycatenaneTwistFraction (M Ntw : ℕ) : ℝ :=
  (Ntw : ℝ) / ((M : ℝ) / 2)

theorem polycatenaneTwistFraction_mem_Icc {M Ntw : ℕ} (hM : 0 < M) (hN : 2 * Ntw ≤ M) :
    0 ≤ polycatenaneTwistFraction M Ntw ∧ polycatenaneTwistFraction M Ntw ≤ 1 := by
  have hMpos : (0 : ℝ) < (M : ℝ) / 2 := by positivity
  have hNle : (Ntw : ℝ) ≤ (M : ℝ) / 2 := by
    have hcast : (2 : ℝ) * (Ntw : ℝ) ≤ (M : ℝ) := by exact_mod_cast hN
    linarith
  refine ⟨by rw [polycatenaneTwistFraction]; positivity, ?_⟩
  rw [polycatenaneTwistFraction, div_le_one hMpos]
  exact hNle

/-- Asymptotic envelope `1 + 2 / M` for maximally twisted `M`-loop excess ropelength ratio,
strictly decreasing to `1`. -/
def polycatenaneExcessAsymptotic (M : ℕ) : ℝ :=
  1 + 2 / (M : ℝ)

theorem polycatenaneExcessAsymptotic_gt_one {M : ℕ} (hM : 0 < M) :
    1 < polycatenaneExcessAsymptotic M := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  simp only [polycatenaneExcessAsymptotic]
  linarith [div_pos (by norm_num : (0 : ℝ) < 2) hMpos]

theorem polycatenaneExcessAsymptotic_strictAnti {M : ℕ} (hM : 0 < M) :
    polycatenaneExcessAsymptotic (M + 1) < polycatenaneExcessAsymptotic M := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  simp only [polycatenaneExcessAsymptotic]
  have hlt : (2 : ℝ) / ((M : ℝ) + 1) < 2 / (M : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hMpos]
    linarith
  push_cast
  linarith

end

end Papers.arxiv_2406_13590
