module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishikesh Gajjala, Jayanth Ravi, "Improved
   upper bounds for the Heilbronn's Problem for $k$-gons", arXiv:2405.12945 (v1),
   https://arxiv.org/abs/2405.12945. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Heilbronn.Defs
public import PaperLib.Geometry.Convex.Heilbronn.Equipartition
public import PaperLib.Geometry.Convex.Heilbronn.Extremal
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.LiminfLimsup

import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2405_12945.GridConstructions

/-!
# Upper Bounds for Heilbronn's Quadrilateral Problem

Pigeonhole subdivision reductions, exact six-point extremal values via central rectangle symmetry,
equal-area convex polygon bisection, iterated dyadic halving, quantitative $O(n^{-3/2})$ bounds,
unconditional $2 / n + o(1 / n)$ asymptotics, and nine-point conditional consequences for
Heilbronn's quadrilateral problem ($k = 4$) on `EuclideanSpace ℝ (Fin 2)`, formalized under
standard Lean axioms:

1. **Four-point pigeonhole subdivision and trivial $3 / (n - 3)$ bound**:
   `heilbronnRect_four_le_inv_floor_mul` specializes strip subdivision to $k = 4$, and
   `heilbronnRect_four_trivial_le` / `heilbronnSquare_four_trivial_le` deduce the baseline bound
   $\Delta_4(n) \le \Delta_4'(n) \le \frac{3}{n - 3}$ for $n \ge 4$.
2. **Central symmetry of unit rectangles and $\Delta_4'(6) = 1 / 2$**:
   `rectangleCenter d` marks the midpoint $(\frac{1}{2} d, \frac{1}{2} d^{-1})$ of
   $[0, d] \times [0, d^{-1}]$. Central reflection $(x, y) \mapsto (d - x, d^{-1} - y)$ proves
   that every oriented line through `rectangleCenter d` bisects `unitRectangle d` into two convex
   regions of area $1 / 2$ (`volumeReal_unitRectangle_inter_orientedHalfPlane_center`). Extending
   the segment from an arbitrary point $P \in \mathcal{P}$ to `rectangleCenter d` into a line and
   applying the pigeonhole principle to the remaining five points yields
   `heilbronnRect_four_six_le_one_half`, which combines with
   `one_half_le_heilbronnRect_four_six` to establish
   $\Delta_4(6) = \Delta_4'(6) = \Delta_4''(6) = 1 / 2$.
3. **Five-stride pigeonhole corollary**:
   `heilbronnRect_four_le_two_point_five_div` and `heilbronnSquare_four_le_two_point_five_div`
   establish $\Delta_4(n) \le \Delta_4'(n) \le \frac{1}{2} \lfloor \frac{n - 1}{5} \rfloor^{-1}
   \le \frac{5 / 2}{n - 5}$ for all $n \ge 6$.
4. **Equal-area polygon bisection and point-halving**:
   `exists_polytope_bisect_through_point`, `exists_convex_bisect_through_point`,
   `exists_polytope_halving_points`, and `exists_convex_halving_points` bisect convex polygons
   (`Convex.IsPolytope`) and bounded convex sets through a chosen point while retaining at least
   $2^{i - 1} \beta + 2$ of $2^i \beta + 2$ points.
5. **Iterated dyadic halving and exact dyadic upper bounds**:
   `exists_polytope_dyadic_halving_four`, `exists_convex_dyadic_halving_four`,
   `heilbronnConvex_four_dyadic_le`, and `heilbronnSquare_le_heilbronnRect_four_dyadic_le` prove
   $\Delta_4(n) \le \Delta_4'(n) \le \Delta_4''(n) \le 2^{-(s - 1)} = \frac{2}{n - 2}$ for
   $n = 2^s + 2$ ($s > 0$).
6. **Quantitative $O(n^{-3/2})$, little-$o(1 / n)$ asymptotics, and nine-point conditional bound**:
   `heilbronnConvex_four_le_two_div_add_rpow`, `heilbronnRect_four_le_two_div_add_rpow`, and
   `heilbronnSquare_four_le_two_div_add_rpow` prove explicit $2 / n + O(n^{-3/2})$ bounds for
   $n \ge 50$, yielding `exists_isLittleO_heilbronnSquare_four`,
   `exists_isLittleO_heilbronnRect_four`, `exists_isLittleO_heilbronnConvex_four`,
   `limsup_mul_heilbronnSquare_four_le`, `limsup_mul_heilbronnConvex_four_le`, and the conditional
   bound `heilbronnSquare_four_le_of_ninePointConjecture`.

## Main declarations

* `Papers.arxiv_2405_12945.heilbronnRect_four_le_inv_floor_mul`,
  `Papers.arxiv_2405_12945.heilbronnRect_four_trivial_le`,
  `Papers.arxiv_2405_12945.heilbronnSquare_four_trivial_le`.
* `Papers.arxiv_2405_12945.rectangleCenter`,
  `Papers.arxiv_2405_12945.volumeReal_unitRectangle_inter_orientedHalfPlane_center`,
  `Papers.arxiv_2405_12945.heilbronnRect_four_six_le_one_half`,
  `Papers.arxiv_2405_12945.heilbronnRect_four_six_eq_one_half`,
  `Papers.arxiv_2405_12945.heilbronnSquare_four_six_eq_one_half`,
  `Papers.arxiv_2405_12945.heilbronnConvex_four_six_eq_one_half`.
* `Papers.arxiv_2405_12945.heilbronnRect_four_le_two_point_five_div`,
  `Papers.arxiv_2405_12945.heilbronnSquare_four_le_two_point_five_div`.
* `Papers.arxiv_2405_12945.exists_polytope_bisect_through_point`,
  `Papers.arxiv_2405_12945.exists_convex_bisect_through_point`,
  `Papers.arxiv_2405_12945.exists_polytope_halving_points`,
  `Papers.arxiv_2405_12945.exists_convex_halving_points`.
* `Papers.arxiv_2405_12945.exists_polytope_dyadic_halving_four`,
  `Papers.arxiv_2405_12945.exists_convex_dyadic_halving_four`,
  `Papers.arxiv_2405_12945.heilbronnConvex_four_dyadic_le`,
  `Papers.arxiv_2405_12945.heilbronnSquare_le_heilbronnRect_four_dyadic_le`.
* `Papers.arxiv_2405_12945.heilbronnConvex_four_le_two_div_add_rpow`,
  `Papers.arxiv_2405_12945.heilbronnRect_four_le_two_div_add_rpow`,
  `Papers.arxiv_2405_12945.heilbronnSquare_four_le_two_div_add_rpow`,
  `Papers.arxiv_2405_12945.exists_isLittleO_heilbronnSquare_four`,
  `Papers.arxiv_2405_12945.exists_isLittleO_heilbronnRect_four`,
  `Papers.arxiv_2405_12945.exists_isLittleO_heilbronnConvex_four`,
  `Papers.arxiv_2405_12945.limsup_mul_heilbronnSquare_four_le`,
  `Papers.arxiv_2405_12945.limsup_mul_heilbronnConvex_four_le`,
  `Papers.arxiv_2405_12945.heilbronnSquare_four_le_of_ninePointConjecture`.

## Source correspondence

* `text.tex` (`\label{thm1}`,
  lines 22--25 and 41--200, arXiv:2405.12945v1).

## Formalization Notes

* In `\label{6_result}` (`text.tex:89-97`), the chain
  $\Delta_4(n) \le \frac{1}{2} \lfloor \frac{n - 1}{5} \rfloor^{-1} \le \frac{2.5}{n - 5}$
  requires $n \ge 6$ (at $n = 4$, $\Delta_4(4) = 1$ while the right-hand side is $-5 / 2$); see
  `README.md#formalization-notes`.
* In the proof of the $2 / n + o(1 / n)$ corollary (`text.tex:151`), the step
  $\frac{2}{n' - 2} < \frac{2}{n' - 1}$ reverses the inequality for $n' > 2$; multiplying
  $\frac{2}{n' - 2}$ directly by the integer-division reciprocal bound
  $\lfloor (n - 1) / (n' - 1) \rfloor^{-1} \le (n' - 1) / (n - n' + 1)$ preserves the exact
  $2 / n + O(n^{-3/2})$ bound since $n' - 2 = 2^{\lceil i / 2 \rceil} \asymp \sqrt{n}$; see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2405_12945

open Asymptotics EuclideanGeometry Filter MeasureTheory Metric Set

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-! ### Four-Point Pigeonhole Subdivision and Baseline Bound -/

section PigeonholeFour

private lemma inv_floor_sub_one_div_le {n₀ n : ℕ} (hn₀ : 2 ≤ n₀) (hn : n₀ ≤ n) :
    (Int.floor (((n : ℝ) - 1) / ((n₀ : ℝ) - 1)) : ℝ)⁻¹ ≤
      ((n₀ : ℝ) - 1) / ((n : ℝ) - (n₀ : ℝ) + 1) := by
  have hn₀1_pos : (0 : ℝ) < (n₀ : ℝ) - 1 := by
    have h : (2 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hn₀
    linarith
  have hlt : ((n : ℝ) - 1) / ((n₀ : ℝ) - 1) - 1 <
      (Int.floor (((n : ℝ) - 1) / ((n₀ : ℝ) - 1)) : ℝ) :=
    Int.sub_one_lt_floor _
  have hmul : ((n : ℝ) - 1) - ((n₀ : ℝ) - 1) <
      (Int.floor (((n : ℝ) - 1) / ((n₀ : ℝ) - 1)) : ℝ) * ((n₀ : ℝ) - 1) := by
    have h1 := mul_lt_mul_of_pos_right hlt hn₀1_pos
    rwa [sub_mul, div_mul_cancel₀ _ hn₀1_pos.ne', one_mul] at h1
  have hmul_sub : (n : ℝ) - (n₀ : ℝ) <
      (Int.floor (((n : ℝ) - 1) / ((n₀ : ℝ) - 1)) : ℝ) * ((n₀ : ℝ) - 1) := by
    linarith
  have hmul_int : (n : ℤ) - (n₀ : ℤ) <
      Int.floor (((n : ℝ) - 1) / ((n₀ : ℝ) - 1)) * ((n₀ : ℤ) - 1) := by
    exact_mod_cast hmul_sub
  have hle_real : (n : ℝ) - (n₀ : ℝ) + 1 ≤
      ((n₀ : ℝ) - 1) * (Int.floor (((n : ℝ) - 1) / ((n₀ : ℝ) - 1)) : ℝ) := by
    rw [mul_comm]
    exact_mod_cast (by omega :
      (n : ℤ) - (n₀ : ℤ) + 1 ≤ Int.floor (((n : ℝ) - 1) / ((n₀ : ℝ) - 1)) * ((n₀ : ℤ) - 1))
  have hden_pos : (0 : ℝ) < (n : ℝ) - (n₀ : ℝ) + 1 := by
    have hle : (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hfl_pos : (0 : ℝ) < (Int.floor (((n : ℝ) - 1) / ((n₀ : ℝ) - 1)) : ℝ) := by
    by_contra hle
    push Not at hle
    have hnp : (Int.floor (((n : ℝ) - 1) / ((n₀ : ℝ) - 1)) : ℝ) * ((n₀ : ℝ) - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle hn₀1_pos.le
    linarith
  rw [inv_eq_one_div, div_le_div_iff₀ hfl_pos hden_pos, one_mul]
  exact hle_real

private lemma floor_sub_one_div_pos {n₀ n : ℕ} (hn₀ : 2 ≤ n₀) (hn : n₀ ≤ n) :
    (0 : ℝ) < (Int.floor (((n : ℝ) - 1) / ((n₀ : ℝ) - 1)) : ℝ) := by
  have hn₀1_pos : (0 : ℝ) < (n₀ : ℝ) - 1 := by
    have h : (2 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hn₀
    linarith
  have hdiv : (1 : ℝ) ≤ ((n : ℝ) - 1) / ((n₀ : ℝ) - 1) := by
    rw [one_le_div hn₀1_pos]
    have h : (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hfl : (1 : ℤ) ≤ Int.floor (((n : ℝ) - 1) / ((n₀ : ℝ) - 1)) :=
    Int.le_floor.mpr (by exact_mod_cast hdiv)
  have hfl_r : (1 : ℝ) ≤ (Int.floor (((n : ℝ) - 1) / ((n₀ : ℝ) - 1)) : ℝ) := by
    exact_mod_cast hfl
  linarith

/-- Pigeonhole subdivision inequality for quadrilaterals in unit-area rectangles: for all integers
$4 \le n' \le n$,
$$\Delta_4'(n) \le \left\lfloor \frac{n - 1}{n' - 1} \right\rfloor^{-1} \Delta_4'(n').$$ -/
theorem heilbronnRect_four_le_inv_floor_mul {n' n : ℕ} (hn' : 4 ≤ n') (hn'n : n' ≤ n) :
    heilbronnRect 4 n ≤
      (Int.floor (((n : ℝ) - 1) / ((n' : ℝ) - 1)) : ℝ)⁻¹ * heilbronnRect 4 n' :=
  heilbronnRect_le_inv_floor_mul (by omega : 3 ≤ 4) hn' hn'n

/-- Baseline pigeonhole upper bound $\Delta_4'(n) \le \frac{3}{n - 3}$ for $n \ge 4$, obtained by
specializing `heilbronnRect_four_le_inv_floor_mul` to $n' = 4$. -/
theorem heilbronnRect_four_trivial_le {n : ℕ} (hn : 4 ≤ n) :
    heilbronnRect 4 n ≤ 3 / ((n : ℝ) - 3) := by
  have hsub := heilbronnRect_four_le_inv_floor_mul (n' := 4) le_rfl hn
  have hfl_pos := floor_sub_one_div_pos (n₀ := 4) (by omega) hn
  have hinv := inv_floor_sub_one_div_le (n₀ := 4) (by omega) hn
  have h1 : heilbronnRect 4 4 ≤ 1 := heilbronnRect_le_one 4 4
  calc
    heilbronnRect 4 n
        ≤ (Int.floor (((n : ℝ) - 1) / (((4 : ℕ) : ℝ) - 1)) : ℝ)⁻¹ * heilbronnRect 4 4 := hsub
    _ ≤ (Int.floor (((n : ℝ) - 1) / (((4 : ℕ) : ℝ) - 1)) : ℝ)⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hfl_pos.le)
    _ ≤ (((4 : ℕ) : ℝ) - 1) / ((n : ℝ) - ((4 : ℕ) : ℝ) + 1) := by
      rw [mul_one]; exact hinv
    _ = 3 / ((n : ℝ) - 3) := by norm_num; ring

/-- Baseline pigeonhole upper bound $\Delta_4(n) \le \frac{3}{n - 3}$ on the unit square for
$n \ge 4$. -/
theorem heilbronnSquare_four_trivial_le {n : ℕ} (hn : 4 ≤ n) :
    heilbronnSquare 4 n ≤ 3 / ((n : ℝ) - 3) :=
  (heilbronnSquare_le_heilbronnRect 4 n).trans (heilbronnRect_four_trivial_le hn)

end PigeonholeFour

/-! ### Central Symmetry of Unit Rectangles and Exact Six-Point Value -/

section SixVertexExact

/-- The geometric center $(\frac{1}{2} d, \frac{1}{2} d^{-1})$ of the unit-area axis-aligned
rectangle $[0, d] \times [0, d^{-1}]$. -/
noncomputable def rectangleCenter (d : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarPoint (d / 2) (d⁻¹ / 2)

/-- Definitional unfolding of `Papers.arxiv_2405_12945.rectangleCenter`. -/
theorem rectangleCenter_def (d : ℝ) :
    rectangleCenter d = planarPoint (d / 2) (d⁻¹ / 2) := by
  rfl

/-- Zeroth coordinate of `Papers.arxiv_2405_12945.rectangleCenter`. -/
@[simp, grind =]
theorem rectangleCenter_apply_zero (d : ℝ) : rectangleCenter d 0 = d / 2 :=
  planarPoint_apply_zero (d / 2) (d⁻¹ / 2)

/-- First coordinate of `Papers.arxiv_2405_12945.rectangleCenter`. -/
@[simp, grind =]
theorem rectangleCenter_apply_one (d : ℝ) : rectangleCenter d 1 = d⁻¹ / 2 :=
  planarPoint_apply_one (d / 2) (d⁻¹ / 2)

/-- For $d > 0$, `rectangleCenter d` belongs to `unitRectangle d`. -/
theorem rectangleCenter_mem_unitRectangle {d : ℝ} (hd : 0 < d) :
    rectangleCenter d ∈ unitRectangle d := by
  have hd_inv : 0 < d⁻¹ := inv_pos.mpr hd
  rw [mem_unitRectangle_iff, rectangleCenter_apply_zero, rectangleCenter_apply_one]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private noncomputable def reflectCenter (d : ℝ) (x : E2) : E2 :=
  -x + (2 : ℝ) • rectangleCenter d

private lemma reflectCenter_apply_zero (d : ℝ) (x : E2) :
    reflectCenter d x 0 = d - x 0 := by
  simp [reflectCenter]
  ring

private lemma reflectCenter_apply_one (d : ℝ) (x : E2) :
    reflectCenter d x 1 = d⁻¹ - x 1 := by
  simp [reflectCenter]
  ring

private lemma reflectCenter_mem_unitRectangle_iff {d : ℝ} {x : E2} :
    reflectCenter d x ∈ unitRectangle d ↔ x ∈ unitRectangle d := by
  rw [mem_unitRectangle_iff, mem_unitRectangle_iff, reflectCenter_apply_zero,
    reflectCenter_apply_one, mem_Icc, mem_Icc, mem_Icc, mem_Icc]
  constructor <;> rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma reflectCenter_mem_orientedHalfPlanePos_iff (d θ : ℝ) (x : E2) :
    reflectCenter d x ∈ orientedHalfPlanePos (rectangleCenter d) θ ↔
      x ∈ orientedHalfPlaneNeg (rectangleCenter d) θ := by
  rw [mem_orientedHalfPlanePos_iff, mem_orientedHalfPlaneNeg_iff]
  have hsub : reflectCenter d x - rectangleCenter d = -(x - rectangleCenter d) := by
    ext i
    fin_cases i <;> simp [reflectCenter] <;> ring
  rw [hsub, inner_neg_left]
  exact neg_nonneg

private lemma preimage_reflectCenter_volume (d : ℝ) (S : Set E2) :
    volume (reflectCenter d ⁻¹' S) = volume S := by
  have hinv : ∀ x : E2, reflectCenter d (reflectCenter d x) = x := fun x ↦ by
    simp [reflectCenter]
  have himg : reflectCenter d ⁻¹' S =
      (fun y : E2 ↦ y + (2 : ℝ) • rectangleCenter d) ''
        (((-1 : ℝ) • (LinearMap.id : E2 →ₗ[ℝ] E2)) '' S) := by
    ext x
    simp only [mem_preimage, mem_image, neg_one_smul]
    constructor
    · intro hx
      refine ⟨-(reflectCenter d x), ⟨reflectCenter d x, hx, rfl⟩, ?_⟩
      simp [reflectCenter]
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      change reflectCenter d (reflectCenter d z) ∈ S
      rwa [hinv z]
  rw [himg, image_add_right, measure_preimage_add_right, Measure.addHaar_image_linearMap,
    LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
  norm_num

/-- Central-symmetry bisection of `unitRectangle d`: for $d > 0$ and any angle
$\theta \in \mathbb{R}$, the oriented line through `rectangleCenter d` cuts
$[0, d] \times [0, d^{-1}]$ into two convex pieces of equal Lebesgue area $1 / 2$. -/
theorem volumeReal_unitRectangle_inter_orientedHalfPlane_center
    {d : ℝ} (hd : 0 < d) (θ : ℝ) :
    volume.real (unitRectangle d ∩ orientedHalfPlanePos (rectangleCenter d) θ) = 1 / 2 ∧
      volume.real (unitRectangle d ∩ orientedHalfPlaneNeg (rectangleCenter d) θ) = 1 / 2 := by
  let C₀ : E2 := rectangleCenter d
  let Hpos : Set E2 := unitRectangle d ∩ orientedHalfPlanePos C₀ θ
  let Hneg : Set E2 := unitRectangle d ∩ orientedHalfPlaneNeg C₀ θ
  have hpre : reflectCenter d ⁻¹' Hpos = Hneg := by
    ext x
    simp only [Hpos, Hneg, C₀, mem_preimage, mem_inter_iff, reflectCenter_mem_unitRectangle_iff,
      reflectCenter_mem_orientedHalfPlanePos_iff]
  have hvol_eq : volume.real Hneg = volume.real Hpos := by
    rw [measureReal_def, measureReal_def, ← hpre, preimage_reflectCenter_volume]
  have hunion : Hpos ∪ Hneg = unitRectangle d := by
    dsimp [Hpos, Hneg]
    rw [← Set.inter_union_distrib_left, orientedHalfPlanePos_union_neg, Set.inter_univ]
  have hinter_sub : Hpos ∩ Hneg ⊆
      orientedHalfPlanePos C₀ θ ∩ orientedHalfPlaneNeg C₀ θ :=
    fun _ hx ↦ ⟨hx.1.2, hx.2.2⟩
  have hinter_null : volume (Hpos ∩ Hneg) = 0 :=
    measure_mono_null hinter_sub (volume_orientedHalfPlanePos_inter_neg C₀ θ)
  have hinter_real : volume.real (Hpos ∩ Hneg) = 0 := by
    simp [measureReal_def, hinter_null]
  have hrect_fin : volume (unitRectangle d) ≠ ⊤ := by
    rw [volume_unitRectangle hd]
    exact ENNReal.one_ne_top
  have hsub_pos : Hpos ⊆ unitRectangle d := Set.inter_subset_left
  have hsub_neg : Hneg ⊆ unitRectangle d := Set.inter_subset_left
  have hmeas_neg : NullMeasurableSet Hneg volume :=
    ((measurableSet_unitRectangle d).inter
      (measurableSet_orientedHalfPlaneNeg C₀ θ)).nullMeasurableSet
  have hadd := measureReal_union_add_inter₀ hmeas_neg
    (measure_ne_top_of_subset hsub_pos hrect_fin)
    (measure_ne_top_of_subset hsub_neg hrect_fin)
  rw [hunion, volumeReal_unitRectangle hd, hinter_real, add_zero] at hadd
  exact ⟨by linarith, by linarith⟩

private lemma exists_orientedLine_through_two_points (C₀ P : E2) :
    ∃ θ ∈ Icc 0 Real.pi,
      P ∈ orientedHalfPlanePos C₀ θ ∧ P ∈ orientedHalfPlaneNeg C₀ θ := by
  let g : ℝ → ℝ := fun θ ↦ inner ℝ (P - C₀) (orientedNormal θ)
  have hg_cont : Continuous g := continuous_const.inner continuous_orientedNormal
  have hg_pi : g Real.pi = -g 0 := by
    dsimp [g]
    have hpi : orientedNormal Real.pi = -orientedNormal 0 := by
      simpa using orientedNormal_add_pi 0
    rw [hpi, inner_neg_right]
  have hex : ∃ θ ∈ Icc 0 Real.pi, g θ = 0 := by
    rcases le_total (g 0) 0 with hle | hge
    · exact intermediate_value_Icc Real.pi_pos.le hg_cont.continuousOn ⟨hle, by linarith⟩
    · exact intermediate_value_Icc' Real.pi_pos.le hg_cont.continuousOn ⟨by linarith, hge⟩
  obtain ⟨θ, hθ_mem, hθ_zero⟩ := hex
  refine ⟨θ, hθ_mem, ?_, ?_⟩
  · rw [mem_orientedHalfPlanePos_iff]
    exact hθ_zero.symm.le
  · rw [mem_orientedHalfPlaneNeg_iff]
    exact hθ_zero.le

private lemma exists_half_card_add_two {C C₁ C₂ : Set E2} {P : Finset E2}
    (hPC : (P : Set E2) ⊆ C) (hunion : C ⊆ C₁ ∪ C₂)
    (hinter_nonempty : ∃ p ∈ P, p ∈ C₁ ∧ p ∈ C₂)
    {m : ℕ} (hm : 2 * m + 2 ≤ P.card) :
    (∃ P₁ ⊆ P, (P₁ : Set E2) ⊆ C₁ ∧ m + 2 ≤ P₁.card) ∨
      (∃ P₂ ⊆ P, (P₂ : Set E2) ⊆ C₂ ∧ m + 2 ≤ P₂.card) := by
  classical
  obtain ⟨p, hpP, hp₁, hp₂⟩ := hinter_nonempty
  let P₀ : Finset E2 := P.erase p
  have hP₀_card : P₀.card = P.card - 1 := Finset.card_erase_of_mem hpP
  let P₁ : Finset E2 := P₀.filter (· ∈ C₁)
  let P₂ : Finset E2 := P₀.filter (· ∈ C₂)
  have hP₀_sub : P₀ ⊆ P₁ ∪ P₂ := by
    intro q hq
    have hqP : q ∈ P := Finset.erase_subset p P hq
    have hqC : q ∈ C := hPC (Finset.mem_coe.mpr hqP)
    rcases hunion hqC with hq₁ | hq₂
    · exact Finset.mem_union_left P₂ (Finset.mem_filter.mpr ⟨hq, hq₁⟩)
    · exact Finset.mem_union_right P₁ (Finset.mem_filter.mpr ⟨hq, hq₂⟩)
  have hsum : 2 * m + 1 ≤ P₁.card + P₂.card := by
    have hle : P₀.card ≤ (P₁ ∪ P₂).card := Finset.card_le_card hP₀_sub
    have hun : (P₁ ∪ P₂).card ≤ P₁.card + P₂.card := Finset.card_union_le P₁ P₂
    omega
  have hp_not_P₀ : p ∉ P₀ := Finset.notMem_erase p P
  rcases le_or_gt (m + 1) P₁.card with h1 | h1
  · left
    have hp_not_P₁ : p ∉ P₁ := fun h ↦ hp_not_P₀ (Finset.filter_subset _ P₀ h)
    refine ⟨insert p P₁, ?_, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq₁
      · exact hpP
      · exact Finset.erase_subset p P (Finset.filter_subset _ P₀ hq₁)
    · intro q hq
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hq) with rfl | hq₁
      · exact hp₁
      · exact (Finset.mem_filter.mp hq₁).2
    · have hcard_ins : (insert p P₁).card = P₁.card + 1 := Finset.card_insert_of_notMem hp_not_P₁
      omega
  · right
    have hp_not_P₂ : p ∉ P₂ := fun h ↦ hp_not_P₀ (Finset.filter_subset _ P₀ h)
    refine ⟨insert p P₂, ?_, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq₂
      · exact hpP
      · exact Finset.erase_subset p P (Finset.filter_subset _ P₀ hq₂)
    · intro q hq
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hq) with rfl | hq₂
      · exact hp₂
      · exact (Finset.mem_filter.mp hq₂).2
    · have hcard_ins : (insert p P₂).card = P₂.card + 1 := Finset.card_insert_of_notMem hp_not_P₂
      omega

/-- Upper bound $\Delta_4'(6) \le 1 / 2$ proved via central symmetry: for any six points in
$[0, d] \times [0, d^{-1}]$, the line joining one chosen point to `rectangleCenter d` bisects the
rectangle into two convex halves of area $1 / 2$, one of which contains at least four of the six
points. -/
theorem heilbronnRect_four_six_le_one_half : heilbronnRect 4 6 ≤ 1 / 2 := by
  rw [heilbronnRect_def]
  refine csSup_le (nonempty_heilbronnRect 4 6) ?_
  rintro _ ⟨d, hd0, _, rfl⟩
  rw [heilbronnArea_def]
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨P, hP_card, hPR, rfl⟩
  obtain ⟨p, hpP⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
  have hpR : p ∈ unitRectangle d := hPR (Finset.mem_coe.mpr hpP)
  let C₀ : E2 := rectangleCenter d
  obtain ⟨θ, -, hp_pos, hp_neg⟩ := exists_orientedLine_through_two_points C₀ p
  obtain ⟨hvol_pos, hvol_neg⟩ := volumeReal_unitRectangle_inter_orientedHalfPlane_center hd0 θ
  let H₁ : Set E2 := unitRectangle d ∩ orientedHalfPlanePos C₀ θ
  let H₂ : Set E2 := unitRectangle d ∩ orientedHalfPlaneNeg C₀ θ
  have hsub₁ : H₁ ⊆ unitRectangle d := Set.inter_subset_left
  have hsub₂ : H₂ ⊆ unitRectangle d := Set.inter_subset_left
  have hcard6 : 2 * 2 + 2 ≤ P.card := by omega
  have hunion : unitRectangle d ⊆ H₁ ∪ H₂ := by
    dsimp [H₁, H₂]
    rw [← Set.inter_union_distrib_left, orientedHalfPlanePos_union_neg, Set.inter_univ]
  have hrect_fin : volume (unitRectangle d) ≠ ⊤ := by
    rw [volume_unitRectangle hd0]
    exact ENNReal.one_ne_top
  rcases exists_half_card_add_two hPR hunion
      ⟨p, hpP, ⟨hpR, hp_pos⟩, ⟨hpR, hp_neg⟩⟩ hcard6 with
    ⟨P', hP'P, hP'H₁, hc₁⟩ | ⟨P', hP'P, hP'H₂, hc₂⟩
  · have hH₁_conv : Convex ℝ H₁ :=
      (convex_unitRectangle d).inter (convex_orientedHalfPlanePos C₀ θ)
    have hH₁_fin : volume H₁ ≠ ⊤ := measure_ne_top_of_subset hsub₁ hrect_fin
    calc
      minHullArea 4 P ≤ minHullArea 4 P' := minHullArea_mono (by omega) hc₁ hP'P
      _ ≤ volume.real H₁ := minHullArea_le_volumeReal_of_subset_convex hH₁_conv hH₁_fin hP'H₁
      _ = 1 / 2 := hvol_pos
  · have hH₂_conv : Convex ℝ H₂ :=
      (convex_unitRectangle d).inter (convex_orientedHalfPlaneNeg C₀ θ)
    have hH₂_fin : volume H₂ ≠ ⊤ := measure_ne_top_of_subset hsub₂ hrect_fin
    calc
      minHullArea 4 P ≤ minHullArea 4 P' := minHullArea_mono (by omega) hc₂ hP'P
      _ ≤ volume.real H₂ := minHullArea_le_volumeReal_of_subset_convex hH₂_conv hH₂_fin hP'H₂
      _ = 1 / 2 := hvol_neg

/-- Exact six-point quadrilateral extremal value on unit-area rectangles:
$\Delta_4'(6) = 1 / 2$. -/
theorem heilbronnRect_four_six_eq_one_half : heilbronnRect 4 6 = 1 / 2 :=
  le_antisymm heilbronnRect_four_six_le_one_half one_half_le_heilbronnRect_four_six

/-- Exact six-point quadrilateral extremal value on the unit square:
$\Delta_4(6) = 1 / 2$. -/
theorem heilbronnSquare_four_six_eq_one_half : heilbronnSquare 4 6 = 1 / 2 := by
  refine le_antisymm
    ((heilbronnSquare_le_heilbronnRect 4 6).trans heilbronnRect_four_six_le_one_half) ?_
  have h := one_div_two_mul_sub_one_le_heilbronnSquare (k := 4) (α := 2) (by omega) (by omega)
  norm_num at h
  exact h

end SixVertexExact

/-! ### Five-Stride Pigeonhole Upper Bound -/

section SixVertexCorollary

/-- For all $n \ge 6$, combining `heilbronnRect_four_le_inv_floor_mul` at $n' = 6$ with
$\Delta_4'(6) = 1 / 2$ yields
$$\Delta_4'(n) \le \frac{1}{2} \left\lfloor \frac{n - 1}{5} \right\rfloor^{-1} \le
  \frac{5 / 2}{n - 5}.$$ -/
theorem heilbronnRect_four_le_two_point_five_div {n : ℕ} (hn : 6 ≤ n) :
    heilbronnRect 4 n ≤ (1 / 2 : ℝ) * (Int.floor (((n : ℝ) - 1) / 5) : ℝ)⁻¹ ∧
      (1 / 2 : ℝ) * (Int.floor (((n : ℝ) - 1) / 5) : ℝ)⁻¹ ≤ (5 / 2 : ℝ) / ((n : ℝ) - 5) := by
  have hsub := heilbronnRect_four_le_inv_floor_mul (n' := 6) (by omega) hn
  rw [heilbronnRect_four_six_eq_one_half] at hsub
  have h6 : (((6 : ℕ) : ℝ) - 1) = 5 := by norm_num
  rw [h6, mul_comm] at hsub
  refine ⟨hsub, ?_⟩
  have hinv := inv_floor_sub_one_div_le (n₀ := 6) (by omega) hn
  have hsub5 : (n : ℝ) - ((6 : ℕ) : ℝ) + 1 = (n : ℝ) - 5 := by push_cast; ring
  rw [h6, hsub5] at hinv
  calc
    (1 / 2 : ℝ) * (Int.floor (((n : ℝ) - 1) / 5) : ℝ)⁻¹
        ≤ (1 / 2 : ℝ) * (5 / ((n : ℝ) - 5)) := by gcongr
    _ = (5 / 2 : ℝ) / ((n : ℝ) - 5) := by ring

/-- For all $n \ge 6$, on the unit square $[0, 1]^2$,
$$\Delta_4(n) \le \frac{1}{2} \left\lfloor \frac{n - 1}{5} \right\rfloor^{-1} \le
  \frac{5 / 2}{n - 5}.$$ -/
theorem heilbronnSquare_four_le_two_point_five_div {n : ℕ} (hn : 6 ≤ n) :
    heilbronnSquare 4 n ≤ (1 / 2 : ℝ) * (Int.floor (((n : ℝ) - 1) / 5) : ℝ)⁻¹ ∧
      (1 / 2 : ℝ) * (Int.floor (((n : ℝ) - 1) / 5) : ℝ)⁻¹ ≤ (5 / 2 : ℝ) / ((n : ℝ) - 5) := by
  obtain ⟨h1, h2⟩ := heilbronnRect_four_le_two_point_five_div hn
  exact ⟨(heilbronnSquare_le_heilbronnRect 4 n).trans h1, h2⟩

end SixVertexCorollary

/-! ### Equal-Area Bisection and Point-Halving Lemma -/

section BisectionAndHalving

/-- For any planar convex polygon $C$ (`Convex.IsPolytope C`) and point $P \in C$, there exists an
oriented line through $P$ at angle $\theta \in [0, \pi]$ cutting $C$ into two planar convex
subpolygons $C \cap H^+(P, \theta)$ and $C \cap H^-(P, \theta)$ containing $P$ whose union is $C$
and whose Lebesgue areas each equal $\mathrm{vol}(C) / 2$. -/
theorem exists_polytope_bisect_through_point
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : Convex.IsPolytope C)
    {P : EuclideanSpace ℝ (Fin 2)} (hP : P ∈ C) :
    ∃ θ ∈ Icc 0 Real.pi,
      Convex.IsPolytope (C ∩ orientedHalfPlanePos P θ) ∧
      Convex.IsPolytope (C ∩ orientedHalfPlaneNeg P θ) ∧
      P ∈ C ∩ orientedHalfPlanePos P θ ∧
      P ∈ C ∩ orientedHalfPlaneNeg P θ ∧
      C = (C ∩ orientedHalfPlanePos P θ) ∪ (C ∩ orientedHalfPlaneNeg P θ) ∧
      volume.real (C ∩ orientedHalfPlanePos P θ) = volume.real C / 2 ∧
      volume.real (C ∩ orientedHalfPlaneNeg P θ) = volume.real C / 2 := by
  obtain ⟨θ, hθ, hpos_vol, hneg_vol⟩ :=
    exists_orientedHalfPlane_bisect_volumeReal hC.isBounded (hC.convex.nullMeasurableSet volume) P
  refine ⟨θ, hθ, hC.inter_orientedHalfPlanePos P θ, hC.inter_orientedHalfPlaneNeg P θ,
    ⟨hP, self_mem_orientedHalfPlanePos P θ⟩, ⟨hP, self_mem_orientedHalfPlaneNeg P θ⟩,
    ?_, hpos_vol, hneg_vol⟩
  rw [← Set.inter_union_distrib_left, orientedHalfPlanePos_union_neg, Set.inter_univ]

/-- For any bounded planar convex set $C$ and point $P \in C$, there exists an oriented line
through $P$ at angle $\theta \in [0, \pi]$ cutting $C$ into two bounded convex subsets
$C \cap H^+(P, \theta)$ and $C \cap H^-(P, \theta)$ containing $P$ whose union is $C$ and whose
Lebesgue areas each equal $\mathrm{vol}(C) / 2$. -/
theorem exists_convex_bisect_through_point
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC_bdd : Bornology.IsBounded C)
    (hC_conv : Convex ℝ C) {P : EuclideanSpace ℝ (Fin 2)} (hP : P ∈ C) :
    ∃ θ ∈ Icc 0 Real.pi,
      Convex ℝ (C ∩ orientedHalfPlanePos P θ) ∧
      Convex ℝ (C ∩ orientedHalfPlaneNeg P θ) ∧
      Bornology.IsBounded (C ∩ orientedHalfPlanePos P θ) ∧
      Bornology.IsBounded (C ∩ orientedHalfPlaneNeg P θ) ∧
      P ∈ C ∩ orientedHalfPlanePos P θ ∧
      P ∈ C ∩ orientedHalfPlaneNeg P θ ∧
      C = (C ∩ orientedHalfPlanePos P θ) ∪ (C ∩ orientedHalfPlaneNeg P θ) ∧
      volume.real (C ∩ orientedHalfPlanePos P θ) = volume.real C / 2 ∧
      volume.real (C ∩ orientedHalfPlaneNeg P θ) = volume.real C / 2 := by
  obtain ⟨θ, hθ, hpos_vol, hneg_vol⟩ :=
    exists_orientedHalfPlane_bisect_volumeReal hC_bdd (hC_conv.nullMeasurableSet volume) P
  refine ⟨θ, hθ,
    hC_conv.inter (convex_orientedHalfPlanePos P θ),
    hC_conv.inter (convex_orientedHalfPlaneNeg P θ),
    hC_bdd.subset Set.inter_subset_left, hC_bdd.subset Set.inter_subset_left,
    ⟨hP, self_mem_orientedHalfPlanePos P θ⟩, ⟨hP, self_mem_orientedHalfPlaneNeg P θ⟩,
    ?_, hpos_vol, hneg_vol⟩
  rw [← Set.inter_union_distrib_left, orientedHalfPlanePos_union_neg, Set.inter_univ]

/-- Single-step point-halving lemma on planar convex polygons: if $i \ge 1$ and a planar convex
polygon $C$ contains a finite point set $P \subseteq C$ of cardinality at least $2^i \beta + 2$,
then $C$ contains a planar convex subpolygon $C' \subseteq C$ of area $\mathrm{vol}(C) / 2$
containing a subset $P' \subseteq P$ of cardinality at least $2^{i - 1} \beta + 2$. -/
theorem exists_polytope_halving_points
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : Convex.IsPolytope C)
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hPC : (P : Set (EuclideanSpace ℝ (Fin 2))) ⊆ C)
    {i β : ℕ} (hi : 1 ≤ i) (hcard : 2 ^ i * β + 2 ≤ P.card) :
    ∃ C' : Set (EuclideanSpace ℝ (Fin 2)), ∃ P' ⊆ P,
      Convex.IsPolytope C' ∧ C' ⊆ C ∧
      volume.real C' = volume.real C / 2 ∧
      (P' : Set (EuclideanSpace ℝ (Fin 2))) ⊆ C' ∧
      2 ^ (i - 1) * β + 2 ≤ P'.card := by
  have hpos : 0 < P.card := by omega
  obtain ⟨p, hpP⟩ := Finset.card_pos.mp hpos
  have hpC : p ∈ C := hPC (Finset.mem_coe.mpr hpP)
  obtain ⟨θ, -, hC₁, hC₂, hp₁, hp₂, hunion, hvol₁, hvol₂⟩ :=
    exists_polytope_bisect_through_point hC hpC
  have hpow : 2 ^ i * β + 2 = 2 * (2 ^ (i - 1) * β) + 2 := by
    have hi_eq : i = (i - 1) + 1 := by omega
    conv_lhs => rw [hi_eq, pow_succ']
    ring
  rcases exists_half_card_add_two hPC hunion.subset ⟨p, hpP, hp₁, hp₂⟩
      (hpow ▸ hcard) with ⟨P₁, hP₁P, hP₁C₁, hc₁⟩ | ⟨P₂, hP₂P, hP₂C₂, hc₂⟩
  · exact ⟨C ∩ orientedHalfPlanePos p θ, P₁, hP₁P, hC₁, Set.inter_subset_left, hvol₁, hP₁C₁, hc₁⟩
  · exact ⟨C ∩ orientedHalfPlaneNeg p θ, P₂, hP₂P, hC₂, Set.inter_subset_left, hvol₂, hP₂C₂, hc₂⟩

/-- Single-step point-halving lemma on bounded planar convex sets: if $i \ge 1$ and a bounded
convex set $C$ contains a finite point set $P \subseteq C$ of cardinality at least
$2^i \beta + 2$, then $C$ contains a bounded convex subset $C' \subseteq C$ of area
$\mathrm{vol}(C) / 2$ containing a subset $P' \subseteq P$ of cardinality at least
$2^{i - 1} \beta + 2$. -/
theorem exists_convex_halving_points
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC_bdd : Bornology.IsBounded C)
    (hC_conv : Convex ℝ C) {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hPC : (P : Set (EuclideanSpace ℝ (Fin 2))) ⊆ C) {i β : ℕ} (hi : 1 ≤ i)
    (hcard : 2 ^ i * β + 2 ≤ P.card) :
    ∃ C' : Set (EuclideanSpace ℝ (Fin 2)), ∃ P' ⊆ P,
      Convex ℝ C' ∧ Bornology.IsBounded C' ∧ C' ⊆ C ∧
      volume.real C' = volume.real C / 2 ∧
      (P' : Set (EuclideanSpace ℝ (Fin 2))) ⊆ C' ∧
      2 ^ (i - 1) * β + 2 ≤ P'.card := by
  have hpos : 0 < P.card := by omega
  obtain ⟨p, hpP⟩ := Finset.card_pos.mp hpos
  have hpC : p ∈ C := hPC (Finset.mem_coe.mpr hpP)
  obtain ⟨θ, -, hC₁_conv, hC₂_conv, hC₁_bdd, hC₂_bdd, hp₁, hp₂, hunion, hvol₁, hvol₂⟩ :=
    exists_convex_bisect_through_point hC_bdd hC_conv hpC
  have hpow : 2 ^ i * β + 2 = 2 * (2 ^ (i - 1) * β) + 2 := by
    have hi_eq : i = (i - 1) + 1 := by omega
    conv_lhs => rw [hi_eq, pow_succ']
    ring
  rcases exists_half_card_add_two hPC hunion.subset ⟨p, hpP, hp₁, hp₂⟩
      (hpow ▸ hcard) with ⟨P₁, hP₁P, hP₁C₁, hc₁⟩ | ⟨P₂, hP₂P, hP₂C₂, hc₂⟩
  · exact ⟨C ∩ orientedHalfPlanePos p θ, P₁, hP₁P, hC₁_conv, hC₁_bdd, Set.inter_subset_left,
      hvol₁, hP₁C₁, hc₁⟩
  · exact ⟨C ∩ orientedHalfPlaneNeg p θ, P₂, hP₂P, hC₂_conv, hC₂_bdd, Set.inter_subset_left,
      hvol₂, hP₂C₂, hc₂⟩

end BisectionAndHalving

/-! ### Iterated Dyadic Halving and Exact Dyadic Upper Bounds -/

section DyadicQuadrilateralBounds

/-- Iterated dyadic halving on a unit-area planar convex polygon: if $s \ge 1$ and $C$ contains a
finite point set $Q \subseteq C$ of cardinality at least $2^s + 2$, then for every $i \le s - 1$
there exist a planar convex subpolygon $C_i \subseteq C$ of area $1 / 2^i$ (hence at most
$1 / 2^i$) and a subset $Q_i \subseteq Q$ in $C_i$ of cardinality at least $2^{s - i} + 2$. -/
theorem exists_polytope_dyadic_halving_four
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : Convex.IsPolytope C)
    (hC_vol : volume.real C = 1) {Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hQC : (Q : Set (EuclideanSpace ℝ (Fin 2))) ⊆ C) {s : ℕ}
    (hs : 1 ≤ s) (hcard : 2 ^ s + 2 ≤ Q.card)
    {i : ℕ} (hi : i ≤ s - 1) :
    ∃ C_i : Set (EuclideanSpace ℝ (Fin 2)), ∃ Q_i ⊆ Q,
      Convex.IsPolytope C_i ∧ C_i ⊆ C ∧
      volume.real C_i = 1 / (2 : ℝ) ^ i ∧
      volume.real C_i ≤ 1 / (2 : ℝ) ^ i ∧
      (Q_i : Set (EuclideanSpace ℝ (Fin 2))) ⊆ C_i ∧
      2 ^ (s - i) + 2 ≤ Q_i.card := by
  induction i with
  | zero =>
    exact ⟨C, Q, Subset.rfl, hC, Subset.rfl, by simp [hC_vol], by simp [hC_vol], hQC,
      by simpa using hcard⟩
  | succ i ih =>
    obtain ⟨C_i, Q_i, hQiQ, hC_i, hC_i_sub, hC_i_vol, _, hQiCi, hC_i_card⟩ := ih (by omega)
    have hcard_mul : 2 ^ (s - i) * 1 + 2 ≤ Q_i.card := by simpa using hC_i_card
    obtain ⟨C', Q', hQ'Qi, hC', hC'_sub, hC'_vol, hQ'C', hC'_card⟩ :=
      exists_polytope_halving_points hC_i hQiCi (by omega : 1 ≤ s - i) hcard_mul
    have hsi : s - i - 1 = s - (i + 1) := by omega
    rw [hsi, mul_one] at hC'_card
    have hvol : volume.real C' = 1 / (2 : ℝ) ^ (i + 1) := by
      rw [hC'_vol, hC_i_vol, pow_succ, div_div]
    exact ⟨C', Q', hQ'Qi.trans hQiQ, hC', hC'_sub.trans hC_i_sub, hvol, hvol.le, hQ'C', hC'_card⟩

/-- Iterated dyadic halving on a unit-area planar convex set: if $s \ge 1$ and $C$ contains a
finite point set $Q \subseteq C$ of cardinality at least $2^s + 2$, then for every $i \le s - 1$
there exist a bounded convex subset $C_i \subseteq C$ of area $1 / 2^i$ (hence at most
$1 / 2^i$) and a subset $Q_i \subseteq Q$ in $C_i$ of cardinality at least $2^{s - i} + 2$. -/
theorem exists_convex_dyadic_halving_four
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC_conv : Convex ℝ C)
    (hC_vol : volume.real C = 1) {Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hQC : (Q : Set (EuclideanSpace ℝ (Fin 2))) ⊆ C) {s : ℕ}
    (hs : 1 ≤ s) (hcard : 2 ^ s + 2 ≤ Q.card)
    {i : ℕ} (hi : i ≤ s - 1) :
    ∃ C_i : Set (EuclideanSpace ℝ (Fin 2)), ∃ Q_i ⊆ Q,
      Convex ℝ C_i ∧ Bornology.IsBounded C_i ∧ C_i ⊆ C ∧
      volume.real C_i = 1 / (2 : ℝ) ^ i ∧
      volume.real C_i ≤ 1 / (2 : ℝ) ^ i ∧
      (Q_i : Set (EuclideanSpace ℝ (Fin 2))) ⊆ C_i ∧
      2 ^ (s - i) + 2 ≤ Q_i.card := by
  have hC_bdd : Bornology.IsBounded C := hC_conv.isBounded_of_volumeReal_pos (by linarith)
  induction i with
  | zero =>
    exact ⟨C, Q, Subset.rfl, hC_conv, hC_bdd, Subset.rfl, by simp [hC_vol], by simp [hC_vol],
      hQC, by simpa using hcard⟩
  | succ i ih =>
    obtain ⟨C_i, Q_i, hQiQ, hC_i_conv, hC_i_bdd, hC_i_sub, hC_i_vol, _, hQiCi, hC_i_card⟩ :=
      ih (by omega)
    have hcard_mul : 2 ^ (s - i) * 1 + 2 ≤ Q_i.card := by simpa using hC_i_card
    obtain ⟨C', Q', hQ'Qi, hC'_conv, hC'_bdd, hC'_sub, hC'_vol, hQ'C', hC'_card⟩ :=
      exists_convex_halving_points hC_i_bdd hC_i_conv hQiCi (by omega : 1 ≤ s - i) hcard_mul
    have hsi : s - i - 1 = s - (i + 1) := by omega
    rw [hsi, mul_one] at hC'_card
    have hvol : volume.real C' = 1 / (2 : ℝ) ^ (i + 1) := by
      rw [hC'_vol, hC_i_vol, pow_succ, div_div]
    exact ⟨C', Q', hQ'Qi.trans hQiQ, hC'_conv, hC'_bdd, hC'_sub.trans hC_i_sub, hvol, hvol.le,
      hQ'C', hC'_card⟩

/-- Exact dyadic upper bound $\Delta_4''(2^s + 2) \le 1 / 2^{s - 1}$ over all unit-area planar
convex sets for $s > 0$. -/
theorem heilbronnConvex_four_dyadic_le {s : ℕ} (hs : 0 < s) :
    heilbronnConvex 4 (2 ^ s + 2) ≤ 1 / (2 : ℝ) ^ (s - 1) := by
  rw [heilbronnConvex_def]
  refine csSup_le (nonempty_heilbronnConvex 4 _) ?_
  rintro _ ⟨C, hC_conv, hC_vol, rfl⟩
  rw [heilbronnArea_def]
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨Q, hQ_card, hQC, rfl⟩
  obtain ⟨C', Q', hQ'Q, hC'_conv, hC'_bdd, _, hC'_vol, _, hQ'C', hC'_card⟩ :=
    exists_convex_dyadic_halving_four hC_conv hC_vol hQC hs hQ_card.symm.le (le_rfl : s - 1 ≤ s - 1)
  have h4_le : 4 ≤ Q'.card := by
    have hsub : s - (s - 1) = 1 := by omega
    rw [hsub] at hC'_card
    simpa using hC'_card
  obtain ⟨R, hR⟩ := hC'_bdd.subset_closedBall 0
  have hC'_fin : volume C' ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hR) (isCompact_closedBall (0 : E2) R).measure_lt_top).ne
  calc
    minHullArea 4 Q ≤ minHullArea 4 Q' := minHullArea_mono (by omega) h4_le hQ'Q
    _ ≤ volume.real C' := minHullArea_le_volumeReal_of_subset_convex hC'_conv hC'_fin hQ'C'
    _ = 1 / (2 : ℝ) ^ (s - 1) := hC'_vol

/-- Exact six-point quadrilateral extremal value across all unit-area planar convex sets:
$\Delta_4''(6) = 1 / 2$. -/
theorem heilbronnConvex_four_six_eq_one_half : heilbronnConvex 4 6 = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · simpa using heilbronnConvex_four_dyadic_le (s := 2) (by omega)
  · rw [← heilbronnRect_four_six_eq_one_half]
    exact heilbronnRect_le_heilbronnConvex 4 6

/-- Exact dyadic upper bound $\Delta_4'(2^s + 2) \le 1 / 2^{s - 1}$ on unit-area rectangles for
$s > 0$. -/
theorem heilbronnRect_four_dyadic_le {s : ℕ} (hs : 0 < s) :
    heilbronnRect 4 (2 ^ s + 2) ≤ 1 / (2 : ℝ) ^ (s - 1) :=
  (heilbronnRect_le_heilbronnConvex 4 _).trans (heilbronnConvex_four_dyadic_le hs)

/-- Exact dyadic upper bound $\Delta_4(2^s + 2) \le 1 / 2^{s - 1}$ on the unit square for
$s > 0$. -/
theorem heilbronnSquare_four_dyadic_le {s : ℕ} (hs : 0 < s) :
    heilbronnSquare 4 (2 ^ s + 2) ≤ 1 / (2 : ℝ) ^ (s - 1) :=
  (heilbronnSquare_le_heilbronnRect 4 _).trans (heilbronnRect_four_dyadic_le hs)

private lemma one_div_pow_pred_eq_two_div_sub_two {n s : ℕ} (hs : 0 < s) (hn : n = 2 ^ s + 2) :
    (1 : ℝ) / (2 : ℝ) ^ (s - 1) = 2 / ((n : ℝ) - 2) := by
  subst hn
  have hs_eq : s = (s - 1) + 1 := by omega
  have h2_ne : (2 : ℝ) ^ (s - 1) ≠ 0 := by positivity
  push_cast
  rw [add_sub_cancel_right]
  conv_rhs => rw [hs_eq, pow_succ]
  field_simp [h2_ne]

/-- If $n = 2^s + 2$ for an integer $s > 0$, then
$$\Delta_4''(n) \le \frac{1}{2^{s - 1}} = \frac{2}{n - 2}.$$ -/
theorem heilbronnConvex_four_le_of_eq_dyadic {n s : ℕ} (hs : 0 < s) (hn : n = 2 ^ s + 2) :
    heilbronnConvex 4 n ≤ 1 / (2 : ℝ) ^ (s - 1) ∧
      (1 : ℝ) / (2 : ℝ) ^ (s - 1) = 2 / ((n : ℝ) - 2) :=
  ⟨hn ▸ heilbronnConvex_four_dyadic_le hs, one_div_pow_pred_eq_two_div_sub_two hs hn⟩

/-- If $n = 2^s + 2$ for an integer $s > 0$, then
$$\Delta_4(n) \le \Delta_4'(n) \le \frac{1}{2^{s - 1}} = \frac{2}{n - 2}.$$ -/
theorem heilbronnSquare_le_heilbronnRect_four_dyadic_le {n s : ℕ} (hs : 0 < s)
    (hn : n = 2 ^ s + 2) :
    heilbronnSquare 4 n ≤ heilbronnRect 4 n ∧
      heilbronnRect 4 n ≤ 1 / (2 : ℝ) ^ (s - 1) ∧
      (1 : ℝ) / (2 : ℝ) ^ (s - 1) = 2 / ((n : ℝ) - 2) :=
  ⟨heilbronnSquare_le_heilbronnRect 4 n, hn ▸ heilbronnRect_four_dyadic_le hs,
    one_div_pow_pred_eq_two_div_sub_two hs hn⟩

end DyadicQuadrilateralBounds

/-! ### Quantitative $O(n^{-3/2})$, Little-$o(1 / n)$ Asymptotics, and Conditional Bound -/

section AsymptoticsAndConjecture

/-- Quantitative $O(n^{-3/2})$ upper bound across unit-area planar convex sets: for all $n \ge 50$,
$$\Delta_4''(n) \le \frac{2}{n} + \frac{6 \cdot 2^{3 / 2}}{n^{3 / 2}}.$$ -/
theorem heilbronnConvex_four_le_two_div_add_rpow {n : ℕ} (hn : 50 ≤ n) :
    heilbronnConvex 4 n ≤
      2 / (n : ℝ) + 6 * (2 : ℝ) ^ ((3 : ℝ) / 2) / (n : ℝ) ^ ((3 : ℝ) / 2) := by
  let j : ℕ := Nat.log 2 (n - 2)
  have hj_ge : 5 ≤ j :=
    Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 5 ≤ n - 2)
  let i : ℕ := j + 1
  have hpow_lo : 2 ^ (i - 1) + 2 ≤ n := by
    have h1 : 2 ^ j ≤ n - 2 := Nat.pow_log_le_self 2 (by omega)
    dsimp [i]
    omega
  have hpow_hi : n - 2 < 2 ^ i := by
    simpa [i] using Nat.lt_pow_succ_log_self (by omega : 1 < 2) (n - 2)
  let s : ℕ := (i + 1) / 2
  have hs_ge : 3 ≤ s := by omega
  have hs_le : s ≤ i - 1 := by omega
  have h2s_upper_exp : s * 2 ≤ (i - 1) + 2 := by omega
  have h2s_lower_exp : i ≤ s * 2 := by omega
  let n' : ℕ := 2 ^ s + 2
  have hn'_ge : 10 ≤ n' := by
    have h8 : 8 ≤ 2 ^ s :=
      (show 8 = 2 ^ 3 by norm_num) ▸ Nat.pow_le_pow_right (by omega) hs_ge
    omega
  have hn'_le : n' ≤ n := by
    have hps : 2 ^ s ≤ 2 ^ (i - 1) := Nat.pow_le_pow_right (by omega) hs_le
    omega
  have hsq_upper_nat : (2 ^ s) ^ 2 ≤ 4 * n := by
    rw [← pow_mul]
    calc
      2 ^ (s * 2) ≤ 2 ^ ((i - 1) + 2) := Nat.pow_le_pow_right (by omega) h2s_upper_exp
      _ = 4 * 2 ^ (i - 1) := by rw [pow_add]; ring
      _ ≤ 4 * n := Nat.mul_le_mul_left 4 (by omega)
  have hsq_lower_nat : n - 1 ≤ (2 ^ s) ^ 2 := by
    rw [← pow_mul]
    have hi_le : n - 1 ≤ 2 ^ i := by omega
    exact hi_le.trans (Nat.pow_le_pow_right (by omega) h2s_lower_exp)
  have hsub := heilbronnConvex_le_inv_floor_mul (k := 4) (n' := n') (by omega) (by omega) hn'_le
  have hinv := inv_floor_sub_one_div_le (n₀ := n') (by omega) hn'_le
  obtain ⟨hdyad, hdyad_eq⟩ := heilbronnConvex_four_le_of_eq_dyadic (n := n') (by omega : 0 < s) rfl
  have hdyad' : heilbronnConvex 4 n' ≤ 2 / ((n' : ℝ) - 2) := hdyad.trans_eq hdyad_eq
  let A : ℝ := (2 : ℝ) ^ s
  let D : ℝ := (n : ℝ) - A - 1
  have hA_pos : 0 < A := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn'2_eq : (n' : ℝ) - 2 = A := by dsimp [n', A]; push_cast; ring
  have hn'1_eq : (n' : ℝ) - 1 = A + 1 := by dsimp [n', A]; push_cast; ring
  have hden_eq : (n : ℝ) - (n' : ℝ) + 1 = D := by dsimp [n', A, D]; push_cast; ring
  let x : ℝ := Real.sqrt (n : ℝ)
  have hx_pos : 0 < x := Real.sqrt_pos.mpr hn_pos
  have hx_sq : x ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hx_ge7 : 7 ≤ x := by
    refine Real.le_sqrt_of_sq_le ?_
    have hn50 : (50 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hA_le_2x : A ≤ 2 * x := by
    have hsq_r : A ^ 2 ≤ 4 * (n : ℝ) := by dsimp [A]; exact_mod_cast hsq_upper_nat
    have hle : A ≤ Real.sqrt (4 * (n : ℝ)) := Real.le_sqrt_of_sq_le hsq_r
    have h4 : Real.sqrt (4 * (n : ℝ)) = 2 * x := by
      rw [show (4 : ℝ) * (n : ℝ) = 2 ^ 2 * (n : ℝ) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    linarith
  have hA_ge_34x : (3 / 4 : ℝ) * x ≤ A := by
    have hsq_lo : (n : ℝ) - 1 ≤ A ^ 2 := by
      have hcast : ((n - 1 : ℕ) : ℝ) ≤ A ^ 2 := by dsimp [A]; exact_mod_cast hsq_lower_nat
      rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hcast
    have hn50 : (50 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h916 : ((3 / 4 : ℝ) * x) ^ 2 ≤ A ^ 2 := by
      calc
        ((3 / 4 : ℝ) * x) ^ 2 = (9 / 16 : ℝ) * x ^ 2 := by ring
        _ = (9 / 16 : ℝ) * (n : ℝ) := by rw [hx_sq]
        _ ≤ (n : ℝ) - 1 := by linarith
        _ ≤ A ^ 2 := hsq_lo
    nlinarith [hx_pos, hA_pos]
  have hD_ge_half : (1 / 2 : ℝ) * (n : ℝ) ≤ D := by
    have hx_le_n7 : 7 * x ≤ (n : ℝ) := by nlinarith [hx_ge7, hx_sq]
    have hn50 : (50 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp [D]
    linarith
  have hD_pos : 0 < D := by linarith
  have hprod_le : heilbronnConvex 4 n ≤ 2 * (A + 1) / (A * D) := by
    have h1 : heilbronnConvex 4 n ≤
        (((n' : ℝ) - 1) / ((n : ℝ) - (n' : ℝ) + 1)) * (2 / ((n' : ℝ) - 2)) := by
      refine hsub.trans (mul_le_mul hinv hdyad' (heilbronnConvex_nonneg 4 n') ?_)
      rw [hn'1_eq, hden_eq]
      exact div_nonneg (by positivity) hD_pos.le
    rw [hn'1_eq, hn'2_eq, hden_eq] at h1
    exact h1.trans_eq (by field_simp [hA_pos.ne', hD_pos.ne'])
  have hsplit : 2 * (A + 1) / (A * D) =
      2 / (n : ℝ) + 2 * ((n : ℝ) + A ^ 2 + A) / (A * (n : ℝ) * D) := by
    field_simp [hA_pos.ne', hn_pos.ne', hD_pos.ne']
    dsimp [D]
    ring
  have hnum_le : 2 * ((n : ℝ) + A ^ 2 + A) ≤ 8 * A * x := by
    have hn_le : (n : ℝ) ≤ (4 / 3 : ℝ) * A * x := by
      have h1 : (3 / 4 : ℝ) * x * x ≤ A * x :=
        mul_le_mul_of_nonneg_right hA_ge_34x hx_pos.le
      nlinarith [hx_sq]
    have hA2_le : A ^ 2 ≤ 2 * A * x := by nlinarith [hA_le_2x, hA_pos]
    have hA_le : A ≤ (1 / 7 : ℝ) * A * x := by nlinarith [hx_ge7, hA_pos]
    linarith
  have hden_ge : (1 / 2 : ℝ) * A * (n : ℝ) ^ 2 ≤ A * (n : ℝ) * D := by
    have h1 : (n : ℝ) * ((1 / 2 : ℝ) * (n : ℝ)) ≤ (n : ℝ) * D :=
      mul_le_mul_of_nonneg_left hD_ge_half hn_pos.le
    have h2 : A * ((n : ℝ) * ((1 / 2 : ℝ) * (n : ℝ))) ≤ A * ((n : ℝ) * D) :=
      mul_le_mul_of_nonneg_left h1 hA_pos.le
    linarith
  have hrem_le : 2 * ((n : ℝ) + A ^ 2 + A) / (A * (n : ℝ) * D) ≤ 16 * x / (n : ℝ) ^ 2 := by
    calc
      2 * ((n : ℝ) + A ^ 2 + A) / (A * (n : ℝ) * D)
          ≤ (8 * A * x) / ((1 / 2 : ℝ) * A * (n : ℝ) ^ 2) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = 16 * x / (n : ℝ) ^ 2 := by
        field_simp [hA_pos.ne', hn_pos.ne']
        ring
  have hc_le : (16 : ℝ) ≤ 6 * (2 : ℝ) ^ ((3 : ℝ) / 2) := by
    have h2_32 : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add two_pos,
        Real.rpow_one]
    rw [h2_32]
    have hsq2 : (4 : ℝ) / 3 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have hrpow_eq : 6 * (2 : ℝ) ^ ((3 : ℝ) / 2) * x / (n : ℝ) ^ 2 =
      6 * (2 : ℝ) ^ ((3 : ℝ) / 2) / (n : ℝ) ^ ((3 : ℝ) / 2) := by
    have hx_rpow : x = (n : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow (n : ℝ)
    have hn2_rpow :
        ((n : ℝ) ^ 2 : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_add hn_pos]
      norm_num
    have hn12_ne : (n : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    rw [hx_rpow, hn2_rpow]
    field_simp [hn12_ne]
  have hrem_rpow : 16 * x / (n : ℝ) ^ 2 ≤
      6 * (2 : ℝ) ^ ((3 : ℝ) / 2) / (n : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [← hrpow_eq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le hx_pos.le) (by positivity)
  linarith

/-- Quantitative $O(n^{-3/2})$ upper bound on unit-area rectangles: for all $n \ge 50$,
$$\Delta_4'(n) \le \frac{2}{n} + \frac{6 \cdot 2^{3 / 2}}{n^{3 / 2}}.$$ -/
theorem heilbronnRect_four_le_two_div_add_rpow {n : ℕ} (hn : 50 ≤ n) :
    heilbronnRect 4 n ≤
      2 / (n : ℝ) + 6 * (2 : ℝ) ^ ((3 : ℝ) / 2) / (n : ℝ) ^ ((3 : ℝ) / 2) :=
  (heilbronnRect_le_heilbronnConvex 4 n).trans (heilbronnConvex_four_le_two_div_add_rpow hn)

/-- Quantitative $O(n^{-3/2})$ upper bound on the unit square: for all $n \ge 50$,
$$\Delta_4(n) \le \frac{2}{n} + \frac{6 \cdot 2^{3 / 2}}{n^{3 / 2}}.$$ -/
theorem heilbronnSquare_four_le_two_div_add_rpow {n : ℕ} (hn : 50 ≤ n) :
    heilbronnSquare 4 n ≤
      2 / (n : ℝ) + 6 * (2 : ℝ) ^ ((3 : ℝ) / 2) / (n : ℝ) ^ ((3 : ℝ) / 2) :=
  (heilbronnSquare_le_heilbronnRect 4 n).trans (heilbronnRect_four_le_two_div_add_rpow hn)

private lemma limsup_mul_le_of_isLittleO {f : ℕ → ℝ} {c : ℝ}
    (hf_nonneg : ∀ n : ℕ, 0 ≤ f n)
    (hlo : ∃ r : ℕ → ℝ, (r =o[Filter.atTop] fun n : ℕ ↦ (1 : ℝ) / n) ∧
      (∀ n : ℕ, 0 ≤ r n) ∧ (∀ n : ℕ, f n ≤ c / n + r n)) :
    Filter.limsup (fun n : ℕ ↦ (n : ℝ) * f n) Filter.atTop ≤ c := by
  obtain ⟨r, hr_lo, hr_nn, hf_le⟩ := hlo
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev_lo : ∀ᶠ n : ℕ in Filter.atTop, ‖r n‖ ≤ ε * ‖(1 : ℝ) / (n : ℝ)‖ :=
    (Asymptotics.isLittleO_iff.mp hr_lo) hε
  have hev_pos : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n :=
    Filter.eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩
  have hev_le : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) * f n ≤ c + ε := by
    filter_upwards [hev_lo, hev_pos] with n hn_lo hn_pos
    have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hinv_nn : 0 ≤ (1 : ℝ) / (n : ℝ) := by positivity
    rw [Real.norm_of_nonneg (hr_nn n), Real.norm_of_nonneg hinv_nn] at hn_lo
    have hnr : (n : ℝ) * r n ≤ ε := by
      calc
        (n : ℝ) * r n ≤ (n : ℝ) * (ε * ((1 : ℝ) / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hn_lo hn_r.le
        _ = ε := by field_simp [hn_r.ne']
    calc
      (n : ℝ) * f n ≤ (n : ℝ) * (c / (n : ℝ) + r n) :=
        mul_le_mul_of_nonneg_left (hf_le n) hn_r.le
      _ = c + (n : ℝ) * r n := by field_simp [hn_r.ne']
      _ ≤ c + ε := by linarith
  have hcobdd : Filter.atTop.IsCoboundedUnder (· ≤ ·) (fun n : ℕ ↦ (n : ℝ) * f n) := by
    refine ⟨0, fun b hb ↦ ?_⟩
    obtain ⟨n, hn⟩ := (Filter.eventually_map.mp hb).exists
    exact le_trans (mul_nonneg (Nat.cast_nonneg n) (hf_nonneg n)) hn
  exact Filter.limsup_le_of_le hcobdd hev_le

/-- Unconditional $2 / n + o(1 / n)$ upper bound across all unit-area planar convex sets: there
exists a nonnegative remainder $r = o(1 / n)$ such that $\Delta_4''(n) \le 2 / n + r(n)$ for all
$n \in \mathbb{N}$. -/
theorem exists_isLittleO_heilbronnConvex_four :
    ∃ r : ℕ → ℝ,
      (r =o[Filter.atTop] fun n : ℕ ↦ (1 : ℝ) / n) ∧
        (∀ n : ℕ, 0 ≤ r n) ∧
        (∀ n : ℕ, heilbronnConvex 4 n ≤ 2 / (n : ℝ) + r n) := by
  let c₀ : ℝ := 6 * (2 : ℝ) ^ ((3 : ℝ) / 2)
  let r : ℕ → ℝ := fun n ↦
    if n < 50 then 1 else c₀ / (n : ℝ) ^ ((3 : ℝ) / 2)
  have hc₀_nn : 0 ≤ c₀ := by positivity
  refine ⟨r, ?_, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro ε hε
    let N : ℕ := max 50 (Nat.ceil ((c₀ / ε) ^ 2) + 1)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hn50 : 50 ≤ n := (le_max_left _ _).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hr_eq : r n = c₀ / (n : ℝ) ^ ((3 : ℝ) / 2) := by
      dsimp [r]
      split_ifs with hlt
      · omega
      · rfl
    have hn32 : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hn_pos,
        Real.rpow_one]
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hceil : (c₀ / ε) ^ 2 < (n : ℝ) := by
      have h1 : Nat.ceil ((c₀ / ε) ^ 2) + 1 ≤ n := (le_max_right _ _).trans hn
      have h2 : (c₀ / ε) ^ 2 ≤ (Nat.ceil ((c₀ / ε) ^ 2) : ℝ) := Nat.le_ceil _
      have h3 : ((Nat.ceil ((c₀ / ε) ^ 2) : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast h1
      linarith
    have hdiv_le : c₀ / Real.sqrt (n : ℝ) ≤ ε := by
      have hsq : c₀ / ε < Real.sqrt (n : ℝ) := (Real.lt_sqrt (by positivity)).mpr hceil
      rw [div_le_iff₀ hsqrt_pos]
      linarith [(div_lt_iff₀ hε).mp hsq]
    have hr_nn : 0 ≤ r n := by rw [hr_eq]; positivity
    have hinv_nn : 0 ≤ (1 : ℝ) / (n : ℝ) := by positivity
    rw [Real.norm_of_nonneg hr_nn, Real.norm_of_nonneg hinv_nn, hr_eq, hn32]
    calc
      c₀ / ((n : ℝ) * Real.sqrt (n : ℝ))
          = (c₀ / Real.sqrt (n : ℝ)) * ((1 : ℝ) / (n : ℝ)) := by ring
      _ ≤ ε * ((1 : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_right hdiv_le hinv_nn
  · intro n
    dsimp [r]
    split_ifs
    · exact zero_le_one
    · positivity
  · intro n
    dsimp [r]
    split_ifs with hlt
    · have h1 : heilbronnConvex 4 n ≤ 1 := heilbronnConvex_le_one 4 n
      have h2 : 0 ≤ 2 / (n : ℝ) := by positivity
      linarith
    · exact heilbronnConvex_four_le_two_div_add_rpow (by omega)

/-- Unconditional $2 / n + o(1 / n)$ upper bound on unit-area rectangles: there exists a
nonnegative remainder $r = o(1 / n)$ such that $\Delta_4'(n) \le 2 / n + r(n)$ for all
$n \in \mathbb{N}$. -/
theorem exists_isLittleO_heilbronnRect_four :
    ∃ r : ℕ → ℝ,
      (r =o[Filter.atTop] fun n : ℕ ↦ (1 : ℝ) / n) ∧
        (∀ n : ℕ, 0 ≤ r n) ∧
        (∀ n : ℕ, heilbronnRect 4 n ≤ 2 / (n : ℝ) + r n) := by
  obtain ⟨r, hr_lo, hr_nn, hr_le⟩ := exists_isLittleO_heilbronnConvex_four
  exact ⟨r, hr_lo, hr_nn, fun n ↦ (heilbronnRect_le_heilbronnConvex 4 n).trans (hr_le n)⟩

/-- Unconditional $2 / n + o(1 / n)$ upper bound for Heilbronn's quadrilateral problem on the unit
square: there exists a nonnegative remainder $r = o(1 / n)$ such that
$\Delta_4(n) \le 2 / n + r(n)$ for all $n \in \mathbb{N}$. -/
theorem exists_isLittleO_heilbronnSquare_four :
    ∃ r : ℕ → ℝ,
      (r =o[Filter.atTop] fun n : ℕ ↦ (1 : ℝ) / n) ∧
        (∀ n : ℕ, 0 ≤ r n) ∧
        (∀ n : ℕ, heilbronnSquare 4 n ≤ 2 / (n : ℝ) + r n) := by
  obtain ⟨r, hr_lo, hr_nn, hr_le⟩ := exists_isLittleO_heilbronnRect_four
  exact ⟨r, hr_lo, hr_nn, fun n ↦ (heilbronnSquare_le_heilbronnRect 4 n).trans (hr_le n)⟩

/-- Asymptotic $\limsup$ bound $\limsup_{n \to \infty} n \, \Delta_4''(n) \le 2$ across all
unit-area planar convex sets. -/
theorem limsup_mul_heilbronnConvex_four_le :
    Filter.limsup (fun n : ℕ ↦ (n : ℝ) * heilbronnConvex 4 n) Filter.atTop ≤ 2 :=
  limsup_mul_le_of_isLittleO (heilbronnConvex_nonneg 4) exists_isLittleO_heilbronnConvex_four

/-- Asymptotic $\limsup$ bound $\limsup_{n \to \infty} n \, \Delta_4'(n) \le 2$ across unit-area
rectangles. -/
theorem limsup_mul_heilbronnRect_four_le :
    Filter.limsup (fun n : ℕ ↦ (n : ℝ) * heilbronnRect 4 n) Filter.atTop ≤ 2 :=
  limsup_mul_le_of_isLittleO (heilbronnRect_nonneg 4) exists_isLittleO_heilbronnRect_four

/-- Asymptotic $\limsup$ bound $\limsup_{n \to \infty} n \, \Delta_4(n) \le 2$ on the unit
square. -/
theorem limsup_mul_heilbronnSquare_four_le :
    Filter.limsup (fun n : ℕ ↦ (n : ℝ) * heilbronnSquare 4 n) Filter.atTop ≤ 2 :=
  limsup_mul_le_of_isLittleO (heilbronnSquare_nonneg 4) exists_isLittleO_heilbronnSquare_four

/-- Conditional $O(1 / n)$ upper bound on $\Delta_4'(n)$ for $n \ge 9$ assuming
`EuclideanGeometry.HeilbronnNinePointConjecture` ($\Delta_4'(9) = 1 / 4$). -/
theorem heilbronnRect_four_le_of_ninePointConjecture
    (h : HeilbronnNinePointConjecture) {n : ℕ} (hn : 9 ≤ n) :
    heilbronnRect 4 n ≤ (1 / 4 : ℝ) * (Int.floor (((n : ℝ) - 1) / 8) : ℝ)⁻¹ ∧
      (1 / 4 : ℝ) * (Int.floor (((n : ℝ) - 1) / 8) : ℝ)⁻¹ ≤ 2 / ((n : ℝ) - 8) :=
  h.heilbronnRect_le hn

/-- Conditional $O(1 / n)$ upper bound $\Delta_4(n) \le \frac{2}{n - 8}$ for $n \ge 9$ assuming
`EuclideanGeometry.HeilbronnNinePointConjecture` ($\Delta_4'(9) = 1 / 4$). -/
theorem heilbronnSquare_four_le_of_ninePointConjecture
    (h : HeilbronnNinePointConjecture) {n : ℕ} (hn : 9 ≤ n) :
    heilbronnSquare 4 n ≤ 2 / ((n : ℝ) - 8) :=
  h.heilbronnSquare_le hn

end AsymptoticsAndConjecture

/-! ### Intended-Domain Non-Vacuity Checks -/

section NonVacuity

/-- Intended-domain non-vacuity check: joint witness for central-symmetry bisection of a
non-square unit-area rectangle $[0, 1 / 2] \times [0, 2]$, exact six-point extremal equality
$\Delta_4(6) = \Delta_4'(6) = \Delta_4''(6) = 1 / 2$, dyadic upper bound $\Delta_4''(10) \le 1 / 4$,
and quantitative $O(n^{-3/2})$ upper bound at $n = 64$. -/
theorem nonvacuity_quadrilateral_bounds :
    rectangleCenter (1 / 2) ∈ unitRectangle (1 / 2) ∧
    volume.real
        (unitRectangle (1 / 2) ∩ orientedHalfPlanePos (rectangleCenter (1 / 2)) 0) = 1 / 2 ∧
    heilbronnSquare 4 6 = 1 / 2 ∧
    heilbronnRect 4 6 = 1 / 2 ∧
    heilbronnConvex 4 6 = 1 / 2 ∧
    heilbronnConvex 4 10 ≤ 1 / 4 ∧
    heilbronnConvex 4 64 ≤
      2 / (64 : ℝ) + 6 * (2 : ℝ) ^ ((3 : ℝ) / 2) / (64 : ℝ) ^ ((3 : ℝ) / 2) := by
  have hd : (0 : ℝ) < 1 / 2 := by norm_num
  have h10 : heilbronnConvex 4 (2 ^ 3 + 2) ≤ 1 / (2 : ℝ) ^ (3 - 1) :=
    heilbronnConvex_four_dyadic_le (by omega)
  norm_num at h10
  exact ⟨rectangleCenter_mem_unitRectangle hd,
    (volumeReal_unitRectangle_inter_orientedHalfPlane_center hd 0).1,
    heilbronnSquare_four_six_eq_one_half,
    heilbronnRect_four_six_eq_one_half,
    heilbronnConvex_four_six_eq_one_half,
    h10,
    heilbronnConvex_four_le_two_div_add_rpow (by omega : 50 ≤ 64)⟩

end NonVacuity

end Papers.arxiv_2405_12945
