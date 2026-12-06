module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rom Pinchasi, "A Note on Lenses in
   Arrangements of Pairwise Intersecting Circles in the Plane", arXiv:2403.05270,
   https://arxiv.org/abs/2403.05270, DOI: https://doi.org/10.37236/12054. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2403_05270.Defs

import PaperLib.Combinatorics.StructuralDecomposition.EulerFormula
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Lunes in Pairwise Intersecting Circle Arrangements and Coaxial-Pencil Sharpness

Examines Theorem 2 (`\label{theorem:lunes}`, citing Alon--Last--Pinchasi--Sharir 2001) of
Rom Pinchasi, *"A note on lenses in arrangements of pairwise intersecting circles in the plane"*
(`arXiv:2403.05270`, lines 173–183):

* **Coaxial-pencil construction (`coaxialPencilCircle`, `coaxialPencil`)**:
  For every `n : ℕ`, `coaxialPencil n` consists of the `n` circles `C_k` (`0 ≤ k < n`) centered
  at `((k : ℝ) + 1, 0)` of radius `Real.sqrt (((k : ℝ) + 1) ^ 2 + 1)`. Every circle in
  `coaxialPencil n` passes through `(0, 1)` and `(0, -1)`, so `coaxialPencil n` is pairwise
  intersecting with `NoNestedDiscs (coaxialPencil n)` and `n` distinct circles.
* **Exact lune count `2n - 2` on coaxial pencils (`luneCount_coaxialPencil_eq`)**:
  In `coaxialPencil n` (`n ≥ 1`), both ordered pairs `(C_k, C_{k+1})` and `(C_{k+1}, C_k)` create
  lunes for every `0 ≤ k < n - 1`, and no non-adjacent pair creates a lune, giving
  `luneCount (coaxialPencil n) = 2 * n - 2`. In particular, for `n = 3` (`luneCount = 4 > 2`),
  the unguarded `≤ 2n - 4` statement of Theorem 2 (`\label{theorem:lunes}`) in `arXiv:2403.05270`
  does not hold without the general-position hypothesis of Alon--Last--Pinchasi--Sharir (2001).
* **Mutual-lune triple-intersection lemma (`exists_triple_mem_of_isLuneIn_both`)**:
  When `3 ≤ F.card` and `IsPairwiseIntersecting F`, if both `(C₁, C₂)` and `(C₂, C₁)` create
  lunes in `F`, then every third circle `C₃ ∈ F \ {C₁, C₂}` passes through a common point of
  `C₁ ∩ C₂`. Consequently, under `NoTripleIntersection F` (the general-position hypothesis of
  `\cite{ALPS01}`), no pair of circles can support lunes in both directions.

* **Lune graph, bipartite planar embedding, and `2n - 4` bound (`luneGraph`,
  `isBipartite_luneGraph`, `isPlanarDrawing_luneGraph`, `isStraightLinePlanar_luneGraph`,
  `luneCount_le_two_mul_sub_four`)**:
  Under `IsPairwiseIntersecting F`, `NoTripleIntersection F`, and `3 ≤ F.card`, the geometric
  graph `luneGraph F` on circle centers is bipartite and admits a straight-line planar drawing on
  the exact circle centers, yielding `luneCount F ≤ 2 * F.card - 4`. Both `NoTripleIntersection F`
  (`luneCount_coaxialPencil_three`) and `3 ≤ F.card` (`luneCount_coaxialPencil_two`) are sharp.

## Main declarations

* `Papers.arxiv_2403_05270.coaxialPencilCircle`
* `Papers.arxiv_2403_05270.coaxialPencil`
* `Papers.arxiv_2403_05270.isPairwiseIntersecting_coaxialPencil`
* `Papers.arxiv_2403_05270.noNestedDiscs_coaxialPencil`
* `Papers.arxiv_2403_05270.luneCount_coaxialPencil_eq`
* `Papers.arxiv_2403_05270.luneCount_coaxialPencil_two`
* `Papers.arxiv_2403_05270.luneCount_coaxialPencil_three`
* `Papers.arxiv_2403_05270.NoTripleIntersection`
* `Papers.arxiv_2403_05270.exists_triple_mem_of_isLuneIn_both`
* `Papers.arxiv_2403_05270.luneGraph`
* `Papers.arxiv_2403_05270.isBipartite_luneGraph`
* `Papers.arxiv_2403_05270.isPlanarDrawing_luneGraph`
* `Papers.arxiv_2403_05270.isStraightLinePlanar_luneGraph`
* `Papers.arxiv_2403_05270.luneCount_le_two_mul_sub_four`

## Source correspondence

* `lenses_int_circles.tex` (Section 1, lines 173–183, Theorem 2
  `\label{theorem:lunes}`).

## Formalization notes

* Compiled Theorem 2 (`\label{theorem:lunes}`, lines 175–183) omits the general-position
  hypothesis (`NoTripleIntersection F`) and `3 ≤ F.card` condition from Alon--Last--Pinchasi--Sharir
  (2001): `coaxialPencil 3` determines `4 > 2 = 2 * 3 - 4` lunes (`luneCount_coaxialPencil_three`),
  and `coaxialPencil 2` determines `2 > 0 = 2 * 2 - 4` lunes even under `NoTripleIntersection`
  (`luneCount_coaxialPencil_two`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_05270

open EuclideanGeometry Set
open scoped EuclideanGeometry

/-! ### 1. Coaxial Pencil of `n` Circles Through `(0, 1)` and `(0, -1)` -/

/-- The `k`-th circle in the coaxial pencil through `(0, 1)` and `(0, -1)`, centered at
`((k : ℝ) + 1, 0)` with radius `Real.sqrt (((k : ℝ) + 1) ^ 2 + 1)`. -/
noncomputable def coaxialPencilCircle (k : ℕ) : Circle where
  center := !₂[(k : ℝ) + 1, 0]
  radius := Real.sqrt (((k : ℝ) + 1) ^ 2 + 1)

/-- The family of the first `n` coaxial circles through `(0, 1)` and `(0, -1)`. -/
noncomputable def coaxialPencil (n : ℕ) : Finset Circle :=
  let _ := Classical.decEq Circle
  (Finset.range n).image coaxialPencilCircle

private lemma coaxialPencilCircle_radius_pos (k : ℕ) :
    0 < (coaxialPencilCircle k).radius := by
  dsimp [coaxialPencilCircle]
  exact Real.sqrt_pos.mpr (by positivity)

private lemma coaxialPencilCircle_sq_sub_radius_sq (k : ℕ) (p : Plane) :
    dist p (coaxialPencilCircle k).center ^ 2 - (coaxialPencilCircle k).radius ^ 2 =
      (p 0 ^ 2 + p 1 ^ 2 - 1) - 2 * ((k : ℝ) + 1) * p 0 := by
  have hd : dist p (coaxialPencilCircle k).center ^ 2 =
      (p 0 - ((k : ℝ) + 1)) ^ 2 + p 1 ^ 2 := by
    rw [dist_eq_norm_vsub, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, coaxialPencilCircle, vsub_eq_sub, Real.norm_eq_abs, sq_abs]
  have hr : (coaxialPencilCircle k).radius ^ 2 = ((k : ℝ) + 1) ^ 2 + 1 := by
    dsimp [coaxialPencilCircle]
    exact Real.sq_sqrt (by positivity)
  rw [hd, hr]
  ring

private lemma mem_coaxialPencilCircle_iff (k : ℕ) (p : Plane) :
    p ∈ (coaxialPencilCircle k : Set Plane) ↔
      p 0 ^ 2 + p 1 ^ 2 - 1 = 2 * ((k : ℝ) + 1) * p 0 := by
  change dist p (coaxialPencilCircle k).center = (coaxialPencilCircle k).radius ↔ _
  have hr := coaxialPencilCircle_radius_pos k
  have hid := coaxialPencilCircle_sq_sub_radius_sq k p
  constructor
  · intro h; rw [h, sub_self] at hid; linarith
  · intro h; rw [h, sub_self] at hid
    nlinarith [dist_nonneg (x := p) (y := (coaxialPencilCircle k).center)]

private lemma mem_closedBall_coaxialPencilCircle_iff (k : ℕ) (p : Plane) :
    p ∈ Metric.closedBall (coaxialPencilCircle k).center (coaxialPencilCircle k).radius ↔
      p 0 ^ 2 + p 1 ^ 2 - 1 ≤ 2 * ((k : ℝ) + 1) * p 0 := by
  rw [Metric.mem_closedBall]
  have hr := coaxialPencilCircle_radius_pos k
  have hid := coaxialPencilCircle_sq_sub_radius_sq k p
  constructor
  · intro h
    have hle : dist p (coaxialPencilCircle k).center ^ 2 -
        (coaxialPencilCircle k).radius ^ 2 ≤ 0 := by
      nlinarith [dist_nonneg (x := p) (y := (coaxialPencilCircle k).center)]
    linarith
  · intro h
    nlinarith [dist_nonneg (x := p) (y := (coaxialPencilCircle k).center)]

private lemma mem_ball_coaxialPencilCircle_iff (k : ℕ) (p : Plane) :
    p ∈ Metric.ball (coaxialPencilCircle k).center (coaxialPencilCircle k).radius ↔
      p 0 ^ 2 + p 1 ^ 2 - 1 < 2 * ((k : ℝ) + 1) * p 0 := by
  rw [Metric.mem_ball]
  have hr := coaxialPencilCircle_radius_pos k
  have hid := coaxialPencilCircle_sq_sub_radius_sq k p
  constructor
  · intro h
    have hlt : dist p (coaxialPencilCircle k).center ^ 2 -
        (coaxialPencilCircle k).radius ^ 2 < 0 := by
      nlinarith [dist_nonneg (x := p) (y := (coaxialPencilCircle k).center)]
    linarith
  · intro h
    nlinarith [dist_nonneg (x := p) (y := (coaxialPencilCircle k).center)]

/-- Distinct indices `k : ℕ` define distinct circles `coaxialPencilCircle k`. -/
theorem coaxialPencilCircle_injective : Function.Injective coaxialPencilCircle := by
  intro j k h
  have hc : (coaxialPencilCircle j).center 0 = (coaxialPencilCircle k).center 0 :=
    congrArg (fun C : Circle ↦ C.center 0) h
  simp only [coaxialPencilCircle, Matrix.cons_val_zero] at hc
  exact Nat.cast_injective (by linarith : (j : ℝ) = (k : ℝ))

/-- The coaxial pencil `coaxialPencil n` contains `n` circles. -/
theorem card_coaxialPencil (n : ℕ) : (coaxialPencil n).card = n := by
  classical
  dsimp [coaxialPencil]
  rw [Finset.card_image_of_injective _ coaxialPencilCircle_injective, Finset.card_range]

/-- Every `coaxialPencil n` is a family of pairwise intersecting positive-radius circles. -/
theorem isPairwiseIntersecting_coaxialPencil (n : ℕ) :
    IsPairwiseIntersecting (coaxialPencil n) := by
  classical
  rw [isPairwiseIntersecting_iff]
  dsimp [coaxialPencil]
  refine ⟨?_, ?_⟩
  · intro C hC
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hC
    exact coaxialPencilCircle_radius_pos k
  · intro C₁ h1 C₂ h2
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h2
    refine ⟨!₂[0, 1], ?_, ?_⟩ <;>
    · rw [mem_coaxialPencilCircle_iff]
      simp [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- No closed disc in `coaxialPencil n` is contained in another distinct closed disc of the
pencil. -/
theorem noNestedDiscs_coaxialPencil (n : ℕ) :
    NoNestedDiscs (coaxialPencil n) := by
  classical
  rw [noNestedDiscs_iff]
  dsimp [coaxialPencil]
  intro C₁ h1 C₂ h2 hne hsub
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h2
  have hjk : j ≠ k := fun h ↦ hne (congrArg _ h)
  have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  set rj := (coaxialPencilCircle j).radius
  set rk := (coaxialPencilCircle k).radius
  have hrj_sq : rj ^ 2 = ((j : ℝ) + 1) ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hrk_sq : rk ^ 2 = ((k : ℝ) + 1) ^ 2 + 1 := Real.sq_sqrt (by positivity)
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hlt_r : (j : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hlt
    set p : Plane := !₂[(k : ℝ) + 1 + rk, 0]
    have hp_k : p ∈ Metric.closedBall (coaxialPencilCircle k).center rk := by
      rw [mem_closedBall_coaxialPencilCircle_iff]
      simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [hrk_sq]
    have hp_j := hsub hp_k
    rw [mem_closedBall_coaxialPencilCircle_iff] at hp_j
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one] at hp_j
    have hrk_pos : 0 < rk := coaxialPencilCircle_radius_pos k
    nlinarith [hrk_sq]
  · have hgt_r : (k : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hgt
    set p : Plane := !₂[(k : ℝ) + 1 - rk, 0]
    have hp_k : p ∈ Metric.closedBall (coaxialPencilCircle k).center rk := by
      rw [mem_closedBall_coaxialPencilCircle_iff]
      simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [hrk_sq]
    have hp_j := hsub hp_k
    rw [mem_closedBall_coaxialPencilCircle_iff] at hp_j
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one] at hp_j
    have hrk_pos : 0 < rk := coaxialPencilCircle_radius_pos k
    have h_left_neg : (k : ℝ) + 1 - rk < 0 := by nlinarith [hrk_sq]
    nlinarith [hrk_sq]

private lemma areCrossingCircles_coaxialPencilCircle {j k : ℕ} (hjk : j ≠ k) :
    AreCrossingCircles (coaxialPencilCircle j) (coaxialPencilCircle k) := by
  classical
  have hint : ((coaxialPencilCircle j : Set Plane) ∩ coaxialPencilCircle k).Nonempty := by
    refine ⟨!₂[0, 1], ?_, ?_⟩ <;>
    · rw [mem_coaxialPencilCircle_iff]
      simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases trichotomy_of_inter_nonempty (coaxialPencilCircle_radius_pos j)
    (coaxialPencilCircle_radius_pos k) (fun h ↦ hjk (coaxialPencilCircle_injective h)) hint with
    hext | hint_t | hcross
  · exfalso
    have hsing := hext.inter_eq_singleton
    have hm1 : !₂[0, 1] ∈ (coaxialPencilCircle j : Set Plane) ∩ coaxialPencilCircle k := by
      refine ⟨?_, ?_⟩ <;>
      · rw [mem_coaxialPencilCircle_iff]; simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hm2 : !₂[0, -1] ∈ (coaxialPencilCircle j : Set Plane) ∩ coaxialPencilCircle k := by
      refine ⟨?_, ?_⟩ <;>
      · rw [mem_coaxialPencilCircle_iff]; simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hsing] at hm1 hm2
    have heq : (!₂[(0 : ℝ), 1] : Plane) = !₂[0, -1] :=
      (Set.mem_singleton_iff.mp hm1).trans (Set.mem_singleton_iff.mp hm2).symm
    have h1 := congrArg (fun v : Plane ↦ v 1) heq
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    linarith
  · exfalso
    have hn := noNestedDiscs_coaxialPencil (max j k + 1)
    have hj_mem : coaxialPencilCircle j ∈ coaxialPencil (max j k + 1) := by
      dsimp [coaxialPencil]
      exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left j k)))
    have hk_mem : coaxialPencilCircle k ∈ coaxialPencil (max j k + 1) := by
      dsimp [coaxialPencil]
      exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right j k)))
    exact hn.not_areInternallyTouching (isPairwiseIntersecting_coaxialPencil _) hj_mem hk_mem hint_t
  · exact hcross

/-- Exact characterization of lunes in `coaxialPencil n`: two circles `C_j, C_k` (`j, k < n`)
create a lune if and only if `|j - k| = 1`. -/
theorem isLuneIn_coaxialPencil_iff {n j k : ℕ} (hj : j < n) (hk : k < n) :
    IsLuneIn (coaxialPencil n) (coaxialPencilCircle j) (coaxialPencilCircle k) ↔
      j + 1 = k ∨ k + 1 = j := by
  classical
  rw [isLuneIn_iff]
  have hj_mem : coaxialPencilCircle j ∈ coaxialPencil n := by
    dsimp [coaxialPencil]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)
  have hk_mem : coaxialPencilCircle k ∈ coaxialPencil n := by
    dsimp [coaxialPencil]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk)
  constructor
  · intro ⟨_, _, hcross, havoid⟩
    have hjk : j ≠ k := fun h ↦ hcross.ne (congrArg _ h)
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · left
      by_contra hne_succ
      have hmid_lt : j + 1 < k := by omega
      set m := j + 1
      have hm_mem : coaxialPencilCircle m ∈ coaxialPencil n := by
        dsimp [coaxialPencil]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
      have hm_ne_j : coaxialPencilCircle m ≠ coaxialPencilCircle j :=
        fun h ↦ (by omega : m ≠ j) (coaxialPencilCircle_injective h)
      have hm_ne_k : coaxialPencilCircle m ≠ coaxialPencilCircle k :=
        fun h ↦ (by omega : m ≠ k) (coaxialPencilCircle_injective h)
      set rm := (coaxialPencilCircle m).radius
      have hrm_sq : rm ^ 2 = ((m : ℝ) + 1) ^ 2 + 1 := Real.sq_sqrt (by positivity)
      have hrm_pos : 0 < rm := coaxialPencilCircle_radius_pos m
      set p : Plane := !₂[(m : ℝ) + 1 - rm, 0]
      have hp0_neg : p 0 < 0 := by
        simp only [p, Matrix.cons_val_zero]; nlinarith [hrm_sq]
      have hp_m : p ∈ (coaxialPencilCircle m : Set Plane) := by
        rw [mem_coaxialPencilCircle_iff]
        simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith [hrm_sq]
      have hj_lt_m : (j : ℝ) + 1 < (m : ℝ) + 1 := by
        have : (j : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (by omega); linarith
      have hm_lt_k : (m : ℝ) + 1 < (k : ℝ) + 1 := by
        have : (m : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hmid_lt; linarith
      have hp_cl_j : p ∈ Metric.closedBall (coaxialPencilCircle j).center
          (coaxialPencilCircle j).radius := by
        rw [mem_closedBall_coaxialPencilCircle_iff]
        have := (mem_coaxialPencilCircle_iff m p).mp hp_m
        nlinarith
      have hp_not_ball_k : p ∉ Metric.ball (coaxialPencilCircle k).center
          (coaxialPencilCircle k).radius := by
        rw [mem_ball_coaxialPencilCircle_iff, not_lt]
        have := (mem_coaxialPencilCircle_iff m p).mp hp_m
        nlinarith
      have hp_in_j := (havoid (coaxialPencilCircle m) hm_mem hm_ne_j hm_ne_k p
        ⟨hp_cl_j, hp_not_ball_k⟩ hp_m).1
      rw [mem_coaxialPencilCircle_iff] at hp_in_j hp_m
      nlinarith
    · right
      by_contra hne_succ
      have hmid_lt : k + 1 < j := by omega
      set m := k + 1
      have hm_mem : coaxialPencilCircle m ∈ coaxialPencil n := by
        dsimp [coaxialPencil]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
      have hm_ne_j : coaxialPencilCircle m ≠ coaxialPencilCircle j :=
        fun h ↦ (by omega : m ≠ j) (coaxialPencilCircle_injective h)
      have hm_ne_k : coaxialPencilCircle m ≠ coaxialPencilCircle k :=
        fun h ↦ (by omega : m ≠ k) (coaxialPencilCircle_injective h)
      set rm := (coaxialPencilCircle m).radius
      have hrm_sq : rm ^ 2 = ((m : ℝ) + 1) ^ 2 + 1 := Real.sq_sqrt (by positivity)
      have hrm_pos : 0 < rm := coaxialPencilCircle_radius_pos m
      set p : Plane := !₂[(m : ℝ) + 1 + rm, 0]
      have hp0_pos : 0 < p 0 := by
        simp only [p, Matrix.cons_val_zero]; positivity
      have hp_m : p ∈ (coaxialPencilCircle m : Set Plane) := by
        rw [mem_coaxialPencilCircle_iff]
        simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith [hrm_sq]
      have hk_lt_m : (k : ℝ) + 1 < (m : ℝ) + 1 := by
        have : (k : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (by omega); linarith
      have hm_lt_j : (m : ℝ) + 1 < (j : ℝ) + 1 := by
        have : (m : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hmid_lt; linarith
      have hp_cl_j : p ∈ Metric.closedBall (coaxialPencilCircle j).center
          (coaxialPencilCircle j).radius := by
        rw [mem_closedBall_coaxialPencilCircle_iff]
        have := (mem_coaxialPencilCircle_iff m p).mp hp_m
        nlinarith
      have hp_not_ball_k : p ∉ Metric.ball (coaxialPencilCircle k).center
          (coaxialPencilCircle k).radius := by
        rw [mem_ball_coaxialPencilCircle_iff, not_lt]
        have := (mem_coaxialPencilCircle_iff m p).mp hp_m
        nlinarith
      have hp_in_j := (havoid (coaxialPencilCircle m) hm_mem hm_ne_j hm_ne_k p
        ⟨hp_cl_j, hp_not_ball_k⟩ hp_m).1
      rw [mem_coaxialPencilCircle_iff] at hp_in_j hp_m
      nlinarith
  · rintro (rfl | rfl)
    · refine ⟨hj_mem, hk_mem, areCrossingCircles_coaxialPencilCircle (by omega), ?_⟩
      intro C₃ h3 hne3j hne3k p ⟨hp_j, hp_not_k⟩ hp3
      dsimp [coaxialPencil] at h3
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp h3
      have hmj : m ≠ j := fun h ↦ hne3j (congrArg _ h)
      have hmk : m ≠ j + 1 := fun h ↦ hne3k (congrArg _ h)
      rw [mem_closedBall_coaxialPencilCircle_iff] at hp_j
      rw [mem_ball_coaxialPencilCircle_iff, not_lt] at hp_not_k
      rw [mem_coaxialPencilCircle_iff] at hp3
      rw [mem_coaxialPencilCircle_iff, mem_coaxialPencilCircle_iff]
      have hj1_lt : (j : ℝ) + 1 < ((j + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
      have hp0_le : p 0 ≤ 0 := by nlinarith
      rcases lt_or_gt_of_ne hmj with hlt | hgt
      · have h_lt : (m : ℝ) + 1 < (j : ℝ) + 1 := by
          have : (m : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hlt; linarith
        have hp0_eq : p 0 = 0 := by nlinarith
        rw [hp0_eq] at hp3
        exact ⟨by rw [hp0_eq]; linarith, by rw [hp0_eq]; linarith⟩
      · have h_gt : ((j + 1 : ℕ) : ℝ) + 1 < (m : ℝ) + 1 := by
          have : (j + 1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : j + 1 < m)
          push_cast; linarith
        have hp0_eq : p 0 = 0 := by nlinarith
        rw [hp0_eq] at hp3
        exact ⟨by rw [hp0_eq]; linarith, by rw [hp0_eq]; linarith⟩
    · refine ⟨hj_mem, hk_mem, areCrossingCircles_coaxialPencilCircle (by omega), ?_⟩
      intro C₃ h3 hne3j hne3k p ⟨hp_j, hp_not_k⟩ hp3
      dsimp [coaxialPencil] at h3
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp h3
      have hmj : m ≠ k + 1 := fun h ↦ hne3j (congrArg _ h)
      have hmk : m ≠ k := fun h ↦ hne3k (congrArg _ h)
      rw [mem_closedBall_coaxialPencilCircle_iff] at hp_j
      rw [mem_ball_coaxialPencilCircle_iff, not_lt] at hp_not_k
      rw [mem_coaxialPencilCircle_iff] at hp3
      rw [mem_coaxialPencilCircle_iff, mem_coaxialPencilCircle_iff]
      have hk1_lt : (k : ℝ) + 1 < ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
      have hp0_ge : 0 ≤ p 0 := by nlinarith
      rcases lt_or_gt_of_ne hmk with hlt | hgt
      · have h_lt : (m : ℝ) + 1 < (k : ℝ) + 1 := by
          have : (m : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hlt; linarith
        have hp0_eq : p 0 = 0 := by nlinarith
        rw [hp0_eq] at hp3
        exact ⟨by rw [hp0_eq]; linarith, by rw [hp0_eq]; linarith⟩
      · have h_gt : ((k + 1 : ℕ) : ℝ) + 1 < (m : ℝ) + 1 := by
          have : (k + 1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : k + 1 < m)
          push_cast; linarith
        have hp0_eq : p 0 = 0 := by nlinarith
        rw [hp0_eq] at hp3
        exact ⟨by rw [hp0_eq]; linarith, by rw [hp0_eq]; linarith⟩

/-- **Exact lune count on `coaxialPencil n`**: for every `n ≥ 1`, `coaxialPencil n` determines
`2 * n - 2` lunes. -/
theorem luneCount_coaxialPencil_eq {n : ℕ} (hn : 1 ≤ n) :
    luneCount (coaxialPencil n) = 2 * n - 2 := by
  classical
  rw [luneCount_def]
  let idxPairs : Finset (ℕ × ℕ) :=
    ((Finset.range (n - 1)).image fun k ↦ (k, k + 1)) ∪
      ((Finset.range (n - 1)).image fun k ↦ (k + 1, k))
  have himg : idxPairs.image (fun p ↦ (coaxialPencilCircle p.1, coaxialPencilCircle p.2)) =
      lunePairs (coaxialPencil n) := by
    ext q
    simp only [Finset.mem_image, mem_lunePairs_iff, idxPairs, Finset.mem_union,
      Finset.mem_range]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨k, hk, heq⟩ | ⟨k, hk, heq⟩, rfl⟩
      · cases heq
        exact (isLuneIn_coaxialPencil_iff (by omega) (by omega)).mpr (Or.inl rfl)
      · cases heq
        exact (isLuneIn_coaxialPencil_iff (by omega) (by omega)).mpr (Or.inr rfl)
    · intro hlune
      have hlune' := isLuneIn_iff.mp hlune
      dsimp [coaxialPencil] at hlune'
      obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp hlune'.1
      obtain ⟨k, hk, hk_eq⟩ := Finset.mem_image.mp hlune'.2.1
      rw [Finset.mem_range] at hj hk
      rw [← hj_eq, ← hk_eq] at hlune
      rcases (isLuneIn_coaxialPencil_iff hj hk).mp hlune with rfl | rfl
      · exact ⟨(j, j + 1), Or.inl ⟨j, by omega, rfl⟩, Prod.ext hj_eq hk_eq⟩
      · exact ⟨(k + 1, k), Or.inr ⟨k, by omega, rfl⟩, Prod.ext hj_eq hk_eq⟩
  have hinj_pair : Function.Injective (fun p : ℕ × ℕ ↦
      (coaxialPencilCircle p.1, coaxialPencilCircle p.2)) := by
    intro p₁ p₂ h
    exact Prod.ext (coaxialPencilCircle_injective (congrArg Prod.fst h))
      (coaxialPencilCircle_injective (congrArg Prod.snd h))
  have hdisj : Disjoint ((Finset.range (n - 1)).image fun k ↦ (k, k + 1))
      ((Finset.range (n - 1)).image fun k ↦ (k + 1, k)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨k₂, _, heq⟩ := Finset.mem_image.mp hp2
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    omega
  rw [← himg, Finset.card_image_of_injective _ hinj_pair, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun a b h ↦ by injection h),
    Finset.card_image_of_injective _ (fun a b h ↦ by injection h), Finset.card_range]
  omega

/-- Three coaxial circles through `(0, 1)` and `(0, -1)` (`coaxialPencil 3`) form a pairwise
intersecting family with `NoNestedDiscs` whose arrangement determines `4 > 2 = 2 * 3 - 4`
lunes. -/
theorem luneCount_coaxialPencil_three :
    (coaxialPencil 3).card = 3 ∧
      IsPairwiseIntersecting (coaxialPencil 3) ∧
      NoNestedDiscs (coaxialPencil 3) ∧
      luneCount (coaxialPencil 3) = 4 ∧
      2 * (coaxialPencil 3).card - 4 < luneCount (coaxialPencil 3) := by
  refine ⟨card_coaxialPencil 3, isPairwiseIntersecting_coaxialPencil 3,
    noNestedDiscs_coaxialPencil 3, luneCount_coaxialPencil_eq (by decide), ?_⟩
  rw [card_coaxialPencil 3, luneCount_coaxialPencil_eq (by decide)]
  decide

/-! ### 2. General-Position Triple-Intersection Obstruction for Mutual Lunes -/

/-- A family `F` of circles has **no triple intersection** if no point of the plane lies on three
pairwise distinct circles of `F`. -/
def NoTripleIntersection (F : Finset Circle) : Prop :=
  ∀ C₁ ∈ F, ∀ C₂ ∈ F, ∀ C₃ ∈ F, C₁ ≠ C₂ → C₂ ≠ C₃ → C₁ ≠ C₃ →
    ∀ p : Plane, ¬ (p ∈ (C₁ : Set Plane) ∧ p ∈ (C₂ : Set Plane) ∧ p ∈ (C₃ : Set Plane))

/-- If `F` is pairwise intersecting and both `(C₁, C₂)` and `(C₂, C₁)` create lunes in `F`, then
every third circle `C₃ ∈ F \ {C₁, C₂}` intersects `C₁` exclusively at points of `C₁ ∩ C₂`,
forcing a triple intersection point in `C₁ ∩ C₂ ∩ C₃`. -/
theorem exists_triple_mem_of_isLuneIn_both {F : Finset Circle}
    (hF : IsPairwiseIntersecting F) {C₁ C₂ C₃ : Circle}
    (h3 : C₃ ∈ F) (h31 : C₃ ≠ C₁) (h32 : C₃ ≠ C₂)
    (hl12 : IsLuneIn F C₁ C₂) (hl21 : IsLuneIn F C₂ C₁) :
    ∃ p : Plane, p ∈ (C₁ : Set Plane) ∧ p ∈ (C₂ : Set Plane) ∧ p ∈ (C₃ : Set Plane) := by
  obtain ⟨_, hFinter⟩ := isPairwiseIntersecting_iff.mp hF
  obtain ⟨h1_mem, _, _, hav12⟩ := isLuneIn_iff.mp hl12
  obtain ⟨_, _, _, hav21⟩ := isLuneIn_iff.mp hl21
  obtain ⟨p, hp3, hp1⟩ := hFinter C₃ h3 C₁ h1_mem
  by_cases hp_ball2 : p ∈ Metric.ball C₂.center C₂.radius
  · have hp_cl2 : p ∈ Metric.closedBall C₂.center C₂.radius :=
      Metric.ball_subset_closedBall hp_ball2
    have hp_not_ball1 : p ∉ Metric.ball C₁.center C₁.radius := by
      rw [Metric.mem_ball, not_lt]; exact le_of_eq (Metric.mem_sphere.mp hp1).symm
    obtain ⟨hp2', hp1'⟩ := hav21 C₃ h3 h32 h31 p ⟨hp_cl2, hp_not_ball1⟩ hp3
    exact ⟨p, hp1', hp2', hp3⟩
  · have hp_cl1 : p ∈ Metric.closedBall C₁.center C₁.radius := Metric.sphere_subset_closedBall hp1
    obtain ⟨hp1', hp2'⟩ := hav12 C₃ h3 h31 h32 p ⟨hp_cl1, hp_ball2⟩ hp3
    exact ⟨p, hp1', hp2', hp3⟩

/-- Under `IsPairwiseIntersecting F` and `NoTripleIntersection F`, once `3 ≤ F.card`, no pair of
circles can support lunes in both directions. -/
theorem not_isLuneIn_both_of_noTripleIntersection {F : Finset Circle}
    (hF : IsPairwiseIntersecting F) (hgen : NoTripleIntersection F)
    (hcard : 3 ≤ F.card) {C₁ C₂ : Circle} (hl12 : IsLuneIn F C₁ C₂) :
    ¬ IsLuneIn F C₂ C₁ := by
  classical
  intro hl21
  obtain ⟨h1_mem, h2_mem, hcross12, _⟩ := isLuneIn_iff.mp hl12
  have h12 : C₁ ≠ C₂ := hcross12.ne
  have h1 := Finset.card_erase_add_one h1_mem
  have h2_mem' : C₂ ∈ F.erase C₁ := Finset.mem_erase.mpr ⟨h12.symm, h2_mem⟩
  have h2 := Finset.card_erase_add_one h2_mem'
  have hcard_erase2 : 1 ≤ ((F.erase C₁).erase C₂).card := by omega
  obtain ⟨C₃, h3_mem⟩ := Finset.card_pos.mp hcard_erase2
  rw [Finset.mem_erase, Finset.mem_erase] at h3_mem
  obtain ⟨p, hp1, hp2, hp3⟩ :=
    exists_triple_mem_of_isLuneIn_both hF h3_mem.2.2 h3_mem.2.1 h3_mem.1 hl12 hl21
  exact hgen C₁ h1_mem C₂ h2_mem C₃ h3_mem.2.2 h12 h3_mem.1.symm h3_mem.2.1.symm p
    ⟨hp1, hp2, hp3⟩

/-- Concrete `n = 2` counterexample showing that `3 ≤ F.card` is also needed in Euler's bound:
two crossing circles in `coaxialPencil 2` trivially satisfy `NoTripleIntersection` and have
`2 > 0 = 2 * 2 - 4` lunes. -/
theorem luneCount_coaxialPencil_two :
    (coaxialPencil 2).card = 2 ∧
      IsPairwiseIntersecting (coaxialPencil 2) ∧
      NoNestedDiscs (coaxialPencil 2) ∧
      NoTripleIntersection (coaxialPencil 2) ∧
      luneCount (coaxialPencil 2) = 2 ∧
      2 * (coaxialPencil 2).card - 4 < luneCount (coaxialPencil 2) := by
  classical
  refine ⟨card_coaxialPencil 2, isPairwiseIntersecting_coaxialPencil 2,
    noNestedDiscs_coaxialPencil 2, ?_, luneCount_coaxialPencil_eq (by decide), ?_⟩
  · intro C₁ h1 C₂ h2 C₃ h3 h12 h23 h13 _ _
    dsimp [coaxialPencil] at h1 h2 h3
    obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_image.mp h2
    obtain ⟨i₃, hi₃, rfl⟩ := Finset.mem_image.mp h3
    rw [Finset.mem_range] at hi₁ hi₂ hi₃
    have h12' : i₁ ≠ i₂ := fun h ↦ h12 (congrArg _ h)
    have h23' : i₂ ≠ i₃ := fun h ↦ h23 (congrArg _ h)
    have h13' : i₁ ≠ i₃ := fun h ↦ h13 (congrArg _ h)
    omega
  · rw [card_coaxialPencil 2, luneCount_coaxialPencil_eq (by decide)]
    decide

/-! ### 3. Bipartite Straight-Line Planar Embedding and the `2n - 4` Lune Bound -/

/-- The undirected geometric lune graph on `F`: two circles `u, v ∈ F` are adjacent iff either
`(u.1, v.1)` or `(v.1, u.1)` creates a lune in `F`. -/
def luneGraph (F : Finset Circle) : SimpleGraph F where
  Adj u v := IsLuneIn F u.1 v.1 ∨ IsLuneIn F v.1 u.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦
    h.elim (fun hl ↦ (isLuneIn_iff.mp hl).2.2.1.ne rfl)
      (fun hl ↦ (isLuneIn_iff.mp hl).2.2.1.ne rfl)⟩

@[simp]
theorem luneGraph_adj {F : Finset Circle} {u v : F} :
    (luneGraph F).Adj u v ↔ IsLuneIn F u.1 v.1 ∨ IsLuneIn F v.1 u.1 := by
  unfold luneGraph; rfl

/-- Under `IsPairwiseIntersecting F` and `NoTripleIntersection F`, the lune graph `luneGraph F` is
bipartite (`SimpleGraph.IsBipartite`). -/
theorem isBipartite_luneGraph {F : Finset Circle}
    (hF : IsPairwiseIntersecting F) (hgen : NoTripleIntersection F) :
    (luneGraph F).IsBipartite := by
  classical
  by_cases hcard : F.card ≤ 2
  · let e : F ≃ Fin (Fintype.card F) := Fintype.equivFin F
    have hc : Fintype.card F = F.card := Fintype.card_coe F
    refine ⟨SimpleGraph.Coloring.mk
      (fun u ↦ ⟨(e u).1, lt_of_lt_of_le (e u).2 (hc.le.trans hcard)⟩) ?_⟩
    intro u v huv heq
    have hval : (e u).1 = (e v).1 := congrArg (Fin.val : Fin 2 → ℕ) heq
    exact (luneGraph F).ne_of_adj huv (e.injective (Fin.ext hval))
  · have h3 : 3 ≤ F.card := by omega
    obtain ⟨_, hFinter⟩ := isPairwiseIntersecting_iff.mp hF
    let A : Set F := {u : F | ∃ v : F, IsLuneIn F u.1 v.1}
    let B : Set F := Aᶜ
    refine SimpleGraph.IsBipartiteWith.isBipartite (G := luneGraph F) (s := A) (t := B)
      ⟨disjoint_compl_right, ?_⟩
    have h_split : ∀ {x y : F}, IsLuneIn F x.1 y.1 → x ∈ A ∧ y ∈ B := by
      intro x y hxy
      refine ⟨⟨y, hxy⟩, fun ⟨w, hyw⟩ ↦ ?_⟩
      by_cases hwx : w = x
      · subst hwx
        exact not_isLuneIn_both_of_noTripleIntersection hF hgen h3 hxy hyw
      · obtain ⟨_, _, hcross_xy, hav_xy⟩ := isLuneIn_iff.mp hxy
        obtain ⟨_, _, hcross_yw, hav_yw⟩ := isLuneIn_iff.mp hyw
        have hxy_ne : x.1 ≠ y.1 := hcross_xy.ne
        have hyw_ne : y.1 ≠ w.1 := hcross_yw.ne
        have hxw_ne : x.1 ≠ w.1 := fun h ↦ hwx (Subtype.ext h.symm)
        obtain ⟨p, hpx, hpw⟩ := hFinter x.1 x.2 w.1 w.2
        by_cases hp_y : p ∈ Metric.ball y.1.center y.1.radius
        · have hp_not_w : p ∉ Metric.ball w.1.center w.1.radius := by
            rw [Metric.mem_ball, not_lt]; exact le_of_eq (Metric.mem_sphere.mp hpw).symm
          obtain ⟨hpy, _⟩ := hav_yw x.1 x.2 hxy_ne hxw_ne p
            ⟨Metric.ball_subset_closedBall hp_y, hp_not_w⟩ hpx
          exact hgen x.1 x.2 y.1 y.2 w.1 w.2 hxy_ne hyw_ne hxw_ne p ⟨hpx, hpy, hpw⟩
        · obtain ⟨_, hpy⟩ := hav_xy w.1 w.2 hxw_ne.symm hyw_ne.symm p
            ⟨Metric.sphere_subset_closedBall hpx, hp_y⟩ hpw
          exact hgen x.1 x.2 y.1 y.2 w.1 w.2 hxy_ne hyw_ne hxw_ne p ⟨hpx, hpy, hpw⟩
    intro u v huv
    rw [luneGraph_adj] at huv
    rcases huv with huv | hvu
    · exact Or.inl (h_split huv)
    · exact Or.inr ((h_split hvu).symm)

/-- Canonical identification of `Plane = EuclideanSpace ℝ (Fin 2)` with `ℂ` used for planar
drawings of geometric graphs. -/
def planeToComplex (p : Plane) : ℂ := ⟨p 0, p 1⟩

private lemma planeToComplex_injective : Function.Injective planeToComplex := by
  intro a b h
  ext i; fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

private lemma planeToComplex_lineMap (a b : Plane) (t : ℝ) :
    planeToComplex (AffineMap.lineMap a b t) =
      AffineMap.lineMap (planeToComplex a) (planeToComplex b) t := by
  apply Complex.ext <;> simp [planeToComplex, AffineMap.lineMap_apply, Complex.real_smul]

/-- If `(C₁, C₂)` creates a lune in a pairwise intersecting family `F`, then no circle center
`C₃.center` (`C₃ ∈ F`) lies on the open segment `(C₁.center, C₂.center)`. -/
private lemma no_center_on_lune_openSegment {F : Finset Circle} (hF : IsPairwiseIntersecting F)
    {C₁ C₂ C₃ : Circle} (h3 : C₃ ∈ F) (hl : IsLuneIn F C₁ C₂) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1)
    (hC3 : C₃.center = AffineMap.lineMap C₁.center C₂.center t) : False := by
  obtain ⟨hFrad, hFinter⟩ := isPairwiseIntersecting_iff.mp hF
  obtain ⟨h1, h2, hcross, hav⟩ := isLuneIn_iff.mp hl
  have hc12 : C₁.center ≠ C₂.center := hcross.center_ne
  have hC3_ne1 : C₃ ≠ C₁ := by
    intro h31
    have hc31 : C₃.center = C₁.center := congrArg Sphere.center h31
    have h0 : t • (C₂.center -ᵥ C₁.center) = 0 := by
      have := congrArg (· -ᵥ C₁.center) (hc31.symm.trans hC3)
      rw [vsub_self, AffineMap.lineMap_apply, vadd_vsub] at this
      exact this.symm
    exact hc12.symm (vsub_eq_zero_iff_eq.mp ((smul_eq_zero.mp h0).resolve_left (ne_of_gt ht0)))
  have hC3_ne2 : C₃ ≠ C₂ := by
    intro h32
    have hc32 : C₃.center = C₂.center := congrArg Sphere.center h32
    have h0 : (1 - t) • (C₁.center -ᵥ C₂.center) = 0 := by
      have h1_eq : C₂.center -ᵥ C₂.center = (1 - t) • (C₁.center -ᵥ C₂.center) := by
        calc C₂.center -ᵥ C₂.center
            = AffineMap.lineMap C₁.center C₂.center t -ᵥ C₂.center := by rw [← hC3, hc32]
          _ = (1 - t) • (C₁.center -ᵥ C₂.center) := by
              rw [AffineMap.lineMap_apply, vadd_vsub_assoc]
              ext i
              simp only [vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
                smul_eq_mul]
              ring
      rw [vsub_self] at h1_eq
      exact h1_eq.symm
    exact hc12 (vsub_eq_zero_iff_eq.mp
      ((smul_eq_zero.mp h0).resolve_left (ne_of_gt (sub_pos.mpr ht1))))
  set d : ℝ := dist C₁.center C₂.center
  have hd_pos : 0 < d := dist_pos.mpr hc12
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  set u : Plane := (1 / d) • (C₁.center -ᵥ C₂.center)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (le_of_lt hd_pos)),
      ← dist_eq_norm_vsub, one_div_mul_cancel hd_ne]
  have hA12 : C₁.center -ᵥ C₂.center = d • u := by
    simp only [u, smul_smul, mul_one_div, div_self hd_ne, one_smul]
  have hA31 : C₃.center -ᵥ C₁.center = (-(t * d)) • u := by
    rw [hC3, AffineMap.lineMap_apply, vadd_vsub]
    have hv : C₂.center -ᵥ C₁.center = -(C₁.center -ᵥ C₂.center) := (neg_vsub_eq_vsub_rev _ _).symm
    rw [hv, hA12, smul_neg, neg_smul, smul_smul]
  have hA32 : C₃.center -ᵥ C₂.center = ((1 - t) * d) • u := by
    calc C₃.center -ᵥ C₂.center
        = (C₃.center -ᵥ C₁.center) + (C₁.center -ᵥ C₂.center) := by
            simp only [vsub_eq_sub]; abel
      _ = (-(t * d)) • u + d • u := by rw [hA31, hA12]
      _ = ((1 - t) * d) • u := by rw [← add_smul]; congr 1; ring
  have hr₁ : 0 < C₁.radius := hFrad C₁ h1
  have hr₂ : 0 < C₂.radius := hFrad C₂ h2
  have hr₃ : 0 < C₃.radius := hFrad C₃ h3
  set p : Plane := C₃.radius • u +ᵥ C₃.center
  have hp3 : p ∈ (C₃ : Set Plane) := by
    change dist p C₃.center = C₃.radius
    rw [dist_vadd_left, norm_smul, Real.norm_of_nonneg (le_of_lt hr₃), hu_norm, mul_one]
  have hp_d2 : dist p C₂.center = (1 - t) * d + C₃.radius := by
    have hv : p -ᵥ C₂.center = ((1 - t) * d + C₃.radius) • u := by
      calc p -ᵥ C₂.center = C₃.radius • u + (C₃.center -ᵥ C₂.center) := vadd_vsub_assoc _ _ _
        _ = C₃.radius • u + ((1 - t) * d) • u := by rw [hA32]
        _ = ((1 - t) * d + C₃.radius) • u := by rw [← add_smul]; congr 1; ring
    have hpos : 0 ≤ (1 - t) * d + C₃.radius := by nlinarith [sub_pos.mpr ht1]
    rw [dist_eq_norm_vsub, hv, norm_smul, Real.norm_of_nonneg hpos, hu_norm, mul_one]
  have hp_d1 : dist p C₁.center = |C₃.radius - t * d| := by
    have hv : p -ᵥ C₁.center = (C₃.radius - t * d) • u := by
      calc p -ᵥ C₁.center = C₃.radius • u + (C₃.center -ᵥ C₁.center) := vadd_vsub_assoc _ _ _
        _ = C₃.radius • u + (-(t * d)) • u := by rw [hA31]
        _ = (C₃.radius - t * d) • u := by rw [← add_smul]; congr 1
    rw [dist_eq_norm_vsub, hv, norm_smul, Real.norm_eq_abs, hu_norm, mul_one]
  have hd32 : dist C₂.center C₃.center = (1 - t) * d := by
    rw [dist_comm, dist_eq_norm_vsub, hA32, norm_smul,
      Real.norm_of_nonneg (by nlinarith [sub_pos.mpr ht1]), hu_norm, mul_one]
  have hd13 : dist C₁.center C₃.center = t * d := by
    rw [dist_comm, dist_eq_norm_vsub, hA31, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by nlinarith), hu_norm, mul_one]
  have hp_not_b2 : p ∉ Metric.ball C₂.center C₂.radius := by
    obtain ⟨y, hy2, hy3⟩ := hFinter C₂ h2 C₃ h3
    have hy2' : dist C₂.center y = C₂.radius := by rw [dist_comm]; exact Metric.mem_sphere.mp hy2
    have hy3' : dist y C₃.center = C₃.radius := Metric.mem_sphere.mp hy3
    have htri := dist_triangle C₂.center C₃.center y
    rw [hd32, hy2', dist_comm C₃.center y, hy3'] at htri
    rw [Metric.mem_ball, not_lt, hp_d2]; exact htri
  have hp_cl1 : p ∈ Metric.closedBall C₁.center C₁.radius := by
    obtain ⟨z, hz1, hz3⟩ := hFinter C₁ h1 C₃ h3
    have hz1' : dist z C₁.center = C₁.radius := Metric.mem_sphere.mp hz1
    have hz3' : dist z C₃.center = C₃.radius := Metric.mem_sphere.mp hz3
    have htri1 := dist_triangle C₃.center C₁.center z
    have htri2 := dist_triangle C₁.center z C₃.center
    rw [dist_comm C₃.center C₁.center, hd13, dist_comm C₁.center z, hz1',
      dist_comm C₃.center z, hz3'] at htri1
    rw [hd13, dist_comm C₁.center z, hz1', hz3'] at htri2
    rw [Metric.mem_closedBall, hp_d1, abs_le]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hp1, hp2⟩ := hav C₃ h3 hC3_ne1 hC3_ne2 p ⟨hp_cl1, hp_not_b2⟩ hp3
  have hp1' : |C₃.radius - t * d| = C₁.radius := by rw [← hp_d1]; exact Metric.mem_sphere.mp hp1
  have hp2' : (1 - t) * d + C₃.radius = C₂.radius := by
    rw [← hp_d2]; exact Metric.mem_sphere.mp hp2
  obtain ⟨_, _, hlt_abs, hlt_sum⟩ := areCrossingCircles_iff.mp hcross
  rcases le_total (t * d) C₃.radius with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hp1'
    have hdiff : C₂.radius - C₁.radius = d := by linarith
    have h1 := (abs_lt.mp hlt_abs).1
    dsimp only [d] at hdiff; linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hp1'
    have hsum : C₁.radius + C₂.radius = d := by linarith
    dsimp only [d] at hsum; linarith

private lemma lineMap_symm_plane (a b : Plane) (t : ℝ) :
    AffineMap.lineMap a b t = AffineMap.lineMap b a (1 - t) := by
  ext i
  simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

private lemma no_shared_endpoint_lune_openSegments {F : Finset Circle}
    (hF : IsPairwiseIntersecting F) {C₀ C₁ C₂ : Circle}
    (hl01 : IsLuneIn F C₀ C₁ ∨ IsLuneIn F C₁ C₀)
    (hl02 : IsLuneIn F C₀ C₂ ∨ IsLuneIn F C₂ C₀)
    (hne12 : C₁ ≠ C₂) {s t : ℝ} (hs0 : 0 < s) (_hs1 : s < 1) (ht0 : 0 < t) (_ht1 : t < 1)
    (heq : AffineMap.lineMap C₀.center C₁.center s =
      AffineMap.lineMap C₀.center C₂.center t) : False := by
  have hvec : s • (C₁.center -ᵥ C₀.center) = t • (C₂.center -ᵥ C₀.center) := by
    have := congrArg (· -ᵥ C₀.center) heq
    simpa only [AffineMap.lineMap_apply, vadd_vsub] using this
  have hC1_mem : C₁ ∈ F :=
    hl01.elim (fun h ↦ (isLuneIn_iff.mp h).2.1) (fun h ↦ (isLuneIn_iff.mp h).1)
  have hC2_mem : C₂ ∈ F :=
    hl02.elim (fun h ↦ (isLuneIn_iff.mp h).2.1) (fun h ↦ (isLuneIn_iff.mp h).1)
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · have hC2_eq : C₂.center = AffineMap.lineMap C₀.center C₁.center (s / t) := by
      have ht_ne : t ≠ 0 := ne_of_gt ht0
      have hv : C₂.center -ᵥ C₀.center = (s / t) • (C₁.center -ᵥ C₀.center) := by
        apply smul_right_injective Plane ht_ne
        dsimp only
        rw [smul_smul, mul_div_cancel₀ _ ht_ne, hvec]
      calc C₂.center = (C₂.center -ᵥ C₀.center) +ᵥ C₀.center := (vsub_vadd _ _).symm
        _ = AffineMap.lineMap C₀.center C₁.center (s / t) := by
            rw [hv, AffineMap.lineMap_apply]
    rcases hl01 with hl01 | hl10
    · exact no_center_on_lune_openSegment hF hC2_mem hl01
        (div_pos hs0 ht0) ((div_lt_one ht0).mpr hlt) hC2_eq
    · exact no_center_on_lune_openSegment hF hC2_mem hl10
        (sub_pos.mpr ((div_lt_one ht0).mpr hlt)) (by rw [sub_lt_self_iff]; exact div_pos hs0 ht0)
        (hC2_eq.trans (lineMap_symm_plane _ _ _))
  · have hcenter : C₁.center = C₂.center := by
      have hv : C₁.center -ᵥ C₀.center = C₂.center -ᵥ C₀.center :=
        smul_right_injective Plane (ne_of_gt hs0) hvec
      calc C₁.center = (C₁.center -ᵥ C₀.center) +ᵥ C₀.center := (vsub_vadd _ _).symm
        _ = (C₂.center -ᵥ C₀.center) +ᵥ C₀.center := by rw [hv]
        _ = C₂.center := vsub_vadd _ _
    exact hne12 (center_injective_of_isPairwiseIntersecting hF hC1_mem hC2_mem hcenter)
  · have hC1_eq : C₁.center = AffineMap.lineMap C₀.center C₂.center (t / s) := by
      have hs_ne : s ≠ 0 := ne_of_gt hs0
      have hv : C₁.center -ᵥ C₀.center = (t / s) • (C₂.center -ᵥ C₀.center) := by
        apply smul_right_injective Plane hs_ne
        dsimp only
        rw [smul_smul, mul_div_cancel₀ _ hs_ne, hvec]
      calc C₁.center = (C₁.center -ᵥ C₀.center) +ᵥ C₀.center := (vsub_vadd _ _).symm
        _ = AffineMap.lineMap C₀.center C₂.center (t / s) := by
            rw [hv, AffineMap.lineMap_apply]
    rcases hl02 with hl02 | hl20
    · exact no_center_on_lune_openSegment hF hC1_mem hl02
        (div_pos ht0 hs0) ((div_lt_one hs0).mpr hgt) hC1_eq
    · exact no_center_on_lune_openSegment hF hC1_mem hl20
        (sub_pos.mpr ((div_lt_one hs0).mpr hgt)) (by rw [sub_lt_self_iff]; exact div_pos ht0 hs0)
        (hC1_eq.trans (lineMap_symm_plane _ _ _))

private lemma circlePower_lin_comb_const {C₀ C₁ C₂ C₃ : Circle} {s t : ℝ}
    (hX : AffineMap.lineMap C₀.center C₁.center s = AffineMap.lineMap C₂.center C₃.center t)
    (p q : Plane) :
    ((1 - s) * (dist p C₀.center ^ 2 - C₀.radius ^ 2) +
        s * (dist p C₁.center ^ 2 - C₁.radius ^ 2)) -
      ((1 - t) * (dist p C₂.center ^ 2 - C₂.radius ^ 2) +
        t * (dist p C₃.center ^ 2 - C₃.radius ^ 2)) =
    ((1 - s) * (dist q C₀.center ^ 2 - C₀.radius ^ 2) +
        s * (dist q C₁.center ^ 2 - C₁.radius ^ 2)) -
      ((1 - t) * (dist q C₂.center ^ 2 - C₂.radius ^ 2) +
        t * (dist q C₃.center ^ 2 - C₃.radius ^ 2)) := by
  have hX_vec : (1 - s) • C₀.center + s • C₁.center = (1 - t) • C₂.center + t • C₃.center := by
    have h0 : AffineMap.lineMap C₀.center C₁.center s =
        (1 - s) • C₀.center + s • C₁.center := by
      ext i; simp [AffineMap.lineMap_apply]; ring
    have h1 : AffineMap.lineMap C₂.center C₃.center t =
        (1 - t) • C₂.center + t • C₃.center := by
      ext i; simp [AffineMap.lineMap_apply]; ring
    rw [← h0, ← h1, hX]
  have hid : ∀ x c : Plane, ∀ r : ℝ,
      dist x c ^ 2 - r ^ 2 = ‖x‖ ^ 2 - 2 * @inner ℝ Plane _ x c + (‖c‖ ^ 2 - r ^ 2) := by
    intro x c r
    rw [dist_eq_norm_vsub]
    have hsub : x -ᵥ c = x - c := rfl
    rw [hsub, norm_sub_sq_real]
    ring
  have hcomb : ∀ x : Plane,
      ((1 - s) * (dist x C₀.center ^ 2 - C₀.radius ^ 2) +
          s * (dist x C₁.center ^ 2 - C₁.radius ^ 2)) -
        ((1 - t) * (dist x C₂.center ^ 2 - C₂.radius ^ 2) +
          t * (dist x C₃.center ^ 2 - C₃.radius ^ 2)) =
      ((1 - s) * (‖C₀.center‖ ^ 2 - C₀.radius ^ 2) + s * (‖C₁.center‖ ^ 2 - C₁.radius ^ 2)) -
        ((1 - t) * (‖C₂.center‖ ^ 2 - C₂.radius ^ 2) +
          t * (‖C₃.center‖ ^ 2 - C₃.radius ^ 2)) := by
    intro x
    rw [hid x C₀.center C₀.radius, hid x C₁.center C₁.radius,
      hid x C₂.center C₂.radius, hid x C₃.center C₃.radius]
    have hin : (1 - s) * @inner ℝ Plane _ x C₀.center + s * @inner ℝ Plane _ x C₁.center =
        (1 - t) * @inner ℝ Plane _ x C₂.center + t * @inner ℝ Plane _ x C₃.center := by
      calc (1 - s) * @inner ℝ Plane _ x C₀.center + s * @inner ℝ Plane _ x C₁.center
          = @inner ℝ Plane _ x ((1 - s) • C₀.center + s • C₁.center) := by
              rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        _ = @inner ℝ Plane _ x ((1 - t) • C₂.center + t • C₃.center) := by rw [hX_vec]
        _ = (1 - t) * @inner ℝ Plane _ x C₂.center + t * @inner ℝ Plane _ x C₃.center := by
              rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linear_combination -2 * hin
  rw [hcomb p, hcomb q]

private lemma disjoint_distinct_lune_openSegments {F : Finset Circle}
    (hF : IsPairwiseIntersecting F) (hgen : NoTripleIntersection F)
    {C₀ C₁ C₂ C₃ : Circle} (hl01 : IsLuneIn F C₀ C₁) (hl23 : IsLuneIn F C₂ C₃)
    (h02 : C₀ ≠ C₂) (h03 : C₀ ≠ C₃) (h12 : C₁ ≠ C₂) (h13 : C₁ ≠ C₃)
    {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (hX : AffineMap.lineMap C₀.center C₁.center s =
      AffineMap.lineMap C₂.center C₃.center t) : False := by
  obtain ⟨_, hFinter⟩ := isPairwiseIntersecting_iff.mp hF
  obtain ⟨h0, h1, hcross01, hav01⟩ := isLuneIn_iff.mp hl01
  obtain ⟨h2, h3, hcross23, hav23⟩ := isLuneIn_iff.mp hl23
  obtain ⟨hr0_pos, hr1_pos, _, _⟩ := areCrossingCircles_iff.mp hcross01
  obtain ⟨hr2_pos, _, _, _⟩ := areCrossingCircles_iff.mp hcross23
  have h01 : C₀ ≠ C₁ := hcross01.ne
  have h23 : C₂ ≠ C₃ := hcross23.ne
  obtain ⟨p, hp0, hp3⟩ := hFinter C₀ h0 C₃ h3
  obtain ⟨q, hq1, hq2⟩ := hFinter C₁ h1 C₂ h2
  have hp0_eq : dist p C₀.center ^ 2 - C₀.radius ^ 2 = 0 := by
    rw [Metric.mem_sphere.mp hp0, sub_self]
  have hp3_eq : dist p C₃.center ^ 2 - C₃.radius ^ 2 = 0 := by
    rw [Metric.mem_sphere.mp hp3, sub_self]
  have hq1_eq : dist q C₁.center ^ 2 - C₁.radius ^ 2 = 0 := by
    rw [Metric.mem_sphere.mp hq1, sub_self]
  have hq2_eq : dist q C₂.center ^ 2 - C₂.radius ^ 2 = 0 := by
    rw [Metric.mem_sphere.mp hq2, sub_self]
  have hp1_le : dist p C₁.center ^ 2 - C₁.radius ^ 2 ≤ 0 := by
    by_cases hp1_ball : p ∈ Metric.ball C₁.center C₁.radius
    · have := Metric.mem_ball.mp hp1_ball
      nlinarith [dist_nonneg (x := p) (y := C₁.center)]
    · obtain ⟨_, hp1⟩ := hav01 C₃ h3 h03.symm h13.symm p
        ⟨Metric.sphere_subset_closedBall hp0, hp1_ball⟩ hp3
      rw [Metric.mem_sphere.mp hp1, sub_self]
  have hp2_ge : 0 ≤ dist p C₂.center ^ 2 - C₂.radius ^ 2 := by
    by_cases hp2_cl : p ∈ Metric.closedBall C₂.center C₂.radius
    · have hp_not_b3 : p ∉ Metric.ball C₃.center C₃.radius := by
        rw [Metric.mem_ball, not_lt]; exact le_of_eq (Metric.mem_sphere.mp hp3).symm
      obtain ⟨hp2, _⟩ := hav23 C₀ h0 h02 h03 p ⟨hp2_cl, hp_not_b3⟩ hp0
      rw [Metric.mem_sphere.mp hp2, sub_self]
    · rw [Metric.mem_closedBall, not_le] at hp2_cl
      nlinarith [le_of_lt hr2_pos]
  have hq0_ge : 0 ≤ dist q C₀.center ^ 2 - C₀.radius ^ 2 := by
    by_cases hq0_cl : q ∈ Metric.closedBall C₀.center C₀.radius
    · have hq_not_b1 : q ∉ Metric.ball C₁.center C₁.radius := by
        rw [Metric.mem_ball, not_lt]; exact le_of_eq (Metric.mem_sphere.mp hq1).symm
      obtain ⟨hq0, _⟩ := hav01 C₂ h2 h02.symm h12.symm q ⟨hq0_cl, hq_not_b1⟩ hq2
      rw [Metric.mem_sphere.mp hq0, sub_self]
    · rw [Metric.mem_closedBall, not_le] at hq0_cl
      nlinarith [le_of_lt hr0_pos]
  have hq3_le : dist q C₃.center ^ 2 - C₃.radius ^ 2 ≤ 0 := by
    by_cases hq3_ball : q ∈ Metric.ball C₃.center C₃.radius
    · have := Metric.mem_ball.mp hq3_ball
      nlinarith [dist_nonneg (x := q) (y := C₃.center)]
    · obtain ⟨_, hq3⟩ := hav23 C₁ h1 h12 h13 q
        ⟨Metric.sphere_subset_closedBall hq2, hq3_ball⟩ hq1
      rw [Metric.mem_sphere.mp hq3, sub_self]
  have hconst := circlePower_lin_comb_const hX p q
  rw [hp0_eq, hp3_eq, hq1_eq, hq2_eq] at hconst
  have hs_1 : 0 < 1 - s := sub_pos.mpr hs1
  have ht_1 : 0 < 1 - t := sub_pos.mpr ht1
  have hp1_eq0 : dist p C₁.center ^ 2 - C₁.radius ^ 2 = 0 := by nlinarith
  have hp1_sph : p ∈ (C₁ : Set Plane) := by
    change dist p C₁.center = C₁.radius
    have hr₁ := le_of_lt hr1_pos
    nlinarith [dist_nonneg (x := p) (y := C₁.center)]
  exact hgen C₀ h0 C₁ h1 C₃ h3 h01 h13 h03 p ⟨hp0, hp1_sph, hp3⟩

/-- Under `IsPairwiseIntersecting F` and `NoTripleIntersection F`, mapping each circle in `F` to
its center gives a straight-line topological planar drawing of `luneGraph F`. -/
theorem isPlanarDrawing_luneGraph {F : Finset Circle}
    (hF : IsPairwiseIntersecting F) (hgen : NoTripleIntersection F) :
    (luneGraph F).IsPlanarDrawing
      (fun u : F ↦ planeToComplex (centerPlacement F u))
      (fun u v _ ↦ _root_.Path.segment
        (planeToComplex (centerPlacement F u)) (planeToComplex (centerPlacement F v))) := by
  let ν : F → ℂ := fun u ↦ planeToComplex (centerPlacement F u)
  have hν_inj : Function.Injective ν :=
    planeToComplex_injective.comp (centerPlacement_injective hF)
  rw [SimpleGraph.isPlanarDrawing_iff]
  refine ⟨hν_inj, fun _ _ h ↦ _root_.Path.segment_injective_of_ne (hν_inj.ne h.ne), ?_, ?_, ?_⟩
  · intro _ _ _; rw [← _root_.Path.segment_symm, _root_.Path.symm_range]
  · intro u v huv w ⟨t, ht, htw⟩
    have ht0 : 0 < (t : ℝ) := ht.1
    have ht1 : (t : ℝ) < 1 := ht.2
    have hcenter : w.1.center = AffineMap.lineMap u.1.center v.1.center (t : ℝ) := by
      apply planeToComplex_injective
      rw [_root_.Path.segment_apply] at htw
      simp only [centerPlacement_apply] at htw
      rw [planeToComplex_lineMap]
      exact htw.symm
    rw [luneGraph_adj] at huv
    rcases huv with hl | hl
    · exact no_center_on_lune_openSegment hF w.2 hl ht0 ht1 hcenter
    · exact no_center_on_lune_openSegment hF w.2 hl (sub_pos.mpr ht1)
        (by rw [sub_lt_self_iff]; exact ht0) (hcenter.trans (lineMap_symm_plane _ _ _))
  · intro u v x y huv hxy hne
    refine Set.disjoint_left.mpr fun z ⟨s, hs, hzs⟩ ⟨t, ht, hzt⟩ ↦ ?_
    have hs0 : 0 < (s : ℝ) := hs.1
    have hs1 : (s : ℝ) < 1 := hs.2
    have ht0 : 0 < (t : ℝ) := ht.1
    have ht1 : (t : ℝ) < 1 := ht.2
    have hX : AffineMap.lineMap u.1.center v.1.center (s : ℝ) =
        AffineMap.lineMap x.1.center y.1.center (t : ℝ) := by
      apply planeToComplex_injective
      rw [_root_.Path.segment_apply] at hzs
      rw [_root_.Path.segment_apply] at hzt
      simp only [centerPlacement_apply] at hzs hzt
      rw [planeToComplex_lineMap, planeToComplex_lineMap]
      exact hzs.trans hzt.symm
    rw [luneGraph_adj] at huv hxy
    by_cases hux : u = x
    · subst hux
      have hvy : v.1 ≠ y.1 := fun heq ↦ hne (congrArg (fun z : F ↦ s(u, z)) (Subtype.ext heq))
      exact no_shared_endpoint_lune_openSegments hF huv hxy hvy hs0 hs1 ht0 ht1 hX
    · by_cases huy : u = y
      · subst huy
        have hvx : v.1 ≠ x.1 := fun heq ↦ by
          apply hne
          have hvx' : v = x := Subtype.ext heq
          rw [hvx', Sym2.eq_swap]
        exact no_shared_endpoint_lune_openSegments hF huv hxy.symm hvx hs0 hs1
          (sub_pos.mpr ht1) (by rw [sub_lt_self_iff]; exact ht0)
          (hX.trans (lineMap_symm_plane _ _ _))
      · by_cases hvx : v = x
        · subst hvx
          have huy' : u.1 ≠ y.1 := fun heq ↦ by
            apply hne
            have : u = y := Subtype.ext heq
            rw [this, Sym2.eq_swap]
          exact no_shared_endpoint_lune_openSegments hF huv.symm hxy huy'
            (sub_pos.mpr hs1) (by rw [sub_lt_self_iff]; exact hs0) ht0 ht1
            ((lineMap_symm_plane _ _ _).symm.trans hX)
        · by_cases hvy : v = y
          · subst hvy
            have hux' : u.1 ≠ x.1 :=
              fun heq ↦ hne (congrArg (fun z : F ↦ s(z, v)) (Subtype.ext heq))
            exact no_shared_endpoint_lune_openSegments hF huv.symm hxy.symm hux'
              (sub_pos.mpr hs1) (by rw [sub_lt_self_iff]; exact hs0)
              (sub_pos.mpr ht1) (by rw [sub_lt_self_iff]; exact ht0)
              ((lineMap_symm_plane _ _ _).symm.trans (hX.trans (lineMap_symm_plane _ _ _)))
          · have hux' : u.1 ≠ x.1 := fun h ↦ hux (Subtype.ext h)
            have huy' : u.1 ≠ y.1 := fun h ↦ huy (Subtype.ext h)
            have hvx' : v.1 ≠ x.1 := fun h ↦ hvx (Subtype.ext h)
            have hvy' : v.1 ≠ y.1 := fun h ↦ hvy (Subtype.ext h)
            rcases huv with hl01 | hl10 <;> rcases hxy with hl23 | hl32
            · exact disjoint_distinct_lune_openSegments hF hgen hl01 hl23
                hux' huy' hvx' hvy' hs0 hs1 ht0 ht1 hX
            · exact disjoint_distinct_lune_openSegments hF hgen hl01 hl32
                huy' hux' hvy' hvx' hs0 hs1 (sub_pos.mpr ht1) (by rw [sub_lt_self_iff]; exact ht0)
                (hX.trans (lineMap_symm_plane _ _ _))
            · exact disjoint_distinct_lune_openSegments hF hgen hl10 hl23
                hvx' hvy' hux' huy' (sub_pos.mpr hs1) (by rw [sub_lt_self_iff]; exact hs0) ht0 ht1
                ((lineMap_symm_plane _ _ _).symm.trans hX)
            · exact disjoint_distinct_lune_openSegments hF hgen hl10 hl32
                hvy' hvx' huy' hux' (sub_pos.mpr hs1) (by rw [sub_lt_self_iff]; exact hs0)
                (sub_pos.mpr ht1) (by rw [sub_lt_self_iff]; exact ht0)
                ((lineMap_symm_plane _ _ _).symm.trans (hX.trans (lineMap_symm_plane _ _ _)))

/-- Under `IsPairwiseIntersecting F` and `NoTripleIntersection F`, `luneGraph F` is straight-line
planar (`SimpleGraph.IsStraightLinePlanar`). -/
theorem isStraightLinePlanar_luneGraph {F : Finset Circle}
    (hF : IsPairwiseIntersecting F) (hgen : NoTripleIntersection F) :
    (luneGraph F).IsStraightLinePlanar :=
  ⟨_, isPlanarDrawing_luneGraph hF hgen⟩

/-- Under `IsPairwiseIntersecting F`, `NoTripleIntersection F`, and `3 ≤ F.card`, the number of
edges of `luneGraph F` equals `luneCount F`. -/
theorem luneGraph_edgeSet_ncard_eq_luneCount {F : Finset Circle}
    (hF : IsPairwiseIntersecting F) (hgen : NoTripleIntersection F) (hcard : 3 ≤ F.card) :
    (luneGraph F).edgeSet.ncard = luneCount F := by
  classical
  let φ : Circle × Circle → Sym2 Circle := fun p ↦ s(p.1, p.2)
  have hφ_injOn : Set.InjOn φ (lunePairs F : Set (Circle × Circle)) := by
    intro ⟨a, b⟩ hab ⟨c, d⟩ hcd heq
    rw [Finset.mem_coe, mem_lunePairs_iff] at hab hcd
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (not_isLuneIn_both_of_noTripleIntersection hF hgen hcard hab hcd).elim
  let ψ : Sym2 F → Sym2 Circle := Sym2.map Subtype.val
  have hψ_inj : Function.Injective ψ := Sym2.map.injective Subtype.val_injective
  have himg : (luneGraph F).edgeFinset.image ψ = (lunePairs F).image φ := by
    ext e
    induction e using Sym2.ind with | _ A B =>
    simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset, mem_lunePairs_iff, ψ, φ]
    constructor
    · rintro ⟨e', he', heq⟩
      induction e' using Sym2.ind with | _ u v =>
      change s(u.1, v.1) = s(A, B) at heq
      have hadj : IsLuneIn F u.1 v.1 ∨ IsLuneIn F v.1 u.1 := (SimpleGraph.mem_edgeSet _).mp he'
      rcases hadj with hl | hl
      · exact ⟨(u.1, v.1), hl, heq⟩
      · exact ⟨(v.1, u.1), hl, Sym2.eq_swap.trans heq⟩
    · rintro ⟨⟨C₁, C₂⟩, hl, heq⟩
      have hl' := isLuneIn_iff.mp hl
      refine ⟨s(⟨C₁, hl'.1⟩, ⟨C₂, hl'.2.1⟩), ?_, heq⟩
      exact (SimpleGraph.mem_edgeSet _).mpr (Or.inl hl)
  rw [← (luneGraph F).coe_edgeFinset, Set.ncard_coe_finset,
    ← Finset.card_image_of_injective _ hψ_inj, himg,
    Finset.card_image_of_injOn hφ_injOn, luneCount_def]

/-- If `F` is a pairwise intersecting family of `3 ≤ F.card` circles in the plane with no three
circles meeting at a common point (`NoTripleIntersection F`), then the arrangement
$\mathcal{A}(\mathcal{F})$ has at most `2 * F.card - 4` lunes. -/
theorem luneCount_le_two_mul_sub_four {F : Finset Circle}
    (hF : IsPairwiseIntersecting F) (hgen : NoTripleIntersection F) (hcard : 3 ≤ F.card) :
    luneCount F ≤ 2 * F.card - 4 := by
  have hplan := (isStraightLinePlanar_luneGraph hF hgen).isTopologicallyPlanar
  have hcf : (luneGraph F).CliqueFree 3 := (isBipartite_luneGraph hF hgen).cliqueFree (by decide)
  have hcard' : 3 ≤ Nat.card F := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]; exact hcard
  have heul := hplan.euler_edge_bounds.2 hcard' hcf
  have heq_ncard := luneGraph_edgeSet_ncard_eq_luneCount hF hgen hcard
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, heq_ncard] at heul
  omega

end Papers.arxiv_2403_05270

end
