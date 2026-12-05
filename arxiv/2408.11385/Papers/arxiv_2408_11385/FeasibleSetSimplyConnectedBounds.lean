module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariana Sarkociová Remešíková, Peter
   Sarkoci, Mária Trnovská, "Length-minimizing LED Trees", arXiv:2408.11385,
   https://arxiv.org/abs/2408.11385. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11385.FeasibleSetExamples

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Simply Connected Proper-Subset Feasible Region: Witnesses and Bounds

Section 6 (`secTheFeasibleSet`, Figure `FigConnectedness` Example 3) of the paper: the 4-leaf
configuration `A = (-1, 0)`, `B = (1, 0)`, `C = (-1/2, -1/2)`, `D = (1/2, -83/100)` on `treeFour`,
its standard and midpoint-centered bisector parametrizations, explicit admissible and inadmissible
witnesses showing that `simplyConnAdmissible` is a nonempty proper subset of `ℝ × ℝ`, and
polynomial/quadrant admissibility bounds used to establish simple connectedness in
`FeasibleSetSimplyConnected`.

## Main declarations

- `Papers.«arxiv-2408.11385».simplyConnLeaves`,
  `Papers.«arxiv-2408.11385».simplyConnY`, `Papers.«arxiv-2408.11385».simplyConnXCenter`,
  `Papers.«arxiv-2408.11385».simplyConnYCenter`,
  `Papers.«arxiv-2408.11385».simplyConnAdmissible`: leaf placement and bisector parametrizations.
- `Papers.«arxiv-2408.11385».simplyConn_center_zero_not_admissible`,
  `Papers.«arxiv-2408.11385».simplyConn_diag_not_admissible`,
  `Papers.«arxiv-2408.11385».simplyConn_witness_admissible`,
  `Papers.«arxiv-2408.11385».simplyConn_center_witness_admissible`,
  `Papers.«arxiv-2408.11385».simplyConn_horizontal_line_admissible`,
  `Papers.«arxiv-2408.11385».simplyConn_proper_subset`: properness, nonemptiness, and horizontal
  line witnesses.
- `Papers.«arxiv-2408.11385».scGamma`, `Papers.«arxiv-2408.11385».scGamma_not_mem`,
  `Papers.«arxiv-2408.11385».sc_above_vert`, `Papers.«arxiv-2408.11385».sc_below_down`,
  `Papers.«arxiv-2408.11385».sc_below_seg_mem`, `Papers.«arxiv-2408.11385».sc_below_right`,
  `Papers.«arxiv-2408.11385».sc_mid_right`, `Papers.«arxiv-2408.11385».sc_mid_vert_lt`,
  `Papers.«arxiv-2408.11385».sc_far_right_quad`,
  `Papers.«arxiv-2408.11385».sc_horiz_between_left`,
  `Papers.«arxiv-2408.11385».sc_horiz_between_right`: region-membership bounds for the Van Kampen
  decomposition of `simplyConnAdmissible`.

## Source correspondence

- `secTheFeasibleSet`, `FigConnectedness` (`arXiv:2408.11385v1`,
  `Length-minimizing_LED_Trees_0824.tex`): `simplyConn_horizontal_line_admissible`,
  `simplyConn_proper_subset`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2408_11385

private lemma dist_fin2_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y = √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [Real.dist_eq, sq_abs]

private lemma dist_fin2_sq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [Real.dist_eq, sq_abs]

private lemma dist_vec_sq_eq (u v x y z : ℝ) (h : (u - x) ^ 2 + (v - y) ^ 2 = z) :
    dist (!₂[u, v] : EuclideanSpace ℝ (Fin 2)) !₂[x, y] = √z := by
  rw [dist_fin2_eq]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [h]

private lemma sq_sub_sqrt_le_iff {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    |√u - √v| ≤ √w ↔ u + v - w ≤ 2 * √(u * v) := by
  rw [← sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg w), sq_abs, Real.sq_sqrt hw]
  rw [show (√u - √v) ^ 2 = u + v - 2 * √(u * v) by
    rw [sub_sq, Real.sq_sqrt hu, Real.sq_sqrt hv, Real.sqrt_mul hu]; ring]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! ### 1. Leaf Placement, Bisector Parametrizations, and Properness Witnesses -/

section SimplyConnectedWitnesses

/-- Leaf placement `A = (-1, 0)`, `B = (1, 0)`, `C = (-1/2, -1/2)`, `D = (1/2, -83/100)` on
`treeFour`. -/
@[expose] noncomputable def simplyConnLeaves :
    LeafVertex treeFour → EuclideanSpace ℝ (Fin 2) :=
  leaves4 !₂[-1, 0] !₂[1, 0] !₂[-1 / 2, -1 / 2] !₂[1 / 2, -83 / 100]

/-- Standard `y`-coordinate bisector parametrization of `CD`:
`t ↦ ((33/100) * t + 4389/20000, t)`. -/
@[expose] noncomputable def simplyConnY (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(33 / 100 : ℝ) * t + 4389 / 20000, t]

/-- Bisector parametrization of `AB` centered at `y = -133/200`. -/
@[expose] noncomputable def simplyConnXCenter (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[0, -133 / 200 + s]

/-- Bisector parametrization of `CD` centered at the midpoint `(0, -133/200)`. -/
@[expose] noncomputable def simplyConnYCenter (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(33 / 100 : ℝ) * t, -133 / 200 + t]

/-- Definitional unfolding of `simplyConnLeaves`. -/
theorem simplyConnLeaves_def :
    simplyConnLeaves = leaves4 !₂[-1, 0] !₂[1, 0] !₂[-1 / 2, -1 / 2] !₂[1 / 2, -83 / 100] := rfl

/-- Definitional unfolding of `simplyConnY`. -/
theorem simplyConnY_def (t : ℝ) :
    simplyConnY t = !₂[(33 / 100 : ℝ) * t + 4389 / 20000, t] := rfl

/-- Definitional unfolding of `simplyConnXCenter`. -/
theorem simplyConnXCenter_def (s : ℝ) :
    simplyConnXCenter s = !₂[0, -133 / 200 + s] := rfl

/-- Definitional unfolding of `simplyConnYCenter`. -/
theorem simplyConnYCenter_def (t : ℝ) :
    simplyConnYCenter t = !₂[(33 / 100 : ℝ) * t, -133 / 200 + t] := rfl

/-- Shift relation between `simplyConnY` and `simplyConnYCenter`. -/
theorem simplyConnY_shift_eq (t : ℝ) :
    simplyConnY (-133 / 200 + t) = simplyConnYCenter t := by
  rw [simplyConnY_def, simplyConnYCenter_def]; ext i; fin_cases i <;> simp; ring

private lemma simplyConnY_eq_dist (t : ℝ) :
    dist (simplyConnY t) !₂[-1 / 2, -1 / 2] = dist (simplyConnY t) !₂[1 / 2, -83 / 100] := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).1
  rw [simplyConnY_def, dist_fin2_sq, dist_fin2_sq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma simplyConnYCenter_eq_dist (t : ℝ) :
    dist (simplyConnYCenter t) !₂[-1 / 2, -1 / 2] =
      dist (simplyConnYCenter t) !₂[1 / 2, -83 / 100] := by
  rw [← simplyConnY_shift_eq]; exact simplyConnY_eq_dist _

/-- On the centered bisector parametrization, `(0, 0)` corresponds to `X = Y = (0, -133/200)` and
is infeasible. -/
theorem simplyConn_center_zero_not_admissible :
    ¬ ∃ r : EuclideanSpace ℝ (Fin 2),
      beta4 r (simplyConnXCenter 0) (simplyConnYCenter 0) ∈ feasibleSet simplyConnLeaves := by
  rw [simplyConnLeaves_def, exists_root_treeFour_iff]
  rintro ⟨_, _, htri⟩
  have dXY : dist (simplyConnXCenter 0) (simplyConnYCenter 0) = 0 := by
    rw [simplyConnXCenter_def, simplyConnYCenter_def, dist_fin2_eq]; simp
  have hlt : dist (simplyConnYCenter 0) !₂[-1 / 2, -1 / 2] <
      dist (simplyConnXCenter 0) !₂[-1, 0] := by
    rw [← sq_lt_sq₀ dist_nonneg dist_nonneg, simplyConnXCenter_def, simplyConnYCenter_def,
      dist_fin2_sq, dist_fin2_sq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  rw [dXY] at htri
  have := abs_nonpos_iff.1 htri; linarith

/-- On the standard `y`-coordinate bisector parametrization, `(-133/200, -133/200)` is
infeasible. -/
theorem simplyConn_diag_not_admissible :
    ¬ ∃ r : EuclideanSpace ℝ (Fin 2),
      beta4 r (!₂[0, -133 / 200]) (simplyConnY (-133 / 200)) ∈ feasibleSet simplyConnLeaves := by
  have h1 : simplyConnXCenter 0 = !₂[0, -133 / 200] := by
    rw [simplyConnXCenter_def]; ext i; fin_cases i <;> simp
  have h2 : simplyConnYCenter 0 = simplyConnY (-133 / 200) := by
    rw [simplyConnYCenter_def, simplyConnY_def]; ext i; fin_cases i <;> simp; ring
  rw [← h1, ← h2]; exact simplyConn_center_zero_not_admissible

/-- `(0, -2)` is admissible on the standard bisector parametrization. -/
theorem simplyConn_witness_admissible :
    ∃ r : EuclideanSpace ℝ (Fin 2),
      beta4 r (!₂[0, 0]) (simplyConnY (-2)) ∈ feasibleSet simplyConnLeaves := by
  rw [simplyConnLeaves_def, exists_root_treeFour_iff]
  refine ⟨by rw [dist_fin2_eq, dist_fin2_eq]; simp, simplyConnY_eq_dist (-2), ?_⟩
  have dXA : dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[-1, 0] = 1 := by rw [dist_fin2_eq]; simp
  have dYC1 : (1 : ℝ) < dist (simplyConnY (-2)) !₂[-1 / 2, -1 / 2] :=
    (sq_lt_sq₀ zero_le_one dist_nonneg).1 (by rw [simplyConnY_def, dist_fin2_sq]; simp; norm_num)
  have dYC2 : dist (simplyConnY (-2)) !₂[-1 / 2, -1 / 2] < 2 :=
    (sq_lt_sq₀ dist_nonneg (by norm_num)).1 (by rw [simplyConnY_def, dist_fin2_sq]; simp; norm_num)
  have dXY : (2 : ℝ) < dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) (simplyConnY (-2)) :=
    (sq_lt_sq₀ (by norm_num) dist_nonneg).1 (by rw [simplyConnY_def, dist_fin2_sq]; simp; norm_num)
  rw [dXA, abs_of_nonneg (by linarith)]; linarith

/-- `(0, -2)` is admissible on the midpoint-centered bisector parametrization. -/
theorem simplyConn_center_witness_admissible :
    ∃ r : EuclideanSpace ℝ (Fin 2),
      beta4 r (simplyConnXCenter 0) (simplyConnYCenter (-2)) ∈ feasibleSet simplyConnLeaves := by
  rw [simplyConnLeaves_def, exists_root_treeFour_iff]
  refine ⟨by rw [simplyConnXCenter_def, dist_fin2_eq, dist_fin2_eq]; simp,
    simplyConnYCenter_eq_dist (-2), ?_⟩
  have dXA1 : (1 : ℝ) < dist (simplyConnXCenter 0) !₂[-1, 0] :=
    (sq_lt_sq₀ zero_le_one dist_nonneg).1
      (by rw [simplyConnXCenter_def, dist_fin2_sq]; simp; norm_num)
  have dXA2 : dist (simplyConnXCenter 0) !₂[-1, 0] < 3 / 2 :=
    (sq_lt_sq₀ dist_nonneg (by norm_num)).1
      (by rw [simplyConnXCenter_def, dist_fin2_sq]; simp; norm_num)
  have dYC1 : (2 : ℝ) < dist (simplyConnYCenter (-2)) !₂[-1 / 2, -1 / 2] :=
    (sq_lt_sq₀ (by norm_num) dist_nonneg).1
      (by rw [simplyConnYCenter_def, dist_fin2_sq]; simp; norm_num)
  have dYC2 : dist (simplyConnYCenter (-2)) !₂[-1 / 2, -1 / 2] < 5 / 2 :=
    (sq_lt_sq₀ dist_nonneg (by norm_num)).1
      (by rw [simplyConnYCenter_def, dist_fin2_sq]; simp; norm_num)
  have dXY : (2 : ℝ) < dist (simplyConnXCenter 0) (simplyConnYCenter (-2)) :=
    (sq_lt_sq₀ (by norm_num) dist_nonneg).1
      (by rw [simplyConnXCenter_def, simplyConnYCenter_def, dist_fin2_sq]; simp)
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

/-- Every point `(s, 1)` on the horizontal line `t = 1` in the midpoint-centered bisector
parametrization is admissible for `simplyConnLeaves`. -/
theorem simplyConn_horizontal_line_admissible (s : ℝ) :
    ∃ r : EuclideanSpace ℝ (Fin 2),
      beta4 r (simplyConnXCenter s) (simplyConnYCenter 1) ∈ feasibleSet simplyConnLeaves := by
  rw [simplyConnLeaves_def, exists_root_treeFour_iff]
  set y : ℝ := -133 / 200 + s
  have hX : simplyConnXCenter s = !₂[0, y] := rfl
  have hY : simplyConnYCenter 1 = !₂[33 / 100, 67 / 200] := by
    rw [simplyConnYCenter_def]; ext i; fin_cases i <;> simp; norm_num
  have dXA : dist (simplyConnXCenter s) !₂[-1, 0] = √(1 + y ^ 2) := by
    rw [hX]; exact dist_vec_sq_eq 0 y (-1) 0 (1 + y ^ 2) (by ring)
  have dXB : dist (simplyConnXCenter s) !₂[1, 0] = √(1 + y ^ 2) := by
    rw [hX]; exact dist_vec_sq_eq 0 y 1 0 (1 + y ^ 2) (by ring)
  have dYC : dist (simplyConnYCenter 1) !₂[-1 / 2, -1 / 2] = √(11089 / 8000) := by
    rw [hY]; exact dist_vec_sq_eq (33 / 100) (67 / 200) (-1 / 2) (-1 / 2) (11089 / 8000)
      (by norm_num)
  have dXY : dist (simplyConnXCenter s) (simplyConnYCenter 1) =
      √((33 / 100) ^ 2 + (y - 67 / 200) ^ 2) := by
    rw [hX, hY]; exact dist_vec_sq_eq 0 y (33 / 100) (67 / 200)
      ((33 / 100) ^ 2 + (y - 67 / 200) ^ 2) (by ring)
  refine ⟨by rw [dXA, dXB], simplyConnYCenter_eq_dist 1, ?_⟩
  rw [dYC, dXA, dXY, sq_sub_sqrt_le_iff (by positivity) (by positivity) (by positivity),
    show 11089 / 8000 + (1 + y ^ 2) - ((33 / 100) ^ 2 + (y - 67 / 200) ^ 2) =
      433 / 200 + (67 / 100) * y by ring]
  by_cases hsign : 0 ≤ 433 / 200 + (67 / 100) * y
  · rw [← sq_le_sq₀ hsign (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (50956 * y - 29011)]
  · exact le_trans (lt_of_not_ge hsign).le (by positivity)

/-- The admissible `(s, t)`-set for `simplyConnLeaves` is a nonempty proper subset of `ℝ × ℝ`,
and `feasibleSet simplyConnLeaves` is nonempty. -/
theorem simplyConn_proper_subset :
    let S : Set (ℝ × ℝ) := {p | ∃ r : EuclideanSpace ℝ (Fin 2),
      beta4 r (simplyConnXCenter p.1) (simplyConnYCenter p.2) ∈ feasibleSet simplyConnLeaves}
    S.Nonempty ∧ S ≠ Set.univ ∧ (feasibleSet simplyConnLeaves).Nonempty := by
  intro S
  obtain ⟨r, hr⟩ := simplyConn_center_witness_admissible
  refine ⟨⟨(0, -2), r, hr⟩, fun huniv ↦ ?_, ⟨_, hr⟩⟩
  have h00 : ((0, 0) : ℝ × ℝ) ∈ S := by rw [huniv]; trivial
  exact simplyConn_center_zero_not_admissible h00

/-- Admissible `(s, t)`-region for `simplyConnLeaves` in the midpoint-centered bisector
parametrization. -/
@[expose] def simplyConnAdmissible : Set (ℝ × ℝ) :=
  {p | ∃ r : EuclideanSpace ℝ (Fin 2),
    beta4 r (simplyConnXCenter p.1) (simplyConnYCenter p.2) ∈ feasibleSet simplyConnLeaves}

/-- Membership characterization of `simplyConnAdmissible`. -/
@[simp, grind =]
theorem mem_simplyConnAdmissible_iff_exists (p : ℝ × ℝ) :
    p ∈ simplyConnAdmissible ↔
      ∃ r : EuclideanSpace ℝ (Fin 2),
        beta4 r (simplyConnXCenter p.1) (simplyConnYCenter p.2) ∈ feasibleSet simplyConnLeaves :=
  Iff.rfl

end SimplyConnectedWitnesses

/-! ### 2. Polynomial and Quadrant Admissibility Bounds for `simplyConnAdmissible` -/

section SimplyConnectedBounds

private noncomputable def scU (s : ℝ) : ℝ := 1 + (s - 133 / 200) ^ 2
private noncomputable def scV (t : ℝ) : ℝ := (11089 / 10000 : ℝ) * t ^ 2 + 11089 / 40000
private noncomputable def scLhs (s t : ℝ) : ℝ := 2 * s * t - (133 / 100 : ℝ) * s + 34389 / 20000
private noncomputable def scPoly (s t : ℝ) : ℝ := 4 * scU s * scV t - scLhs s t ^ 2
private noncomputable def scA (s : ℝ) : ℝ := 4 * scU s * (11089 / 10000) - 4 * s ^ 2
private noncomputable def scB (s : ℝ) : ℝ := -4 * s * (34389 / 20000 - (133 / 100) * s)
private noncomputable def scC (s : ℝ) : ℝ :=
  4 * scU s * (11089 / 40000) - (34389 / 20000 - (133 / 100) * s) ^ 2
private noncomputable def scAlpha (t : ℝ) : ℝ := 4 * scV t - (2 * t - 133 / 100) ^ 2
private noncomputable def scBeta (t : ℝ) : ℝ :=
  4 * (-133 / 100) * scV t - 2 * (2 * t - 133 / 100) * (34389 / 20000)
private noncomputable def scGam (t : ℝ) : ℝ :=
  4 * (1 + (133 / 200 : ℝ) ^ 2) * scV t - (34389 / 20000) ^ 2

/-- Piecewise-linear curve `max 0 ((11 / 20) * s)` separating the upper and lower branches of
`simplyConnAdmissible` for `s < 13 / 20`. -/
@[expose] noncomputable def scGamma (s : ℝ) : ℝ := max 0 ((11 / 20 : ℝ) * s)

/-- Definitional unfolding of `scGamma`. -/
theorem scGamma_def (s : ℝ) : scGamma s = max 0 ((11 / 20 : ℝ) * s) := rfl

/-- Nonnegativity of `scGamma`. -/
theorem scGamma_nonneg (s : ℝ) : 0 ≤ scGamma s := le_max_left _ _

/-- Linear lower bound `(11 / 20) * s ≤ scGamma s`. -/
theorem mul_le_scGamma (s : ℝ) : (11 / 20 : ℝ) * s ≤ scGamma s := le_max_right _ _

/-- Strict upper bound `scGamma s < 1` for `s < 13 / 20`. -/
theorem scGamma_lt_one {s : ℝ} (hs : s < 13 / 20) : scGamma s < 1 :=
  max_lt zero_lt_one (by linarith)

private lemma scPoly_eq_t (s t : ℝ) : scPoly s t = scA s * t ^ 2 + scB s * t + scC s := by
  dsimp [scPoly, scU, scV, scLhs, scA, scB, scC]; ring

private lemma scPoly_eq_s (s t : ℝ) : scPoly s t = scAlpha t * s ^ 2 + scBeta t * s + scGam t := by
  dsimp [scPoly, scU, scV, scLhs, scAlpha, scBeta, scGam]; ring

private lemma mem_simplyConnAdmissible_iff (s t : ℝ) :
    (s, t) ∈ simplyConnAdmissible ↔ scLhs s t ≤ 0 ∨ 0 ≤ scPoly s t := by
  have dXA : dist (simplyConnXCenter s) !₂[-1, 0] = √(scU s) := by
    rw [simplyConnXCenter_def]; exact dist_vec_sq_eq 0 (-133 / 200 + s) (-1) 0 (scU s)
      (by dsimp [scU]; ring)
  have dXB : dist (simplyConnXCenter s) !₂[1, 0] = √(scU s) := by
    rw [simplyConnXCenter_def]; exact dist_vec_sq_eq 0 (-133 / 200 + s) 1 0 (scU s)
      (by dsimp [scU]; ring)
  have dYC : dist (simplyConnYCenter t) !₂[-1 / 2, -1 / 2] = √(scV t) := by
    rw [simplyConnYCenter_def]; exact dist_vec_sq_eq ((33 / 100) * t) (-133 / 200 + t) (-1 / 2)
      (-1 / 2) (scV t) (by dsimp [scV]; ring)
  have hw_nn : 0 ≤ scU s + scV t - scLhs s t := by
    rw [show scU s + scV t - scLhs s t = ((33 / 100 : ℝ) * t) ^ 2 + (s - t) ^ 2 by
      dsimp [scU, scV, scLhs]; ring]; positivity
  have dXY : dist (simplyConnXCenter s) (simplyConnYCenter t) = √(scU s + scV t - scLhs s t) := by
    rw [simplyConnXCenter_def, simplyConnYCenter_def]; exact dist_vec_sq_eq 0 (-133 / 200 + s)
      ((33 / 100) * t) (-133 / 200 + t) (scU s + scV t - scLhs s t)
      (by dsimp [scU, scV, scLhs]; ring)
  have hU : 0 ≤ scU s := by dsimp [scU]; positivity
  have hV : 0 ≤ scV t := by dsimp [scV]; positivity
  have hmem : (s, t) ∈ simplyConnAdmissible ↔ scLhs s t ≤ 2 * √(scU s * scV t) := by
    rw [mem_simplyConnAdmissible_iff_exists, simplyConnLeaves_def, exists_root_treeFour_iff]
    refine ⟨fun ⟨_, _, htri⟩ ↦ ?_, fun hle ↦ ⟨by rw [dXA, dXB], simplyConnYCenter_eq_dist t, ?_⟩⟩
    · rw [dYC, dXA, dXY, sq_sub_sqrt_le_iff hV hU hw_nn] at htri
      rw [mul_comm (scU s) (scV t)]; linarith
    · rw [dYC, dXA, dXY, sq_sub_sqrt_le_iff hV hU hw_nn, mul_comm (scV t) (scU s)]; linarith
  rw [hmem]
  have hUV : 0 ≤ scU s * scV t := mul_nonneg hU hV
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hneg : scLhs s t ≤ 0
    · exact Or.inl hneg
    · have hsq := (sq_le_sq₀ (lt_of_not_ge hneg).le (by positivity)).2 h
      rw [mul_pow, Real.sq_sqrt hUV] at hsq; right; dsimp [scPoly]; linarith
  · rintro (hneg | hpoly)
    · exact le_trans hneg (by positivity)
    · by_cases hneg : scLhs s t ≤ 0
      · exact le_trans hneg (by positivity)
      · refine (sq_le_sq₀ (lt_of_not_ge hneg).le (by positivity)).1 ?_
        rw [mul_pow, Real.sq_sqrt hUV]; dsimp [scPoly] at hpoly; linarith

private lemma not_mem_simplyConnAdmissible_iff (s t : ℝ) :
    (s, t) ∉ simplyConnAdmissible ↔ 0 < scLhs s t ∧ scPoly s t < 0 := by
  rw [mem_simplyConnAdmissible_iff, not_or, not_le, not_le]

private lemma quad_nonneg_of_convex_ge {a b c x0 x1 x : ℝ} (ha : 0 < a)
    (hx0 : a * x0 ^ 2 + b * x0 + c < 0) (hx1 : 0 ≤ a * x1 ^ 2 + b * x1 + c)
    (h01 : x0 < x1) (h1x : x1 ≤ x) : 0 ≤ a * x ^ 2 + b * x + c := by
  rcases eq_or_lt_of_le h1x with rfl | hlt; · exact hx1
  have hid : (x1 - x0) * (a * x ^ 2 + b * x + c) + (x - x1) * (a * x0 ^ 2 + b * x0 + c) -
      (x - x0) * (a * x1 ^ 2 + b * x1 + c) = a * (x - x1) * (x1 - x0) * (x - x0) := by ring
  have h1 := sub_pos.mpr hlt; have h2 := sub_pos.mpr h01; have h3 : 0 < x - x0 := by linarith
  have h4 : 0 < a * (x - x1) * (x1 - x0) * (x - x0) := by positivity
  have h5 := mul_nonneg h3.le hx1; have h6 := mul_neg_of_pos_of_neg h1 hx0
  exact (mul_pos_iff_of_pos_left h2).1 (by linarith) |>.le

private lemma quad_nonneg_of_convex_le {a b c x0 x1 x : ℝ} (ha : 0 < a)
    (hx0 : a * x0 ^ 2 + b * x0 + c < 0) (hx1 : 0 ≤ a * x1 ^ 2 + b * x1 + c)
    (h10 : x1 < x0) (hx1' : x ≤ x1) : 0 ≤ a * x ^ 2 + b * x + c := by
  have h := quad_nonneg_of_convex_ge (a := a) (b := -b) (c := c) ha
    (by convert hx0 using 1; ring) (by convert hx1 using 1; ring)
    (neg_lt_neg h10) (neg_le_neg hx1')
  convert h using 1; ring

private lemma quad_nonneg_of_concave_between {a b c x0 x1 x : ℝ} (ha : a ≤ 0)
    (hx0 : 0 ≤ a * x0 ^ 2 + b * x0 + c) (hx1 : 0 ≤ a * x1 ^ 2 + b * x1 + c)
    (h0 : x0 ≤ x) (h1 : x ≤ x1) : 0 ≤ a * x ^ 2 + b * x + c := by
  rcases eq_or_lt_of_le h0 with rfl | h0'; · exact hx0
  rcases eq_or_lt_of_le h1 with rfl | h1'; · exact hx1
  have hid : (x1 - x0) * (a * x ^ 2 + b * x + c) - (x1 - x) * (a * x0 ^ 2 + b * x0 + c) -
      (x - x0) * (a * x1 ^ 2 + b * x1 + c) = (-a) * (x1 - x) * (x - x0) * (x1 - x0) := by ring
  have ha' := neg_nonneg.mpr ha; have h2 := sub_pos.mpr h1'; have h3 := sub_pos.mpr h0'
  have h4 : 0 < x1 - x0 := by linarith
  have h5 : 0 ≤ (-a) * (x1 - x) * (x - x0) * (x1 - x0) := by positivity
  have h6 := mul_nonneg h2.le hx0; have h7 := mul_nonneg h3.le hx1
  exact nonneg_of_mul_nonneg_right (by linarith) h4

private lemma quad_pos_of_pos_deriv_ge {a b c x0 x : ℝ} (ha : 0 < a)
    (hx0 : 0 < a * x0 ^ 2 + b * x0 + c) (hd : 0 ≤ 2 * a * x0 + b) (h : x0 ≤ x) :
    0 < a * x ^ 2 + b * x + c := by
  rw [show a * x ^ 2 + b * x + c =
    a * (x - x0) ^ 2 + (2 * a * x0 + b) * (x - x0) + (a * x0 ^ 2 + b * x0 + c) by ring]
  have : 0 ≤ x - x0 := sub_nonneg.mpr h; positivity

private lemma quad_pos_of_neg_deriv_le {a b c x0 x : ℝ} (ha : 0 < a)
    (hx0 : 0 < a * x0 ^ 2 + b * x0 + c) (hd : 2 * a * x0 + b ≤ 0) (h : x ≤ x0) :
    0 < a * x ^ 2 + b * x + c := by
  have := quad_pos_of_pos_deriv_ge (a := a) (b := -b) (c := c) ha
    (by convert hx0 using 1; ring) (by linarith) (neg_le_neg h)
  convert this using 1; ring

private lemma bernstein2_pos {a b s c0 c1 c2 : ℝ} (hab : a < b) (hs : s ∈ Set.Icc a b)
    (hc0 : 0 < c0) (hc1 : 0 ≤ c1) (hc2 : 0 < c2) :
    0 < c0 * (s - a) ^ 2 + c1 * (s - a) * (b - s) + c2 * (b - s) ^ 2 := by
  have h1 := sub_nonneg.mpr hs.1; have h2 := sub_nonneg.mpr hs.2
  rcases eq_or_lt_of_le h1 with h1' | h1'
  · have : 0 < b - s := by linarith
    positivity
  · positivity

private lemma scPoly_pos_of_t_Icc {s t : ℝ} (ht : t ∈ Set.Icc (3 / 5 : ℝ) (3 / 2)) :
    0 < scPoly s t := by
  have hx := sub_nonneg.mpr ht.1
  have hAlpha : 0 < scAlpha t := by
    rw [show scAlpha t = (1089 / 2500 : ℝ) * (t - 3 / 5) ^ 2 + (36517 / 6250) * (t - 3 / 5) +
      168051 / 62500 by dsimp [scAlpha, scV]; ring]; positivity
  have hdisc : 4 * scAlpha t * scPoly s t = (2 * scAlpha t * s + scBeta t) ^ 2 -
      (11089 / 100000000 : ℝ) * (134 * t - 233) * (398 * t - 233) * (4 * t ^ 2 + 1) := by
    dsimp [scPoly, scAlpha, scBeta, scU, scV, scLhs]; ring
  have h1 : 0 < -(134 * t - 233) := by linarith [ht.2]
  have h2 : 0 < 398 * t - 233 := by linarith [ht.1]
  have hp : 0 < (11089 / 100000000 : ℝ) * (-(134 * t - 233)) *
      (398 * t - 233) * (4 * t ^ 2 + 1) := by positivity
  nlinarith [sq_nonneg (2 * scAlpha t * s + scBeta t)]

private lemma scPoly_pos_of_s_Icc {s t : ℝ} (hs : s ∈ Set.Icc (3 / 4 : ℝ) (23 / 20)) :
    0 < scPoly s t := by
  have hx := sub_nonneg.mpr hs.2
  have hA : 0 < scA s := by
    rw [show scA s = (1089 / 2500 : ℝ) * (23 / 20 - s) ^ 2 + (1224367 / 250000) * (23 / 20 - s) +
      18896401 / 100000000 by dsimp [scA, scU]; ring]; positivity
  have hdisc : 4 * scA s * scPoly s t = (2 * scA s * t + scB s) ^ 2 -
      (11089 / 25000000 : ℝ) * (200 * s - 233) * (332 * s - 233) * scU s := by
    dsimp [scPoly, scA, scB, scU, scV, scLhs]; ring
  have h1 : 0 < -(200 * s - 233) := by linarith [hs.2]
  have h2 : 0 < 332 * s - 233 := by linarith [hs.1]
  have hU : 0 < scU s := by dsimp [scU]; positivity
  have hp : 0 < (11089 / 25000000 : ℝ) * (-(200 * s - 233)) *
      (332 * s - 233) * scU s := by positivity
  nlinarith [sq_nonneg (2 * scA s * t + scB s)]

/-- Every point `(s, 1)` lies in `simplyConnAdmissible`. -/
theorem sc_mem_one (s : ℝ) : (s, (1 : ℝ)) ∈ simplyConnAdmissible :=
  (mem_simplyConnAdmissible_iff s 1).2 (Or.inr (scPoly_pos_of_t_Icc ⟨by norm_num, by norm_num⟩).le)

/-- Every point `(s, t)` with `s ∈ [3 / 4, 23 / 20]` lies in `simplyConnAdmissible`. -/
theorem sc_s_Icc_mem {s : ℝ} (hs : s ∈ Set.Icc (3 / 4 : ℝ) (23 / 20)) (t : ℝ) :
    (s, t) ∈ simplyConnAdmissible :=
  (mem_simplyConnAdmissible_iff s t).2 (Or.inr (scPoly_pos_of_s_Icc hs).le)

private lemma scA_pos_of_le {s : ℝ} (hs : s ≤ 13 / 20) : 0 < scA s := by
  have hx := sub_nonneg.mpr hs
  rw [show scA s = (1089 / 2500 : ℝ) * (13 / 20 - s) ^ 2 + (1333267 / 250000) * (13 / 20 - s) +
    274659801 / 100000000 by dsimp [scA, scU]; ring]; positivity

/-- Points `(s, scGamma s)` with `s ≤ 13 / 20` are excluded from `simplyConnAdmissible`. -/
theorem scGamma_not_mem {s : ℝ} (hs : s ≤ 13 / 20) :
    (s, scGamma s) ∉ simplyConnAdmissible := by
  rw [not_mem_simplyConnAdmissible_iff]; dsimp [scGamma]
  rcases le_or_gt s 0 with hs0 | hs0
  · rw [max_eq_left (by nlinarith : (11 / 20 : ℝ) * s ≤ 0)]
    refine ⟨by dsimp [scLhs]; linarith, ?_⟩
    rw [show scPoly s 0 = -(33 / 50 : ℝ) * s ^ 2 + (30989 / 10000) * s - 54289 / 40000 by
      dsimp [scPoly, scU, scV, scLhs]; ring]; nlinarith [sq_nonneg s]
  · rw [max_eq_right (by nlinarith : 0 ≤ (11 / 20 : ℝ) * s)]
    refine ⟨?_, ?_⟩
    · rw [show scLhs s ((11 / 20 : ℝ) * s) =
          (11 / 10 : ℝ) * (s - 133 / 220) ^ 2 + 144917 / 110000 by dsimp [scLhs]; ring]
      positivity
    · have hu2 := sub_nonneg.mpr hs
      have hpos : 0 < (28561 / 160000 : ℝ) * (-scPoly s ((11 / 20 : ℝ) * s)) := by
        rw [show (28561 / 160000 : ℝ) * (-scPoly s ((11 / 20 : ℝ) * s)) =
          (1046938129351 / 16000000000000) * s ^ 4 +
          (9532363134561 / 8000000000000) * s ^ 3 * (13 / 20 - s) +
          (50559682698871 / 16000000000000) * s ^ 2 * (13 / 20 - s) ^ 2 +
          (682923 / 200000) * s * (13 / 20 - s) ^ 3 + (54289 / 40000) * (13 / 20 - s) ^ 4 by
          dsimp [scPoly, scU, scV, scLhs]; ring]; positivity
      nlinarith

private lemma scPoly_pos_top {s t : ℝ} (hs : s ≤ 13 / 20) (ht : 13 / 20 ≤ t) : 0 < scPoly s t := by
  have hx := sub_nonneg.mpr hs
  have hP0 : 0 < scPoly s (13 / 20) := scPoly_pos_of_t_Icc ⟨by norm_num, by norm_num⟩
  have hd : 0 ≤ 2 * scA s * (13 / 20) + scB s := by
    rw [show 2 * scA s * (13 / 20) + scB s = (147157 / 25000 : ℝ) * (13 / 20 - s) ^ 2 +
      (17236971 / 2500000) * (13 / 20 - s) + 1347707413 / 1000000000 by dsimp [scA, scB, scU]; ring]
    positivity
  rw [scPoly_eq_t] at hP0 ⊢; exact quad_pos_of_pos_deriv_ge (scA_pos_of_le hs) hP0 hd ht

/-- Vertical segment admissibility above `scGamma s` for `s < 13 / 20`. -/
theorem sc_above_vert {s t t' : ℝ} (hs : s < 13 / 20) (ht : scGamma s < t)
    (hadm : (s, t) ∈ simplyConnAdmissible) (ht' : t' ∈ Set.uIcc t 1) :
    (s, t') ∈ simplyConnAdmissible := by
  by_cases htop : 13 / 20 ≤ t'
  · exact (mem_simplyConnAdmissible_iff s t').2 (Or.inr (scPoly_pos_top hs.le htop).le)
  · have htt' : t ≤ t' := by
      rcases le_total t 1 with h1 | h1
      · exact (Set.uIcc_of_le h1 ▸ ht').1
      · linarith [(Set.uIcc_of_ge h1 ▸ ht').1]
    have hL : 0 < scLhs s t := by
      rcases le_or_gt s 0 with hs0 | hs0
      · have ht0 : 0 < t := lt_of_le_of_lt (scGamma_nonneg s) ht
        dsimp [scLhs]; nlinarith [mul_nonneg_of_nonpos_of_nonpos
          (by linarith : 2 * t - 133 / 100 ≤ 0) hs0]
      · have : (11 / 20 : ℝ) * s ≤ scGamma s := mul_le_scGamma s
        dsimp [scLhs]; nlinarith
    have hPt := ((mem_simplyConnAdmissible_iff s t).1 hadm).resolve_left (not_le.mpr hL)
    have hPg := ((not_mem_simplyConnAdmissible_iff s (scGamma s)).1 (scGamma_not_mem hs.le)).2
    refine (mem_simplyConnAdmissible_iff s t').2 (Or.inr ?_)
    rw [scPoly_eq_t] at hPg hPt ⊢
    exact quad_nonneg_of_convex_ge (scA_pos_of_le hs.le) hPg hPt ht htt'

/-- Downward vertical ray admissibility below `scGamma s` for `s < 13 / 20`. -/
theorem sc_below_down {s t t' : ℝ} (hs : s < 13 / 20) (ht : t < scGamma s)
    (hadm : (s, t) ∈ simplyConnAdmissible) (ht' : t' ≤ t) :
    (s, t') ∈ simplyConnAdmissible := by
  rcases (mem_simplyConnAdmissible_iff s t).1 hadm with hL | hP
  · have hs0 : 0 ≤ s := by
      by_contra hneg; have hlt := lt_of_not_ge hneg
      have hg : scGamma s = 0 := max_eq_left (by nlinarith)
      rw [hg] at ht; have : 0 < scLhs s t := by dsimp [scLhs]; nlinarith
      linarith
    refine (mem_simplyConnAdmissible_iff s t').2 (Or.inl ?_); dsimp [scLhs] at hL ⊢; nlinarith
  · have hPg := ((not_mem_simplyConnAdmissible_iff s (scGamma s)).1 (scGamma_not_mem hs.le)).2
    refine (mem_simplyConnAdmissible_iff s t').2 (Or.inr ?_)
    rw [scPoly_eq_t] at hPg hP ⊢
    exact quad_nonneg_of_convex_le (scA_pos_of_le hs.le) hPg hP ht ht'

/-- Lower half-plane admissibility for `s < 13 / 20` and `t ≤ s - 2`. -/
theorem sc_below_seg_mem {s t : ℝ} (hs : s < 13 / 20) (ht : t ≤ s - 2) :
    (s, t) ∈ simplyConnAdmissible ∧ t < scGamma s := by
  refine ⟨(mem_simplyConnAdmissible_iff s t).2 (Or.inr ?_),
    by linarith [scGamma_nonneg s]⟩
  let x := 13 / 20 - s; let y := s - 2 - t
  have hx := sub_pos.mpr hs; have hy := sub_nonneg.mpr ht
  rw [show scPoly s t = (1089 / 2500 : ℝ) * x ^ 4 + (1089 / 1250) * x ^ 3 * y +
    (297297 / 250000) * x ^ 3 + (1089 / 2500) * x ^ 2 * y ^ 2 + (407641 / 62500) * x ^ 2 * y +
    (1013596261 / 100000000) * x ^ 2 + (1333267 / 250000) * x * y ^ 2 +
    (996533981 / 50000000) * x * y + (17168871057 / 1000000000) * x +
    (274659801 / 100000000) * y ^ 2 + (9638684627 / 1000000000) * y +
    335390374929 / 40000000000 by dsimp [x, y, scPoly, scU, scV, scLhs]; ring]; positivity

private lemma scPoly_pos_below_edge16 {t : ℝ} (ht : t ≤ 1 / 10) : 0 < scPoly (16 / 25) t := by
  have hy := sub_nonneg.mpr ht
  rw [show scPoly (16 / 25) t = (11199889 / 4000000 : ℝ) * (1 / 10 - t) ^ 2 +
    (33254511 / 20000000) * (1 / 10 - t) + 64585089 / 400000000 by
    dsimp [scPoly, scU, scV, scLhs]; ring]; positivity

private lemma scPoly_pos_below_edge13 {t : ℝ} (ht : t ≤ 1 / 10) : 0 < scPoly (13 / 20) t := by
  have hy := sub_nonneg.mpr ht
  rw [show scPoly (13 / 20) t = (274659801 / 100000000 : ℝ) * (1 / 10 - t) ^ 2 +
    (836775199 / 500000000) * (1 / 10 - t) + 1833889801 / 10000000000 by
    dsimp [scPoly, scU, scV, scLhs]; ring]; positivity

private lemma scPoly_pos_below_far {s t : ℝ} (hs : s ≤ 13 / 20) (ht : 0 < scAlpha t)
    (htle : t ≤ 1 / 10) : 0 < scPoly s t := by
  have ht12 : t < -12 := by
    by_contra hge
    linarith [bernstein2_pos (by norm_num : (-12 : ℝ) < 1 / 10) ⟨le_of_not_gt hge, htle⟩
      (by norm_num : (0 : ℝ) < 30911 / 250000) (by norm_num : (0 : ℝ) ≤ 410459 / 6250)
      (by norm_num : (0 : ℝ) < 2217 / 1250),
      show (14641 / 100 : ℝ) * (-scAlpha t) = (30911 / 250000 : ℝ) * (t - (-12)) ^ 2 +
        (410459 / 6250) * (t - (-12)) * (1 / 10 - t) + (2217 / 1250) * (1 / 10 - t) ^ 2 by
        dsimp [scAlpha, scV]; ring]
  have hy := sub_nonneg.mpr ht12.le
  have hP0 := scPoly_pos_below_edge13 htle
  have hd : 2 * scAlpha t * (13 / 20) + scBeta t ≤ 0 := by
    have h : 0 < -(2 * scAlpha t * (13 / 20) + scBeta t) := by
      rw [show -(2 * scAlpha t * (13 / 20) + scBeta t) = (1333267 / 250000 : ℝ) * (-12 - t) ^ 2 +
        (16003979 / 125000) * (-12 - t) + 191544823 / 250000 by dsimp [scAlpha, scBeta, scV]; ring]
      positivity
    linarith
  rw [scPoly_eq_s] at hP0 ⊢; exact quad_pos_of_neg_deriv_le ht hP0 hd hs

private lemma scPoly_nonneg_below_strip {s t : ℝ} (hs : s ∈ Set.Icc (16 / 25 : ℝ) (13 / 20))
    (ht : t ≤ 1 / 10) : 0 ≤ scPoly s t := by
  rcases le_or_gt (scAlpha t) 0 with hA | hA
  · rw [scPoly_eq_s]; exact quad_nonneg_of_concave_between hA
      (by rw [← scPoly_eq_s]; exact (scPoly_pos_below_edge16 ht).le)
      (by rw [← scPoly_eq_s]; exact (scPoly_pos_below_edge13 ht).le) hs.1 hs.2
  · exact (scPoly_pos_below_far hs.2 hA ht).le

/-- Strip admissibility for `s ∈ [16 / 25, 13 / 20]` and `t ≤ 1 / 10`. -/
theorem sc_below_strip_mem {s t : ℝ} (hs : s ∈ Set.Icc (16 / 25 : ℝ) (13 / 20))
    (ht : t ≤ 1 / 10) : (s, t) ∈ simplyConnAdmissible :=
  (mem_simplyConnAdmissible_iff s t).2 (Or.inr (scPoly_nonneg_below_strip hs ht))

/-- Rightward horizontal admissibility below `t ≤ 1 / 10` up to `s' ≤ 16 / 25`. -/
theorem sc_below_right {s s' t : ℝ} (hss' : s ≤ s') (hs' : s' ≤ 16 / 25)
    (ht : t ≤ 1 / 10) (hadm : (s, t) ∈ simplyConnAdmissible) :
    (s', t) ∈ simplyConnAdmissible := by
  rcases le_or_gt (scAlpha t) 0 with hA | hA
  · rcases (mem_simplyConnAdmissible_iff s t).1 hadm with hL | hP
    · refine (mem_simplyConnAdmissible_iff s' t).2 (Or.inl ?_); dsimp [scLhs] at hL ⊢; nlinarith
    · refine (mem_simplyConnAdmissible_iff s' t).2 (Or.inr ?_); rw [scPoly_eq_s] at hP ⊢
      exact quad_nonneg_of_concave_between hA hP
        (by rw [← scPoly_eq_s]; exact (scPoly_pos_below_edge16 ht).le) hss' hs'
  · exact (mem_simplyConnAdmissible_iff s' t).2
      (Or.inr (scPoly_pos_below_far (by linarith) hA ht).le)

private lemma sc_bern2_mid {s : ℝ} (hs : s ∈ Set.Icc (3 / 5 : ℝ) (3 / 4)) {c0 c1 c2 x : ℝ}
    (hx : (9 / 400 : ℝ) * x =
      c0 * (s - 3 / 5) ^ 2 + c1 * (s - 3 / 5) * (3 / 4 - s) + c2 * (3 / 4 - s) ^ 2)
    (hc0 : 0 < c0) (hc1 : 0 ≤ c1) (hc2 : 0 < c2) : 0 < x := by
  linarith [bernstein2_pos (by norm_num : (3 / 5 : ℝ) < 3 / 4) hs hc0 hc1 hc2]

private lemma scA_pos_mid {s : ℝ} (hs : s ∈ Set.Icc (3 / 5 : ℝ) (3 / 4)) : 0 < scA s :=
  sc_bern2_mid hs (by
    rw [show (9 / 400 : ℝ) * scA s = (221764721 / 100000000 : ℝ) * (s - 3 / 5) ^ 2 +
      (261109331 / 50000000) * (s - 3 / 5) * (3 / 4 - s) +
      (301434041 / 100000000) * (3 / 4 - s) ^ 2 by dsimp [scA, scU]; ring])
    (by norm_num) (by norm_num) (by norm_num)

/-- Rightward horizontal admissibility in the strip `3 / 5 ≤ s ≤ s' ≤ 3 / 4`. -/
theorem sc_mid_right {s s' t : ℝ} (hs : 3 / 5 ≤ s) (hss' : s ≤ s') (hs' : s' ≤ 3 / 4)
    (hadm : (s, t) ∈ simplyConnAdmissible) : (s', t) ∈ simplyConnAdmissible := by
  have hs'_Icc : s' ∈ Set.Icc (3 / 5 : ℝ) (3 / 4) := ⟨by linarith, hs'⟩
  have hA := scA_pos_mid hs'_Icc
  rcases le_or_gt t (3 / 20) with ht_lo | ht_lo
  · refine (mem_simplyConnAdmissible_iff s' t).2 (Or.inr ?_)
    have hP0 := sc_bern2_mid hs'_Icc (by
      rw [show (9 / 400 : ℝ) * scPoly s' (3 / 20) = (12828782489 / 40000000000 : ℝ) *
        (s' - 3 / 5) ^ 2 + (6360193979 / 20000000000) * (s' - 3 / 5) * (3 / 4 - s') +
        (24626369 / 40000000000) * (3 / 4 - s') ^ 2 by dsimp [scPoly, scU, scV, scLhs]; ring])
      (by norm_num) (by norm_num) (by norm_num)
    have hd : 2 * scA s' * (3 / 20) + scB s' ≤ 0 := by
      have := sc_bern2_mid hs'_Icc (by
        rw [show (9 / 400 : ℝ) * (-(2 * scA s' * (3 / 20) + scB s')) =
          (1500555837 / 1000000000 : ℝ) * (s' - 3 / 5) ^ 2 + (1465187007 / 500000000) *
          (s' - 3 / 5) * (3 / 4 - s') + (1307177877 / 1000000000) * (3 / 4 - s') ^ 2 by
          dsimp [scA, scB, scU]; ring])
        (by norm_num) (by norm_num) (by norm_num)
      linarith
    rw [scPoly_eq_t] at hP0 ⊢; exact (quad_pos_of_neg_deriv_le hA hP0 hd ht_lo).le
  · rcases le_or_gt (59 / 100) t with ht_hi | ht_hi
    · refine (mem_simplyConnAdmissible_iff s' t).2 (Or.inr ?_)
      have hP0 := sc_bern2_mid hs'_Icc (by
        rw [show (9 / 400 : ℝ) * scPoly s' (59 / 100) = (89811493801 / 1000000000000 : ℝ) *
          (s' - 3 / 5) ^ 2 + (19830231211 / 500000000000) * (s' - 3 / 5) * (3 / 4 - s') +
          (9033696721 / 1000000000000) * (3 / 4 - s') ^ 2 by dsimp [scPoly, scU, scV, scLhs]; ring])
        (by norm_num) (by norm_num) (by norm_num)
      have hd : 0 ≤ 2 * scA s' * (59 / 100) + scB s' := (sc_bern2_mid hs'_Icc (by
        rw [show (9 / 400 : ℝ) * (2 * scA s' * (59 / 100) + scB s') =
          (2254868539 / 5000000000 : ℝ) * (s' - 3 / 5) ^ 2 + (4162875529 / 2500000000) *
          (s' - 3 / 5) * (3 / 4 - s') + (6727208419 / 5000000000) * (3 / 4 - s') ^ 2 by
          dsimp [scA, scB, scU]; ring])
        (by norm_num) (by norm_num) (by norm_num)).le
      rw [scPoly_eq_t] at hP0 ⊢; exact (quad_pos_of_pos_deriv_ge hA hP0 hd ht_hi).le
    · have hv1 := sub_nonneg.mpr ht_lo.le; have hv2 := sub_nonneg.mpr ht_hi.le
      have hL : 0 < scLhs s t := by dsimp [scLhs]; nlinarith
      have hPs := ((mem_simplyConnAdmissible_iff s t).1 hadm).resolve_left (not_le.mpr hL)
      let m := (s + s') / 2
      have hm1 : 0 ≤ m - 3 / 5 := by dsimp [m]; linarith
      have hm2 : 0 ≤ 3 / 4 - m := by dsimp [m]; linarith
      have hdP : 0 ≤ 2 * scAlpha t * m + scBeta t := by
        have h : 0 ≤ (363 / 12500 : ℝ) * (2 * scAlpha t * m + scBeta t) := by
          rw [show (363 / 12500 : ℝ) * (2 * scAlpha t * m + scBeta t) =
            (2332708753 / 2500000000 : ℝ) * (m - 3 / 5) * (t - 3 / 20) ^ 2 +
            (1026223801 / 250000000) * (m - 3 / 5) * (t - 3 / 20) * (59 / 100 - t) +
            (215619617 / 100000000) * (m - 3 / 5) * (59 / 100 - t) ^ 2 +
            (359884483 / 2500000000) * (3 / 4 - m) * (t - 3 / 20) ^ 2 +
            (824181211 / 250000000) * (3 / 4 - m) * (t - 3 / 20) * (59 / 100 - t) +
            (211185587 / 100000000) * (3 / 4 - m) * (59 / 100 - t) ^ 2 by
            dsimp [m, scAlpha, scBeta, scV]; ring]; positivity
        nlinarith
      have hdiff : scPoly s' t - scPoly s t = (s' - s) * (2 * scAlpha t * m + scBeta t) := by
        rw [scPoly_eq_s, scPoly_eq_s]; dsimp [m]; ring
      refine (mem_simplyConnAdmissible_iff s' t).2 (Or.inr ?_); nlinarith [sub_nonneg.mpr hss']

private lemma sc_left_strip_pos {s t : ℝ} (hs : s ∈ Set.Icc (3 / 5 : ℝ) (23 / 20))
    (ht : 1 ≤ t) : 0 < scPoly s t := by
  rcases le_or_gt (3 / 4) s with hge | hlt
  · exact scPoly_pos_of_s_Icc ⟨hge, hs.2⟩
  · have hs_mid : s ∈ Set.Icc (3 / 5 : ℝ) (3 / 4) := ⟨hs.1, hlt.le⟩
    have hP0 : 0 < scPoly s 1 := scPoly_pos_of_t_Icc ⟨by norm_num, by norm_num⟩
    have hd : 0 ≤ 2 * scA s * 1 + scB s := (sc_bern2_mid hs_mid (by
      rw [show (9 / 400 : ℝ) * (2 * scA s * 1 + scB s) =
        (113472221 / 50000000 : ℝ) * (s - 3 / 5) ^ 2 + (148683581 / 25000000) *
        (s - 3 / 5) * (3 / 4 - s) + (190860041 / 50000000) * (3 / 4 - s) ^ 2 by
        dsimp [scA, scB, scU]; ring])
      (by norm_num) (by norm_num) (by norm_num)).le
    rw [scPoly_eq_t] at hP0 ⊢; exact quad_pos_of_pos_deriv_ge (scA_pos_mid hs_mid) hP0 hd ht

/-- Admissibility on the left upper strip `s ∈ [3 / 5, 23 / 20]` and `1 ≤ t`. -/
theorem sc_left_strip_mem {s t : ℝ} (hs : s ∈ Set.Icc (3 / 5 : ℝ) (23 / 20)) (ht : 1 ≤ t) :
    (s, t) ∈ simplyConnAdmissible :=
  (mem_simplyConnAdmissible_iff s t).2 (Or.inr (sc_left_strip_pos hs ht).le)

/-- Points `(13 / 10, t)` with `37 / 20 ≤ t` are excluded from `simplyConnAdmissible`. -/
theorem sc_right_wall_not_mem {t : ℝ} (ht : 37 / 20 ≤ t) :
    ((13 / 10 : ℝ), t) ∉ simplyConnAdmissible := by
  rw [not_mem_simplyConnAdmissible_iff]; refine ⟨by dsimp [scLhs]; linarith, ?_⟩
  have hy := sub_nonneg.mpr ht
  have hpos : 0 < -scPoly (13 / 10) t := by
    rw [show -scPoly (13 / 10) t = (53585519 / 100000000 : ℝ) * (t - 37 / 20) ^ 2 +
      (1933004203 / 1000000000) * (t - 37 / 20) + 7445935511 / 40000000000 by
      dsimp [scPoly, scU, scV, scLhs]; ring]; positivity
  linarith

private lemma sc_mid_half_mem {s t : ℝ} (hs : 3 / 4 ≤ s) (ht : t ≤ 3 / 2) :
    (s, t) ∈ simplyConnAdmissible := by
  rcases le_or_gt s (23 / 20) with hs1 | hs1
  · exact (mem_simplyConnAdmissible_iff s t).2 (Or.inr (scPoly_pos_of_s_Icc ⟨hs, hs1⟩).le)
  · rcases le_or_gt (3 / 5) t with ht1 | ht1
    · exact (mem_simplyConnAdmissible_iff s t).2 (Or.inr (scPoly_pos_of_t_Icc ⟨ht1, ht⟩).le)
    · rcases le_or_gt (1 / 4) t with ht2 | ht2
      · have hx := sub_nonneg.mpr hs; have hv1 := sub_nonneg.mpr ht2
        have hv2 := sub_nonneg.mpr ht1.le
        let u := s - 3 / 4; let v := t - 1 / 4; let w := 3 / 5 - t
        have h : 0 ≤ (49 / 400 : ℝ) * scPoly s t := by
          rw [show (49 / 400 : ℝ) * scPoly s t = (168051 / 62500 : ℝ) * u ^ 2 * v ^ 2 +
            (83317 / 25000) * u ^ 2 * v * w + (27889 / 40000) * u ^ 2 * w ^ 2 +
            (1377623 / 1562500) * u * v ^ 2 + (4476107 / 1250000) * u * v * w +
            (8226313 / 4000000) * u * w ^ 2 + (236357489 / 2500000000) * v ^ 2 +
            (15721663 / 1000000000) * v * w + (308544721 / 1600000000) * w ^ 2 by
            dsimp [u, v, w, scPoly, scU, scV, scLhs]; ring]; positivity
        exact (mem_simplyConnAdmissible_iff s t).2 (Or.inr (by nlinarith))
      · rcases le_or_gt t (-1 / 10) with ht3 | ht3
        · refine (mem_simplyConnAdmissible_iff s t).2 (Or.inl ?_)
          have hx := sub_nonneg.mpr hs1.le; have hy := sub_nonneg.mpr ht3
          have h : scLhs s t = -2 * (s - 23 / 20) * (-1 / 10 - t) - (153 / 100) * (s - 23 / 20) -
              (23 / 10) * (-1 / 10 - t) - 801 / 20000 := by dsimp [scLhs]; ring
          nlinarith [mul_nonneg hx hy]
        · rcases le_or_gt (21 / 10) s with hs2 | hs2
          · refine (mem_simplyConnAdmissible_iff s t).2 (Or.inl ?_)
            have hx := sub_nonneg.mpr hs2; have hy := sub_nonneg.mpr ht2.le
            have h : scLhs s t = -2 * (s - 21 / 10) * (1 / 4 - t) - (83 / 100) * (s - 21 / 10) -
                (21 / 5) * (1 / 4 - t) - 471 / 20000 := by dsimp [scLhs]; ring
            nlinarith [mul_nonneg hx hy]
          · have hu1 := sub_nonneg.mpr hs1.le; have hu2 := sub_nonneg.mpr hs2.le
            have hv1 := sub_nonneg.mpr ht3.le; have hv2 := sub_nonneg.mpr ht2.le
            let a := s - 23 / 20; let b := 21 / 10 - s; let c := t - (-1 / 10); let d := 1 / 4 - t
            have h : 0 ≤ (17689 / 160000 : ℝ) * scPoly s t := by
              rw [show (17689 / 160000 : ℝ) * scPoly s t =
                (6783861841 / 1600000000 : ℝ) * a ^ 2 * c ^ 2 +
                (12071856159 / 2000000000) * a ^ 2 * c * d +
                (12973779841 / 10000000000) * a ^ 2 * d ^ 2 +
                (3790156671 / 800000000) * a * b * c ^ 2 +
                (9053495829 / 1000000000) * a * b * c * d +
                (18960766671 / 5000000000) * a * b * d ^ 2 +
                (1803244401 / 1600000000) * b ^ 2 * c ^ 2 +
                (5053612599 / 2000000000) * b ^ 2 * c * d +
                (14229266401 / 10000000000) * b ^ 2 * d ^ 2 by
                dsimp [a, b, c, d, scPoly, scU, scV, scLhs]; ring]; positivity
            exact (mem_simplyConnAdmissible_iff s t).2 (Or.inr (by nlinarith))

/-- Vertical segment admissibility toward `t = 1` for `3 / 4 ≤ s` and `t < 19 / 10`. -/
theorem sc_mid_vert_lt {s t t' : ℝ} (hs : 3 / 4 ≤ s) (ht : t < 19 / 10)
    (hadm : (s, t) ∈ simplyConnAdmissible) (ht' : t' ∈ Set.uIcc t 1) :
    (s, t') ∈ simplyConnAdmissible := by
  by_cases hlow : t' ≤ 3 / 2; · exact sc_mid_half_mem hs hlow
  have ht'_gt : 3 / 2 < t' := lt_of_not_ge hlow
  have ht'_le : t' ≤ t := by
    rcases le_total t 1 with h1 | h1
    · linarith [(Set.uIcc_of_le h1 ▸ ht').2]
    · exact (Set.uIcc_of_ge h1 ▸ ht').2
  have hL : 0 < scLhs s t := by dsimp [scLhs]; nlinarith
  have hPt := ((mem_simplyConnAdmissible_iff s t).1 hadm).resolve_left (not_le.mpr hL)
  refine (mem_simplyConnAdmissible_iff s t').2 (Or.inr ?_)
  rcases le_or_gt s (23 / 20) with hs1 | hs1
  · exact (scPoly_pos_of_s_Icc ⟨hs, hs1⟩).le
  · rcases le_or_gt s (6 / 5) with hs2 | hs2
    · have hu1 := sub_nonneg.mpr hs1.le; have hu2 := sub_nonneg.mpr hs2
      have hv1 : 0 ≤ t' - 1 := by linarith
      have hv2 : 0 ≤ 19 / 10 - t' := by linarith
      let a := s - 23 / 20; let b := 6 / 5 - s; let c := t' - 1; let d := 19 / 10 - t'
      have h : 0 ≤ (81 / 40000 : ℝ) * scPoly s t' := by
        rw [show (81 / 40000 : ℝ) * scPoly s t' =
          (872893921 / 10000000000 : ℝ) * a ^ 2 * c ^ 2 +
          (447684259 / 500000000) * a ^ 2 * c * d + (76367461 / 100000000) * a ^ 2 * d ^ 2 +
          (2076975891 / 5000000000) * a * b * c ^ 2 + (426852639 / 250000000) * a * b * c * d +
          (69989481 / 50000000) * a * b * d ^ 2 + (3556570761 / 10000000000) * b ^ 2 * c ^ 2 +
          (425725119 / 500000000) * b ^ 2 * c * d + (64885401 / 100000000) * b ^ 2 * d ^ 2 by
          dsimp [a, b, c, d, scPoly, scU, scV, scLhs]; ring]; positivity
      nlinarith
    · rcases le_or_gt (scA s) 0 with hA | hA
      · have hP1 : 0 < scPoly s 1 := scPoly_pos_of_t_Icc ⟨by norm_num, by norm_num⟩
        rw [scPoly_eq_t] at hP1 hPt ⊢
        exact quad_nonneg_of_concave_between hA hP1.le hPt (by linarith) ht'_le
      · have hs12 : 12 ≤ s := by
          by_contra hlt12
          linarith [bernstein2_pos (by norm_num : (6 / 5 : ℝ) < 12)
              ⟨hs2.le, (lt_of_not_ge hlt12).le⟩
            (by norm_num : (0 : ℝ) < 166864279 / 100000000)
            (by norm_num : (0 : ℝ) ≤ 2626592359 / 50000000)
            (by norm_num : (0 : ℝ) < 5482039 / 100000000),
            show (2916 / 25 : ℝ) * (-scA s) = (166864279 / 100000000 : ℝ) * (s - 6 / 5) ^ 2 +
              (2626592359 / 50000000) * (s - 6 / 5) * (12 - s) +
              (5482039 / 100000000) * (12 - s) ^ 2 by dsimp [scA, scU]; ring]
        have hx := sub_nonneg.mpr hs12
        have hd : 0 ≤ 2 * scA s * 1 + scB s := by
          rw [show 2 * scA s * 1 + scB s = (7739 / 1250 : ℝ) * (s - 12) ^ 2 +
            (8119519 / 62500) * (s - 12) + 34010455721 / 50000000 by dsimp [scA, scB, scU]; ring]
          positivity
        have hP1 : 0 < scPoly s 1 := scPoly_pos_of_t_Icc ⟨by norm_num, by norm_num⟩
        rw [scPoly_eq_t] at hP1 ⊢; exact (quad_pos_of_pos_deriv_ge hA hP1 hd (by linarith)).le

/-- Admissibility on the far right upper quadrant `13 ≤ s`, `1 ≤ t`. -/
theorem sc_far_right_quad {s t : ℝ} (hs : 13 ≤ s) (ht : 1 ≤ t) :
    (s, t) ∈ simplyConnAdmissible := by
  refine (mem_simplyConnAdmissible_iff s t).2 (Or.inr ?_)
  let x := s - 13; let y := t - 1
  have hx := sub_nonneg.mpr hs; have hy := sub_nonneg.mpr ht
  rw [show scPoly s t = (1089 / 2500 : ℝ) * x ^ 2 * y ^ 2 + (7739 / 1250) * x ^ 2 * y +
    (12739 / 2500) * x ^ 2 + (1356563 / 250000) * x * y ^ 2 + (8893419 / 62500) * x * y +
    (15350919 / 125000) * x + (332200921 / 100000000) * y ^ 2 +
    (40815630921 / 50000000) * y + 74037908421 / 100000000 by
    dsimp [x, y, scPoly, scU, scV, scLhs]; ring]; positivity

private lemma scAlpha_pos_top {t : ℝ} (ht : 37 / 20 ≤ t) : 0 < scAlpha t := by
  have hy := sub_nonneg.mpr ht
  rw [show scAlpha t = (1089 / 2500 : ℝ) * (t - 37 / 20) ^ 2 +
    (173293 / 25000) * (t - 37 / 20) + 10672841 / 1000000 by dsimp [scAlpha, scV]; ring]; positivity

private lemma scLhs_pos_top {s t : ℝ} (hs : 3 / 5 ≤ s) (ht : 37 / 20 ≤ t) : 0 < scLhs s t := by
  have hx := sub_nonneg.mpr hs; have hy := sub_nonneg.mpr ht
  rw [show scLhs s t = 2 * (s - 3 / 5) * (t - 37 / 20) + (237 / 100) * (s - 3 / 5) +
    (6 / 5) * (t - 37 / 20) + 62829 / 20000 by dsimp [scLhs]; ring]; positivity

/-- Horizontal segment admissibility toward `s = 23 / 20` on the left of the upper wall
`s < 13 / 10`, `37 / 20 < t`. -/
theorem sc_horiz_between_left {s s' t : ℝ} (ht : 37 / 20 < t)
    (hs1 : 3 / 5 < s) (hs2 : s < 13 / 10) (hadm : (s, t) ∈ simplyConnAdmissible)
    (hs' : s' ∈ Set.uIcc s (23 / 20)) : (s', t) ∈ simplyConnAdmissible := by
  rcases le_or_gt s (23 / 20) with hle | hge
  · have hs'_Icc : s' ∈ Set.Icc s (23 / 20) := Set.uIcc_of_le hle ▸ hs'
    rcases le_or_gt (3 / 4) s' with h1 | h1
    · exact (mem_simplyConnAdmissible_iff s' t).2 (Or.inr (scPoly_pos_of_s_Icc ⟨h1, hs'_Icc.2⟩).le)
    · exact sc_mid_right hs1.le hs'_Icc.1 h1.le hadm
  · have hs'_Icc : s' ∈ Set.Icc (23 / 20) s := Set.uIcc_of_ge hge.le ▸ hs'
    have hPw := ((not_mem_simplyConnAdmissible_iff (13 / 10) t).1 (sc_right_wall_not_mem ht.le)).2
    have hPs := ((mem_simplyConnAdmissible_iff s t).1 hadm).resolve_left
      (not_le.mpr (scLhs_pos_top hs1.le ht.le))
    refine (mem_simplyConnAdmissible_iff s' t).2 (Or.inr ?_)
    rw [scPoly_eq_s] at hPw hPs ⊢
    exact quad_nonneg_of_convex_le (scAlpha_pos_top ht.le) hPw hPs hs2 hs'_Icc.2

/-- Horizontal segment admissibility toward `max s 13` on the right of the upper wall
`13 / 10 < s`, `37 / 20 < t`. -/
theorem sc_horiz_between_right {s s' t : ℝ} (ht : 37 / 20 < t)
    (hs : 13 / 10 < s) (hadm : (s, t) ∈ simplyConnAdmissible)
    (hs' : s' ∈ Set.uIcc s (max s 13)) : (s', t) ∈ simplyConnAdmissible := by
  rcases le_or_gt 13 s with h13 | h13
  · rw [max_eq_left h13, Set.uIcc_self, Set.mem_singleton_iff] at hs'; rwa [hs']
  · rw [max_eq_right h13.le, Set.uIcc_of_le h13.le] at hs'
    have hPw := ((not_mem_simplyConnAdmissible_iff (13 / 10) t).1 (sc_right_wall_not_mem ht.le)).2
    have hPs := ((mem_simplyConnAdmissible_iff s t).1 hadm).resolve_left
      (not_le.mpr (scLhs_pos_top (by linarith : (3 / 5 : ℝ) ≤ s) ht.le))
    refine (mem_simplyConnAdmissible_iff s' t).2 (Or.inr ?_)
    rw [scPoly_eq_s] at hPw hPs ⊢
    exact quad_nonneg_of_convex_ge (scAlpha_pos_top ht.le) hPw hPs hs hs'.1

end SimplyConnectedBounds

end Papers.arxiv_2408_11385
