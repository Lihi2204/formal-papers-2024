module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cédric Lorand, "K5 and K3,3 are Toroidal
   Penny Graphs", arXiv:2410.10673, https://arxiv.org/abs/2410.10673. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SpherePacking.FlatTorusDrawing
public import PaperLib.Geometry.SpherePacking.HarborthBound
public import PaperLib.Geometry.SpherePacking.PennyGraph
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Papers.arxiv_2410_10673.K5

/-!
# The Octahedral Graph: Toroidal Penny Embedding, Planarity, and Table 2 Erratum

Formalizes Section 5.2 (Table 2) of Cédric Lorand,
*"$K_5$ and $K_{3,3}$ are Toroidal Penny Graphs"* (`arXiv:2410.10673`).

## Main declarations

- **Octahedral graph**: `Papers.arxiv_2410_10673.octaAntipode`,
  `Papers.arxiv_2410_10673.octahedralGraph`,
  `Papers.arxiv_2410_10673.octahedralGraphIsoCompleteEquipartite`,
  `Papers.arxiv_2410_10673.octahedralGraph_four_regular`,
  `Papers.arxiv_2410_10673.octahedralGraph_edgeSet_ncard`.
- **Packing diameter and Table 2 erratum**:
  `Papers.arxiv_2410_10673.octahedralDiameter`,
  `Papers.arxiv_2410_10673.octahedralRadius`,
  `Papers.arxiv_2410_10673.octahedralDiameter_sq_eq`,
  `Papers.arxiv_2410_10673.table2LiteralPoints`,
  `Papers.arxiv_2410_10673.table2Literal_not_isSpherePacking`,
  `Papers.arxiv_2410_10673.table2Literal_not_isPennyEmbedding`.
- **Repaired toroidal penny and geodesic embeddings**:
  `Papers.arxiv_2410_10673.octaOffset`,
  `Papers.arxiv_2410_10673.octahedralRepairedPoints`,
  `Papers.arxiv_2410_10673.isPennyEmbedding_octahedralRepaired`,
  `Papers.arxiv_2410_10673.isToroidalPennyGraph_octahedralGraph`,
  `Papers.arxiv_2410_10673.isToroidalGeodesicEmbeddable_octahedralGraph`.
- **Planarity vs. non-planar-penny contrast**:
  `Papers.arxiv_2410_10673.octaPlanarVertex`,
  `Papers.arxiv_2410_10673.isPlanarDrawing_octahedralGraph`,
  `Papers.arxiv_2410_10673.isStraightLinePlanar_octahedralGraph`,
  `Papers.arxiv_2410_10673.isTopologicallyPlanar_octahedralGraph`,
  `Papers.arxiv_2410_10673.not_isPlanarPennyGraph_octahedralGraph`.

## Source correspondence

Corresponds to `k33penny.tex` (`arXiv:2410.10673`, Section 5.2 /
Table 2).

## Formalization Notes

Table 2 (`k33penny.tex`, lines 236–242) prints coordinates under which several adjacent pairs
(including `{Node 1, Node 6}`, `{Node 2, Node 3}`, `{Node 2, Node 4}`, and `{Node 5, Node 6}`)
lie strictly closer than the claimed packing diameter `l` while `(1, 3)` and `(4, 5)` lie
strictly farther than `l`; `table2Literal_not_isSpherePacking` and
`table2Literal_not_isPennyEmbedding` formalize this discrepancy, and `octahedralRepairedPoints`
provides a Musin–Nikitenko coordinate realization realizing `octahedralGraph` at diameter `l`.
-/

@[expose] public section

namespace Papers.arxiv_2410_10673

open Complex Dynamics EuclideanGeometry Function Metric Set SimpleGraph
open scoped Real unitInterval

/-! ### 1. The octahedral graph `K_{2,2,2}` -/

section OctahedralGraph

/-- Antipodal pairing on `Fin 6` matching Table 2 vertex numbering (`1 ↔ 4`, `2 ↔ 6`, `3 ↔ 5`
in 1-based numbering, i.e. `0 ↔ 3`, `1 ↔ 5`, `2 ↔ 4` in `Fin 6`). -/
def octaAntipode : Fin 6 → Fin 6
  | 0 => 3
  | 1 => 5
  | 2 => 4
  | 3 => 0
  | 4 => 2
  | 5 => 1

/-- Definitional unfolding of `octaAntipode`. -/
theorem octaAntipode_def (i : Fin 6) :
    octaAntipode i = match i with | 0 => 3 | 1 => 5 | 2 => 4 | 3 => 0 | 4 => 2 | 5 => 1 := by
  fin_cases i <;> rfl

/-- The octahedral graph on `Fin 6` (the `4`-regular `6`-vertex graph omitting antipodal pairs
`{0, 3}`, `{1, 5}`, and `{2, 4}`). -/
def octahedralGraph : SimpleGraph (Fin 6) where
  Adj i j := i ≠ j ∧ j ≠ octaAntipode i
  symm.symm i j hij := by
    fin_cases i <;> fin_cases j <;> simp_all [octaAntipode]
  loopless.irrefl i hii := hii.1 rfl

/-- Adjacency characterization for `octahedralGraph`. -/
@[simp, grind =]
theorem octahedralGraph_adj {i j : Fin 6} :
    octahedralGraph.Adj i j ↔ i ≠ j ∧ j ≠ octaAntipode i := Iff.rfl

/-- Decidable adjacency instance for `octahedralGraph`. -/
instance instDecidableRelOctahedralGraphAdj : DecidableRel octahedralGraph.Adj := fun i j ↦ by
  rw [octahedralGraph_adj]
  infer_instance

/-- Graph isomorphism between `octahedralGraph` and the complete tripartite graph `K_{2,2,2}`
(`completeEquipartiteGraph 3 2`). -/
def octahedralGraphIsoCompleteEquipartite :
    octahedralGraph ≃g completeEquipartiteGraph 3 2 where
  toEquiv :=
    { toFun := fun
        | 0 => (0, 0)
        | 3 => (0, 1)
        | 1 => (1, 0)
        | 5 => (1, 1)
        | 2 => (2, 0)
        | 4 => (2, 1)
      invFun := fun
        | (0, 0) => 0
        | (0, 1) => 3
        | (1, 0) => 1
        | (1, 1) => 5
        | (2, 0) => 2
        | (2, 1) => 4
      left_inv := fun x ↦ by fin_cases x <;> rfl
      right_inv := fun ⟨a, b⟩ ↦ by fin_cases a <;> fin_cases b <;> rfl }
  map_rel_iff' {i j} := by
    fin_cases i <;> fin_cases j <;> decide

/-- `octahedralGraph` is `4`-regular on `6` vertices. -/
theorem octahedralGraph_four_regular : octahedralGraph.IsRegularOfDegree 4 := fun v ↦ by
  rw [← octahedralGraph.card_neighborFinset_eq_degree]
  fin_cases v <;> decide

/-- `octahedralGraph` has `12` edges. -/
theorem octahedralGraph_edgeSet_ncard : octahedralGraph.edgeSet.ncard = 12 := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  decide

end OctahedralGraph

/-! ### 2. Octahedral packing diameter, algebraic identities, and rational bounds -/

section DiameterAndBounds

/-- Packing diameter `l = (1 + 3√3 - √(4 + 6√3)) / 6` for the optimal 6-circle flat-torus packing
(Musin–Nikitenko; Section 5.2). -/
noncomputable def octahedralDiameter : ℝ :=
  (1 + 3 * Real.sqrt 3 - Real.sqrt (4 + 6 * Real.sqrt 3)) / 6

/-- Definitional unfolding of `octahedralDiameter`. -/
theorem octahedralDiameter_def :
    octahedralDiameter = (1 + 3 * Real.sqrt 3 - Real.sqrt (4 + 6 * Real.sqrt 3)) / 6 := rfl

/-- Packing radius `octahedralDiameter / 2` for the optimal 6-circle flat-torus packing. -/
noncomputable def octahedralRadius : ℝ := octahedralDiameter / 2

/-- Definitional unfolding of `octahedralRadius`. -/
theorem octahedralRadius_def : octahedralRadius = octahedralDiameter / 2 := rfl

/-- Exact relation `2 * octahedralRadius = octahedralDiameter`. -/
theorem two_mul_octahedralRadius : 2 * octahedralRadius = octahedralDiameter := by
  rw [octahedralRadius_def]
  ring

private lemma sqrt3_bounds : (173 : ℝ) / 100 < Real.sqrt 3 ∧ Real.sqrt 3 < 174 / 100 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

private lemma sqrt_rad_bounds :
    (379 : ℝ) / 100 < Real.sqrt (4 + 6 * Real.sqrt 3) ∧
      Real.sqrt (4 + 6 * Real.sqrt 3) < 38 / 10 := by
  obtain ⟨h3l, h3u⟩ := sqrt3_bounds
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    linarith
  · rw [Real.sqrt_lt' (by norm_num)]
    linarith

/-- Sharp rational bounds `239 / 600 < octahedralDiameter < 81 / 200`. -/
theorem octahedralDiameter_bounds :
    (239 : ℝ) / 600 < octahedralDiameter ∧ octahedralDiameter < 81 / 200 := by
  obtain ⟨h3l, h3u⟩ := sqrt3_bounds
  obtain ⟨hrl, hru⟩ := sqrt_rad_bounds
  rw [octahedralDiameter_def]
  constructor <;> linarith

/-- Positivity of `octahedralRadius`. -/
theorem octahedralRadius_pos : 0 < octahedralRadius := by
  rw [octahedralRadius_def]
  linarith [octahedralDiameter_bounds.1]

/-- Upper bound `octahedralRadius < 1 / 4`. -/
theorem octahedralRadius_lt_quarter : octahedralRadius < 1 / 4 := by
  rw [octahedralRadius_def]
  linarith [octahedralDiameter_bounds.2]

/-- Quadratic equation `3 * l² - (1 + 3√3) * l + 2 = 0` satisfied by
`l = octahedralDiameter`. -/
theorem octahedralDiameter_sq_eq :
    3 * octahedralDiameter ^ 2 - (1 + 3 * Real.sqrt 3) * octahedralDiameter + 2 = 0 := by
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrad_nn : 0 ≤ 4 + 6 * Real.sqrt 3 := by positivity
  have hrad_sq : Real.sqrt (4 + 6 * Real.sqrt 3) ^ 2 = 4 + 6 * Real.sqrt 3 :=
    Real.sq_sqrt hrad_nn
  have h6 : 6 * octahedralDiameter - (1 + 3 * Real.sqrt 3) =
      -Real.sqrt (4 + 6 * Real.sqrt 3) := by
    rw [octahedralDiameter_def]
    ring
  have hsq : (6 * octahedralDiameter - (1 + 3 * Real.sqrt 3)) ^ 2 =
      (-Real.sqrt (4 + 6 * Real.sqrt 3)) ^ 2 := congrArg (· ^ 2) h6
  rw [neg_sq, hrad_sq] at hsq
  nlinarith

end DiameterAndBounds

/-! ### 3. Table 2 literal coordinates erratum -/

section Table2Erratum

/-- Literal coordinate lift printed in Table 2 (`k33penny.tex`, lines 236–242). -/
noncomputable def table2LiteralCoords : Fin 6 → EuclideanSpace ℝ (Fin 2)
  | 0 => torusVec ((octahedralDiameter - 1) / 2) ((octahedralDiameter - 1) / 2)
  | 1 => torusVec ((1 + Real.sqrt 3) / 2 * octahedralDiameter - 1 / 2) (-1 / 2)
  | 2 => torusVec (-(octahedralDiameter - 1) / 2) (-octahedralDiameter / 2)
  | 3 => torusVec (-(octahedralDiameter - 1) / 2) (octahedralDiameter / 2)
  | 4 => torusVec ((octahedralDiameter - 1) / 2) (-(octahedralDiameter - 1) / 2)
  | 5 => torusVec (-(1 + Real.sqrt 3) / 2 * octahedralDiameter + 1 / 2) 0

/-- Flat-torus points for the literal coordinates printed in Table 2 (`k33penny.tex`, lines
236–242). -/
noncomputable def table2LiteralPoints : Fin 6 → EuclideanTorus 2 := fun i ↦
  euclideanTorusMk 2 (table2LiteralCoords i)

private lemma dist_table2Literal_zero_five_lt :
    dist (table2LiteralPoints 0) (table2LiteralPoints 5) < octahedralDiameter := by
  have hl_lo : (239 : ℝ) / 600 < octahedralDiameter := octahedralDiameter_bounds.1
  have hl_hi : octahedralDiameter < 81 / 200 := octahedralDiameter_bounds.2
  have h3_lo : (173 : ℝ) / 100 < Real.sqrt 3 := sqrt3_bounds.1
  have h3_hi : Real.sqrt 3 < 174 / 100 := sqrt3_bounds.2
  refine torusDist_lt_of_norm_lt (m := ![0, 0]) ?_
  have hsq :
      ‖table2LiteralCoords 0 - table2LiteralCoords 5 - euclideanIntCastHom 2 ![0, 0]‖ ^ 2 <
        octahedralDiameter ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [table2LiteralCoords, PiLp.sub_apply, euclideanIntCastHom_apply,
      torusVec_apply_zero, torusVec_apply_one, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, sub_zero]
    have hdx_neg : ((octahedralDiameter - 1) / 2 -
        (-(1 + Real.sqrt 3) / 2 * octahedralDiameter + 1 / 2)) < 0 := by nlinarith
    have hdx_gt : -(26 : ℝ) / 100 < ((octahedralDiameter - 1) / 2 -
        (-(1 + Real.sqrt 3) / 2 * octahedralDiameter + 1 / 2)) := by nlinarith
    have hdy_neg : (octahedralDiameter - 1) / 2 < 0 := by linarith
    have hdy_gt : -(301 : ℝ) / 1000 < (octahedralDiameter - 1) / 2 := by linarith
    nlinarith
  nlinarith [norm_nonneg (table2LiteralCoords 0 - table2LiteralCoords 5 -
    euclideanIntCastHom 2 ![0, 0]), octahedralDiameter_bounds.1]

/-- **Erratum 1 (sphere-packing counterexample)**: the literal Table 2 coordinates fail the
radius-`octahedralRadius` sphere-packing condition on `EuclideanTorus 2`, because Node 1 (`0`)
and Node 6 (`5`) lie strictly closer than `octahedralDiameter`. -/
theorem table2Literal_not_isSpherePacking :
    ¬ IsSpherePacking octahedralRadius (Set.range table2LiteralPoints) := by
  intro hpack
  have hlt := dist_table2Literal_zero_five_lt
  have hge : (1 / 4 : ℝ) ≤ dist (table2LiteralPoints 0) (table2LiteralPoints 5) := by
    refine le_torusDist_of_forall_int_sq fun m ↦ ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [table2LiteralCoords, PiLp.sub_apply, euclideanIntCastHom_apply,
      torusVec_apply_zero, torusVec_apply_one, Real.norm_eq_abs, sq_abs]
    have hm1 : m 1 ≤ -1 ∨ 0 ≤ m 1 := by omega
    have hm1_sq : (1 / 4 : ℝ) ^ 2 ≤ ((octahedralDiameter - 1) / 2 - 0 - (m 1 : ℝ)) ^ 2 := by
      have hl1 := octahedralDiameter_bounds.1
      have hl2 := octahedralDiameter_bounds.2
      rcases hm1 with h | h
      · have : (m 1 : ℝ) ≤ -1 := by exact_mod_cast h
        nlinarith
      · have : (0 : ℝ) ≤ m 1 := by exact_mod_cast h
        nlinarith
    nlinarith [sq_nonneg ((octahedralDiameter - 1) / 2 -
      (-(1 + Real.sqrt 3) / 2 * octahedralDiameter + 1 / 2) - (m 0 : ℝ))]
  have h05 : table2LiteralPoints 0 ≠ table2LiteralPoints 5 := fun hEq ↦ by
    rw [hEq, _root_.dist_self] at hge
    norm_num at hge
  have hle := hpack.dist_le ⟨0, rfl⟩ ⟨5, rfl⟩ h05
  rw [two_mul_octahedralRadius] at hle
  linarith

/-- **Erratum 1 (penny-embedding counterexample)**: the literal Table 2 coordinates do not form a
penny embedding of `octahedralGraph` on `EuclideanTorus 2` for any radius `r > 0`. -/
theorem table2Literal_not_isPennyEmbedding :
    ¬ ∃ r : ℝ, IsPennyEmbedding octahedralGraph r table2LiteralPoints := by
  rintro ⟨r, hf⟩
  have h1 := hf.dist_eq_of_adj (by decide : octahedralGraph.Adj 0 1)
  have h05 : 2 * r ≤ dist (table2LiteralPoints 0) (table2LiteralPoints 5) :=
    hf.two_mul_le_dist (by decide)
  have h01_sq :
      ‖table2LiteralCoords 0 - table2LiteralCoords 1 - euclideanIntCastHom 2 ![0, 0]‖ ^ 2 =
        octahedralDiameter ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [table2LiteralCoords, PiLp.sub_apply, euclideanIntCastHom_apply,
      torusVec_apply_zero, torusVec_apply_one, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, sub_zero]
    have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hquad := octahedralDiameter_sq_eq
    nlinarith
  have h01_lt : ‖table2LiteralCoords 0 - table2LiteralCoords 1 -
      euclideanIntCastHom 2 ![0, 0]‖ < 1 / 2 := by
    have hpos : 0 < octahedralDiameter := by linarith [octahedralDiameter_bounds.1]
    have hbd := octahedralDiameter_bounds.2
    nlinarith [norm_nonneg (table2LiteralCoords 0 - table2LiteralCoords 1 -
      euclideanIntCastHom 2 ![0, 0])]
  have h01_eq := torusDist_eq_of_norm_lt_half h01_lt
  change dist (table2LiteralPoints 0) (table2LiteralPoints 1) = _ at h01_eq
  have hd01 : dist (table2LiteralPoints 0) (table2LiteralPoints 1) = octahedralDiameter := by
    rw [h01_eq]
    have hpos : 0 < octahedralDiameter := by linarith [octahedralDiameter_bounds.1]
    nlinarith [norm_nonneg (table2LiteralCoords 0 - table2LiteralCoords 1 -
      euclideanIntCastHom 2 ![0, 0])]
  linarith [dist_table2Literal_zero_five_lt]

end Table2Erratum

/-! ### 4. Repaired Musin–Nikitenko toroidal penny and geodesic embeddings -/

section RepairedOctahedron

/-- Horizontal symmetry offset `√(octahedralDiameter - 1 / 4)` appearing in the repaired
Musin–Nikitenko coordinates for the 6-circle flat-torus packing. -/
noncomputable def octaOffset : ℝ := Real.sqrt (octahedralDiameter - 1 / 4)

/-- Definitional unfolding of `octaOffset`. -/
theorem octaOffset_def : octaOffset = Real.sqrt (octahedralDiameter - 1 / 4) := rfl

private lemma octaOffset_sq : octaOffset ^ 2 = octahedralDiameter - 1 / 4 :=
  Real.sq_sqrt (by linarith [octahedralDiameter_bounds.1])

private lemma octaOffset_pos : 0 < octaOffset :=
  Real.sqrt_pos.mpr (by linarith [octahedralDiameter_bounds.1])

private lemma octa_main_identity :
    let u : ℝ := 1 - Real.sqrt 3 / 2 * octahedralDiameter
    (u - octaOffset) ^ 2 + ((1 - octahedralDiameter) / 2) ^ 2 = octahedralDiameter ^ 2 := by
  intro u
  set l := octahedralDiameter
  set s := octaOffset
  let lhs : ℝ := 1 + (1 / 2 - Real.sqrt 3) * l
  have hl_lo := octahedralDiameter_bounds.1
  have hl_hi := octahedralDiameter_bounds.2
  have h3_lo := sqrt3_bounds.1
  have h3_hi := sqrt3_bounds.2
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hquad := octahedralDiameter_sq_eq
  have hssq : s ^ 2 = l - 1 / 4 := octaOffset_sq
  have hs_pos : 0 < s := octaOffset_pos
  have hu_pos : 0 < u := by dsimp [u]; nlinarith
  have hlhs_pos : 0 < lhs := by dsimp [lhs]; nlinarith
  have hsq_eq : (2 * u * s) ^ 2 = lhs ^ 2 := by
    have h1 : (2 * u * s) ^ 2 - lhs ^ 2 =
        (l - 1) * (3 * l ^ 2 - (1 + 3 * Real.sqrt 3) * l + 2) := by
      calc (2 * u * s) ^ 2 - lhs ^ 2
          = 4 * u ^ 2 * s ^ 2 - lhs ^ 2 := by ring
        _ = 4 * u ^ 2 * (l - 1 / 4) - lhs ^ 2 := by rw [hssq]
        _ = (l - 1) * (3 * l ^ 2 - (1 + 3 * Real.sqrt 3) * l + 2) +
              (l - 1 / 4) * l ^ 2 * (Real.sqrt 3 ^ 2 - 3) - l ^ 2 * (Real.sqrt 3 ^ 2 - 3) := by
            dsimp [u, lhs]; ring
        _ = (l - 1) * (3 * l ^ 2 - (1 + 3 * Real.sqrt 3) * l + 2) := by rw [h3sq]; ring
    rw [show 3 * l ^ 2 - (1 + 3 * Real.sqrt 3) * l + 2 = 0 from hquad, mul_zero,
      sub_eq_zero] at h1
    exact h1
  have hus_pos : 0 < 2 * u * s := by positivity
  have hprod_eq : 2 * u * s = lhs := by nlinarith
  have hzero : (u - s) ^ 2 + ((1 - l) / 2) ^ 2 - l ^ 2 = 0 := by
    calc (u - s) ^ 2 + ((1 - l) / 2) ^ 2 - l ^ 2
        = (u ^ 2 + s ^ 2 - lhs + ((1 - l) / 2) ^ 2 - l ^ 2) - (2 * u * s - lhs) := by ring
      _ = (l ^ 2 / 4) * (Real.sqrt 3 ^ 2 - 3) - (2 * u * s - lhs) := by
          rw [hssq]
          dsimp [u, lhs]
          ring
      _ = 0 := by rw [h3sq, hprod_eq]; ring
  exact sub_eq_zero.mp hzero

/-- Repaired Musin–Nikitenko flat-torus coordinates for the octahedral graph at diameter
`octahedralDiameter`. -/
noncomputable def octahedralRepairedCoords : Fin 6 → EuclideanSpace ℝ (Fin 2)
  | 0 => torusVec (-(1 - octaOffset) / 2) ((octahedralDiameter - 1) / 2)
  | 1 => torusVec (-(1 - octaOffset) / 2 + Real.sqrt 3 / 2 * octahedralDiameter) (-1 / 2)
  | 2 => torusVec ((1 - octaOffset) / 2) (-octahedralDiameter / 2)
  | 3 => torusVec ((1 - octaOffset) / 2) (octahedralDiameter / 2)
  | 4 => torusVec (-(1 - octaOffset) / 2) (-(octahedralDiameter - 1) / 2)
  | 5 => torusVec ((1 - octaOffset) / 2 - Real.sqrt 3 / 2 * octahedralDiameter) 0

/-- Repaired vertex placement of `octahedralGraph` on `Dynamics.EuclideanTorus 2`. -/
noncomputable def octahedralRepairedPoints : Fin 6 → EuclideanTorus 2 := fun i ↦
  euclideanTorusMk 2 (octahedralRepairedCoords i)

private def octaShift : Fin 6 → Fin 6 → Fin 2 → ℤ
  | 0, 2 => ![-1, 0]
  | 2, 0 => ![1, 0]
  | 0, 4 => ![0, -1]
  | 4, 0 => ![0, 1]
  | 1, 3 => ![0, -1]
  | 3, 1 => ![0, 1]
  | 1, 4 => ![0, -1]
  | 4, 1 => ![0, 1]
  | 3, 4 => ![1, 0]
  | 4, 3 => ![-1, 0]
  | _, _ => ![0, 0]

private lemma norm_sq_octaRepaired_adj {i j : Fin 6} (hij : octahedralGraph.Adj i j) :
    ‖octahedralRepairedCoords i - octahedralRepairedCoords j -
        euclideanIntCastHom 2 (octaShift i j)‖ ^ 2 = octahedralDiameter ^ 2 := by
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hssq : octaOffset ^ 2 = octahedralDiameter - 1 / 4 := octaOffset_sq
  have hmain := octa_main_identity
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | (simp only [octahedralRepairedCoords, octaShift, PiLp.sub_apply, euclideanIntCastHom_apply,
        torusVec_apply_zero, torusVec_apply_one, Real.norm_eq_abs, sq_abs,
        Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero]
       push_cast
       nlinarith)

private lemma dist_octaRepaired_adj {i j : Fin 6} (hij : octahedralGraph.Adj i j) :
    dist (octahedralRepairedPoints i) (octahedralRepairedPoints j) = octahedralDiameter := by
  have hsq := norm_sq_octaRepaired_adj hij
  have hl_pos : 0 < octahedralDiameter := by linarith [octahedralDiameter_bounds.1]
  have hl_half : octahedralDiameter < 1 / 2 := by linarith [octahedralDiameter_bounds.2]
  have hlt : ‖octahedralRepairedCoords i - octahedralRepairedCoords j -
      euclideanIntCastHom 2 (octaShift i j)‖ < 1 / 2 := by
    nlinarith [norm_nonneg (octahedralRepairedCoords i - octahedralRepairedCoords j -
      euclideanIntCastHom 2 (octaShift i j))]
  have heq := torusDist_eq_of_norm_lt_half hlt
  change dist (octahedralRepairedPoints i) (octahedralRepairedPoints j) = _ at heq
  rw [heq]
  nlinarith [norm_nonneg (octahedralRepairedCoords i - octahedralRepairedCoords j -
    euclideanIntCastHom 2 (octaShift i j))]

private lemma half_le_dist_octaRepaired_antipode {i j : Fin 6} (hne : i ≠ j)
    (hnadj : ¬ octahedralGraph.Adj i j) :
    1 / 2 ≤ dist (octahedralRepairedPoints i) (octahedralRepairedPoints j) := by
  refine le_torusDist_of_forall_int_sq fun m ↦ ?_
  have hcoord : |((octahedralRepairedCoords i - octahedralRepairedCoords j) 1)| = 1 / 2 := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hne
      | exact absurd (by decide : octahedralGraph.Adj _ _) hnadj
      | (simp only [octahedralRepairedCoords, PiLp.sub_apply, torusVec_apply_one]
         ring_nf
         first | done | norm_num)
  have hpm := (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp hcoord
  have hm1_sq : (1 / 2 : ℝ) ^ 2 ≤
      ((octahedralRepairedCoords i - octahedralRepairedCoords j) 1 - (m 1 : ℝ)) ^ 2 := by
    have h1 : m 1 ≤ 0 ∨ 1 ≤ m 1 := by omega
    have h2 : m 1 ≤ -1 ∨ 0 ≤ m 1 := by omega
    rcases hpm with hpos | hneg
    · rw [hpos]
      rcases h1 with h | h
      · have : (m 1 : ℝ) ≤ 0 := by exact_mod_cast h
        nlinarith
      · have : (1 : ℝ) ≤ m 1 := by exact_mod_cast h
        nlinarith
    · rw [hneg]
      rcases h2 with h | h
      · have : (m 1 : ℝ) ≤ -1 := by exact_mod_cast h
        nlinarith
      · have : (0 : ℝ) ≤ m 1 := by exact_mod_cast h
        nlinarith
  rw [PiLp.sub_apply] at hm1_sq
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, euclideanIntCastHom_apply, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg ((octahedralRepairedCoords i - octahedralRepairedCoords j) 0 - (m 0 : ℝ))]

/-- Distance formula on `octahedralRepairedPoints`: adjacent pairs lie at `octahedralDiameter`
while antipodal distinct pairs lie at distance `≥ 1 / 2 > octahedralDiameter`. -/
theorem dist_octahedralRepairedPoints {i j : Fin 6} (hij : i ≠ j) :
    (octahedralGraph.Adj i j →
      dist (octahedralRepairedPoints i) (octahedralRepairedPoints j) = octahedralDiameter) ∧
    (¬ octahedralGraph.Adj i j →
      1 / 2 ≤ dist (octahedralRepairedPoints i) (octahedralRepairedPoints j)) :=
  ⟨fun hadj ↦ dist_octaRepaired_adj hadj, fun hnadj ↦ half_le_dist_octaRepaired_antipode hij hnadj⟩

/-- The repaired Musin–Nikitenko coordinates form a radius-`octahedralRadius` penny embedding of
`octahedralGraph` on `Dynamics.EuclideanTorus 2`. -/
theorem isPennyEmbedding_octahedralRepaired :
    IsPennyEmbedding octahedralGraph octahedralRadius octahedralRepairedPoints := by
  have hl_pos : 0 < octahedralDiameter := by linarith [octahedralDiameter_bounds.1]
  have hl_half : octahedralDiameter < 1 / 2 := by linarith [octahedralDiameter_bounds.2]
  refine ⟨octahedralRadius_pos, ?_, ?_, ?_⟩
  · intro i j hEq
    by_contra hij
    by_cases hadj : octahedralGraph.Adj i j
    · have hd := dist_octaRepaired_adj hadj
      rw [hEq, _root_.dist_self] at hd
      linarith
    · have hd := half_le_dist_octaRepaired_antipode hij hadj
      rw [hEq, _root_.dist_self] at hd
      linarith
  · intro i j hij
    rw [two_mul_octahedralRadius]
    by_cases hadj : octahedralGraph.Adj i j
    · exact (dist_octaRepaired_adj hadj).ge
    · exact hl_half.le.trans (half_le_dist_octaRepaired_antipode hij hadj)
  · intro i j
    rw [two_mul_octahedralRadius]
    constructor
    · intro hadj
      exact ⟨hadj.ne, dist_octaRepaired_adj hadj⟩
    · rintro ⟨hij, hd⟩
      by_contra hnadj
      have hge := half_le_dist_octaRepaired_antipode hij hnadj
      linarith

/-- **The octahedral graph is a toroidal penny graph** (Section 5.2). -/
theorem isToroidalPennyGraph_octahedralGraph :
    IsToroidalPennyGraph octahedralGraph :=
  ⟨octahedralRadius, octahedralRepairedPoints, isPennyEmbedding_octahedralRepaired⟩

/-- **The octahedral graph admits a crossing-free geodesic drawing on the flat torus**
(Section 5.2). -/
theorem isToroidalGeodesicEmbeddable_octahedralGraph :
    IsToroidalGeodesicEmbeddable octahedralGraph :=
  isToroidalGeodesicEmbeddable_of_pennyEmbedding_lt_quarter
    isPennyEmbedding_octahedralRepaired octahedralRadius_lt_quarter

end RepairedOctahedron

/-! ### 5. Planarity vs. non-planar-penny contrast (Section 5.2) -/

section PlanarVsPenny

/-- Planar integer coordinates for a straight-line planar embedding of `octahedralGraph`: outer
triangle `(0, 10)`, `(-10, -6)`, `(10, -6)` and nested antipodal inner triangle `(0, -2)`,
`(-2, 1)`, `(2, 1)`. -/
def octaPlanarCoords : Fin 6 → ℤ × ℤ
  | 0 => (0, 10)
  | 1 => (-10, -6)
  | 2 => (10, -6)
  | 3 => (0, -2)
  | 4 => (-2, 1)
  | 5 => (2, 1)

/-- Complex-plane placement of `octahedralGraph` vertices for a straight-line planar drawing. -/
noncomputable def octaPlanarVertex (i : Fin 6) : ℂ :=
  ((octaPlanarCoords i).1 : ℝ) + ((octaPlanarCoords i).2 : ℝ) * Complex.I

private lemma octaPlanarVertex_re (i : Fin 6) :
    (octaPlanarVertex i).re = ((octaPlanarCoords i).1 : ℝ) := by
  simp [octaPlanarVertex]

private lemma octaPlanarVertex_im (i : Fin 6) :
    (octaPlanarVertex i).im = ((octaPlanarCoords i).2 : ℝ) := by
  simp [octaPlanarVertex]

private lemma injective_octaPlanarVertex : Injective octaPlanarVertex := by
  intro i j hEq
  have hre_r : ((octaPlanarCoords i).1 : ℝ) = ((octaPlanarCoords j).1 : ℝ) := by
    rw [← octaPlanarVertex_re, ← octaPlanarVertex_re, hEq]
  have him_r : ((octaPlanarCoords i).2 : ℝ) = ((octaPlanarCoords j).2 : ℝ) := by
    rw [← octaPlanarVertex_im, ← octaPlanarVertex_im, hEq]
  have hre : (octaPlanarCoords i).1 = (octaPlanarCoords j).1 := Int.cast_injective hre_r
  have him : (octaPlanarCoords i).2 = (octaPlanarCoords j).2 := Int.cast_injective him_r
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact absurd (Prod.ext hre him) (by decide)

private def notOnIntOpenSeg (w a b : ℤ × ℤ) : Bool :=
  let dx := b.1 - a.1
  let dy := b.2 - a.2
  let wx := w.1 - a.1
  let wy := w.2 - a.2
  !(dx * wy == dy * wx && 0 < dx * wx + dy * wy && dx * wx + dy * wy < dx * dx + dy * dy)

private def disjointIntOpenSegs (a b c d : ℤ × ℤ) : Bool :=
  let ux := b.1 - a.1
  let uy := b.2 - a.2
  let vx := d.1 - c.1
  let vy := d.2 - c.2
  let rx := c.1 - a.1
  let ry := c.2 - a.2
  let det := ux * vy - uy * vx
  let ds := rx * vy - ry * vx
  let dt := uy * rx - ux * ry
  if det == 0 then
    (dt != 0) || (ds != 0) ||
      (decide (ux * (c.1 - a.1) + uy * (c.2 - a.2) ≤ 0) &&
        decide (ux * (d.1 - a.1) + uy * (d.2 - a.2) ≤ 0)) ||
      (decide (ux * ux + uy * uy ≤ ux * (c.1 - a.1) + uy * (c.2 - a.2)) &&
        decide (ux * ux + uy * uy ≤ ux * (d.1 - a.1) + uy * (d.2 - a.2)))
  else if 0 < det then
    !(0 < ds && ds < det && 0 < dt && dt < det)
  else
    !(det < ds && ds < 0 && det < dt && dt < 0)

private lemma notOnIntOpenSeg_sound {w a b : ℤ × ℤ} (hab : a ≠ b)
    (hok : notOnIntOpenSeg w a b = true) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hre : (1 - t) * (a.1 : ℝ) + t * (b.1 : ℝ) = (w.1 : ℝ))
    (him : (1 - t) * (a.2 : ℝ) + t * (b.2 : ℝ) = (w.2 : ℝ)) : False := by
  let dx : ℤ := b.1 - a.1
  let dy : ℤ := b.2 - a.2
  let wx : ℤ := w.1 - a.1
  let wy : ℤ := w.2 - a.2
  have hwx : (wx : ℝ) = t * (dx : ℝ) := by
    dsimp [wx, dx]; push_cast; linarith
  have hwy : (wy : ℝ) = t * (dy : ℝ) := by
    dsimp [wy, dy]; push_cast; linarith
  have hcross_r : ((dx * wy : ℤ) : ℝ) = ((dy * wx : ℤ) : ℝ) := by
    push_cast; rw [hwx, hwy]; ring
  have hcross : dx * wy = dy * wx := Int.cast_injective hcross_r
  have hdnz : dx ≠ 0 ∨ dy ≠ 0 := by
    by_contra! h
    apply hab
    exact Prod.ext (by dsimp [dx] at h; omega) (by dsimp [dy] at h; omega)
  have hnorm_pos : (0 : ℝ) < ((dx * dx + dy * dy : ℤ) : ℝ) := by
    have : 0 < dx * dx + dy * dy := by
      rcases hdnz with hx | hy
      · rcases (by omega : dx ≤ -1 ∨ 1 ≤ dx) with h | h <;> nlinarith [mul_self_nonneg dy]
      · rcases (by omega : dy ≤ -1 ∨ 1 ≤ dy) with h | h <;> nlinarith [mul_self_nonneg dx]
    exact_mod_cast this
  have hdot_eq : ((dx * wx + dy * wy : ℤ) : ℝ) = t * ((dx * dx + dy * dy : ℤ) : ℝ) := by
    push_cast; rw [hwx, hwy]; ring
  have hdot_pos : 0 < dx * wx + dy * wy := by
    have : (0 : ℝ) < ((dx * wx + dy * wy : ℤ) : ℝ) := by rw [hdot_eq]; positivity
    exact_mod_cast this
  have hdot_lt : dx * wx + dy * wy < dx * dx + dy * dy := by
    have : ((dx * wx + dy * wy : ℤ) : ℝ) < ((dx * dx + dy * dy : ℤ) : ℝ) := by
      rw [hdot_eq]; nlinarith
    exact_mod_cast this
  have h1 : (dx * wy == dy * wx) = true := beq_iff_eq.mpr hcross
  have h2 : decide (0 < dx * wx + dy * wy) = true := decide_eq_true hdot_pos
  have h3 : decide (dx * wx + dy * wy < dx * dx + dy * dy) = true := decide_eq_true hdot_lt
  dsimp only [notOnIntOpenSeg] at hok
  change !(dx * wy == dy * wx && decide (0 < dx * wx + dy * wy) &&
    decide (dx * wx + dy * wy < dx * dx + dy * dy)) = true at hok
  rw [h1, h2, h3] at hok
  exact Bool.noConfusion hok

private lemma disjointIntOpenSegs_sound {a b c d : ℤ × ℤ} (hab : a ≠ b)
    (hok : disjointIntOpenSegs a b c d = true) {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ht0 : 0 < t) (ht1 : t < 1)
    (hre : (1 - t) * (c.1 : ℝ) + t * (d.1 : ℝ) = (1 - s) * (a.1 : ℝ) + s * (b.1 : ℝ))
    (him : (1 - t) * (c.2 : ℝ) + t * (d.2 : ℝ) = (1 - s) * (a.2 : ℝ) + s * (b.2 : ℝ)) : False := by
  let ux : ℤ := b.1 - a.1
  let uy : ℤ := b.2 - a.2
  let vx : ℤ := d.1 - c.1
  let vy : ℤ := d.2 - c.2
  let rx : ℤ := c.1 - a.1
  let ry : ℤ := c.2 - a.2
  let det : ℤ := ux * vy - uy * vx
  let ds : ℤ := rx * vy - ry * vx
  let dt : ℤ := uy * rx - ux * ry
  have h1 : s * (ux : ℝ) - t * (vx : ℝ) = (rx : ℝ) := by
    dsimp [ux, vx, rx]; push_cast; linarith
  have h2 : s * (uy : ℝ) - t * (vy : ℝ) = (ry : ℝ) := by
    dsimp [uy, vy, ry]; push_cast; linarith
  have hds_r : s * (det : ℝ) = (ds : ℝ) := by
    dsimp [det, ds]; push_cast
    linear_combination (vy : ℝ) * h1 - (vx : ℝ) * h2
  have hdt_r : t * (det : ℝ) = (dt : ℝ) := by
    dsimp [det, dt]; push_cast
    linear_combination (uy : ℝ) * h1 - (ux : ℝ) * h2
  change (if det == 0 then
    (dt != 0) || (ds != 0) ||
      (decide (ux * (c.1 - a.1) + uy * (c.2 - a.2) ≤ 0) &&
        decide (ux * (d.1 - a.1) + uy * (d.2 - a.2) ≤ 0)) ||
      (decide (ux * ux + uy * uy ≤ ux * (c.1 - a.1) + uy * (c.2 - a.2)) &&
        decide (ux * ux + uy * uy ≤ ux * (d.1 - a.1) + uy * (d.2 - a.2)))
  else if 0 < det then
    !(0 < ds && ds < det && 0 < dt && dt < det)
  else
    !(det < ds && ds < 0 && det < dt && dt < 0)) = true at hok
  rcases lt_trichotomy det 0 with hdn | hd0 | hdp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt beq_iff_eq.mp hdn.ne)),
      ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr hdn.le))] at hok
    have hdet_r : (det : ℝ) < 0 := by exact_mod_cast hdn
    have hds1 : det < ds := by exact_mod_cast (by rw [← hds_r]; nlinarith : (det : ℝ) < ds)
    have hds2 : ds < 0 := by exact_mod_cast (by rw [← hds_r]; nlinarith : (ds : ℝ) < 0)
    have hdt1 : det < dt := by exact_mod_cast (by rw [← hdt_r]; nlinarith : (det : ℝ) < dt)
    have hdt2 : dt < 0 := by exact_mod_cast (by rw [← hdt_r]; nlinarith : (dt : ℝ) < 0)
    rw [decide_eq_true hds1, decide_eq_true hds2,
      decide_eq_true hdt1, decide_eq_true hdt2] at hok
    exact Bool.noConfusion hok
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (beq_iff_eq.mpr hd0))] at hok
    have hds0 : ds = 0 := by
      exact_mod_cast (by rw [← hds_r, hd0, Int.cast_zero, mul_zero] : (ds : ℝ) = 0)
    have hdt0 : dt = 0 := by
      exact_mod_cast (by rw [← hdt_r, hd0, Int.cast_zero, mul_zero] : (dt : ℝ) = 0)
    have hdt_ne : (dt != 0) = false := by simp [hdt0]
    have hds_ne : (ds != 0) = false := by simp [hds0]
    rw [hdt_ne, hds_ne, Bool.false_or, Bool.false_or] at hok
    have hdnz : ux ≠ 0 ∨ uy ≠ 0 := by
      by_contra! h
      apply hab
      exact Prod.ext (by dsimp [ux] at h; omega) (by dsimp [uy] at h; omega)
    have hu_pos : (0 : ℝ) < ((ux * ux + uy * uy : ℤ) : ℝ) := by
      have : 0 < ux * ux + uy * uy := by
        rcases hdnz with hx | hy
        · rcases (by omega : ux ≤ -1 ∨ 1 ≤ ux) with h | h <;> nlinarith [mul_self_nonneg uy]
        · rcases (by omega : uy ≤ -1 ∨ 1 ≤ uy) with h | h <;> nlinarith [mul_self_nonneg ux]
      exact_mod_cast this
    have hdot : s * ((ux : ℝ) * (ux : ℝ) + (uy : ℝ) * (uy : ℝ)) =
        (1 - t) * ((ux : ℝ) * ((c.1 : ℝ) - (a.1 : ℝ)) + (uy : ℝ) * ((c.2 : ℝ) - (a.2 : ℝ))) +
          t * ((ux : ℝ) * ((d.1 : ℝ) - (a.1 : ℝ)) + (uy : ℝ) * ((d.2 : ℝ) - (a.2 : ℝ))) := by
      have hre' : (1 - t) * ((c.1 : ℝ) - (a.1 : ℝ)) + t * ((d.1 : ℝ) - (a.1 : ℝ)) =
          s * (ux : ℝ) := by
        dsimp [ux]; push_cast; linarith
      have him' : (1 - t) * ((c.2 : ℝ) - (a.2 : ℝ)) + t * ((d.2 : ℝ) - (a.2 : ℝ)) =
          s * (uy : ℝ) := by
        dsimp [uy]; push_cast; linarith
      linear_combination (ux : ℝ) * hre'.symm + (uy : ℝ) * him'.symm
    rcases Bool.or_eq_true_iff.mp hok with hA | hB
    · obtain ⟨hc0_b, hd0_b⟩ := Bool.and_eq_true_iff.mp hA
      have hc_r : (ux : ℝ) * ((c.1 : ℝ) - (a.1 : ℝ)) +
          (uy : ℝ) * ((c.2 : ℝ) - (a.2 : ℝ)) ≤ 0 := by
        exact_mod_cast of_decide_eq_true hc0_b
      have hd_r : (ux : ℝ) * ((d.1 : ℝ) - (a.1 : ℝ)) +
          (uy : ℝ) * ((d.2 : ℝ) - (a.2 : ℝ)) ≤ 0 := by
        exact_mod_cast of_decide_eq_true hd0_b
      have h_neg1 : (1 - t) * ((ux : ℝ) * ((c.1 : ℝ) - (a.1 : ℝ)) +
          (uy : ℝ) * ((c.2 : ℝ) - (a.2 : ℝ))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hc_r
      have h_neg2 : t * ((ux : ℝ) * ((d.1 : ℝ) - (a.1 : ℝ)) +
          (uy : ℝ) * ((d.2 : ℝ) - (a.2 : ℝ))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ht0.le hd_r
      have hu_pos' : 0 < (ux : ℝ) * (ux : ℝ) + (uy : ℝ) * (uy : ℝ) := by exact_mod_cast hu_pos
      linarith [mul_pos hs0 hu_pos']
    · obtain ⟨hc1_b, hd1_b⟩ := Bool.and_eq_true_iff.mp hB
      have hc_r : (ux : ℝ) * (ux : ℝ) + (uy : ℝ) * (uy : ℝ) ≤
          (ux : ℝ) * ((c.1 : ℝ) - (a.1 : ℝ)) + (uy : ℝ) * ((c.2 : ℝ) - (a.2 : ℝ)) := by
        exact_mod_cast of_decide_eq_true hc1_b
      have hd_r : (ux : ℝ) * (ux : ℝ) + (uy : ℝ) * (uy : ℝ) ≤
          (ux : ℝ) * ((d.1 : ℝ) - (a.1 : ℝ)) + (uy : ℝ) * ((d.2 : ℝ) - (a.2 : ℝ)) := by
        exact_mod_cast of_decide_eq_true hd1_b
      have h_ge1 := mul_le_mul_of_nonneg_left hc_r (by linarith : 0 ≤ 1 - t)
      have h_ge2 := mul_le_mul_of_nonneg_left hd_r ht0.le
      have hu_pos' : 0 < (ux : ℝ) * (ux : ℝ) + (uy : ℝ) * (uy : ℝ) := by exact_mod_cast hu_pos
      have hs_lt : s * ((ux : ℝ) * (ux : ℝ) + (uy : ℝ) * (uy : ℝ)) <
          1 * ((ux : ℝ) * (ux : ℝ) + (uy : ℝ) * (uy : ℝ)) := mul_lt_mul_of_pos_right hs1 hu_pos'
      linarith
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt beq_iff_eq.mp hdp.ne')),
      ite_eq_left_of_eq_true _ _ (eq_true hdp)] at hok
    have hdet_r : (0 : ℝ) < (det : ℝ) := by exact_mod_cast hdp
    have hds1 : 0 < ds := by exact_mod_cast (by rw [← hds_r]; nlinarith : (0 : ℝ) < ds)
    have hds2 : ds < det := by exact_mod_cast (by rw [← hds_r]; nlinarith : (ds : ℝ) < det)
    have hdt1 : 0 < dt := by exact_mod_cast (by rw [← hdt_r]; nlinarith : (0 : ℝ) < dt)
    have hdt2 : dt < det := by exact_mod_cast (by rw [← hdt_r]; nlinarith : (dt : ℝ) < det)
    rw [decide_eq_true hds1, decide_eq_true hds2,
      decide_eq_true hdt1, decide_eq_true hdt2] at hok
    exact Bool.noConfusion hok

private def octaEdgeList : List (Fin 6 × Fin 6) :=
  ((List.finRange 6).product (List.finRange 6)).filter
    fun p ↦ p.1 != p.2 && p.2 != octaAntipode p.1

private lemma mem_octaEdgeList {u v : Fin 6} (h : octahedralGraph.Adj u v) :
    (u, v) ∈ octaEdgeList := by
  fin_cases u <;> fin_cases v <;>
    first
    | exact absurd h (by decide)
    | decide

private lemma octa_edges_avoid_vertices_ok :
    octaEdgeList.all (fun e ↦ (List.finRange 6).all fun w ↦
      notOnIntOpenSeg (octaPlanarCoords w) (octaPlanarCoords e.1) (octaPlanarCoords e.2)) =
      true := by
  decide

private lemma octa_edges_disjoint_ok :
    octaEdgeList.all (fun e₁ ↦ octaEdgeList.all fun e₂ ↦
      (e₁.1 == e₂.1 && e₁.2 == e₂.2) || (e₁.1 == e₂.2 && e₁.2 == e₂.1) ||
        disjointIntOpenSegs (octaPlanarCoords e₁.1) (octaPlanarCoords e₁.2)
          (octaPlanarCoords e₂.1) (octaPlanarCoords e₂.2)) = true := by
  decide

/-- Explicit straight-line planar drawing of `octahedralGraph` in `ℂ`. -/
theorem isPlanarDrawing_octahedralGraph :
    octahedralGraph.IsPlanarDrawing octaPlanarVertex
      (fun u v _ ↦ _root_.Path.segment (octaPlanarVertex u) (octaPlanarVertex v)) := by
  refine isPlanarDrawing_iff.mpr ⟨injective_octaPlanarVertex,
    fun u v h ↦
      _root_.Path.segment_injective_of_ne (injective_octaPlanarVertex.ne h.ne),
    ?_, ?_, ?_⟩
  · intro u v _
    rw [← _root_.Path.segment_symm, _root_.Path.symm_range]
  · intro u v h w ⟨t, ht, htw⟩
    have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
    have ht1 : (t : ℝ) < 1 := ht.2
    rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module] at htw
    have hre : (1 - (t : ℝ)) * ((octaPlanarCoords u).1 : ℝ) +
        (t : ℝ) * ((octaPlanarCoords v).1 : ℝ) = ((octaPlanarCoords w).1 : ℝ) := by
      have hr := congrArg Complex.re htw
      simpa [octaPlanarVertex_re] using hr
    have him : (1 - (t : ℝ)) * ((octaPlanarCoords u).2 : ℝ) +
        (t : ℝ) * ((octaPlanarCoords v).2 : ℝ) = ((octaPlanarCoords w).2 : ℝ) := by
      have hi := congrArg Complex.im htw
      simpa [octaPlanarVertex_im] using hi
    have hok1 := List.all_eq_true.mp octa_edges_avoid_vertices_ok (u, v) (mem_octaEdgeList h)
    have hok := List.all_eq_true.mp hok1 w (List.mem_finRange w)
    have hab : octaPlanarCoords u ≠ octaPlanarCoords v := fun hEq ↦ h.ne (by
      apply injective_octaPlanarVertex
      simp only [octaPlanarVertex, hEq])
    exact notOnIntOpenSeg_sound hab hok ht0 ht1 hre him
  · intro u v u' v' h h' hne
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
    have hs0 : (0 : ℝ) < (s : ℝ) := hs.1
    have hs1 : (s : ℝ) < 1 := hs.2
    have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
    have ht1 : (t : ℝ) < 1 := ht.2
    rw [_root_.Path.segment_apply, _root_.Path.segment_apply, AffineMap.lineMap_apply_module,
      AffineMap.lineMap_apply_module] at hst
    have hre : (1 - (t : ℝ)) * ((octaPlanarCoords u').1 : ℝ) +
        (t : ℝ) * ((octaPlanarCoords v').1 : ℝ) =
        (1 - (s : ℝ)) * ((octaPlanarCoords u).1 : ℝ) +
          (s : ℝ) * ((octaPlanarCoords v).1 : ℝ) := by
      have hr := congrArg Complex.re hst
      simpa [octaPlanarVertex_re] using hr
    have him : (1 - (t : ℝ)) * ((octaPlanarCoords u').2 : ℝ) +
        (t : ℝ) * ((octaPlanarCoords v').2 : ℝ) =
        (1 - (s : ℝ)) * ((octaPlanarCoords u).2 : ℝ) +
          (s : ℝ) * ((octaPlanarCoords v).2 : ℝ) := by
      have hi := congrArg Complex.im hst
      simpa [octaPlanarVertex_im] using hi
    have hok1 := List.all_eq_true.mp octa_edges_disjoint_ok (u, v) (mem_octaEdgeList h)
    have hok2 := List.all_eq_true.mp hok1 (u', v') (mem_octaEdgeList h')
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hok2
    have hab : octaPlanarCoords u ≠ octaPlanarCoords v := fun hEq ↦ h.ne (by
      apply injective_octaPlanarVertex
      simp only [octaPlanarVertex, hEq])
    rcases hok2 with (⟨h1, h2⟩ | ⟨h1, h2⟩) | hdisj
    · exact hne (by rw [h1, h2])
    · exact hne (by rw [h1, h2, Sym2.eq_swap])
    · exact disjointIntOpenSegs_sound hab hdisj hs0 hs1 ht0 ht1 hre him

/-- **The octahedral graph is straight-line planar** (Section 5.2). -/
theorem isStraightLinePlanar_octahedralGraph : octahedralGraph.IsStraightLinePlanar :=
  ⟨octaPlanarVertex, isPlanarDrawing_octahedralGraph⟩

/-- **The octahedral graph is topologically planar** (Section 5.2). -/
theorem isTopologicallyPlanar_octahedralGraph : octahedralGraph.IsTopologicallyPlanar :=
  isPlanarDrawing_octahedralGraph.isTopologicallyPlanar

/-- Although `octahedralGraph` is planar, it is **not** a planar penny graph because `12` edges
exceeds Harborth's bound `⌊18 - √69⌋ = 9` (`69 ≤ (18 - 12)²` fails). -/
theorem not_isPlanarPennyGraph_octahedralGraph : ¬ IsPlanarPennyGraph octahedralGraph := by
  intro h
  have hsq := (h.harborth_sq_bound).2
  rw [Nat.card_fin, octahedralGraph_edgeSet_ncard] at hsq
  norm_num at hsq

end PlanarVsPenny

end Papers.arxiv_2410_10673
