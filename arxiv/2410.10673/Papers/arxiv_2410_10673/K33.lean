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
public import PaperLib.Geometry.SpherePacking.PennyGraph
public import Papers.arxiv_2410_10673.K5
public import Papers.arxiv_2410_10673.Octahedron

/-!
# $K_{3,3}$ as a Toroidal Penny Graph, Radius Erratum, and Disproof of Conjecture 1

Formalizes Section 5.3 (Table 3, diameter comparison with the octahedral packing, radius-vs-diameter
discrepancy, and disproof of Conjecture 1) of Cédric Lorand,
*"$K_5$ and $K_{3,3}$ are Toroidal Penny Graphs"* (`arXiv:2410.10673`).

## Main declarations

- **Section 5.3 ($K_{3,3}$ as a toroidal penny graph, Table 3)**:
  `Papers.arxiv_2410_10673.k33Diameter`, `Papers.arxiv_2410_10673.k33Radius`,
  `Papers.arxiv_2410_10673.k33NonEdgeDist`,
  `Papers.arxiv_2410_10673.k33Table3Coords`, `Papers.arxiv_2410_10673.k33Table3Points`,
  `Papers.arxiv_2410_10673.dist_k33Table3Points_adj`,
  `Papers.arxiv_2410_10673.dist_k33Table3Points_nonadj`,
  `Papers.arxiv_2410_10673.isPennyEmbedding_k33Table3`,
  `Papers.arxiv_2410_10673.isToroidalPennyGraph_k33`,
  `Papers.arxiv_2410_10673.isToroidalGeodesicEmbeddable_k33`,
  `Papers.arxiv_2410_10673.k33_three_regular`,
  `Papers.arxiv_2410_10673.k33_edgeSet_ncard`,
  `Papers.arxiv_2410_10673.not_isTopologicallyPlanar_k33`,
  `Papers.arxiv_2410_10673.not_isPlanarPennyGraph_k33`.
- **Packing-diameter comparison & radius-vs-diameter erratum**:
  `Papers.arxiv_2410_10673.k33_diameter_lt_octahedralDiameter`,
  `Papers.arxiv_2410_10673.k33_radius_lt_octahedralRadius`,
  `Papers.arxiv_2410_10673.not_isSpherePacking_k33_diameter_as_radius`,
  `Papers.arxiv_2410_10673.table3_not_isSpherePacking_at_diameter`.
- **Disproof of Conjecture 1**:
  `Papers.arxiv_2410_10673.k33Alt28Radius`, `Papers.arxiv_2410_10673.k33Alt28Diameter`,
  `Papers.arxiv_2410_10673.k33Alt28Coords`, `Papers.arxiv_2410_10673.k33Alt28Points`,
  `Papers.arxiv_2410_10673.isPennyEmbedding_k33Alt28`,
  `Papers.arxiv_2410_10673.Conjecture1StrictIsometry`,
  `Papers.arxiv_2410_10673.Conjecture1Similarity`,
  `Papers.arxiv_2410_10673.Conjecture1PointSetSimilarity`,
  `Papers.arxiv_2410_10673.not_conjecture1_pointSet_similarity`,
  `Papers.arxiv_2410_10673.not_conjecture1_similarity`,
  `Papers.arxiv_2410_10673.not_conjecture1_strict_isometry`.

## Source correspondence

Corresponds to `k33penny.tex` (`arXiv:2410.10673`, Section 5.3 /
Table 3 and Conjecture 1). `k33Alt28Points` exhibits a non-isometric (in fact non-similar)
rational toroidal penny embedding of `K₃,₃`, resolving Conjecture 1 in the negative.

## Formalization Notes

Section 5.3 (`k33penny.tex`, lines 252 and 275) refers to `l = 5√2 / 18` as the "packing radius"
rather than the packing diameter (`r = l / 2 = 5√2 / 36`);
`not_isSpherePacking_k33_diameter_as_radius` proves that no `6`-point sphere packing on
`EuclideanTorus 2` can have radius `5√2 / 18`.
-/

@[expose] public section

namespace Papers.arxiv_2410_10673

open Dynamics EuclideanGeometry Function Metric Set SimpleGraph
open scoped Real

/-! ### 1. Table 3 toroidal penny embedding of `K₃,₃` (Section 5.3) -/

section K33Table3

/-- Packing diameter `l = 5√2 / 18` of the Table 3 toroidal embedding of `K₃,₃`. -/
noncomputable def k33Diameter : ℝ := 5 * Real.sqrt 2 / 18

/-- Definitional unfolding of `k33Diameter`. -/
theorem k33Diameter_def : k33Diameter = 5 * Real.sqrt 2 / 18 := rfl

/-- Packing radius `5√2 / 36` of the Table 3 toroidal embedding of `K₃,₃`. -/
noncomputable def k33Radius : ℝ := 5 * Real.sqrt 2 / 36

/-- Definitional unfolding of `k33Radius`. -/
theorem k33Radius_def : k33Radius = 5 * Real.sqrt 2 / 36 := rfl

/-- Exact relation `2 * k33Radius = k33Diameter`. -/
theorem two_mul_k33Radius : 2 * k33Radius = k33Diameter := by
  rw [k33Radius_def, k33Diameter_def]
  ring

/-- Positivity of `k33Radius`. -/
theorem k33Radius_pos : 0 < k33Radius := by
  rw [k33Radius_def]
  positivity

/-- Upper bound `k33Diameter < 1 / 2`. -/
theorem k33Diameter_lt_half : k33Diameter < 1 / 2 := by
  rw [k33Diameter_def]
  have h2 : Real.sqrt 2 < 9 / 5 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- Upper bound `k33Radius < 1 / 4`. -/
theorem k33Radius_lt_quarter : k33Radius < 1 / 4 := by
  linarith [two_mul_k33Radius, k33Diameter_lt_half]

/-- Non-adjacent torus distance `√2 / 3` attained on all `6` non-edges of Table 3. -/
noncomputable def k33NonEdgeDist : ℝ := Real.sqrt 2 / 3

/-- Definitional unfolding of `k33NonEdgeDist`. -/
theorem k33NonEdgeDist_def : k33NonEdgeDist = Real.sqrt 2 / 3 := rfl

/-- Upper bound `k33NonEdgeDist < 1 / 2`. -/
theorem k33NonEdgeDist_lt_half : k33NonEdgeDist < 1 / 2 := by
  rw [k33NonEdgeDist_def]
  have h2 : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- Strict inequality `k33Diameter < k33NonEdgeDist`. -/
theorem k33Diameter_lt_nonEdgeDist : k33Diameter < k33NonEdgeDist := by
  rw [k33Diameter_def, k33NonEdgeDist_def]
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Explicit Euclidean lift coordinates from Table 3 (`arXiv:2410.10673`, Section 5.3) for `K₃,₃`,
indexing odd-numbered Table 3 vertices `{1, 3, 5}` as `Sum.inl 0, 1, 2` and even-numbered
vertices `{2, 4, 6}` as `Sum.inr 0, 1, 2`. -/
noncomputable def k33Table3Coords : Fin 3 ⊕ Fin 3 → EuclideanSpace ℝ (Fin 2)
  | Sum.inl 0 => torusVec (13 / 36) (-13 / 36)
  | Sum.inl 1 => torusVec (1 / 36) (11 / 36)
  | Sum.inl 2 => torusVec (-11 / 36) (-1 / 36)
  | Sum.inr 0 => torusVec (11 / 36) (1 / 36)
  | Sum.inr 1 => torusVec (-13 / 36) (13 / 36)
  | Sum.inr 2 => torusVec (-1 / 36) (-11 / 36)

/-- Table 3 vertex placement of `K₃,₃` on `Dynamics.EuclideanTorus 2`. -/
noncomputable def k33Table3Points : Fin 3 ⊕ Fin 3 → EuclideanTorus 2 := fun v ↦
  euclideanTorusMk 2 (k33Table3Coords v)

private def k33Table3Shift : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 → Fin 2 → ℤ
  | Sum.inl 0, Sum.inl 1 => ![0, -1]
  | Sum.inl 1, Sum.inl 0 => ![0, 1]
  | Sum.inl 0, Sum.inl 2 => ![1, 0]
  | Sum.inl 2, Sum.inl 0 => ![-1, 0]
  | Sum.inl 0, Sum.inr 1 => ![1, -1]
  | Sum.inr 1, Sum.inl 0 => ![-1, 1]
  | Sum.inl 1, Sum.inr 2 => ![0, 1]
  | Sum.inr 2, Sum.inl 1 => ![0, -1]
  | Sum.inl 2, Sum.inr 0 => ![-1, 0]
  | Sum.inr 0, Sum.inl 2 => ![1, 0]
  | Sum.inr 0, Sum.inr 1 => ![1, 0]
  | Sum.inr 1, Sum.inr 0 => ![-1, 0]
  | Sum.inr 1, Sum.inr 2 => ![0, 1]
  | Sum.inr 2, Sum.inr 1 => ![0, -1]
  | _, _ => ![0, 0]

private lemma norm_sq_k33Table3_sub_adj {u v : Fin 3 ⊕ Fin 3}
    (h : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v) :
    ‖k33Table3Coords u - k33Table3Coords v -
        euclideanIntCastHom 2 (k33Table3Shift u v)‖ ^ 2 = 25 / 162 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  rcases u with i | i <;> rcases v with j | j
  · simp [completeBipartiteGraph_adj] at h
  · fin_cases i <;> fin_cases j <;>
    · simp only [k33Table3Coords, k33Table3Shift, PiLp.sub_apply, euclideanIntCastHom_apply,
        torusVec_apply_zero, torusVec_apply_one, Real.norm_eq_abs, sq_abs]
      norm_num
  · fin_cases i <;> fin_cases j <;>
    · simp only [k33Table3Coords, k33Table3Shift, PiLp.sub_apply, euclideanIntCastHom_apply,
        torusVec_apply_zero, torusVec_apply_one, Real.norm_eq_abs, sq_abs]
      norm_num
  · simp [completeBipartiteGraph_adj] at h

private lemma norm_sq_k33Table3_sub_nonadj {u v : Fin 3 ⊕ Fin 3} (hne : u ≠ v)
    (hn : ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v) :
    ‖k33Table3Coords u - k33Table3Coords v -
        euclideanIntCastHom 2 (k33Table3Shift u v)‖ ^ 2 = 2 / 9 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  rcases u with i | i <;> rcases v with j | j
  · fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hne
      | (simp only [k33Table3Coords, k33Table3Shift, PiLp.sub_apply, euclideanIntCastHom_apply,
          torusVec_apply_zero, torusVec_apply_one, Real.norm_eq_abs, sq_abs]
         norm_num)
  · exfalso; exact hn (by simp [completeBipartiteGraph_adj])
  · exfalso; exact hn (by simp [completeBipartiteGraph_adj])
  · fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hne
      | (simp only [k33Table3Coords, k33Table3Shift, PiLp.sub_apply, euclideanIntCastHom_apply,
          torusVec_apply_zero, torusVec_apply_one, Real.norm_eq_abs, sq_abs]
         norm_num)

/-- Every adjacent pair in Table 3 lies at torus distance `k33Diameter = 5√2 / 18`. -/
theorem dist_k33Table3Points_adj {u v : Fin 3 ⊕ Fin 3}
    (h : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v) :
    dist (k33Table3Points u) (k33Table3Points v) = k33Diameter := by
  have hsq := norm_sq_k33Table3_sub_adj h
  have hlt : ‖k33Table3Coords u - k33Table3Coords v -
      euclideanIntCastHom 2 (k33Table3Shift u v)‖ < 1 / 2 := by
    nlinarith [norm_nonneg (k33Table3Coords u - k33Table3Coords v -
      euclideanIntCastHom 2 (k33Table3Shift u v))]
  have heq := torusDist_eq_of_norm_lt_half hlt
  change dist (k33Table3Points u) (k33Table3Points v) = _ at heq
  rw [heq, k33Diameter_def]
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ 5 * Real.sqrt 2 / 18 := by positivity
  nlinarith [norm_nonneg (k33Table3Coords u - k33Table3Coords v -
    euclideanIntCastHom 2 (k33Table3Shift u v))]

/-- Every distinct non-adjacent pair in Table 3 lies at torus distance `√2 / 3 > k33Diameter`. -/
theorem dist_k33Table3Points_nonadj {u v : Fin 3 ⊕ Fin 3} (hne : u ≠ v)
    (hn : ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v) :
    dist (k33Table3Points u) (k33Table3Points v) = k33NonEdgeDist := by
  have hsq := norm_sq_k33Table3_sub_nonadj hne hn
  have hlt : ‖k33Table3Coords u - k33Table3Coords v -
      euclideanIntCastHom 2 (k33Table3Shift u v)‖ < 1 / 2 := by
    nlinarith [norm_nonneg (k33Table3Coords u - k33Table3Coords v -
      euclideanIntCastHom 2 (k33Table3Shift u v))]
  have heq := torusDist_eq_of_norm_lt_half hlt
  change dist (k33Table3Points u) (k33Table3Points v) = _ at heq
  rw [heq, k33NonEdgeDist_def]
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 2 / 3 := by positivity
  nlinarith [norm_nonneg (k33Table3Coords u - k33Table3Coords v -
    euclideanIntCastHom 2 (k33Table3Shift u v))]

/-- The Table 3 coordinates define a radius-`5√2 / 36` penny embedding of `K₃,₃` on
`Dynamics.EuclideanTorus 2`. -/
theorem isPennyEmbedding_k33Table3 :
    IsPennyEmbedding (completeBipartiteGraph (Fin 3) (Fin 3)) k33Radius k33Table3Points := by
  refine ⟨k33Radius_pos, ?_, ?_, ?_⟩
  · intro u v hEq
    by_contra hne
    by_cases hadj : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v
    · have hd := dist_k33Table3Points_adj hadj
      rw [hEq, _root_.dist_self, k33Diameter_def] at hd
      have hpos : 0 < 5 * Real.sqrt 2 / 18 := by positivity
      linarith
    · have hd := dist_k33Table3Points_nonadj hne hadj
      rw [hEq, _root_.dist_self, k33NonEdgeDist_def] at hd
      have hpos : 0 < Real.sqrt 2 / 3 := by positivity
      linarith
  · intro u v hne
    rw [two_mul_k33Radius]
    by_cases hadj : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v
    · exact (dist_k33Table3Points_adj hadj).ge
    · exact (dist_k33Table3Points_nonadj hne hadj ▸ k33Diameter_lt_nonEdgeDist.le)
  · intro u v
    rw [two_mul_k33Radius]
    constructor
    · intro hadj
      exact ⟨hadj.ne, dist_k33Table3Points_adj hadj⟩
    · rintro ⟨hne, hd⟩
      by_contra hnadj
      rw [dist_k33Table3Points_nonadj hne hnadj] at hd
      linarith [k33Diameter_lt_nonEdgeDist]

/-- **`K₃,₃` is a toroidal penny graph** (Section 5.3). -/
theorem isToroidalPennyGraph_k33 :
    IsToroidalPennyGraph (completeBipartiteGraph (Fin 3) (Fin 3)) :=
  ⟨k33Radius, k33Table3Points, isPennyEmbedding_k33Table3⟩

/-- **`K₃,₃` admits a crossing-free geodesic drawing on the flat torus** (Section 5.3). -/
theorem isToroidalGeodesicEmbeddable_k33 :
    IsToroidalGeodesicEmbeddable (completeBipartiteGraph (Fin 3) (Fin 3)) :=
  isToroidalGeodesicEmbeddable_of_pennyEmbedding_lt_quarter isPennyEmbedding_k33Table3
    k33Radius_lt_quarter

/-- `K₃,₃` is a `3`-regular graph on `6` vertices: every vertex has `3` neighbors. -/
theorem k33_three_regular (v : Fin 3 ⊕ Fin 3) :
    ((completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet v).ncard = 3 := by
  classical
  rw [← coe_neighborFinset, Set.ncard_coe_finset]
  cases v with
  | inl i =>
    have h : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborFinset (Sum.inl i) =
        Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext x; cases x <;> simp [mem_neighborFinset]
    rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  | inr j =>
    have h : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborFinset (Sum.inr j) =
        Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext x; cases x <;> simp [mem_neighborFinset]
    rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- `K₃,₃` has `9` edges. -/
theorem k33_edgeSet_ncard :
    (completeBipartiteGraph (Fin 3) (Fin 3)).edgeSet.ncard = 9 := by
  let φ : Fin 3 × Fin 3 → (completeBipartiteGraph (Fin 3) (Fin 3)).edgeSet := fun p ↦
    ⟨s(Sum.inl p.1, Sum.inr p.2), by simp [completeBipartiteGraph_adj]⟩
  have hbij : Bijective φ := by
    refine ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hEq ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · have hsym := congrArg Subtype.val hEq
      rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
      · exact absurd h1 (by simp)
    · induction e using Sym2.ind with | _ x y =>
      rw [mem_edgeSet, completeBipartiteGraph_adj] at he
      rcases x with i | i <;> rcases y with j | j
      · simp at he
      · exact ⟨(i, j), Subtype.ext rfl⟩
      · exact ⟨(j, i), Subtype.ext Sym2.eq_swap⟩
      · simp at he
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective φ hbij)]
  simp

/-- **`K₃,₃` is not topologically planar** (Sections 2 and 5.3). -/
theorem not_isTopologicallyPlanar_k33 :
    ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).IsTopologicallyPlanar :=
  not_isTopologicallyPlanar_completeBipartiteGraph_fin3

/-- **`K₃,₃` is not a planar penny graph** (Sections 2–5.3). -/
theorem not_isPlanarPennyGraph_k33 :
    ¬ IsPlanarPennyGraph (completeBipartiteGraph (Fin 3) (Fin 3)) :=
  not_isPlanarPennyGraph_completeBipartiteGraph_fin3

end K33Table3

/-! ### 2. Packing-diameter comparison and radius-vs-diameter erratum -/

section ComparisonAndErratum

/-- The packing diameter of the Table 3 embedding of `K₃,₃` is strictly smaller than the
octahedral packing diameter (`5√2 / 18 < (1 + 3√3 - √(4 + 6√3)) / 6`). -/
theorem k33_diameter_lt_octahedralDiameter : k33Diameter < octahedralDiameter := by
  rw [k33Diameter_def, octahedralDiameter_def]
  have h2_lo : (14 : ℝ) / 10 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h2_hi : Real.sqrt 2 < 71 / 50 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h3_lo : (173 : ℝ) / 100 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h6_eq : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h6_hi : Real.sqrt 6 < 49 / 20 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrad_sq : Real.sqrt (4 + 6 * Real.sqrt 3) ^ 2 = 4 + 6 * Real.sqrt 3 :=
    Real.sq_sqrt (by positivity)
  have hrad_nn : 0 ≤ Real.sqrt (4 + 6 * Real.sqrt 3) := Real.sqrt_nonneg _
  have hdiff_pos : 0 < 3 + 9 * Real.sqrt 3 - 5 * Real.sqrt 2 := by linarith
  have hsq_lt : (3 * Real.sqrt (4 + 6 * Real.sqrt 3)) ^ 2 <
      (3 + 9 * Real.sqrt 3 - 5 * Real.sqrt 2) ^ 2 := by
    have hid : (3 + 9 * Real.sqrt 3 - 5 * Real.sqrt 2) ^ 2 -
        (3 * Real.sqrt (4 + 6 * Real.sqrt 3)) ^ 2 =
        266 - 30 * Real.sqrt 2 - 90 * Real.sqrt 6 := by
      nlinarith [h2sq, h3sq, hrad_sq, h6_eq]
    linarith
  have hlt : 3 * Real.sqrt (4 + 6 * Real.sqrt 3) < 3 + 9 * Real.sqrt 3 - 5 * Real.sqrt 2 := by
    nlinarith
  linarith

/-- The packing radius of the Table 3 embedding of `K₃,₃` is strictly smaller than
`octahedralRadius`. -/
theorem k33_radius_lt_octahedralRadius : k33Radius < octahedralRadius := by
  linarith [two_mul_k33Radius, two_mul_octahedralRadius, k33_diameter_lt_octahedralDiameter]

/-- **Erratum 2 (impossibility at radius `k33Diameter`)**: `k33Diameter = 5√2 / 18` cannot be
the packing radius of any `6`-point sphere packing on `EuclideanTorus 2` (`k33penny.tex` lines 252
and 275 refer to `5√2 / 18` as a "packing radius" instead of a packing diameter). -/
theorem not_isSpherePacking_k33_diameter_as_radius
    (f : Fin 3 ⊕ Fin 3 → EuclideanTorus 2) (hinj : Injective f) :
    ¬ IsSpherePacking k33Diameter (Set.range f) := by
  intro hpack
  have hr4 := hpack.lt_quarter_of_six_le_ncard_euclideanTorus (Set.finite_range f)
    (by rw [Set.ncard_range_of_injective hinj, Nat.card_sum, Nat.card_fin])
  have h2_lo : (7 : ℝ) / 5 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  rw [k33Diameter_def] at hr4
  linarith

/-- Concrete instance of Erratum 2 on `k33Table3Points`: `Set.range k33Table3Points` is a sphere
packing of radius `k33Radius = 5√2 / 36`, not of radius `k33Diameter = 5√2 / 18`. -/
theorem table3_not_isSpherePacking_at_diameter :
    ¬ IsSpherePacking k33Diameter (Set.range k33Table3Points) :=
  not_isSpherePacking_k33_diameter_as_radius k33Table3Points isPennyEmbedding_k33Table3.injective

end ComparisonAndErratum

/-! ### 3. Disproof of Conjecture 1 (Section 5.3) -/

section Conjecture1Disproof

/-- Packing radius `5 / 28` for the alternative rational toroidal penny embedding of `K₃,₃`. -/
noncomputable def k33Alt28Radius : ℝ := 5 / 28

/-- Definitional unfolding of `k33Alt28Radius`. -/
theorem k33Alt28Radius_def : k33Alt28Radius = 5 / 28 := rfl

/-- Packing diameter `5 / 14` for the alternative rational toroidal penny embedding of `K₃,₃`. -/
noncomputable def k33Alt28Diameter : ℝ := 5 / 14

/-- Definitional unfolding of `k33Alt28Diameter`. -/
theorem k33Alt28Diameter_def : k33Alt28Diameter = 5 / 14 := rfl

/-- Explicit `(ℤ / 28)²` Euclidean lift coordinates of a non-isometric toroidal penny embedding of
`K₃,₃`: parts `[(0, 0), (1/2, 1/14), (1/2, 1/2)]` and `[(3/14, 2/7), (-3/14, 2/7), (2/7, -3/14)]`.
-/
noncomputable def k33Alt28Coords : Fin 3 ⊕ Fin 3 → EuclideanSpace ℝ (Fin 2)
  | Sum.inl 0 => torusVec 0 0
  | Sum.inl 1 => torusVec (1 / 2) (1 / 14)
  | Sum.inl 2 => torusVec (1 / 2) (1 / 2)
  | Sum.inr 0 => torusVec (3 / 14) (2 / 7)
  | Sum.inr 1 => torusVec (-3 / 14) (2 / 7)
  | Sum.inr 2 => torusVec (2 / 7) (-3 / 14)

/-- Toroidal vertex placement of the alternative rational `K₃,₃` penny embedding. -/
noncomputable def k33Alt28Points : Fin 3 ⊕ Fin 3 → EuclideanTorus 2 := fun v ↦
  euclideanTorusMk 2 (k33Alt28Coords v)

private def k33Alt28Shift : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 → Fin 2 → ℤ
  | Sum.inl 1, Sum.inr 1 => ![1, 0]
  | Sum.inr 1, Sum.inl 1 => ![-1, 0]
  | Sum.inl 2, Sum.inr 1 => ![1, 0]
  | Sum.inr 1, Sum.inl 2 => ![-1, 0]
  | Sum.inl 2, Sum.inr 2 => ![0, 1]
  | Sum.inr 2, Sum.inl 2 => ![0, -1]
  | _, _ => ![0, 0]

private lemma dist_k33Alt28_adj {u v : Fin 3 ⊕ Fin 3}
    (h : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v) :
    dist (k33Alt28Points u) (k33Alt28Points v) = 5 / 14 := by
  have hsq : ‖k33Alt28Coords u - k33Alt28Coords v -
      euclideanIntCastHom 2 (k33Alt28Shift u v)‖ ^ 2 = (5 / 14 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    rcases u with i | i <;> rcases v with j | j
    · simp [completeBipartiteGraph_adj] at h
    · fin_cases i <;> fin_cases j <;>
      · simp only [k33Alt28Coords, k33Alt28Shift, PiLp.sub_apply, euclideanIntCastHom_apply,
          torusVec_apply_zero, torusVec_apply_one, Real.norm_eq_abs, sq_abs]
        norm_num
    · fin_cases i <;> fin_cases j <;>
      · simp only [k33Alt28Coords, k33Alt28Shift, PiLp.sub_apply, euclideanIntCastHom_apply,
          torusVec_apply_zero, torusVec_apply_one, Real.norm_eq_abs, sq_abs]
        norm_num
    · simp [completeBipartiteGraph_adj] at h
  have hlt : ‖k33Alt28Coords u - k33Alt28Coords v -
      euclideanIntCastHom 2 (k33Alt28Shift u v)‖ < 1 / 2 := by
    nlinarith [norm_nonneg (k33Alt28Coords u - k33Alt28Coords v -
      euclideanIntCastHom 2 (k33Alt28Shift u v))]
  have heq := torusDist_eq_of_norm_lt_half hlt
  change dist (k33Alt28Points u) (k33Alt28Points v) = _ at heq
  rw [heq]
  nlinarith [norm_nonneg (k33Alt28Coords u - k33Alt28Coords v -
    euclideanIntCastHom 2 (k33Alt28Shift u v))]

private lemma dist_k33Alt28_nonadj_ge_three_sevenths {u v : Fin 3 ⊕ Fin 3} (hne : u ≠ v)
    (hn : ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v) :
    (3 : ℝ) / 7 ≤ dist (k33Alt28Points u) (k33Alt28Points v) := by
  refine le_torusDist_of_forall_int_sq fun m ↦ ?_
  have half_bound : ∀ {a b : ℝ} (k : ℤ), |a - b| ≤ 1 / 2 → (3 / 7 : ℝ) ≤ |a - b| →
      (3 / 7 : ℝ) ^ 2 ≤ (a - b - (k : ℝ)) ^ 2 := fun {a b} k hx1 hx2 ↦ by
    rcases (by omega : k ≤ -1 ∨ k = 0 ∨ 1 ≤ k) with hk | rfl | hk
    · have hk_r : (k : ℝ) ≤ -1 := by exact_mod_cast hk
      have hdiff : (1 / 2 : ℝ) ≤ (a - b) - (k : ℝ) := by linarith [(abs_le.mp hx1).1]
      nlinarith
    · simp only [Int.cast_zero, sub_zero]
      rw [← sq_abs (a - b)]
      nlinarith
    · have hk_r : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hdiff : (a - b) - (k : ℝ) ≤ -(1 / 2 : ℝ) := by linarith [(abs_le.mp hx1).2]
      nlinarith
  have hsq_coord :
      (3 / 7 : ℝ) ^ 2 ≤ ((k33Alt28Coords u).ofLp 0 - (k33Alt28Coords v).ofLp 0 - (m 0 : ℝ)) ^ 2 ∨
      (3 / 7 : ℝ) ^ 2 ≤
        ((k33Alt28Coords u).ofLp 1 - (k33Alt28Coords v).ofLp 1 - (m 1 : ℝ)) ^ 2 := by
    rcases u with i | i <;> rcases v with j | j
    · fin_cases i <;> fin_cases j <;>
        (try exact absurd rfl hne) <;>
        simp only [k33Alt28Coords, torusVec_apply_zero, torusVec_apply_one]
      · left; apply half_bound (m 0) <;> norm_num
      · left; apply half_bound (m 0) <;> norm_num
      · left; apply half_bound (m 0) <;> norm_num
      · right; apply half_bound (m 1) <;> norm_num
      · left; apply half_bound (m 0) <;> norm_num
      · right; apply half_bound (m 1) <;> norm_num
    · exfalso; exact hn (by simp [completeBipartiteGraph_adj])
    · exfalso; exact hn (by simp [completeBipartiteGraph_adj])
    · fin_cases i <;> fin_cases j <;>
        (try exact absurd rfl hne) <;>
        simp only [k33Alt28Coords, torusVec_apply_zero, torusVec_apply_one]
      · left; apply half_bound (m 0) <;> norm_num
      · right; apply half_bound (m 1) <;> norm_num
      · left; apply half_bound (m 0) <;> norm_num
      · left; apply half_bound (m 0) <;> norm_num
      · right; apply half_bound (m 1) <;> norm_num
      · left; apply half_bound (m 0) <;> norm_num
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, euclideanIntCastHom_apply, Real.norm_eq_abs, sq_abs]
  rcases hsq_coord with h0 | h1
  · nlinarith [sq_nonneg ((k33Alt28Coords u).ofLp 1 - (k33Alt28Coords v).ofLp 1 - (m 1 : ℝ))]
  · nlinarith [sq_nonneg ((k33Alt28Coords u).ofLp 0 - (k33Alt28Coords v).ofLp 0 - (m 0 : ℝ))]

/-- The `(ℤ / 28)²` coordinates form a radius-`5 / 28` penny embedding of `K₃,₃` on
`Dynamics.EuclideanTorus 2`. -/
theorem isPennyEmbedding_k33Alt28 :
    IsPennyEmbedding (completeBipartiteGraph (Fin 3) (Fin 3)) k33Alt28Radius k33Alt28Points := by
  have h2r : 2 * k33Alt28Radius = 5 / 14 := by
    rw [k33Alt28Radius_def]
    norm_num
  refine ⟨by rw [k33Alt28Radius_def]; norm_num, ?_, ?_, ?_⟩
  · intro u v hEq
    by_contra hne
    by_cases hadj : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v
    · have hd := dist_k33Alt28_adj hadj
      rw [hEq, _root_.dist_self] at hd
      norm_num at hd
    · have hd := dist_k33Alt28_nonadj_ge_three_sevenths hne hadj
      rw [hEq, _root_.dist_self] at hd
      norm_num at hd
  · intro u v hne
    rw [h2r]
    by_cases hadj : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v
    · exact (dist_k33Alt28_adj hadj).ge
    · exact (by norm_num : (5 : ℝ) / 14 ≤ 3 / 7).trans
        (dist_k33Alt28_nonadj_ge_three_sevenths hne hadj)
  · intro u v
    rw [h2r]
    constructor
    · intro hadj
      exact ⟨hadj.ne, dist_k33Alt28_adj hadj⟩
    · rintro ⟨hne, hd⟩
      by_contra hnadj
      have hge := dist_k33Alt28_nonadj_ge_three_sevenths hne hnadj
      norm_num at hge hd
      linarith

private lemma dist_k33Alt28_inl0_inl2 :
    dist (k33Alt28Points (Sum.inl 0)) (k33Alt28Points (Sum.inl 2)) = Real.sqrt 2 / 2 := by
  have hle : dist (k33Alt28Points (Sum.inl 0)) (k33Alt28Points (Sum.inl 2)) ≤ Real.sqrt 2 / 2 := by
    have hnorm := torusDist_le_norm (k33Alt28Coords (Sum.inl 0)) (k33Alt28Coords (Sum.inl 2))
      ![0, 0]
    have hsq : ‖k33Alt28Coords (Sum.inl 0) - k33Alt28Coords (Sum.inl 2) -
        euclideanIntCastHom 2 ![0, 0]‖ ^ 2 = (Real.sqrt 2 / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [k33Alt28Coords, PiLp.sub_apply, euclideanIntCastHom_apply,
        torusVec_apply_zero, torusVec_apply_one, Real.norm_eq_abs, sq_abs,
        Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, sub_zero]
      have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      linarith
    have hpos : 0 ≤ Real.sqrt 2 / 2 := by positivity
    have hle' : ‖k33Alt28Coords (Sum.inl 0) - k33Alt28Coords (Sum.inl 2) -
        euclideanIntCastHom 2 ![0, 0]‖ ≤ Real.sqrt 2 / 2 := by
      nlinarith [norm_nonneg (k33Alt28Coords (Sum.inl 0) - k33Alt28Coords (Sum.inl 2) -
        euclideanIntCastHom 2 ![0, 0])]
    exact hnorm.trans hle'
  have hge : Real.sqrt 2 / 2 ≤ dist (k33Alt28Points (Sum.inl 0)) (k33Alt28Points (Sum.inl 2)) := by
    refine le_torusDist_of_forall_int_sq fun m ↦ ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [k33Alt28Coords, PiLp.sub_apply, euclideanIntCastHom_apply,
      torusVec_apply_zero, torusVec_apply_one, Real.norm_eq_abs, sq_abs]
    have half_sq : ∀ k : ℤ, (1 / 4 : ℝ) ≤ (0 - 1 / 2 - (k : ℝ)) ^ 2 := fun k ↦ by
      rcases (by omega : k ≤ -1 ∨ 0 ≤ k) with hk | hk
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast hk
        nlinarith
      · have : (0 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
    have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linarith [half_sq (m 0), half_sq (m 1)]
  exact le_antisymm hle hge

private lemma dist_k33Alt28_inl1_inl2 :
    dist (k33Alt28Points (Sum.inl 1)) (k33Alt28Points (Sum.inl 2)) = 3 / 7 := by
  have hsq : ‖k33Alt28Coords (Sum.inl 1) - k33Alt28Coords (Sum.inl 2) -
      euclideanIntCastHom 2 ![0, 0]‖ ^ 2 = (3 / 7 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [k33Alt28Coords, PiLp.sub_apply, euclideanIntCastHom_apply,
      torusVec_apply_zero, torusVec_apply_one, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, sub_zero]
    norm_num
  have hlt : ‖k33Alt28Coords (Sum.inl 1) - k33Alt28Coords (Sum.inl 2) -
      euclideanIntCastHom 2 ![0, 0]‖ < 1 / 2 := by
    nlinarith [norm_nonneg (k33Alt28Coords (Sum.inl 1) - k33Alt28Coords (Sum.inl 2) -
      euclideanIntCastHom 2 ![0, 0])]
  have heq := torusDist_eq_of_norm_lt_half hlt
  change dist (k33Alt28Points (Sum.inl 1)) (k33Alt28Points (Sum.inl 2)) = _ at heq
  rw [heq]
  nlinarith [norm_nonneg (k33Alt28Coords (Sum.inl 1) - k33Alt28Coords (Sum.inl 2) -
    euclideanIntCastHom 2 ![0, 0])]

/-- Conjecture 1 (`arXiv:2410.10673`, Section 5.3), strict-isometry reading: every toroidal penny
embedding of `K₃,₃` agrees with `k33Table3Points` up to a torus isometry and a graph
automorphism of `K₃,₃`. -/
def Conjecture1StrictIsometry : Prop :=
  ∀ (r : ℝ) (f : Fin 3 ⊕ Fin 3 → EuclideanTorus 2),
    IsPennyEmbedding (completeBipartiteGraph (Fin 3) (Fin 3)) r f →
      ∃ (φ : EuclideanTorus 2 → EuclideanTorus 2)
        (e : completeBipartiteGraph (Fin 3) (Fin 3) ≃g completeBipartiteGraph (Fin 3) (Fin 3)),
        Isometry φ ∧ f ∘ e = φ ∘ k33Table3Points

/-- Definitional unfolding of `Conjecture1StrictIsometry`. -/
theorem conjecture1StrictIsometry_def :
    Conjecture1StrictIsometry ↔
      ∀ (r : ℝ) (f : Fin 3 ⊕ Fin 3 → EuclideanTorus 2),
        IsPennyEmbedding (completeBipartiteGraph (Fin 3) (Fin 3)) r f →
          ∃ (φ : EuclideanTorus 2 → EuclideanTorus 2)
            (e : completeBipartiteGraph (Fin 3) (Fin 3) ≃g
              completeBipartiteGraph (Fin 3) (Fin 3)),
            Isometry φ ∧ f ∘ e = φ ∘ k33Table3Points := Iff.rfl

/-- Conjecture 1 (`arXiv:2410.10673`, Section 5.3), labeled configuration similarity reading: every
toroidal penny embedding of `K₃,₃` agrees with `k33Table3Points` up to a positive distance scale
factor `c > 0` on the `6`-point configuration `Set.range k33Table3Points` and a graph automorphism
of `K₃,₃`. -/
def Conjecture1Similarity : Prop :=
  ∀ (r : ℝ) (f : Fin 3 ⊕ Fin 3 → EuclideanTorus 2),
    IsPennyEmbedding (completeBipartiteGraph (Fin 3) (Fin 3)) r f →
      ∃ (c : ℝ) (φ : EuclideanTorus 2 → EuclideanTorus 2)
        (e : completeBipartiteGraph (Fin 3) (Fin 3) ≃g completeBipartiteGraph (Fin 3) (Fin 3)),
        0 < c ∧
          (∀ x ∈ Set.range k33Table3Points, ∀ y ∈ Set.range k33Table3Points,
            dist (φ x) (φ y) = c * dist x y) ∧
          f ∘ e = φ ∘ k33Table3Points

/-- Definitional unfolding of `Conjecture1Similarity`. -/
theorem conjecture1Similarity_def :
    Conjecture1Similarity ↔
      ∀ (r : ℝ) (f : Fin 3 ⊕ Fin 3 → EuclideanTorus 2),
        IsPennyEmbedding (completeBipartiteGraph (Fin 3) (Fin 3)) r f →
          ∃ (c : ℝ) (φ : EuclideanTorus 2 → EuclideanTorus 2)
            (e : completeBipartiteGraph (Fin 3) (Fin 3) ≃g
              completeBipartiteGraph (Fin 3) (Fin 3)),
            0 < c ∧
              (∀ x ∈ Set.range k33Table3Points, ∀ y ∈ Set.range k33Table3Points,
                dist (φ x) (φ y) = c * dist x y) ∧
              f ∘ e = φ ∘ k33Table3Points :=
  Iff.rfl

/-- Conjecture 1 (`arXiv:2410.10673`, Section 5.3), unlabeled point-set similarity reading: the
center set of every toroidal penny embedding of `K₃,₃` agrees with `Set.range k33Table3Points` up
to a positive distance scale factor `c > 0` on `Set.range k33Table3Points`. -/
def Conjecture1PointSetSimilarity : Prop :=
  ∀ (r : ℝ) (f : Fin 3 ⊕ Fin 3 → EuclideanTorus 2),
    IsPennyEmbedding (completeBipartiteGraph (Fin 3) (Fin 3)) r f →
      ∃ (c : ℝ) (φ : EuclideanTorus 2 → EuclideanTorus 2),
        0 < c ∧
          (∀ x ∈ Set.range k33Table3Points, ∀ y ∈ Set.range k33Table3Points,
            dist (φ x) (φ y) = c * dist x y) ∧
          Set.range f = φ '' Set.range k33Table3Points

/-- Definitional unfolding of `Conjecture1PointSetSimilarity`. -/
theorem conjecture1PointSetSimilarity_def :
    Conjecture1PointSetSimilarity ↔
      ∀ (r : ℝ) (f : Fin 3 ⊕ Fin 3 → EuclideanTorus 2),
        IsPennyEmbedding (completeBipartiteGraph (Fin 3) (Fin 3)) r f →
          ∃ (c : ℝ) (φ : EuclideanTorus 2 → EuclideanTorus 2),
            0 < c ∧
              (∀ x ∈ Set.range k33Table3Points, ∀ y ∈ Set.range k33Table3Points,
                dist (φ x) (φ y) = c * dist x y) ∧
              Set.range f = φ '' Set.range k33Table3Points := Iff.rfl

/-- **Disproof of Conjecture 1 (even as unlabeled point sets up to configuration similarity)**:
`k33Alt28Points` is a toroidal penny embedding of `K₃,₃` whose center set realizes three distinct
positive pairwise distances (`5 / 14`, `3 / 7`, and `√2 / 2`), whereas `k33Table3Points` realizes
only two (`5√2 / 18` and `√2 / 3`). -/
theorem not_conjecture1_pointSet_similarity : ¬ Conjecture1PointSetSimilarity := by
  intro hconj
  obtain ⟨c, φ, _, hsim, hrange⟩ :=
    hconj k33Alt28Radius k33Alt28Points isPennyEmbedding_k33Alt28
  have hmem : ∀ u v : Fin 3 ⊕ Fin 3, u ≠ v →
      dist (k33Alt28Points u) (k33Alt28Points v) = c * k33Diameter ∨
      dist (k33Alt28Points u) (k33Alt28Points v) = c * k33NonEdgeDist := by
    intro u v huv
    have hu : k33Alt28Points u ∈ φ '' Set.range k33Table3Points := by
      rw [← hrange]; exact ⟨u, rfl⟩
    have hv : k33Alt28Points v ∈ φ '' Set.range k33Table3Points := by
      rw [← hrange]; exact ⟨v, rfl⟩
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hu
    obtain ⟨_, ⟨b, rfl⟩, hb⟩ := hv
    have hab : a ≠ b := fun hEq ↦
      isPennyEmbedding_k33Alt28.injective.ne huv
        (ha.symm.trans ((congrArg (fun x ↦ φ (k33Table3Points x)) hEq).trans hb))
    rw [← ha, ← hb, hsim _ ⟨a, rfl⟩ _ ⟨b, rfl⟩]
    by_cases hadj : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj a b
    · left; rw [dist_k33Table3Points_adj hadj]
    · right; rw [dist_k33Table3Points_nonadj hab hadj]
  have hd1 := hmem (Sum.inl 0) (Sum.inr 0) (by decide)
  rw [dist_k33Alt28_adj (by simp [completeBipartiteGraph_adj])] at hd1
  have hd2 := hmem (Sum.inl 1) (Sum.inl 2) (by decide)
  rw [dist_k33Alt28_inl1_inl2] at hd2
  have hd3 := hmem (Sum.inl 0) (Sum.inl 2) (by decide)
  rw [dist_k33Alt28_inl0_inl2] at hd3
  have h2_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  rcases hd1 with h1 | h1 <;> rcases hd2 with h2 | h2 <;> rcases hd3 with h3 | h3 <;>
    linarith

/-- **Disproof of Conjecture 1 (up to configuration similarity and graph automorphism)**. -/
theorem not_conjecture1_similarity : ¬ Conjecture1Similarity := by
  intro hconj
  apply not_conjecture1_pointSet_similarity
  intro r f hf
  obtain ⟨c, φ, e, hc, hsim, hcomp⟩ := hconj r f hf
  refine ⟨c, φ, hc, hsim, ?_⟩
  ext x
  simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨e.symm v, ?_⟩
    have hv := congrArg (fun g ↦ g (e.symm v)) hcomp
    simpa only [Function.comp_apply, RelIso.apply_symm_apply] using hv.symm
  · rintro ⟨w, rfl⟩
    refine ⟨e w, ?_⟩
    have hw := congrArg (fun g ↦ g w) hcomp
    simpa only [Function.comp_apply] using hw

/-- **Disproof of Conjecture 1 (strict-isometry reading)**: `k33Alt28Points` is not isometric to
`k33Table3Points` on `Dynamics.EuclideanTorus 2`. -/
theorem not_conjecture1_strict_isometry : ¬ Conjecture1StrictIsometry := by
  intro hconj
  apply not_conjecture1_similarity
  intro r f hf
  obtain ⟨φ, e, hiso, hcomp⟩ := hconj r f hf
  exact ⟨1, φ, e, one_pos, fun x _ y _ ↦ by rw [hiso.dist_eq, one_mul], hcomp⟩

end Conjecture1Disproof

end Papers.arxiv_2410_10673
