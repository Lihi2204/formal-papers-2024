module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Sonar, Ravi Srivastava, "A graph
   product and its Application", arXiv:2410.13388, https://arxiv.org/abs/2410.13388. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import Papers.arxiv_2410_13388.WienerAndIntegral

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Distance Matrix Blocks and Counterexamples for Section 4 of `arXiv:2410.13388`

Formalization in Lean with standard axioms of the distance matrix block decomposition in
Subsection 4.3 (`main.tex` lines 290--293) together with explicit counterexamples for the remaining
discrepancies in Subsections 4.3 and 4.4 of Bishal Sonar and Ravi Srivastava, *A graph product and
its Application* (`arXiv:2410.13388`):

1. **Distance matrix Kronecker block decomposition (`main.tex` lines 290--293)**:
   the exact general block identity `distanceMatrix_graphProd_of_connected` for connected `G₁` and
   arbitrary `G₂`, the `G₂.ediam ≤ 2` specialization `distanceMatrix_graphProd_of_ediam_le_two`,
   the Kronecker-order relation `reindex_claimed_distanceMatrix_block₁₁`, and concrete
   counterexamples on `K₂ ⊛ K₃` (`not_distanceMatrix_graphProd_block₁₁_complete_two_three`,
   `not_distanceMatrix_graphProd_block₁₂_complete_two_three`) and `K₂ ⊛ P₄`
   (`not_distanceMatrix_graphProd_block₂₂_path_four`).
2. **Wiener index proof-line slip (`main.tex` line 299)**:
   concrete witness `not_wienerIndex_proof_line_complete_two_two` showing `W(K₂ ⊛ K₂) = 46 ≠ 38`.
3. **Theorem 4.5 and Theorem `\label{Th4}` without regularity (`main.tex` lines 314--319)**:
   exact signless Laplacian characteristic polynomial
   `charpoly_signlessLapMatrix_graphProd_path_three_top_two` of `P₃ ⊛ K₂`, disproof
   `not_charpoly_signlessLapMatrix_graphProd_path_three_top_two` for non-regular `Q`-integral `P₃`,
   the coronal calculation `matrixCoronalShift_signlessLapMatrix_path_three` for `K₁ ⊛ P₃`, and
   non-polynomial rational coronal factors
   `not_exists_poly_theorem45_factor_complete_one_path_three` and
   `not_exists_poly_theorem44_factor_complete_two_one`.

## Main declarations

- **Distance matrix block decompositions and block counterexamples**:
  `Papers.arxiv_2410_13388.distanceMatrix_graphProd_of_connected`,
  `Papers.arxiv_2410_13388.distanceMatrix_eq_two_mul_allOnesMatrix_sub_of_ediam_le_two`,
  `Papers.arxiv_2410_13388.distanceMatrix_graphProd_of_ediam_le_two`,
  `Papers.arxiv_2410_13388.reindex_claimed_distanceMatrix_block₁₁`,
  `Papers.arxiv_2410_13388.not_distanceMatrix_graphProd_block₁₁_complete_two_three`,
  `Papers.arxiv_2410_13388.not_distanceMatrix_graphProd_block₁₂_complete_two_three`,
  `Papers.arxiv_2410_13388.not_distanceMatrix_graphProd_block₂₂_path_four`.
- **Wiener index proof-line counterexample**:
  `Papers.arxiv_2410_13388.not_wienerIndex_proof_line_complete_two_two`.
- **Signless Laplacian and integral-graph counterexamples**:
  `Papers.arxiv_2410_13388.not_isRegularOfDegree_path_three`,
  `Papers.arxiv_2410_13388.charpoly_signlessLapMatrix_path_three`,
  `Papers.arxiv_2410_13388.isSignlessLaplacianIntegral_path_three`,
  `Papers.arxiv_2410_13388.charpoly_signlessLapMatrix_graphProd_path_three_top_two`,
  `Papers.arxiv_2410_13388.not_charpoly_signlessLapMatrix_graphProd_path_three_top_two`,
  `Papers.arxiv_2410_13388.matrixCoronal_signlessLapMatrix_path_three`,
  `Papers.arxiv_2410_13388.matrixCoronalShift_signlessLapMatrix_path_three`,
  `Papers.arxiv_2410_13388.matrixCoronalShift_signlessLapMatrix_path_three_ne_regular_form`,
  `Papers.arxiv_2410_13388.not_exists_poly_theorem45_factor_complete_one_path_three`,
  `Papers.arxiv_2410_13388.not_exists_poly_theorem44_factor_complete_two_one`.

## Source correspondence

Corresponds to `main.tex` Subsections 4.3 and 4.4:
- Distance matrix block form (`main.tex` lines 290--293):
  `distanceMatrix_graphProd_of_connected`, `distanceMatrix_graphProd_of_ediam_le_two`,
  `reindex_claimed_distanceMatrix_block₁₁`,
  `not_distanceMatrix_graphProd_block₁₁_complete_two_three`,
  `not_distanceMatrix_graphProd_block₁₂_complete_two_three`,
  `not_distanceMatrix_graphProd_block₂₂_path_four`.
- Proof-line Wiener formula (`main.tex` line 299):
  `not_wienerIndex_proof_line_complete_two_two`.
- Integral graph theorems (`main.tex` lines 307--319):
  `charpoly_signlessLapMatrix_graphProd_path_three_top_two`,
  `not_charpoly_signlessLapMatrix_graphProd_path_three_top_two`,
  `matrixCoronalShift_signlessLapMatrix_path_three_ne_regular_form`,
  `not_exists_poly_theorem45_factor_complete_one_path_three`,
  `not_exists_poly_theorem44_factor_complete_two_one`.

## Formalization Notes

Documents concrete Lean 4 counterexamples for the Subsection 4.3--4.4 discrepancies logged in
`README.md#formalization-notes`.
-/

public section

open scoped Finset Kronecker Matrix Polynomial

namespace Papers.arxiv_2410_13388

/-! ### 1. Distance Matrix Block Decomposition and Block Counterexamples -/

section DistanceMatrixBlocks

/-- Exact $2 \times 2$ Kronecker block decomposition of `(graphProd G₁ G₂).distanceMatrix R` for
every connected finite simple graph `G₁` and arbitrary finite simple graph `G₂`. -/
theorem distanceMatrix_graphProd_of_connected {V₁ V₂ : Type*}
    [DecidableEq V₁] [DecidableEq V₂] {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂)
    [DecidableRel G₂.Adj] (R : Type*) [Ring R] (hG₁ : G₁.Connected) :
    (graphProd G₁ G₂).distanceMatrix R =
      Matrix.fromBlocks
        (G₁.distanceMatrix R ⊗ₖ SimpleGraph.allOnesMatrix V₂ R +
          (1 : Matrix V₁ V₁ R) ⊗ₖ (2 • (SimpleGraph.allOnesMatrix V₂ R - 1)))
        ((G₁.distanceMatrix R + SimpleGraph.allOnesMatrix V₁ R) ⊗ₖ SimpleGraph.allOnesMatrix V₂ R)
        ((G₁.distanceMatrix R + SimpleGraph.allOnesMatrix V₁ R) ⊗ₖ SimpleGraph.allOnesMatrix V₂ R)
        ((1 : Matrix V₁ V₁ R) ⊗ₖ (2 • (SimpleGraph.allOnesMatrix V₂ R - 1) - G₂.adjMatrix R) +
          (2 • (SimpleGraph.allOnesMatrix V₁ R - 1) + G₁.distanceMatrix R) ⊗ₖ
            SimpleGraph.allOnesMatrix V₂ R) := by
  ext (⟨u₁, w₁⟩ | ⟨u₁, w₁⟩) (⟨u₂, w₂⟩ | ⟨u₂, w₂⟩)
  · simp only [SimpleGraph.distanceMatrix_apply, dist_graphProd_inl_inl, Matrix.fromBlocks_apply₁₁,
      Matrix.add_apply, Matrix.kroneckerMap_apply, SimpleGraph.allOnesMatrix_apply, mul_one,
      Matrix.smul_apply, Matrix.sub_apply, nsmul_eq_mul, Nat.cast_ofNat]
    by_cases hu : u₁ = u₂
    · subst hu
      by_cases hw : w₁ = w₂
      · subst hw; simp
      · simp [hw]
    · simp [hu]
  · simp only [SimpleGraph.distanceMatrix_apply, dist_graphProd_inl_inr G₂ hG₁,
      Matrix.fromBlocks_apply₁₂, Matrix.kroneckerMap_apply, Matrix.add_apply,
      SimpleGraph.allOnesMatrix_apply, mul_one, Nat.cast_add, Nat.cast_one]
  · simp only [SimpleGraph.distanceMatrix_apply, dist_graphProd_inr_inl G₂ hG₁,
      Matrix.fromBlocks_apply₂₁, Matrix.kroneckerMap_apply, Matrix.add_apply,
      SimpleGraph.allOnesMatrix_apply, mul_one, Nat.cast_add, Nat.cast_one]
  · simp only [SimpleGraph.distanceMatrix_apply, dist_graphProd_inr_inr G₂ hG₁,
      Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
      Matrix.sub_apply, SimpleGraph.allOnesMatrix_apply, nsmul_eq_mul, Nat.cast_ofNat, mul_one]
    by_cases hu : u₁ = u₂
    · subst hu
      by_cases hw : w₁ = w₂
      · subst hw; simp
      · by_cases hadj : G₂.Adj w₁ w₂
        · simp [hw, hadj, SimpleGraph.adjMatrix_apply]; norm_num
        · simp [hw, hadj, SimpleGraph.adjMatrix_apply]
    · simp [hu, Nat.cast_add, add_comm]

/-- For a nonempty graph `G` with `G.ediam ≤ 2`, the distance matrix `G.distanceMatrix R` equals
`2 • (SimpleGraph.allOnesMatrix V R - 1) - G.adjMatrix R`. -/
theorem distanceMatrix_eq_two_mul_allOnesMatrix_sub_of_ediam_le_two {V : Type*} [Nonempty V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (R : Type*) [Ring R]
    (hdiam : G.ediam ≤ 2) :
    G.distanceMatrix R = 2 • (SimpleGraph.allOnesMatrix V R - 1) - G.adjMatrix R := by
  have hG : G.Connected :=
    G.connected_of_ediam_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hdiam)
  ext u v
  simp only [SimpleGraph.distanceMatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
    SimpleGraph.allOnesMatrix_apply, nsmul_eq_mul, Nat.cast_ofNat]
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hadj : G.Adj u v
    · rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
      simp [huv, hadj, SimpleGraph.adjMatrix_apply]; norm_num
    · have hge : 2 ≤ G.dist u v := by
        have hpos : 0 < G.dist u v := hG.pos_dist_of_ne huv
        have hne1 : G.dist u v ≠ 1 := fun h1 ↦ hadj (SimpleGraph.dist_eq_one_iff_adj.mp h1)
        omega
      have hle : G.dist u v ≤ 2 := by
        have hed := SimpleGraph.ediam_le_iff.mp hdiam u v
        rw [← (hG u v).coe_dist_eq_edist] at hed
        exact_mod_cast hed
      rw [le_antisymm hle hge]
      simp [huv, hadj, SimpleGraph.adjMatrix_apply]

/-- Repaired $2 \times 2$ Kronecker block decomposition of `(graphProd G₁ G₂).distanceMatrix R` when
`G₁` is connected and `G₂.ediam ≤ 2` (`V₂` nonempty). -/
theorem distanceMatrix_graphProd_of_ediam_le_two {V₁ V₂ : Type*}
    [DecidableEq V₁] [DecidableEq V₂] [Nonempty V₂] {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (R : Type*) [Ring R]
    (hG₁ : G₁.Connected) (hdiam : G₂.ediam ≤ 2) :
    (graphProd G₁ G₂).distanceMatrix R =
      Matrix.fromBlocks
        (G₁.distanceMatrix R ⊗ₖ SimpleGraph.allOnesMatrix V₂ R +
          (1 : Matrix V₁ V₁ R) ⊗ₖ (2 • (SimpleGraph.allOnesMatrix V₂ R - 1)))
        ((G₁.distanceMatrix R + SimpleGraph.allOnesMatrix V₁ R) ⊗ₖ SimpleGraph.allOnesMatrix V₂ R)
        ((G₁.distanceMatrix R + SimpleGraph.allOnesMatrix V₁ R) ⊗ₖ SimpleGraph.allOnesMatrix V₂ R)
        ((1 : Matrix V₁ V₁ R) ⊗ₖ G₂.distanceMatrix R +
          (2 • (SimpleGraph.allOnesMatrix V₁ R - 1) + G₁.distanceMatrix R) ⊗ₖ
            SimpleGraph.allOnesMatrix V₂ R) := by
  classical
  rw [distanceMatrix_graphProd_of_connected G₂ R hG₁,
    distanceMatrix_eq_two_mul_allOnesMatrix_sub_of_ediam_le_two R hdiam]

/-- Reindexing the swapped `(1, 1)`-block Kronecker order
`(I_{n₂} ⊗ D(G₁)) + (J_{n₂} - I_{n₂}) ⊗ (2 I_{n₁} + D(G₁))` by `Equiv.prodComm V₂ V₁` recovers
the exact `(1, 1)` distance block in `V₁ × V₂` vertex order. -/
theorem reindex_claimed_distanceMatrix_block₁₁ {V₁ V₂ : Type*}
    [DecidableEq V₁] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (R : Type*) [Ring R] :
    (((1 : Matrix V₂ V₂ R) ⊗ₖ G₁.distanceMatrix R +
        (SimpleGraph.allOnesMatrix V₂ R - 1) ⊗ₖ
          (2 • (1 : Matrix V₁ V₁ R) + G₁.distanceMatrix R)).reindex
      (Equiv.prodComm V₂ V₁) (Equiv.prodComm V₂ V₁)) =
      G₁.distanceMatrix R ⊗ₖ SimpleGraph.allOnesMatrix V₂ R +
        (1 : Matrix V₁ V₁ R) ⊗ₖ (2 • (SimpleGraph.allOnesMatrix V₂ R - 1)) := by
  ext ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm,
    Equiv.prodComm_apply, Prod.swap, Matrix.add_apply,
    Matrix.kroneckerMap_apply, Matrix.sub_apply, SimpleGraph.allOnesMatrix_apply, Matrix.smul_apply,
    nsmul_eq_mul, Nat.cast_ofNat]
  by_cases hu : u₁ = u₂
  · subst hu
    by_cases hw : w₁ = w₂
    · subst hw; simp
    · simp [hw]
  · by_cases hw : w₁ = w₂
    · subst hw; simp [hu]
    · simp [hu, hw]

/-- Counterexample showing that reversing the Kronecker factor order in the `(1, 1)` distance block
fails: on `K₂ ⊛ K₃`, in row-major `a₁₁, a₁₂, a₁₃, a₂₁, a₂₂, a₂₃` (`Fin 2 × Fin 3 ≃ Fin 6`) order,
entry `(0, 1)` of the actual `(1, 1)` distance block is `2`, whereas entry `(0, 1)` of
`(I₃ ⊗ₖ D(K₂)) + (J₃ - I₃) ⊗ₖ (2 I₂ + D(K₂))` (`Fin 3 × Fin 2 ≃ Fin 6`) is `1`. -/
theorem not_distanceMatrix_graphProd_block₁₁_complete_two_three :
    let G₁ : SimpleGraph (Fin 2) := ⊤
    let G₂ : SimpleGraph (Fin 3) := ⊤
    let actual₁₁ : Matrix (Fin 6) (Fin 6) ℝ :=
      ((graphProd G₁ G₂).distanceMatrix ℝ).submatrix
        (fun idx ↦ Sum.inl (finProdFinEquiv.symm idx))
        (fun idx ↦ Sum.inl (finProdFinEquiv.symm idx))
    let claimed₁₁ : Matrix (Fin 6) (Fin 6) ℝ :=
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ G₁.distanceMatrix ℝ +
        (SimpleGraph.allOnesMatrix (Fin 3) ℝ - 1) ⊗ₖ (2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          G₁.distanceMatrix ℝ)).reindex finProdFinEquiv finProdFinEquiv
    actual₁₁ 0 1 = 2 ∧ claimed₁₁ 0 1 = 1 ∧ actual₁₁ ≠ claimed₁₁ := by
  intro G₁ G₂ actual₁₁ claimed₁₁
  have hact : actual₁₁ 0 1 = 2 := by
    have h01 : (finProdFinEquiv.symm (0 : Fin 6) : Fin 2 × Fin 3) = (0, 0) := by decide
    have h02 : (finProdFinEquiv.symm (1 : Fin 6) : Fin 2 × Fin 3) = (0, 1) := by decide
    simp only [actual₁₁, Matrix.submatrix_apply, h01, h02, SimpleGraph.distanceMatrix_apply,
      dist_graphProd_inl_inl]
    norm_num
  have hclm : claimed₁₁ 0 1 = 1 := by
    have h01 : (finProdFinEquiv.symm (0 : Fin 6) : Fin 3 × Fin 2) = (0, 0) := by decide
    have h02 : (finProdFinEquiv.symm (1 : Fin 6) : Fin 3 × Fin 2) = (0, 1) := by decide
    have hd01 : G₁.dist 0 1 = 1 := SimpleGraph.dist_top_of_ne (by decide)
    simp only [claimed₁₁, Matrix.reindex_apply, Matrix.submatrix_apply, h01, h02,
      Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.sub_apply,
      SimpleGraph.allOnesMatrix_apply, nsmul_eq_mul, SimpleGraph.distanceMatrix_apply, hd01]
    norm_num
  refine ⟨hact, hclm, fun heq ↦ ?_⟩
  have hpt := congrFun (congrFun heq 0) 1
  rw [hact, hclm] at hpt
  norm_num at hpt

/-- Counterexample showing that `1_{n₂}ᵀ ⊗ (D(G₁) + J_{n₁}) ⊗ 1_{n₂}` differs from the `(1, 2)`
distance block of `G₁ ⊛ G₂`: on `K₂ ⊛ K₃`, its column order is `V₂ × V₁` rather than `V₁ × V₂`,
giving entry `2 ≠ 1` at `(0, 1)`. -/
theorem not_distanceMatrix_graphProd_block₁₂_complete_two_three :
    let G₁ : SimpleGraph (Fin 2) := ⊤
    let G₂ : SimpleGraph (Fin 3) := ⊤
    let rowOnes : Matrix Unit (Fin 3) ℝ := Matrix.allOnesMatrix Unit (Fin 3)
    let colOnes : Matrix (Fin 3) Unit ℝ := Matrix.allOnesMatrix (Fin 3) Unit
    let eRows : (Unit × Fin 2) × Fin 3 ≃ Fin 6 :=
      ((Equiv.punitProd (Fin 2)).prodCongr (Equiv.refl (Fin 3))).trans finProdFinEquiv
    let eCols : (Fin 3 × Fin 2) × Unit ≃ Fin 6 :=
      (Equiv.prodPUnit (Fin 3 × Fin 2)).trans finProdFinEquiv
    let actual₁₂ : Matrix (Fin 6) (Fin 6) ℝ :=
      ((graphProd G₁ G₂).distanceMatrix ℝ).submatrix
        (fun idx ↦ Sum.inl (finProdFinEquiv.symm idx))
        (fun idx ↦ Sum.inr (finProdFinEquiv.symm idx))
    let claimed₁₂ : Matrix (Fin 6) (Fin 6) ℝ :=
      ((rowOnes ⊗ₖ (G₁.distanceMatrix ℝ + SimpleGraph.allOnesMatrix (Fin 2) ℝ)) ⊗ₖ
        colOnes).reindex eRows eCols
    actual₁₂ 0 1 = 1 ∧ claimed₁₂ 0 1 = 2 ∧ actual₁₂ ≠ claimed₁₂ := by
  intro G₁ G₂ rowOnes colOnes eRows eCols actual₁₂ claimed₁₂
  have hact : actual₁₂ 0 1 = 1 := by
    have h0 : (finProdFinEquiv.symm (0 : Fin 6) : Fin 2 × Fin 3) = (0, 0) := by decide
    have h1 : (finProdFinEquiv.symm (1 : Fin 6) : Fin 2 × Fin 3) = (0, 1) := by decide
    dsimp only [actual₁₂]
    rw [Matrix.submatrix_apply, h0, h1, SimpleGraph.distanceMatrix_apply,
      dist_graphProd_inl_inr G₂ SimpleGraph.connected_top, SimpleGraph.dist_self]
    norm_num
  have hclm : claimed₁₂ 0 1 = 2 := by
    have hr : eRows.symm 0 = (((), 0), 0) := by decide
    have hc : eCols.symm 1 = ((0, 1), ()) := by decide
    have hd01 : G₁.dist 0 1 = 1 := SimpleGraph.dist_top_of_ne (by decide)
    simp only [claimed₁₂, Matrix.reindex_apply, Matrix.submatrix_apply, hr, hc,
      Matrix.kroneckerMap_apply, Matrix.add_apply, SimpleGraph.allOnesMatrix_apply, rowOnes,
      colOnes, Matrix.allOnesMatrix_apply, SimpleGraph.distanceMatrix_apply, hd01]
    norm_num
  refine ⟨hact, hclm, fun heq ↦ ?_⟩
  have hpt := congrFun (congrFun heq 0) 1
  rw [hact, hclm] at hpt
  norm_num at hpt

/-- Counterexample showing that replacing `2(J_{n₂} - I_{n₂}) - A_{G₂}` by `D(G₂)` in the
`(2, 2)` distance block fails when `diam(G₂) ≥ 3`: on `K₂ ⊛ P₄`, the actual `(2, 2)` distance
between `.inr (0, 0)` and `.inr (0, 3)` is `2`, whereas
`I₂ ⊗ D(P₄) + (2(J₂ - I₂) + D(K₂)) ⊗ J₄` gives `D(P₄)(0, 3) = 3`. -/
theorem not_distanceMatrix_graphProd_block₂₂_path_four :
    let G₁ : SimpleGraph (Fin 2) := ⊤
    let G₂ : SimpleGraph (Fin 4) := SimpleGraph.pathGraph 4
    let actual₂₂ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℝ :=
      ((graphProd G₁ G₂).distanceMatrix ℝ).submatrix Sum.inr Sum.inr
    let claimed₂₂ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℝ :=
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ G₂.distanceMatrix ℝ +
        (2 • (SimpleGraph.allOnesMatrix (Fin 2) ℝ - 1) + G₁.distanceMatrix ℝ) ⊗ₖ
          SimpleGraph.allOnesMatrix (Fin 4) ℝ
    actual₂₂ (0, 0) (0, 3) = 2 ∧ claimed₂₂ (0, 0) (0, 3) = 3 ∧ actual₂₂ ≠ claimed₂₂ := by
  intro G₁ G₂ actual₂₂ claimed₂₂
  have hna : ¬ G₂.Adj (0 : Fin 4) 3 := by simp [G₂, SimpleGraph.pathGraph_adj]
  have hact : actual₂₂ (0, 0) (0, 3) = 2 := by
    dsimp only [actual₂₂]
    rw [Matrix.submatrix_apply, SimpleGraph.distanceMatrix_apply,
      dist_graphProd_inr_inr G₂ SimpleGraph.connected_top]
    simp [hna]
  have hclm : claimed₂₂ (0, 0) (0, 3) = 3 := by
    have hd03 : G₂.dist 0 3 = 3 := by simp [G₂]
    simp only [claimed₂₂, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
      SimpleGraph.distanceMatrix_apply, hd03, Matrix.smul_apply, Matrix.sub_apply,
      SimpleGraph.allOnesMatrix_apply, sub_self, smul_zero, SimpleGraph.dist_self, Nat.cast_zero,
      zero_mul, add_zero, one_mul]
    norm_num
  refine ⟨hact, hclm, fun heq ↦ ?_⟩
  have hpt := congrFun (congrFun heq (0, 0)) (0, 3)
  rw [hact, hclm] at hpt
  norm_num at hpt

end DistanceMatrixBlocks

/-! ### 2. Counterexample to the Proof-Line Wiener Formula (`main.tex` line 299) -/

section WienerProofLine

/-- Counterexample showing that `4 n₂ W(G₁)` cannot replace `4 n₂² W(G₁)` in the product Wiener
index formula: on `K₂ ⊛ K₂`, the actual Wiener index is `46` whereas substituting `4 n₂ W(K₂)`
gives `38`. -/
theorem not_wienerIndex_proof_line_complete_two_two :
    wienerIndex (graphProd (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2))) = 46 ∧
      4 * Fintype.card (Fin 2) * wienerIndex (⊤ : SimpleGraph (Fin 2)) +
          Fintype.card (Fin 2) * wienerIndex (⊤ : SimpleGraph (Fin 2)) +
          Fintype.card (Fin 2) * Fintype.card (Fin 2) *
            (2 * Fintype.card (Fin 2) * Fintype.card (Fin 2) - 1) = 38 ∧
      wienerIndex (graphProd (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2))) ≠
        4 * Fintype.card (Fin 2) * wienerIndex (⊤ : SimpleGraph (Fin 2)) +
          Fintype.card (Fin 2) * wienerIndex (⊤ : SimpleGraph (Fin 2)) +
          Fintype.card (Fin 2) * Fintype.card (Fin 2) *
            (2 * Fintype.card (Fin 2) * Fintype.card (Fin 2) - 1) := by
  have hdiam : (⊤ : SimpleGraph (Fin 2)).ediam ≤ 2 :=
    SimpleGraph.ediam_le_iff.mpr fun u v ↦ by
      by_cases huv : u = v
      · subst huv; simp
      · exact (SimpleGraph.edist_le (SimpleGraph.Walk.cons (G := (⊤ : SimpleGraph (Fin 2)))
          huv .nil)).trans (by norm_num)
  have hW :
      wienerIndex (graphProd (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2))) = 46 := by
    rw [wienerIndex_graphProd_eq_of_ediam_le_two SimpleGraph.connected_top hdiam, wienerIndex_top]
    simp only [Fintype.card_fin]; decide
  have hline :
      4 * Fintype.card (Fin 2) * wienerIndex (⊤ : SimpleGraph (Fin 2)) +
          Fintype.card (Fin 2) * wienerIndex (⊤ : SimpleGraph (Fin 2)) +
          Fintype.card (Fin 2) * Fintype.card (Fin 2) *
            (2 * Fintype.card (Fin 2) * Fintype.card (Fin 2) - 1) = 38 := by
    rw [wienerIndex_top]
    simp only [Fintype.card_fin]
  exact ⟨hW, hline, by rw [hW, hline]; decide⟩

end WienerProofLine

/-! ### 3. Counterexamples to Theorem `\label{Th4}` and Theorem 4.5 Without Regularity -/

section IntegralCounterexamples

private lemma path_three_deg :
    (SimpleGraph.pathGraph 3).degree 0 = 1 ∧ (SimpleGraph.pathGraph 3).degree 1 = 2 ∧
      (SimpleGraph.pathGraph 3).degree 2 = 1 := by
  have hdeg : ∀ v : Fin 3, (SimpleGraph.pathGraph 3).degree v =
      #(Finset.univ.filter fun w : Fin 3 ↦ (SimpleGraph.pathGraph 3).Adj v w) := fun v ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  simp only [hdeg, SimpleGraph.pathGraph_adj]
  decide

private lemma ratFunc_X_sub_nat_ne_zero (n : ℕ) :
    (RatFunc.X : RatFunc ℝ) - (n : RatFunc ℝ) ≠ 0 := by
  simpa [RatFunc.algebraMap_eq_C] using ratFunc_X_sub_C_ne_zero (n : ℝ)

/-- The $3$-vertex path `P₃ = SimpleGraph.pathGraph 3` is not regular. -/
theorem not_isRegularOfDegree_path_three :
    ¬ ∃ r : ℕ, (SimpleGraph.pathGraph 3).IsRegularOfDegree r := by
  rintro ⟨r, hr⟩
  have h0 : r = (SimpleGraph.pathGraph 3).degree 0 := (hr 0).symm
  have h1 : r = (SimpleGraph.pathGraph 3).degree 1 := (hr 1).symm
  have ⟨hd0, hd1, _⟩ := path_three_deg
  omega

/-- The signless Laplacian characteristic polynomial of `P₃ = SimpleGraph.pathGraph 3` is
`X * (X - 1) * (X - 3)`. -/
theorem charpoly_signlessLapMatrix_path_three :
    ((SimpleGraph.pathGraph 3).signlessLapMatrix ℝ).charpoly =
      Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 3) := by
  let Q : Matrix (Fin 3) (Fin 3) ℤ := (SimpleGraph.pathGraph 3).signlessLapMatrix ℤ
  have hQ : Q = Matrix.of fun i j : Fin 3 ↦
      if i = j then (if i = 1 then 2 else 1)
      else if (SimpleGraph.pathGraph 3).Adj i j then 1 else 0 := by
    ext i j
    have hd : ∀ v : Fin 3, (SimpleGraph.pathGraph 3).degree v = if v = 1 then 2 else 1 := fun v ↦ by
      fin_cases v <;> simp [path_three_deg]
    by_cases hij : i = j
    · subst hij
      simp [Q, SimpleGraph.signlessLapMatrix_def, SimpleGraph.degMatrix, hd]
    · by_cases hadj : (SimpleGraph.pathGraph 3).Adj i j <;>
        simp [Q, SimpleGraph.signlessLapMatrix_def, SimpleGraph.degMatrix, hij, hadj]
  have hZ : Q.charpoly = Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 3) := by
    rw [Matrix.charpoly, hQ, Matrix.det_fin_three]
    simp only [Matrix.charmatrix_apply, Matrix.of_apply, SimpleGraph.pathGraph_adj]
    norm_num
    ring
  have hQeq : (SimpleGraph.pathGraph 3).signlessLapMatrix ℤ = Q := rfl
  rw [← map_signlessLapMatrix_ringHom (SimpleGraph.pathGraph 3) (Int.castRingHom ℝ),
    Matrix.charpoly_map, hQeq, hZ]
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
    Polynomial.map_ofNat]

/-- The $3$-vertex path `P₃ = SimpleGraph.pathGraph 3` is signless Laplacian integral (with
eigenvalues `0, 1, 3`). -/
theorem isSignlessLaplacianIntegral_path_three :
    IsSignlessLaplacianIntegral (SimpleGraph.pathGraph 3) := by
  rw [isSignlessLaplacianIntegral_iff_aeval_charpoly]
  intro x hx
  simp only [charpoly_signlessLapMatrix_path_three, map_mul, map_sub, Polynomial.aeval_X,
    map_one, map_ofNat] at hx
  rcases mul_eq_zero.mp hx with h01 | h3
  · rcases mul_eq_zero.mp h01 with h0 | h1
    · exact ⟨0, by simpa using h0⟩
    · exact ⟨1, by push_cast; linarith⟩
  · exact ⟨3, by push_cast; linarith⟩

private lemma charpoly_signlessLapMatrix_top_two :
    ((⊤ : SimpleGraph (Fin 2)).signlessLapMatrix ℝ).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C 2) := by
  have hM : (⊤ : SimpleGraph (Fin 2)).signlessLapMatrix ℤ =
      Matrix.of fun _ _ : Fin 2 ↦ 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hZ : ((⊤ : SimpleGraph (Fin 2)).signlessLapMatrix ℤ).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C 2) := by
    rw [hM, Matrix.charpoly_fin_two]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Fin.sum_univ_two,
      Matrix.det_fin_two, one_mul, sub_self, Polynomial.C_0, add_zero]
    rw [show (1 : ℤ) + 1 = 2 by rfl]
    ring
  rw [← map_signlessLapMatrix_ringHom (⊤ : SimpleGraph (Fin 2)) (Int.castRingHom ℝ),
    Matrix.charpoly_map, hZ, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, eq_intCast, Int.cast_ofNat]

/-- Exact signless Laplacian characteristic polynomial of `P₃ ⊛ K₂`:
`(X - 6)^2 * (X - 4)^2 * (X - 2)^4 * (X^2 - 12 X + 28) * (X^2 - 6 X + 4)`. -/
theorem charpoly_signlessLapMatrix_graphProd_path_three_top_two :
    ((graphProd (SimpleGraph.pathGraph 3) (⊤ : SimpleGraph (Fin 2))).signlessLapMatrix ℝ).charpoly =
      (Polynomial.X - 6) ^ 2 * (Polynomial.X - 4) ^ 2 * (Polynomial.X - 2) ^ 4 *
        (Polynomial.X ^ 2 - 12 * Polynomial.X + 28) *
        (Polynomial.X ^ 2 - 6 * Polynomial.X + 4) := by
  let G₁ := SimpleGraph.pathGraph 3
  let G₂ : SimpleGraph (Fin 2) := ⊤
  let c : ℝ →+* RatFunc ℝ := algebraMap ℝ (RatFunc ℝ)
  let χ : RatFunc ℝ := matrixCoronalShift (G₂.signlessLapMatrix ℝ) 2
  let S₁ : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) (RatFunc ℝ) :=
    (RatFunc.X : RatFunc ℝ) • 1 -
      ((G₁.degMatrix ℝ + 1).map c) ⊗ₖ ((2 : RatFunc ℝ) • (1 : Matrix (Fin 2) (Fin 2) (RatFunc ℝ))) -
      (G₁.adjMatrix ℝ).map c ⊗ₖ SimpleGraph.allOnesMatrix (Fin 2) (RatFunc ℝ)
  let S₂ : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) (RatFunc ℝ) :=
    -((1 : Matrix (Fin 3) (Fin 3) (RatFunc ℝ)) ⊗ₖ SimpleGraph.allOnesMatrix (Fin 2) (RatFunc ℝ))
  let B : Matrix (Fin 2) (Fin 2) (RatFunc ℝ) :=
    ((RatFunc.X : RatFunc ℝ) - 2) • 1 - (G₂.signlessLapMatrix ℝ).map c
  let S₄ : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) (RatFunc ℝ) :=
    (1 : Matrix (Fin 3) (Fin 3) (RatFunc ℝ)) ⊗ₖ B
  have hblock :
      (RatFunc.X : RatFunc ℝ) •
            (1 : Matrix ((Fin 3 × Fin 2) ⊕ (Fin 3 × Fin 2))
              ((Fin 3 × Fin 2) ⊕ (Fin 3 × Fin 2)) (RatFunc ℝ)) -
          ((graphProd G₁ G₂).signlessLapMatrix ℝ).map c =
        Matrix.fromBlocks S₁ S₂ S₂ S₄ := by
    rw [signlessLapMatrix_graphProd G₁ G₂ ℝ]
    ext (⟨u₁, w₁⟩ | ⟨u₁, w₁⟩) (⟨u₂, w₂⟩ | ⟨u₂, w₂⟩)
    · by_cases hu : u₁ = u₂ <;> by_cases hw : w₁ = w₂ <;>
        simp [S₁, hu, hw, c, RatFunc.algebraMap_eq_C, map_ofNat, Matrix.kroneckerMap_apply]; ring
    · by_cases hu : u₁ = u₂ <;> simp [S₂, hu]
    · by_cases hu : u₁ = u₂ <;> simp [S₂, hu]
    · by_cases hu : u₁ = u₂ <;> by_cases hw : w₁ = w₂ <;>
        simp [S₄, B, hu, hw, c, RatFunc.algebraMap_eq_C, map_ofNat, Matrix.kroneckerMap_apply]; ring
  have hB : IsUnit B.det := by
    have h2 : (RatFunc.X : RatFunc ℝ) - 2 = RatFunc.X - c (Fintype.card (Fin 2) : ℝ) := by
      simp [c, RatFunc.algebraMap_eq_C, map_ofNat]
    rw [show B = ((RatFunc.X : RatFunc ℝ) - c (Fintype.card (Fin 2) : ℝ)) • 1 -
        (G₂.signlessLapMatrix ℝ).map c from by rw [← h2]]
    exact isUnit_det_X_sub_smul_sub_map (G₂.signlessLapMatrix ℝ) (Fintype.card (Fin 2) : ℝ)
  have hS₄ : IsUnit S₄.det := by
    rw [kronecker_det, Matrix.det_one, one_pow, one_mul]
    exact hB.pow _
  have hB_det : B.det = ((RatFunc.X : RatFunc ℝ) - 2) * ((RatFunc.X : RatFunc ℝ) - 4) := by
    have hchK₂ : (G₂.signlessLapMatrix ℝ).charpoly =
        Polynomial.X * (Polynomial.X - Polynomial.C 2) :=
      charpoly_signlessLapMatrix_top_two
    have hdet := det_X_sub_smul_sub_map (G₂.signlessLapMatrix ℝ) 2
    rw [hchK₂, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.C_comp] at hdet
    have hc2 : c 2 = 2 := by simp [c, RatFunc.algebraMap_eq_C, map_ofNat]
    have hB' : B = ((RatFunc.X : RatFunc ℝ) - c 2) • 1 - (G₂.signlessLapMatrix ℝ).map c := by
      rw [hc2]
    rw [hB', hdet]
    simp only [map_mul, map_sub, RatFunc.algebraMap_X, map_ofNat]
    ring
  have hS₄_det : S₄.det = (((RatFunc.X : RatFunc ℝ) - 2) * ((RatFunc.X : RatFunc ℝ) - 4)) ^ 3 := by
    rw [kronecker_det, Matrix.det_one, one_pow, one_mul, hB_det, Fintype.card_fin]
  have hχ : χ = 2 / ((RatFunc.X : RatFunc ℝ) - 4) := by
    have hreg₂ : G₂.IsRegularOfDegree 1 := fun v ↦ by fin_cases v <;> decide
    have hs := signlessLapCoronalShift_of_isRegularOfDegree hreg₂ 2
    simp only [Fintype.card_fin, Nat.cast_ofNat, Nat.cast_one, mul_one, RatFunc.algebraMap_eq_C,
      map_ofNat] at hs
    rw [show χ = matrixCoronalShift (G₂.signlessLapMatrix ℝ) 2 from rfl, hs]
    ring
  have hschur_inv :
      S₂ * S₄⁻¹ * S₂ =
        (χ • (1 : Matrix (Fin 3) (Fin 3) (RatFunc ℝ))) ⊗ₖ
          SimpleGraph.allOnesMatrix (Fin 2) (RatFunc ℝ) := by
    have h1 : (1 : Matrix (Fin 3) (Fin 3) (RatFunc ℝ))⁻¹ = 1 := Matrix.inv_eq_right_inv (by simp)
    simp only [S₂, S₄, Matrix.neg_mul, Matrix.mul_neg, neg_neg, kronecker_inv, h1,
      kronecker_allOnesMatrix_mul_kronecker_mul]
    have hcor : (∑ i : Fin 2, ∑ j : Fin 2, B⁻¹ i j) = χ := by
      simp [χ, matrixCoronalShift_def, matrixCoronalAt_def, B, c, RatFunc.algebraMap_eq_C,
        map_ofNat]
    rw [hcor, Matrix.kronecker_smul, Matrix.smul_kronecker]
  let M : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) (RatFunc ℝ) := S₁ - S₂ * S₄⁻¹ * S₂
  have hM :
      M = (RatFunc.X : RatFunc ℝ) • 1 -
          ((G₁.degMatrix ℝ + 1).map c) ⊗ₖ
            ((2 : RatFunc ℝ) • (1 : Matrix (Fin 2) (Fin 2) (RatFunc ℝ))) -
          ((G₁.adjMatrix ℝ).map c + χ • 1) ⊗ₖ SimpleGraph.allOnesMatrix (Fin 2) (RatFunc ℝ) := by
    dsimp only [M]
    rw [hschur_inv]
    ext ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
    simp [S₁, Matrix.kroneckerMap_apply]
    ring
  let H₂ : Matrix (Fin 2) (Fin 2) (RatFunc ℝ) :=
    Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then -1 else 1
  let H₂inv : Matrix (Fin 2) (Fin 2) (RatFunc ℝ) := (2 : RatFunc ℝ)⁻¹ • H₂
  let P : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) (RatFunc ℝ) :=
    (1 : Matrix (Fin 3) (Fin 3) (RatFunc ℝ)) ⊗ₖ H₂
  let Qinv : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) (RatFunc ℝ) :=
    (1 : Matrix (Fin 3) (Fin 3) (RatFunc ℝ)) ⊗ₖ H₂inv
  have hH₂_mul : H₂inv * H₂ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H₂inv, H₂, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hQP : Qinv * P = 1 := by
    dsimp only [Qinv, P]
    rw [kronecker_mul_kronecker, mul_one, hH₂_mul]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    by_cases hi : i₁ = j₁ <;> by_cases hj : i₂ = j₂
    · subst hi; subst hj; simp
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
  have hH₂_ones : H₂inv * SimpleGraph.allOnesMatrix (Fin 2) (RatFunc ℝ) * H₂ =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (2 : RatFunc ℝ) else 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H₂inv, H₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hM_conj :
      Qinv * M * P =
        (RatFunc.X : RatFunc ℝ) • 1 -
          ((G₁.degMatrix ℝ + 1).map c) ⊗ₖ
            ((2 : RatFunc ℝ) • (1 : Matrix (Fin 2) (Fin 2) (RatFunc ℝ))) -
          ((G₁.adjMatrix ℝ).map c + χ • 1) ⊗ₖ
            (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (2 : RatFunc ℝ) else 0) := by
    have hx : Qinv * ((RatFunc.X : RatFunc ℝ) • 1) * P = (RatFunc.X : RatFunc ℝ) • 1 := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQP]
    have hd :
        Qinv * (((G₁.degMatrix ℝ + 1).map c) ⊗ₖ
            ((2 : RatFunc ℝ) • (1 : Matrix (Fin 2) (Fin 2) (RatFunc ℝ)))) * P =
          ((G₁.degMatrix ℝ + 1).map c) ⊗ₖ
            ((2 : RatFunc ℝ) • (1 : Matrix (Fin 2) (Fin 2) (RatFunc ℝ))) := by
      dsimp only [Qinv, P]
      rw [kronecker_mul_kronecker, kronecker_mul_kronecker, one_mul, mul_one, Matrix.mul_smul,
        Matrix.mul_one, Matrix.smul_mul, hH₂_mul]
    have ha :
        Qinv * (((G₁.adjMatrix ℝ).map c + χ • 1) ⊗ₖ
            SimpleGraph.allOnesMatrix (Fin 2) (RatFunc ℝ)) * P =
          ((G₁.adjMatrix ℝ).map c + χ • 1) ⊗ₖ
            (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (2 : RatFunc ℝ) else 0) := by
      dsimp only [Qinv, P]
      rw [kronecker_mul_kronecker, kronecker_mul_kronecker, one_mul, mul_one, hH₂_ones]
    rw [hM, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, hx, hd, ha]
  have hdeg0 : G₁.degree 0 = 1 := path_three_deg.1
  have hdeg1 : G₁.degree 1 = 2 := path_three_deg.2.1
  have hdeg2 : G₁.degree 2 = 1 := path_three_deg.2.2
  let e : (Fin 3 × Fin 2) ≃ Fin 3 ⊕ Fin 3 :=
    ⟨fun p ↦ if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1,
     fun s ↦ match s with | .inl u => (u, 0) | .inr u => (u, 1),
     fun ⟨u, w⟩ ↦ by fin_cases w <;> rfl,
     fun s ↦ by rcases s with u | u <;> rfl⟩
  let B₀ : Matrix (Fin 3) (Fin 3) (RatFunc ℝ) :=
    Matrix.of fun i j : Fin 3 ↦
      if i = j then (RatFunc.X : RatFunc ℝ) - (if i = 1 then 6 else 4) - 2 * χ
      else if G₁.Adj i j then -2 else 0
  let B₁ : Matrix (Fin 3) (Fin 3) (RatFunc ℝ) :=
    Matrix.of fun i j : Fin 3 ↦
      if i = j then (RatFunc.X : RatFunc ℝ) - (if i = 1 then 6 else 4) else 0
  have hreind : (Qinv * M * P).reindex e e = Matrix.fromBlocks B₀ 0 0 B₁ := by
    ext (i | i) (j | j)
    · fin_cases i <;> fin_cases j <;>
        simp [e, hM_conj, B₀, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, G₁,
          SimpleGraph.pathGraph_adj, hdeg0, hdeg1, hdeg2, c, RatFunc.algebraMap_eq_C,
          map_ofNat] <;> norm_num <;> ring
    · simp [e, hM_conj]
    · simp [e, hM_conj]
    · fin_cases i <;> fin_cases j <;>
        simp [e, hM_conj, B₁, SimpleGraph.degMatrix, hdeg0, hdeg1, hdeg2, c,
          RatFunc.algebraMap_eq_C, map_ofNat] <;> norm_num
  have hdetM : M.det = B₀.det * B₁.det := by
    have hqmp : (Qinv * M * P).det = M.det := by
      rw [Matrix.det_mul, Matrix.det_mul]
      calc Qinv.det * M.det * P.det = (Qinv.det * P.det) * M.det := by ring
        _ = (Qinv * P).det * M.det := by rw [← Matrix.det_mul]
        _ = M.det := by rw [hQP, Matrix.det_one, one_mul]
    rw [← hqmp, ← Matrix.det_reindex_self e, hreind, Matrix.det_fromBlocks_zero₂₁]
  have hB₁_det : B₁.det = ((RatFunc.X : RatFunc ℝ) - 4) ^ 2 * ((RatFunc.X : RatFunc ℝ) - 6) := by
    rw [Matrix.det_fin_three]
    simp only [B₁, Matrix.of_apply]
    norm_num
    ring
  have hB₀_det :
      (((RatFunc.X : RatFunc ℝ) - 4) ^ 3 * B₀.det) =
        ((RatFunc.X : RatFunc ℝ) - 2) * ((RatFunc.X : RatFunc ℝ) - 6) *
          ((RatFunc.X : RatFunc ℝ) ^ 2 - 12 * (RatFunc.X : RatFunc ℝ) + 28) *
          ((RatFunc.X : RatFunc ℝ) ^ 2 - 6 * (RatFunc.X : RatFunc ℝ) + 4) := by
    have hne4 : (RatFunc.X : RatFunc ℝ) - 4 ≠ 0 := ratFunc_X_sub_nat_ne_zero 4
    rw [Matrix.det_fin_three]
    simp only [B₀, Matrix.of_apply, G₁, SimpleGraph.pathGraph_adj]
    norm_num
    rw [hχ]
    field_simp [hne4]
    ring
  apply FaithfulSMul.algebraMap_injective ℝ[X] (RatFunc ℝ)
  have hlhs :
      algebraMap ℝ[X] (RatFunc ℝ) ((graphProd G₁ G₂).signlessLapMatrix ℝ).charpoly =
        S₄.det * M.det := by
    rw [← det_X_smul_sub_map, hblock]
    exact det_fromBlocks_of_isUnit_det₂₂ S₁ S₂ S₂ S₄ hS₄
  rw [hlhs, hS₄_det, hdetM, hB₁_det]
  have hfac :
      (((RatFunc.X : RatFunc ℝ) - 2) * ((RatFunc.X : RatFunc ℝ) - 4)) ^ 3 *
          (B₀.det * (((RatFunc.X : RatFunc ℝ) - 4) ^ 2 * ((RatFunc.X : RatFunc ℝ) - 6))) =
        ((RatFunc.X : RatFunc ℝ) - 2) ^ 3 * ((RatFunc.X : RatFunc ℝ) - 4) ^ 2 *
          ((RatFunc.X : RatFunc ℝ) - 6) * (((RatFunc.X : RatFunc ℝ) - 4) ^ 3 * B₀.det) := by ring
  rw [hfac, hB₀_det]
  simp only [map_mul, map_pow, map_add, map_sub, RatFunc.algebraMap_X, map_ofNat]
  ring

/-- Counterexample showing the signless Laplacian product characteristic-polynomial formula fails
when `G₁` is not regular, even when both `G₁ = P₃` and `G₂ = K₂` are signless Laplacian integral
(and `G₂` is `1`-regular): `P₃ ⊛ K₂` is not `Q`-integral, no scalar `c : ℝ` satisfies the factored
identity, and `(X - 2(r₁ + 1))^3` fails to divide the charpoly for every `r₁ ≥ 1`. -/
theorem not_charpoly_signlessLapMatrix_graphProd_path_three_top_two :
    let G₁ : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
    let G₂ : SimpleGraph (Fin 2) := ⊤
    (¬ ∃ r : ℕ, G₁.IsRegularOfDegree r) ∧
      IsSignlessLaplacianIntegral G₁ ∧
      IsSignlessLaplacianIntegral G₂ ∧
      ¬ IsSignlessLaplacianIntegral (graphProd G₁ G₂) ∧
      (∀ c : ℝ,
        ((graphProd G₁ G₂).signlessLapMatrix ℝ).charpoly ≠
          (Polynomial.X - Polynomial.C c) ^ (Fintype.card (Fin 3) * (Fintype.card (Fin 2) - 1)) *
            (∏ j : Fin (Fintype.card (Fin 2) - 1),
              (Polynomial.X - Polynomial.C ((Fintype.card (Fin 2) : ℝ) +
                signlessLapEigenvalues₀ G₂ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩))) ^
              Fintype.card (Fin 3) *
            ∏ u : Fin 3, ((Polynomial.X - Polynomial.C ((Fintype.card (Fin 2) : ℝ) + 2 * (1 : ℕ))) *
              (Polynomial.X - Polynomial.C ((Fintype.card (Fin 2) : ℝ) *
                (1 + signlessLapEigenvalues G₁ u))) -
              Polynomial.C ((Fintype.card (Fin 2) : ℝ) ^ 2))) ∧
      (∀ r₁ : ℕ, 1 ≤ r₁ →
        ¬ (Polynomial.X - Polynomial.C (2 * ((r₁ : ℝ) + 1))) ^ 3 ∣
          ((graphProd G₁ G₂).signlessLapMatrix ℝ).charpoly) := by
  intro G₁ G₂
  have hchK₂ : (G₂.signlessLapMatrix ℝ).charpoly = Polynomial.X * (Polynomial.X - 2) := by
    simpa [map_ofNat] using charpoly_signlessLapMatrix_top_two
  have hQ₂ : IsSignlessLaplacianIntegral G₂ := by
    rw [isSignlessLaplacianIntegral_iff_aeval_charpoly]
    intro x hx
    simp only [hchK₂, map_mul, map_sub, Polynomial.aeval_X, map_ofNat] at hx
    rcases mul_eq_zero.mp hx with h0 | h2
    · exact ⟨0, by simpa using h0⟩
    · exact ⟨2, by push_cast; linarith⟩
  have hnot_int : ¬ IsSignlessLaplacianIntegral (graphProd G₁ G₂) := by
    rw [isSignlessLaplacianIntegral_iff_aeval_charpoly]
    intro h
    have hroot : Polynomial.aeval (3 + Real.sqrt 5)
        ((graphProd G₁ G₂).signlessLapMatrix ℝ).charpoly = 0 := by
      rw [charpoly_signlessLapMatrix_graphProd_path_three_top_two]
      simp only [map_mul, map_pow, map_add, map_sub, Polynomial.aeval_X, map_ofNat]
      have hsq : (3 + Real.sqrt 5) ^ 2 - 6 * (3 + Real.sqrt 5) + 4 = 0 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      rw [hsq, mul_zero]
    obtain ⟨k, hk⟩ := h (3 + Real.sqrt 5) hroot
    have hsq : Real.sqrt 5 = ((k - 3 : ℤ) : ℝ) := by push_cast; linarith
    have hsqz : (k - 3) ^ 2 = (5 : ℤ) := by
      exact_mod_cast (by rw [Int.cast_pow, ← hsq, Real.sq_sqrt (by norm_num)] :
        (((k - 3 : ℤ) ^ 2 : ℤ) : ℝ) = 5)
    have hlt : (k - 3) ^ 2 < (3 : ℤ) ^ 2 := by linarith
    have hlo : -2 ≤ k - 3 := by nlinarith
    have hhi : k - 3 ≤ 2 := by nlinarith
    interval_cases h : (k - 3) <;> norm_num at hsqz
  have hnot_eq :
      ∀ c : ℝ,
        ((graphProd G₁ G₂).signlessLapMatrix ℝ).charpoly ≠
          (Polynomial.X - Polynomial.C c) ^ (Fintype.card (Fin 3) * (Fintype.card (Fin 2) - 1)) *
            (∏ j : Fin (Fintype.card (Fin 2) - 1),
              (Polynomial.X - Polynomial.C ((Fintype.card (Fin 2) : ℝ) +
                signlessLapEigenvalues₀ G₂ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩))) ^
              Fintype.card (Fin 3) *
            ∏ u : Fin 3, ((Polynomial.X - Polynomial.C ((Fintype.card (Fin 2) : ℝ) + 2 * (1 : ℕ))) *
              (Polynomial.X - Polynomial.C ((Fintype.card (Fin 2) : ℝ) *
                (1 + signlessLapEigenvalues G₁ u))) -
              Polynomial.C ((Fintype.card (Fin 2) : ℝ) ^ 2)) := by
    intro c heq
    have hreg₂ : G₂.IsRegularOfDegree 1 := fun v ↦ by fin_cases v <;> decide
    have hG₂_prod :
        (∏ j : Fin (Fintype.card (Fin 2) - 1),
            (Polynomial.X - Polynomial.C ((Fintype.card (Fin 2) : ℝ) +
              signlessLapEigenvalues₀ G₂ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩))) =
          Polynomial.X - 2 := by
      have huniv : (Finset.univ : Finset (Fin (Fintype.card (Fin 2) - 1))) = {⟨0, by simp⟩} := by
        ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
        have := j.2; simp only [Fintype.card_fin] at this; omega
      have hK₂_eig1 : signlessLapEigenvalues₀ G₂ ⟨1, by simp⟩ = 0 := by
        have hprod := charpoly_signlessLapMatrix_eq_prod_eigenvalues₀ G₂
        have hre :
            (∏ i : Fin (Fintype.card (Fin 2)),
                (Polynomial.X - Polynomial.C (signlessLapEigenvalues₀ G₂ i))) =
              ∏ i : Fin 2,
                (Polynomial.X - Polynomial.C (signlessLapEigenvalues₀ G₂
                  (finCongr (Fintype.card_fin 2).symm i))) :=
          Fintype.prod_equiv (finCongr (Fintype.card_fin 2)) _ _ fun _ ↦ rfl
        rw [hchK₂, hre, Fin.prod_univ_two] at hprod
        have h0 := signlessLapEigenvalues₀_zero_eq_of_isRegularOfDegree hreg₂
        simp only [Nat.cast_one, mul_one] at h0
        have heq₀ :
            (finCongr (Fintype.card_fin 2).symm 0 : Fin (Fintype.card (Fin 2))) = ⟨0, by simp⟩ :=
          rfl
        have heq₁ :
            (finCongr (Fintype.card_fin 2).symm 1 : Fin (Fintype.card (Fin 2))) = ⟨1, by simp⟩ :=
          rfl
        rw [heq₀, heq₁, h0] at hprod
        have hlin : Polynomial.X - Polynomial.C (signlessLapEigenvalues₀ G₂ ⟨1, by simp⟩) =
            Polynomial.X := by
          refine mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (2 : ℝ)) ?_
          simpa [mul_comm, map_ofNat] using hprod.symm
        have hev := congrArg (Polynomial.eval 0) hlin
        simpa using hev.symm
      rw [huniv, Finset.prod_singleton]
      simp [hK₂_eig1, map_ofNat]
    have hG₁_prod :
        (∏ u : Fin 3, ((Polynomial.X - 4) *
            (Polynomial.X - Polynomial.C (2 * (1 + signlessLapEigenvalues G₁ u))) - 4)) =
          (Polynomial.X ^ 2 - 6 * Polynomial.X + 4) * ((Polynomial.X - 6) * (Polynomial.X - 2)) *
            (Polynomial.X ^ 2 - 12 * Polynomial.X + 28) := by
      apply FaithfulSMul.algebraMap_injective ℝ[X] (RatFunc ℝ)
      let z : RatFunc ℝ :=
        ((RatFunc.X : RatFunc ℝ) ^ 2 - 6 * RatFunc.X + 4) / (2 * (RatFunc.X - 4))
      have hne4 : (RatFunc.X : RatFunc ℝ) - 4 ≠ 0 := ratFunc_X_sub_nat_ne_zero 4
      have hterm : ∀ u : Fin 3,
          algebraMap ℝ[X] (RatFunc ℝ) ((Polynomial.X - 4) *
            (Polynomial.X - Polynomial.C (2 * (1 + signlessLapEigenvalues G₁ u))) - 4) =
            (2 * ((RatFunc.X : RatFunc ℝ) - 4)) *
              (z - algebraMap ℝ (RatFunc ℝ) (signlessLapEigenvalues G₁ u)) := fun u ↦ by
        simp only [map_sub, map_mul, map_add, map_one, map_ofNat, RatFunc.algebraMap_X,
          RatFunc.algebraMap_C]
        dsimp only [z]
        field_simp [hne4]
        simp [RatFunc.algebraMap_eq_C]
        ring
      have hprod_eval :
          (∏ u : Fin 3, (z - algebraMap ℝ (RatFunc ℝ) (signlessLapEigenvalues G₁ u))) =
            z * (z - 1) * (z - 3) := by
        have hch := congrArg (Polynomial.aeval z) charpoly_signlessLapMatrix_path_three
        rw [charpoly_signlessLapMatrix_eq_prod] at hch
        simpa [G₁, signlessLapEigenvalues_def, map_prod, map_sub, map_mul, map_one,
          map_ofNat] using hch
      simp only [map_prod] at hterm ⊢
      rw [Finset.prod_congr rfl fun u _ ↦ hterm u, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, hprod_eval]
      simp only [map_mul, map_sub, map_add, map_pow, RatFunc.algebraMap_X, map_ofNat]
      dsimp only [z]
      field_simp [hne4]
      ring
    rw [hG₂_prod] at heq
    have hC4 : (Polynomial.C (4 : ℝ) : ℝ[X]) = 4 := map_ofNat Polynomial.C 4
    simp only [Fintype.card_fin, Nat.cast_ofNat, Nat.cast_one, mul_one,
      show (2 : ℝ) + 2 = 4 by norm_num, show (2 : ℝ) ^ 2 = 4 by norm_num, hC4] at heq
    rw [charpoly_signlessLapMatrix_graphProd_path_three_top_two, hG₁_prod] at heq
    change _ = (Polynomial.X - Polynomial.C c) ^ 3 * (Polynomial.X - 2) ^ 3 * _ at heq
    have hcomm :
        (Polynomial.X - Polynomial.C c) ^ 3 * (Polynomial.X - 2) ^ 3 *
            ((Polynomial.X ^ 2 - 6 * Polynomial.X + 4) * ((Polynomial.X - 6) * (Polynomial.X - 2)) *
              (Polynomial.X ^ 2 - 12 * Polynomial.X + 28)) =
          (Polynomial.X - Polynomial.C c) ^ 3 *
            ((Polynomial.X - 6) * (Polynomial.X - 2) ^ 4 *
              (Polynomial.X ^ 2 - 12 * Polynomial.X + 28) *
              (Polynomial.X ^ 2 - 6 * Polynomial.X + 4)) := by ring
    have hlhs_comm :
        ((Polynomial.X : ℝ[X]) - 6) ^ 2 * ((Polynomial.X : ℝ[X]) - 4) ^ 2 *
            ((Polynomial.X : ℝ[X]) - 2) ^ 4 *
            ((Polynomial.X : ℝ[X]) ^ 2 - 12 * Polynomial.X + 28) *
            ((Polynomial.X : ℝ[X]) ^ 2 - 6 * Polynomial.X + 4) =
          (((Polynomial.X : ℝ[X]) - 6) * ((Polynomial.X : ℝ[X]) - 4) ^ 2) *
            (((Polynomial.X : ℝ[X]) - 6) * ((Polynomial.X : ℝ[X]) - 2) ^ 4 *
              ((Polynomial.X : ℝ[X]) ^ 2 - 12 * Polynomial.X + 28) *
              ((Polynomial.X : ℝ[X]) ^ 2 - 6 * Polynomial.X + 4)) := by ring
    rw [hcomm, hlhs_comm] at heq
    have hnz :
        ((Polynomial.X - 6) * (Polynomial.X - 2) ^ 4 *
            (Polynomial.X ^ 2 - 12 * Polynomial.X + 28) *
            (Polynomial.X ^ 2 - 6 * Polynomial.X + 4) : ℝ[X]) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero 4 ?_)) ?_) ?_
      · simpa [map_ofNat] using Polynomial.X_sub_C_ne_zero (6 : ℝ)
      · simpa [map_ofNat] using Polynomial.X_sub_C_ne_zero (2 : ℝ)
      · intro h0; have := congrArg (Polynomial.eval 0) h0; norm_num at this
      · intro h0; have := congrArg (Polynomial.eval 0) h0; norm_num at this
    have hcub := mul_right_cancel₀ hnz heq
    have hc4 : c = 4 := by
      have he4 := congrArg (Polynomial.eval 4) hcub
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_ofNat, Polynomial.eval_C, sub_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero] at he4
      have : (4 - c) = 0 := eq_zero_of_pow_eq_zero he4.symm
      linarith
    have he6 := congrArg (Polynomial.eval 6) hcub
    rw [hc4] at he6
    norm_num at he6
  have hnot_dvd :
      ∀ r₁ : ℕ, 1 ≤ r₁ →
        ¬ (Polynomial.X - Polynomial.C (2 * ((r₁ : ℝ) + 1))) ^ 3 ∣
          ((graphProd G₁ G₂).signlessLapMatrix ℝ).charpoly := by
    intro r₁ hr₁ hdvd
    rw [charpoly_signlessLapMatrix_graphProd_path_three_top_two] at hdvd
    obtain ⟨q, hq⟩ := hdvd
    have heval_a :
        ((2 * ((r₁ : ℝ) + 1) - 6) ^ 2 * (2 * ((r₁ : ℝ) + 1) - 4) ^ 2 *
          (2 * ((r₁ : ℝ) + 1) - 2) ^ 4 *
          ((2 * ((r₁ : ℝ) + 1)) ^ 2 - 12 * (2 * ((r₁ : ℝ) + 1)) + 28) *
          ((2 * ((r₁ : ℝ) + 1)) ^ 2 - 6 * (2 * ((r₁ : ℝ) + 1)) + 4)) = 0 := by
      have ha := congrArg (Polynomial.eval (2 * ((r₁ : ℝ) + 1))) hq
      simpa using ha.symm
    have hr1_ge : (1 : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast hr₁
    have h2nz : (2 * ((r₁ : ℝ) + 1) - 2) ^ 4 ≠ 0 := pow_ne_zero 4 (by linarith)
    have hq1nz : (2 * ((r₁ : ℝ) + 1)) ^ 2 - 12 * (2 * ((r₁ : ℝ) + 1)) + 28 ≠ 0 := by
      intro hz
      have hsqR : (2 * ((r₁ : ℝ) + 1) - 6) ^ 2 = 8 := by linarith
      have hsq : ((2 * (r₁ : ℤ) + 2 - 6 : ℤ)) ^ 2 = 8 := by exact_mod_cast hsqR
      have hlo : -3 ≤ 2 * (r₁ : ℤ) + 2 - 6 := by nlinarith
      have hhi : 2 * (r₁ : ℤ) + 2 - 6 ≤ 3 := by nlinarith
      interval_cases h : (2 * (r₁ : ℤ) + 2 - 6) <;> norm_num at hsq
    have hq2nz : (2 * ((r₁ : ℝ) + 1)) ^ 2 - 6 * (2 * ((r₁ : ℝ) + 1)) + 4 ≠ 0 := by
      intro hz
      have hsqR : (2 * ((r₁ : ℝ) + 1) - 3) ^ 2 = 5 := by linarith
      have hsq : ((2 * (r₁ : ℤ) + 2 - 3 : ℤ)) ^ 2 = 5 := by exact_mod_cast hsqR
      have hlo : -2 ≤ 2 * (r₁ : ℤ) + 2 - 3 := by nlinarith
      have hhi : 2 * (r₁ : ℤ) + 2 - 3 ≤ 2 := by nlinarith
      interval_cases h : (2 * (r₁ : ℤ) + 2 - 3) <;> norm_num at hsq
    rcases mul_eq_zero.mp heval_a with h1234 | hq2
    · rcases mul_eq_zero.mp h1234 with h123 | hq1
      · rcases mul_eq_zero.mp h123 with h12 | h2
        · rcases mul_eq_zero.mp h12 with h6 | h4
          · have hr2 : (r₁ : ℝ) = 2 := by linarith [eq_zero_of_pow_eq_zero h6]
            have hC6 : (Polynomial.C (6 : ℝ) : ℝ[X]) = 6 := map_ofNat Polynomial.C 6
            have hdiv6 :
                ((Polynomial.X : ℝ[X]) - 6) ^ 3 ∣
                  ((Polynomial.X : ℝ[X]) - 6) ^ 2 *
                    (((Polynomial.X : ℝ[X]) - 4) ^ 2 * ((Polynomial.X : ℝ[X]) - 2) ^ 4 *
                      ((Polynomial.X : ℝ[X]) ^ 2 - 12 * Polynomial.X + 28) *
                      ((Polynomial.X : ℝ[X]) ^ 2 - 6 * Polynomial.X + 4)) := by
              refine ⟨q, ?_⟩
              rw [show (Polynomial.X - Polynomial.C (2 * ((r₁ : ℝ) + 1))) = Polynomial.X - 6 by
                rw [hr2, show (2 : ℝ) * (2 + 1) = 6 by norm_num, hC6]] at hq
              rw [← hq]; ring
            have h6nz : ((Polynomial.X : ℝ[X]) - 6) ^ 2 ≠ 0 := by
              rw [← hC6]
              exact pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero (6 : ℝ))
            have hd6 :
                ((Polynomial.X : ℝ[X]) - 6) ∣
                  (((Polynomial.X : ℝ[X]) - 4) ^ 2 * ((Polynomial.X : ℝ[X]) - 2) ^ 4 *
                    ((Polynomial.X : ℝ[X]) ^ 2 - 12 * Polynomial.X + 28) *
                    ((Polynomial.X : ℝ[X]) ^ 2 - 6 * Polynomial.X + 4)) := by
              rcases hdiv6 with ⟨k, hk⟩
              refine ⟨k, mul_left_cancel₀ h6nz ?_⟩
              calc ((Polynomial.X : ℝ[X]) - 6) ^ 2 *
                      (((Polynomial.X : ℝ[X]) - 4) ^ 2 * ((Polynomial.X : ℝ[X]) - 2) ^ 4 *
                        ((Polynomial.X : ℝ[X]) ^ 2 - 12 * Polynomial.X + 28) *
                        ((Polynomial.X : ℝ[X]) ^ 2 - 6 * Polynomial.X + 4))
                  = ((Polynomial.X : ℝ[X]) - 6) ^ 3 * k := hk
                _ = ((Polynomial.X : ℝ[X]) - 6) ^ 2 * (((Polynomial.X : ℝ[X]) - 6) * k) := by ring
            obtain ⟨k, hk⟩ := hd6
            have hev6 := congrArg (Polynomial.eval 6) hk
            simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
              Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_ofNat, sub_self,
              zero_mul] at hev6
            norm_num at hev6
          · have hr1' : (r₁ : ℝ) = 1 := by linarith [eq_zero_of_pow_eq_zero h4]
            have hC4 : (Polynomial.C (4 : ℝ) : ℝ[X]) = 4 := map_ofNat Polynomial.C 4
            have hdiv4 :
                ((Polynomial.X : ℝ[X]) - 4) ^ 3 ∣
                  ((Polynomial.X : ℝ[X]) - 4) ^ 2 *
                    (((Polynomial.X : ℝ[X]) - 6) ^ 2 * ((Polynomial.X : ℝ[X]) - 2) ^ 4 *
                      ((Polynomial.X : ℝ[X]) ^ 2 - 12 * Polynomial.X + 28) *
                      ((Polynomial.X : ℝ[X]) ^ 2 - 6 * Polynomial.X + 4)) := by
              refine ⟨q, ?_⟩
              rw [show (Polynomial.X - Polynomial.C (2 * ((r₁ : ℝ) + 1))) = Polynomial.X - 4 by
                rw [hr1', show (2 : ℝ) * (1 + 1) = 4 by norm_num, hC4]] at hq
              rw [← hq]; ring
            have h4nz : ((Polynomial.X : ℝ[X]) - 4) ^ 2 ≠ 0 := by
              rw [← hC4]
              exact pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero (4 : ℝ))
            have hd4 :
                ((Polynomial.X : ℝ[X]) - 4) ∣
                  (((Polynomial.X : ℝ[X]) - 6) ^ 2 * ((Polynomial.X : ℝ[X]) - 2) ^ 4 *
                    ((Polynomial.X : ℝ[X]) ^ 2 - 12 * Polynomial.X + 28) *
                    ((Polynomial.X : ℝ[X]) ^ 2 - 6 * Polynomial.X + 4)) := by
              rcases hdiv4 with ⟨k, hk⟩
              refine ⟨k, mul_left_cancel₀ h4nz ?_⟩
              calc ((Polynomial.X : ℝ[X]) - 4) ^ 2 *
                      (((Polynomial.X : ℝ[X]) - 6) ^ 2 * ((Polynomial.X : ℝ[X]) - 2) ^ 4 *
                        ((Polynomial.X : ℝ[X]) ^ 2 - 12 * Polynomial.X + 28) *
                        ((Polynomial.X : ℝ[X]) ^ 2 - 6 * Polynomial.X + 4))
                  = ((Polynomial.X : ℝ[X]) - 4) ^ 3 * k := hk
                _ = ((Polynomial.X : ℝ[X]) - 4) ^ 2 * (((Polynomial.X : ℝ[X]) - 4) * k) := by ring
            obtain ⟨k, hk⟩ := hd4
            have hev4 := congrArg (Polynomial.eval 4) hk
            simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
              Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_ofNat, sub_self,
              zero_mul] at hev4
            norm_num at hev4
        · exact h2nz h2
      · exact hq1nz hq1
    · exact hq2nz hq2
  exact ⟨not_isRegularOfDegree_path_three, isSignlessLaplacianIntegral_path_three, hQ₂, hnot_int,
    hnot_eq, hnot_dvd⟩

/-- Exact signless Laplacian coronal of the $3$-vertex path `P₃`:
`χ_{Q_{P₃}}(X) = (3 X - 1) / (X (X - 3))`. -/
theorem matrixCoronal_signlessLapMatrix_path_three :
    matrixCoronal ((SimpleGraph.pathGraph 3).signlessLapMatrix ℝ) =
      (3 * (RatFunc.X : RatFunc ℝ) - 1) / ((RatFunc.X : RatFunc ℝ) * (RatFunc.X - 3)) := by
  let M : Matrix (Fin 3) (Fin 3) (RatFunc ℝ) :=
    ((SimpleGraph.pathGraph 3).signlessLapMatrix ℝ).map (algebraMap ℝ (RatFunc ℝ))
  let A : Matrix (Fin 3) (Fin 3) (RatFunc ℝ) :=
    (RatFunc.X : RatFunc ℝ) • (1 : Matrix (Fin 3) (Fin 3) (RatFunc ℝ)) - M
  have hunit : IsUnit A.det :=
    isUnit_det_X_smul_sub_map ((SimpleGraph.pathGraph 3).signlessLapMatrix ℝ)
  let denom : RatFunc ℝ := (RatFunc.X : RatFunc ℝ) * ((RatFunc.X : RatFunc ℝ) - 3)
  have hX0 : (RatFunc.X : RatFunc ℝ) ≠ 0 := by simpa using ratFunc_X_sub_nat_ne_zero 0
  have hX3 : (RatFunc.X : RatFunc ℝ) - 3 ≠ 0 := ratFunc_X_sub_nat_ne_zero 3
  have hden0 : denom ≠ 0 := mul_ne_zero hX0 hX3
  let v : Fin 3 → RatFunc ℝ := fun i ↦
    if i = 1 then ((RatFunc.X : RatFunc ℝ) + 1) / denom else ((RatFunc.X : RatFunc ℝ) - 1) / denom
  have hdeg0 : (SimpleGraph.pathGraph 3).degree 0 = 1 := path_three_deg.1
  have hdeg1 : (SimpleGraph.pathGraph 3).degree 1 = 2 := path_three_deg.2.1
  have hdeg2 : (SimpleGraph.pathGraph 3).degree 2 = 1 := path_three_deg.2.2
  have hA :
      A = Matrix.of fun i j : Fin 3 ↦
        if i = j then (if i = 1 then (RatFunc.X : RatFunc ℝ) - 2 else (RatFunc.X : RatFunc ℝ) - 1)
        else if (SimpleGraph.pathGraph 3).Adj i j then -1 else 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, M, SimpleGraph.signlessLapMatrix_def, SimpleGraph.degMatrix,
        SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj, hdeg0, hdeg1, hdeg2,
        RatFunc.algebraMap_eq_C, map_ofNat]
  have hmul : A *ᵥ v = (1 : Fin 3 → RatFunc ℝ) := by
    ext i
    fin_cases i <;>
      (simp only [hA, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
          SimpleGraph.pathGraph_adj, Pi.one_apply, v];
        norm_num; field_simp [hden0]; ring)
  have hinv : A⁻¹ *ᵥ (1 : Fin 3 → RatFunc ℝ) = v := by
    calc A⁻¹ *ᵥ (1 : Fin 3 → RatFunc ℝ) = A⁻¹ *ᵥ (A *ᵥ v) := by rw [hmul]
      _ = (A⁻¹ * A) *ᵥ v := Matrix.mulVec_mulVec _ _ _
      _ = v := by rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  rw [matrixCoronal_def, matrixCoronalAt_eq_dotProduct]
  change (1 : Fin 3 → RatFunc ℝ) ⬝ᵥ (A⁻¹ *ᵥ (1 : Fin 3 → RatFunc ℝ)) = _
  rw [hinv]
  simp only [dotProduct, Fin.sum_univ_three, Pi.one_apply, one_mul, v]
  norm_num
  dsimp only [denom]
  field_simp [hX0, hX3]
  ring

/-- Shifted signless Laplacian coronal of `P₃` at `n₂ = 3`:
`χ_{Q_{P₃}}(X - 3) = (3 (X - 3) - 1) / ((X - 3) (X - 6))`. -/
theorem matrixCoronalShift_signlessLapMatrix_path_three :
    matrixCoronalShift ((SimpleGraph.pathGraph 3).signlessLapMatrix ℝ) 3 =
      (3 * ((RatFunc.X : RatFunc ℝ) - 3) - 1) /
        (((RatFunc.X : RatFunc ℝ) - 3) * ((RatFunc.X : RatFunc ℝ) - 6)) := by
  rw [← ratFuncShift_matrixCoronal, matrixCoronal_signlessLapMatrix_path_three]
  simp only [map_div₀, map_sub, map_mul, map_ofNat, ratFuncShift_X, RatFunc.algebraMap_eq_C,
    map_one]
  congr 1
  ring

/-- For non-regular `Q`-integral `P₃`, `matrixCoronalShift (P₃.signlessLapMatrix ℝ) 3` has two
distinct poles (`3` and `6`) and therefore never equals the regular coronal form `3 / (X - 3 - c)`
for any scalar `c : ℝ`. -/
theorem matrixCoronalShift_signlessLapMatrix_path_three_ne_regular_form (c : ℝ) :
    matrixCoronalShift ((SimpleGraph.pathGraph 3).signlessLapMatrix ℝ) 3 ≠
      (3 : RatFunc ℝ) / ((RatFunc.X : RatFunc ℝ) - 3 - RatFunc.C c) := by
  intro heq
  rw [matrixCoronalShift_signlessLapMatrix_path_three] at heq
  have hX3 : (RatFunc.X : RatFunc ℝ) - 3 ≠ 0 := ratFunc_X_sub_nat_ne_zero 3
  have hX6 : (RatFunc.X : RatFunc ℝ) - 6 ≠ 0 := ratFunc_X_sub_nat_ne_zero 6
  have hXc : (RatFunc.X : RatFunc ℝ) - 3 - RatFunc.C c ≠ 0 := by
    rw [show (RatFunc.X : RatFunc ℝ) - 3 - RatFunc.C c =
        RatFunc.X - algebraMap ℝ (RatFunc ℝ) (3 + c) by
      simp [RatFunc.algebraMap_eq_C, map_ofNat]; ring]
    exact ratFunc_X_sub_C_ne_zero (3 + c)
  have hcross :
      (3 * ((RatFunc.X : RatFunc ℝ) - 3) - 1) * ((RatFunc.X : RatFunc ℝ) - 3 - RatFunc.C c) =
        3 * (((RatFunc.X : RatFunc ℝ) - 3) * ((RatFunc.X : RatFunc ℝ) - 6)) := by
    rw [div_eq_div_iff (mul_ne_zero hX3 hX6) hXc] at heq
    exact heq
  have hpoly :
      (3 * (Polynomial.X - 3) - 1) * (Polynomial.X - 3 - Polynomial.C c) =
        3 * ((Polynomial.X - 3) * (Polynomial.X - 6)) := by
    apply FaithfulSMul.algebraMap_injective ℝ[X] (RatFunc ℝ)
    simpa [map_mul, map_sub, map_ofNat, RatFunc.algebraMap_X, RatFunc.algebraMap_C] using hcross
  have he3 := congrArg (Polynomial.eval 3) hpoly
  have he6 := congrArg (Polynomial.eval 6) hpoly
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_C, Polynomial.eval_one, sub_self, zero_mul, mul_zero] at he3 he6
  linarith

/-- On `K₁ ⊛ P₃` (where `G₂ = P₃` is non-regular and `Q`-integral), the coronal factor
`X - 3 - 3 ν₁₀ - 3 χ_{Q_{P₃}}(X - 3)` is a non-polynomial rational function with poles at `6` and
`3`, not a polynomial in `ℝ[X]`. -/
theorem not_exists_poly_theorem45_factor_complete_one_path_three :
    ¬ ∃ p : ℝ[X],
      algebraMap ℝ[X] (RatFunc ℝ) p =
        (RatFunc.X : RatFunc ℝ) - 3 -
          algebraMap ℝ (RatFunc ℝ) (3 * signlessLapEigenvalues (⊤ : SimpleGraph (Fin 1)) 0) -
          3 * matrixCoronalShift ((SimpleGraph.pathGraph 3).signlessLapMatrix ℝ) 3 := by
  rintro ⟨p, hp⟩
  have hnu : signlessLapEigenvalues (⊤ : SimpleGraph (Fin 1)) 0 = 0 := by
    have hae : Polynomial.aeval (signlessLapEigenvalues (⊤ : SimpleGraph (Fin 1)) 0)
        ((⊤ : SimpleGraph (Fin 1)).signlessLapMatrix ℝ).charpoly = 0 := by
      rw [charpoly_signlessLapMatrix_eq_prod, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp)
    have h0 : (⊤ : SimpleGraph (Fin 1)).signlessLapMatrix ℝ = 0 := by
      ext i j; fin_cases i; fin_cases j; simp
    rwa [h0, Matrix.charpoly_zero, Fintype.card_fin, pow_one, Polynomial.aeval_X] at hae
  rw [hnu, mul_zero, map_zero, sub_zero, matrixCoronalShift_signlessLapMatrix_path_three] at hp
  have hX3 : (RatFunc.X : RatFunc ℝ) - 3 ≠ 0 := ratFunc_X_sub_nat_ne_zero 3
  have hX6 : (RatFunc.X : RatFunc ℝ) - 6 ≠ 0 := ratFunc_X_sub_nat_ne_zero 6
  have hden : ((RatFunc.X : RatFunc ℝ) - 3) * ((RatFunc.X : RatFunc ℝ) - 6) ≠ 0 :=
    mul_ne_zero hX3 hX6
  have hmul := congrArg (· * (((RatFunc.X : RatFunc ℝ) - 3) * ((RatFunc.X : RatFunc ℝ) - 6))) hp
  have hsimp :
      ((RatFunc.X : RatFunc ℝ) - 3 -
          3 * ((3 * ((RatFunc.X : RatFunc ℝ) - 3) - 1) /
            (((RatFunc.X : RatFunc ℝ) - 3) * ((RatFunc.X : RatFunc ℝ) - 6)))) *
          (((RatFunc.X : RatFunc ℝ) - 3) * ((RatFunc.X : RatFunc ℝ) - 6)) =
        ((RatFunc.X : RatFunc ℝ) - 3) ^ 2 * ((RatFunc.X : RatFunc ℝ) - 6) -
          3 * (3 * ((RatFunc.X : RatFunc ℝ) - 3) - 1) := by
    field_simp [hden]
  rw [hsimp] at hmul
  have hpoly :
      p * ((Polynomial.X - 3) * (Polynomial.X - 6)) =
        (Polynomial.X - 3) ^ 2 * (Polynomial.X - 6) - 3 * (3 * (Polynomial.X - 3) - 1) := by
    apply FaithfulSMul.algebraMap_injective ℝ[X] (RatFunc ℝ)
    simpa [map_mul, map_sub, map_pow, map_ofNat, RatFunc.algebraMap_X] using hmul
  have he6 := congrArg (Polynomial.eval 6) hpoly
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_one, sub_self, mul_zero] at he6
  norm_num at he6

/-- On `K₂ ⊛ K₁`, the coronal factor `X - 1 - μ₁ᵤ - χ_{L_{K₁}}(X - 1)` is a non-polynomial
rational function with a simple pole at `n₂ = 1`, not a polynomial in `ℝ[X]`. -/
theorem not_exists_poly_theorem44_factor_complete_two_one (u : Fin 2) :
    ¬ ∃ p : ℝ[X],
      algebraMap ℝ[X] (RatFunc ℝ) p =
        (RatFunc.X : RatFunc ℝ) - 1 -
          algebraMap ℝ (RatFunc ℝ) (lapEigenvalues (⊤ : SimpleGraph (Fin 2)) u) -
          matrixCoronalShift ((⊤ : SimpleGraph (Fin 1)).lapMatrix ℝ) 1 := by
  rintro ⟨p, hp⟩
  rw [lapCoronalShift_eq] at hp
  simp only [Fintype.card_fin, Nat.cast_one, RatFunc.algebraMap_eq_C, map_one] at hp
  have hX1 : (RatFunc.X : RatFunc ℝ) - 1 ≠ 0 := by simpa using ratFunc_X_sub_nat_ne_zero 1
  have hmul := congrArg (· * ((RatFunc.X : RatFunc ℝ) - 1)) hp
  have hsimp :
      ((RatFunc.X : RatFunc ℝ) - 1 -
          RatFunc.C (lapEigenvalues (⊤ : SimpleGraph (Fin 2)) u) -
          (1 : RatFunc ℝ) / ((RatFunc.X : RatFunc ℝ) - 1)) *
          ((RatFunc.X : RatFunc ℝ) - 1) =
        ((RatFunc.X : RatFunc ℝ) - 1 -
          RatFunc.C (lapEigenvalues (⊤ : SimpleGraph (Fin 2)) u)) *
          ((RatFunc.X : RatFunc ℝ) - 1) - 1 := by
    field_simp [hX1]
  rw [hsimp] at hmul
  have hpoly :
      p * (Polynomial.X - 1) =
        (Polynomial.X - 1 - Polynomial.C (lapEigenvalues (⊤ : SimpleGraph (Fin 2)) u)) *
          (Polynomial.X - 1) - 1 := by
    apply FaithfulSMul.algebraMap_injective ℝ[X] (RatFunc ℝ)
    simpa [map_mul, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C] using hmul
  have he1 := congrArg (Polynomial.eval 1) hpoly
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_C, sub_self, mul_zero] at he1
  norm_num at he1

end IntegralCounterexamples

end Papers.arxiv_2410_13388
