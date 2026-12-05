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

public import Papers.arxiv_2410_13388.Cospectrality

/-!
# Laplacian and Signless Laplacian Spectra of the Joseph Graph Product

This module formalizes in Lean with standard axioms Subsections 3.2 and 3.3 of Bishal Sonar and
Ravi Srivastava, *A graph product and its Application* (`arXiv:2410.13388`):

1. **Laplacian spectrum of `graphProd` (Subsection 3.2)**:
   `charpoly_lapMatrix_graphProd_of_isRegularOfDegree_left` (without requiring regularity of
   `G₂`), the cleared-denominator polynomial identity `charpoly_lapMatrix_graphProd_poly`, the
   cancelled polynomial factorization `charpoly_lapMatrix_graphProd_eq`, the $n_2 = 1$ corona
   specialization `charpoly_lapMatrix_corona_of_isRegularOfDegree`, and both parts of the
   $L$-cospectrality corollary (`areLapCospectral_graphProd_left`,
   `areLapCospectral_graphProd_left_of_areCospectral`, `areLapCospectral_graphProd_right`,
   `areLapCospectral_graphProd_right'`).
2. **Signless Laplacian spectrum of `graphProd` (Subsection 3.3)**:
   `charpoly_signlessLapMatrix_graphProd_of_isRegularOfDegree_left`, the cleared-denominator
   polynomial identity `charpoly_signlessLapMatrix_graphProd_poly_of_isRegularOfDegree`, the
   cancelled polynomial factorization
   `charpoly_signlessLapMatrix_graphProd_eq_of_isRegularOfDegree`, the repaired $n_2 = 1$ corona
   formula `charpoly_signlessLapMatrix_corona_of_isRegularOfDegree`, the bipartite equality
   criterion `charpoly_signlessLapMatrix_graphProd_eq_lapMatrix_corona_of_isBipartite`, and both
   parts of the $Q$-cospectrality corollary (`areSignlessLapCospectral_graphProd_left`,
   `areSignlessLapCospectral_graphProd_left_of_areCospectral`,
   `areSignlessLapCospectral_graphProd_right`).

## Main declarations

**Laplacian spectra of `graphProd`**:
`Papers.arxiv_2410_13388.charpoly_lapMatrix_graphProd_of_isRegularOfDegree_left`,
`Papers.arxiv_2410_13388.charpoly_lapMatrix_graphProd_poly`,
`Papers.arxiv_2410_13388.charpoly_lapMatrix_graphProd_eq`,
`Papers.arxiv_2410_13388.charpoly_lapMatrix_corona_of_isRegularOfDegree`,
`Papers.arxiv_2410_13388.areLapCospectral_graphProd_left`,
`Papers.arxiv_2410_13388.areLapCospectral_graphProd_left_of_areCospectral`,
`Papers.arxiv_2410_13388.areLapCospectral_graphProd_right`,
`Papers.arxiv_2410_13388.areLapCospectral_graphProd_right'`.

**Signless Laplacian spectra of `graphProd`**:
`Papers.arxiv_2410_13388.charpoly_signlessLapMatrix_graphProd_of_isRegularOfDegree_left`,
`Papers.arxiv_2410_13388.charpoly_signlessLapMatrix_graphProd_poly_of_isRegularOfDegree`,
`Papers.arxiv_2410_13388.charpoly_signlessLapMatrix_graphProd_eq_of_isRegularOfDegree`,
`Papers.arxiv_2410_13388.charpoly_signlessLapMatrix_corona_of_isRegularOfDegree`,
`Papers.arxiv_2410_13388.charpoly_signlessLapMatrix_eq_lapMatrix_of_isBipartite`,
`Papers.arxiv_2410_13388.isBipartite_corona_of_unique`,
`Papers.arxiv_2410_13388.charpoly_signlessLapMatrix_graphProd_eq_lapMatrix_corona_of_isBipartite`,
`Papers.arxiv_2410_13388.areSignlessLapCospectral_graphProd_left`,
`Papers.arxiv_2410_13388.areSignlessLapCospectral_graphProd_left_of_areCospectral`,
`Papers.arxiv_2410_13388.areSignlessLapCospectral_graphProd_right`.

## Source correspondence

Corresponds to `main.tex` Subsections 3.2 and 3.3 (lines 125--225):
- `\label{Th3}` and `\label{Eqn4}` (lines 127--164):
  `charpoly_lapMatrix_graphProd_of_isRegularOfDegree_left`, `charpoly_lapMatrix_graphProd_poly`,
  `charpoly_lapMatrix_graphProd_eq`.
- `\label{C1}` (lines 166--178): `charpoly_lapMatrix_corona_of_isRegularOfDegree`.
- Unlabelled $L$-cospectrality corollary (lines 180--186):
  `areLapCospectral_graphProd_left`, `areLapCospectral_graphProd_left_of_areCospectral`,
  `areLapCospectral_graphProd_right`, `areLapCospectral_graphProd_right'`.
- `\label{Th4}` (lines 190--210):
  `charpoly_signlessLapMatrix_graphProd_of_isRegularOfDegree_left`,
  `charpoly_signlessLapMatrix_graphProd_poly_of_isRegularOfDegree`,
  `charpoly_signlessLapMatrix_graphProd_eq_of_isRegularOfDegree`.
- First unlabelled corollary in Subsection 3.3 (lines 211--216):
  `charpoly_signlessLapMatrix_corona_of_isRegularOfDegree`,
  `charpoly_signlessLapMatrix_graphProd_eq_lapMatrix_corona_of_isBipartite`.
- Second unlabelled $Q$-cospectrality corollary (lines 218--224):
  `areSignlessLapCospectral_graphProd_left`,
  `areSignlessLapCospectral_graphProd_left_of_areCospectral`,
  `areSignlessLapCospectral_graphProd_right`.

## Formalization Notes

See `Papers/arxiv_2410_13388/SpectralCounterexamples.lean` and `README.md#formalization-notes`
for the four Subsections 3.2--3.3 discrepancies and verified Lean counterexamples.
-/

public section

open scoped Finset Kronecker Matrix Polynomial

namespace Papers.arxiv_2410_13388

/-! ### 1. Laplacian Spectrum of `graphProd` and Corollaries -/

section LaplacianSpectrum

private lemma map_fromBlocks {m n R S : Type*} (A : Matrix m m R) (B : Matrix m n R)
    (C : Matrix n m R) (D : Matrix n n R) (f : R → S) :
    (Matrix.fromBlocks A B C D).map f =
      Matrix.fromBlocks (A.map f) (B.map f) (C.map f) (D.map f) := by
  ext (i | i) (j | j) <;> rfl

private lemma smul_fromBlocks_one {m n R : Type*} [DecidableEq m] [DecidableEq n] [Semiring R]
    (x : R) :
    x • (1 : Matrix (m ⊕ n) (m ⊕ n) R) =
      Matrix.fromBlocks (x • (1 : Matrix m m R)) 0 0 (x • (1 : Matrix n n R)) := by
  ext (i | i) (j | j)
  · by_cases hij : i = j <;> simp [hij]
  · simp
  · simp
  · by_cases hij : i = j <;> simp [hij]

private lemma inv_one_matrix {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] :
    (1 : Matrix n n R)⁻¹ = 1 :=
  Matrix.inv_eq_right_inv (by simp)

private lemma kronecker_schur_allOnesMatrix {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (M : Matrix V₂ V₂ ℝ) (d : ℝ) :
    ((1 : Matrix V₁ V₁ (RatFunc ℝ)) ⊗ₖ SimpleGraph.allOnesMatrix V₂ (RatFunc ℝ)) *
        ((1 : Matrix V₁ V₁ (RatFunc ℝ)) ⊗ₖ
          (((RatFunc.X : RatFunc ℝ) - algebraMap ℝ (RatFunc ℝ) d) •
              (1 : Matrix V₂ V₂ (RatFunc ℝ)) -
            M.map (algebraMap ℝ (RatFunc ℝ))))⁻¹ *
        ((1 : Matrix V₁ V₁ (RatFunc ℝ)) ⊗ₖ SimpleGraph.allOnesMatrix V₂ (RatFunc ℝ)) =
      (matrixCoronalShift M d • (1 : Matrix V₁ V₁ (RatFunc ℝ))) ⊗ₖ
        SimpleGraph.allOnesMatrix V₂ (RatFunc ℝ) := by
  rw [kronecker_inv, inv_one_matrix, kronecker_allOnesMatrix_mul_kronecker_mul]
  have hcor :
      (∑ i : V₂, ∑ j : V₂,
        (((RatFunc.X : RatFunc ℝ) - algebraMap ℝ (RatFunc ℝ) d) •
            (1 : Matrix V₂ V₂ (RatFunc ℝ)) -
          M.map (algebraMap ℝ (RatFunc ℝ)))⁻¹ i j) = matrixCoronalShift M d := by
    rw [matrixCoronalShift_def, matrixCoronalAt_def]
  rw [hcor, Matrix.kronecker_smul, Matrix.smul_kronecker]

private lemma ratFunc_charpoly_lapMatrix_graphProd_schur
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    let c : ℝ →+* RatFunc ℝ := algebraMap ℝ (RatFunc ℝ)
    let n₂ : RatFunc ℝ := (Fintype.card V₂ : RatFunc ℝ)
    let χ : RatFunc ℝ := matrixCoronalShift (G₂.lapMatrix ℝ) (Fintype.card V₂ : ℝ)
    algebraMap ℝ[X] (RatFunc ℝ) ((graphProd G₁ G₂).lapMatrix ℝ).charpoly =
      algebraMap ℝ[X] (RatFunc ℝ)
        (((G₂.lapMatrix ℝ).charpoly.comp
          (Polynomial.X - Polynomial.C (Fintype.card V₂ : ℝ))) ^ Fintype.card V₁) *
      ((RatFunc.X : RatFunc ℝ) • (1 : Matrix (V₁ × V₂) (V₁ × V₂) (RatFunc ℝ)) -
        ((G₁.degMatrix ℝ + 1).map c) ⊗ₖ (n₂ • (1 : Matrix V₂ V₂ (RatFunc ℝ))) +
        ((G₁.adjMatrix ℝ).map c - χ • (1 : Matrix V₁ V₁ (RatFunc ℝ))) ⊗ₖ
          SimpleGraph.allOnesMatrix V₂ (RatFunc ℝ)).det := by
  intro c n₂ χ
  let K := RatFunc ℝ
  let S₁ : Matrix (V₁ × V₂) (V₁ × V₂) K :=
    (RatFunc.X : K) • 1 - ((G₁.degMatrix ℝ + 1).map c) ⊗ₖ (n₂ • (1 : Matrix V₂ V₂ K)) +
      (G₁.adjMatrix ℝ).map c ⊗ₖ SimpleGraph.allOnesMatrix V₂ K
  let S₂ : Matrix (V₁ × V₂) (V₁ × V₂) K :=
    (1 : Matrix V₁ V₁ K) ⊗ₖ SimpleGraph.allOnesMatrix V₂ K
  let B : Matrix V₂ V₂ K :=
    ((RatFunc.X : K) - c (Fintype.card V₂ : ℝ)) • 1 - (G₂.lapMatrix ℝ).map c
  let S₄ : Matrix (V₁ × V₂) (V₁ × V₂) K := (1 : Matrix V₁ V₁ K) ⊗ₖ B
  have hblock :
      (RatFunc.X : K) • (1 : Matrix ((V₁ × V₂) ⊕ (V₁ × V₂)) ((V₁ × V₂) ⊕ (V₁ × V₂)) K) -
          ((graphProd G₁ G₂).lapMatrix ℝ).map c =
        Matrix.fromBlocks S₁ S₂ S₂ S₄ := by
    rw [lapMatrix_graphProd G₁ G₂ ℝ, map_fromBlocks, smul_fromBlocks_one]
    ext (⟨u₁, w₁⟩ | ⟨u₁, w₁⟩) (⟨u₂, w₂⟩ | ⟨u₂, w₂⟩)
    · by_cases hu : u₁ = u₂ <;> by_cases hw : w₁ = w₂ <;>
        simp [S₁, hu, hw, n₂, c, Matrix.kroneckerMap_apply, map_mul, map_natCast]; ring
    · by_cases hu : u₁ = u₂ <;> simp [S₂, hu]
    · by_cases hu : u₁ = u₂ <;> simp [S₂, hu]
    · by_cases hu : u₁ = u₂ <;> by_cases hw : w₁ = w₂ <;>
        simp [S₄, B, hu, hw, c, Matrix.kroneckerMap_apply, map_add, map_natCast]; ring
  have hB : IsUnit B.det :=
    isUnit_det_X_sub_smul_sub_map (G₂.lapMatrix ℝ) (Fintype.card V₂ : ℝ)
  have hS₄ : IsUnit S₄.det := by
    rw [kronecker_det, Matrix.det_one, one_pow, one_mul]
    exact hB.pow _
  have hS₄_det :
      S₄.det = algebraMap ℝ[X] K
        (((G₂.lapMatrix ℝ).charpoly.comp
          (Polynomial.X - Polynomial.C (Fintype.card V₂ : ℝ))) ^ Fintype.card V₁) := by
    rw [kronecker_det, Matrix.det_one, one_pow, one_mul, map_pow]
    exact congrArg (· ^ Fintype.card V₁)
      (det_X_sub_smul_sub_map (G₂.lapMatrix ℝ) (Fintype.card V₂ : ℝ))
  have hschur :
      S₂ * S₄⁻¹ * S₂ = (χ • (1 : Matrix V₁ V₁ K)) ⊗ₖ SimpleGraph.allOnesMatrix V₂ K :=
    kronecker_schur_allOnesMatrix (G₂.lapMatrix ℝ) (Fintype.card V₂ : ℝ)
  have hS₁ :
      S₁ - S₂ * S₄⁻¹ * S₂ =
        (RatFunc.X : K) • 1 - ((G₁.degMatrix ℝ + 1).map c) ⊗ₖ (n₂ • (1 : Matrix V₂ V₂ K)) +
          ((G₁.adjMatrix ℝ).map c - χ • 1) ⊗ₖ SimpleGraph.allOnesMatrix V₂ K := by
    rw [hschur]
    ext ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
    simp [S₁, Matrix.kroneckerMap_apply]
    ring
  rw [← det_X_smul_sub_map, hblock, det_fromBlocks_of_isUnit_det₂₂ S₁ S₂ S₂ S₄ hS₄, hS₄_det, hS₁]

/-- Laplacian characteristic polynomial of `graphProd G₁ G₂` over `RatFunc ℝ` when `G₁` is
`r₁`-regular and `V₂` is nonempty (without requiring regularity of `G₂`). -/
theorem charpoly_lapMatrix_graphProd_of_isRegularOfDegree_left
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) :
    algebraMap ℝ[X] (RatFunc ℝ) ((graphProd G₁ G₂).lapMatrix ℝ).charpoly =
      ((RatFunc.X : RatFunc ℝ) -
          algebraMap ℝ (RatFunc ℝ) ((r₁ : ℝ) * (Fintype.card V₂ : ℝ) + (Fintype.card V₂ : ℝ))) ^
          (Fintype.card V₁ * (Fintype.card V₂ - 1)) *
        algebraMap ℝ[X] (RatFunc ℝ)
          (((G₂.lapMatrix ℝ).charpoly.comp
            (Polynomial.X - Polynomial.C (Fintype.card V₂ : ℝ))) ^ Fintype.card V₁) *
        ∏ u : V₁, ((RatFunc.X : RatFunc ℝ) - algebraMap ℝ (RatFunc ℝ) (Fintype.card V₂ : ℝ) -
          algebraMap ℝ (RatFunc ℝ) ((Fintype.card V₂ : ℝ) * lapEigenvalues G₁ u) -
          algebraMap ℝ (RatFunc ℝ) (Fintype.card V₂ : ℝ) *
            matrixCoronalShift (G₂.lapMatrix ℝ) (Fintype.card V₂ : ℝ)) := by
  let c : ℝ →+* RatFunc ℝ := algebraMap ℝ (RatFunc ℝ)
  let s : RatFunc ℝ :=
    (RatFunc.X : RatFunc ℝ) - c ((r₁ : ℝ) * (Fintype.card V₂ : ℝ) + (Fintype.card V₂ : ℝ))
  let χ : RatFunc ℝ := matrixCoronalShift (G₂.lapMatrix ℝ) (Fintype.card V₂ : ℝ)
  have hschur := ratFunc_charpoly_lapMatrix_graphProd_schur G₁ G₂
  dsimp only at hschur
  have hdeg :
      (RatFunc.X : RatFunc ℝ) • (1 : Matrix (V₁ × V₂) (V₁ × V₂) (RatFunc ℝ)) -
          ((G₁.degMatrix ℝ + 1).map c) ⊗ₖ
            ((Fintype.card V₂ : RatFunc ℝ) • (1 : Matrix V₂ V₂ (RatFunc ℝ))) +
          ((G₁.adjMatrix ℝ).map c - χ • (1 : Matrix V₁ V₁ (RatFunc ℝ))) ⊗ₖ
            SimpleGraph.allOnesMatrix V₂ (RatFunc ℝ) =
        s • (1 : Matrix (V₁ × V₂) (V₁ × V₂) (RatFunc ℝ)) +
          ((G₁.adjMatrix ℝ).map c - χ • (1 : Matrix V₁ V₁ (RatFunc ℝ))) ⊗ₖ
            SimpleGraph.allOnesMatrix V₂ (RatFunc ℝ) := by
    congr 1
    ext ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
    by_cases hu : u₁ = u₂ <;> by_cases hw : w₁ = w₂
    · subst hu; subst hw
      simp [s, c, SimpleGraph.degMatrix, hG₁.degree_eq]
      ring
    · simp [s, hu, hw, Matrix.kroneckerMap_apply]
    · simp [s, hu, hw, Matrix.kroneckerMap_apply, SimpleGraph.degMatrix]
    · simp [s, hu, hw, Matrix.kroneckerMap_apply]
  have hdet1 :
      (s • (1 : Matrix (V₁ × V₂) (V₁ × V₂) (RatFunc ℝ)) +
          ((G₁.adjMatrix ℝ).map c - χ • (1 : Matrix V₁ V₁ (RatFunc ℝ))) ⊗ₖ
            SimpleGraph.allOnesMatrix V₂ (RatFunc ℝ)).det =
        s ^ (Fintype.card V₁ * (Fintype.card V₂ - 1)) *
          (s • (1 : Matrix V₁ V₁ (RatFunc ℝ)) +
            (Fintype.card V₂ : RatFunc ℝ) •
              ((G₁.adjMatrix ℝ).map c - χ • (1 : Matrix V₁ V₁ (RatFunc ℝ)))).det :=
    det_smul_one_add_kronecker_allOnesMatrix V₂ ((G₁.adjMatrix ℝ).map c - χ • 1) s
  have hmat1 :
      s • (1 : Matrix V₁ V₁ (RatFunc ℝ)) +
          (Fintype.card V₂ : RatFunc ℝ) •
            ((G₁.adjMatrix ℝ).map c - χ • (1 : Matrix V₁ V₁ (RatFunc ℝ))) =
        ((RatFunc.X : RatFunc ℝ) - c (Fintype.card V₂ : ℝ) -
            (Fintype.card V₂ : RatFunc ℝ) * χ) •
            (1 : Matrix V₁ V₁ (RatFunc ℝ)) -
          c (Fintype.card V₂ : ℝ) • (G₁.lapMatrix ℝ).map c := by
    ext u₁ u₂
    by_cases hu : u₁ = u₂
    · subst hu
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.sub_apply,
        Matrix.map_apply, smul_eq_mul, mul_one, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
        Matrix.diagonal_apply_eq, hG₁.degree_eq, map_sub, map_natCast]
      simp only [s, c, RatFunc.algebraMap_eq_C, map_add, map_mul, map_natCast]
      ring
    · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hu, Matrix.sub_apply,
        Matrix.map_apply, smul_eq_mul, mul_zero, sub_zero, SimpleGraph.lapMatrix,
        SimpleGraph.degMatrix, Matrix.diagonal_apply_ne _ hu, zero_sub, map_neg]
      simp [c]
  have hdet2 :
      (((RatFunc.X : RatFunc ℝ) - c (Fintype.card V₂ : ℝ) -
            (Fintype.card V₂ : RatFunc ℝ) * χ) •
            (1 : Matrix V₁ V₁ (RatFunc ℝ)) -
          c (Fintype.card V₂ : ℝ) • (G₁.lapMatrix ℝ).map c).det =
        ∏ u : V₁, ((RatFunc.X : RatFunc ℝ) - c (Fintype.card V₂ : ℝ) -
          c ((Fintype.card V₂ : ℝ) * lapEigenvalues G₁ u) -
          c (Fintype.card V₂ : ℝ) * χ) := by
    rw [det_smul_one_sub_smul_map_of_isHermitian (G₁.isHermitian_lapMatrix ℝ)]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    simp [lapEigenvalues_def, c]
    ring
  rw [hschur, hdeg, hdet1, hmat1, hdet2]
  ring

/-- Polynomial identity in `ℝ[X]` for the Laplacian characteristic polynomial of `graphProd G₁ G₂`
when `G₁` is `r₁`-regular and `V₂` is nonempty. -/
theorem charpoly_lapMatrix_graphProd_poly
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) :
    (Polynomial.X - Polynomial.C (Fintype.card V₂ : ℝ)) ^ Fintype.card V₁ *
        ((graphProd G₁ G₂).lapMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C ((r₁ : ℝ) * (Fintype.card V₂ : ℝ) + (Fintype.card V₂ : ℝ))) ^
          (Fintype.card V₁ * (Fintype.card V₂ - 1)) *
        ((G₂.lapMatrix ℝ).charpoly.comp
          (Polynomial.X - Polynomial.C (Fintype.card V₂ : ℝ))) ^ Fintype.card V₁ *
        ∏ u : V₁, (Polynomial.X ^ 2 -
          Polynomial.C ((Fintype.card V₂ : ℝ) * (2 + lapEigenvalues G₁ u)) * Polynomial.X +
          Polynomial.C ((Fintype.card V₂ : ℝ) ^ 2 * lapEigenvalues G₁ u)) := by
  apply FaithfulSMul.algebraMap_injective ℝ[X] (RatFunc ℝ)
  simp only [map_mul, map_pow, map_sub, map_add, map_prod, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C]
  rw [charpoly_lapMatrix_graphProd_of_isRegularOfDegree_left G₂ hG₁,
    lapCoronalShift_eq G₂ (Fintype.card V₂ : ℝ)]
  have hpow :
      ((RatFunc.X : RatFunc ℝ) - RatFunc.C (Fintype.card V₂ : ℝ)) ^ Fintype.card V₁ =
        ∏ _u : V₁, ((RatFunc.X : RatFunc ℝ) - RatFunc.C (Fintype.card V₂ : ℝ)) :=
    (Finset.prod_const _).symm
  have hprod :
      (∏ _u : V₁, ((RatFunc.X : RatFunc ℝ) - RatFunc.C (Fintype.card V₂ : ℝ))) *
          ∏ u : V₁, ((RatFunc.X : RatFunc ℝ) - algebraMap ℝ (RatFunc ℝ) (Fintype.card V₂ : ℝ) -
            algebraMap ℝ (RatFunc ℝ) ((Fintype.card V₂ : ℝ) * lapEigenvalues G₁ u) -
            algebraMap ℝ (RatFunc ℝ) (Fintype.card V₂ : ℝ) *
              ((Fintype.card V₂ : RatFunc ℝ) /
                ((RatFunc.X : RatFunc ℝ) - algebraMap ℝ (RatFunc ℝ) (Fintype.card V₂ : ℝ)))) =
        ∏ u : V₁, ((RatFunc.X : RatFunc ℝ) ^ 2 -
          RatFunc.C ((Fintype.card V₂ : ℝ) * (2 + lapEigenvalues G₁ u)) *
            (RatFunc.X : RatFunc ℝ) +
          RatFunc.C ((Fintype.card V₂ : ℝ) ^ 2 * lapEigenvalues G₁ u)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    have hne : (RatFunc.X : RatFunc ℝ) - RatFunc.C (Fintype.card V₂ : ℝ) ≠ 0 := by
      simpa [RatFunc.algebraMap_eq_C] using ratFunc_X_sub_C_ne_zero (Fintype.card V₂ : ℝ)
    have hnc : (Fintype.card V₂ : RatFunc ℝ) = RatFunc.C (Fintype.card V₂ : ℝ) :=
      (map_natCast (RatFunc.C : ℝ →+* RatFunc ℝ) _).symm
    have h2 : (2 : RatFunc ℝ) = RatFunc.C (2 : ℝ) :=
      (map_ofNat (RatFunc.C : ℝ →+* RatFunc ℝ) 2).symm
    simp only [RatFunc.algebraMap_eq_C, hnc, map_mul, map_add, map_pow, ← h2]
    field_simp [hne]
    ring
  rw [mul_left_comm (((RatFunc.X : RatFunc ℝ) - RatFunc.C (Fintype.card V₂ : ℝ)) ^
    Fintype.card V₁) _ (∏ u : V₁, _), hpow, hprod]
  simp only [RatFunc.algebraMap_eq_C, map_pow, map_add, map_mul, map_natCast]

/-- On any nonempty finite vertex set, the last (smallest) sorted Laplacian eigenvalue
`lapEigenvalues₀ G ⟨n - 1, _⟩` is `0`. -/
theorem lapEigenvalues₀_last_eq_zero {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    lapEigenvalues₀ G ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = 0 := by
  let hH := G.isHermitian_lapMatrix ℝ
  have h0_mem : (0 : ℝ) ∈ Set.range hH.eigenvalues := by
    rw [← hH.spectrum_real_eq_range_eigenvalues]
    exact G.zero_mem_spectrum_lapMatrix ℝ
  obtain ⟨v, hv⟩ := h0_mem
  let j := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm v
  have hle : lapEigenvalues₀ G ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      lapEigenvalues₀ G j :=
    lapEigenvalues₀_antitone G (by simp only [Fin.le_def]; omega)
  have hj : lapEigenvalues₀ G j = 0 := by
    simpa [lapEigenvalues₀_def, Matrix.IsHermitian.eigenvalues, j] using hv
  have hge : 0 ≤ lapEigenvalues₀ G
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    have hmem :
        lapEigenvalues₀ G ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
          lapEigenvalues G (e ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) :=
      by simp [lapEigenvalues_def, lapEigenvalues₀_def, Matrix.IsHermitian.eigenvalues, e]
    rw [hmem]
    exact lapEigenvalues_nonneg G _
  linarith

private lemma charpoly_lapMatrix_eq_X_mul_prod_castSucc {V₂ : Type*} [Fintype V₂] [DecidableEq V₂]
    [Nonempty V₂] (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] :
    (G₂.lapMatrix ℝ).charpoly =
      Polynomial.X *
        ∏ j : Fin (Fintype.card V₂ - 1),
          (Polynomial.X - Polynomial.C (lapEigenvalues₀ G₂ ⟨j.1, by omega⟩)) := by
  rw [charpoly_lapMatrix_eq_prod_eigenvalues₀]
  have hcard : Fintype.card V₂ - 1 + 1 = Fintype.card V₂ := Nat.sub_add_cancel Fintype.card_pos
  let e : Fin (Fintype.card V₂) ≃ Fin (Fintype.card V₂ - 1 + 1) := finCongr hcard.symm
  have hprod :
      (∏ i : Fin (Fintype.card V₂), (Polynomial.X - Polynomial.C (lapEigenvalues₀ G₂ i))) =
        ∏ i : Fin (Fintype.card V₂ - 1 + 1),
          (Polynomial.X - Polynomial.C (lapEigenvalues₀ G₂ (e.symm i))) :=
    (Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl).symm
  rw [hprod, Fin.prod_univ_castSucc, mul_comm]
  have hlast : lapEigenvalues₀ G₂ (e.symm (Fin.last (Fintype.card V₂ - 1))) = 0 := by
    simpa [e, Fin.last] using lapEigenvalues₀_last_eq_zero G₂
  rw [hlast, Polynomial.C_0, sub_zero]
  refine congrArg (Polynomial.X * ·) (Finset.prod_congr rfl fun j _ ↦ ?_)
  have heq : (⟨j.1, by omega⟩ : Fin (Fintype.card V₂)) = e.symm j.castSucc := by
    ext
    simp [e]
  rw [← heq]

/-- Cancelled polynomial factorization of `((graphProd G₁ G₂).lapMatrix ℝ).charpoly` in `ℝ[X]`
when `G₁` is `r₁`-regular and `V₂` is nonempty. -/
theorem charpoly_lapMatrix_graphProd_eq
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) :
    ((graphProd G₁ G₂).lapMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C ((r₁ : ℝ) * (Fintype.card V₂ : ℝ) + (Fintype.card V₂ : ℝ))) ^
          (Fintype.card V₁ * (Fintype.card V₂ - 1)) *
        (∏ j : Fin (Fintype.card V₂ - 1),
          (Polynomial.X - Polynomial.C ((Fintype.card V₂ : ℝ) +
            lapEigenvalues₀ G₂ ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩))) ^
          Fintype.card V₁ *
        ∏ u : V₁, (Polynomial.X ^ 2 -
          Polynomial.C ((Fintype.card V₂ : ℝ) * (2 + lapEigenvalues G₁ u)) * Polynomial.X +
          Polynomial.C ((Fintype.card V₂ : ℝ) ^ 2 * lapEigenvalues G₁ u)) := by
  have hpoly := charpoly_lapMatrix_graphProd_poly G₂ hG₁
  have hG₂ :
      (G₂.lapMatrix ℝ).charpoly.comp (Polynomial.X - Polynomial.C (Fintype.card V₂ : ℝ)) =
        (Polynomial.X - Polynomial.C (Fintype.card V₂ : ℝ)) *
          ∏ j : Fin (Fintype.card V₂ - 1),
            (Polynomial.X - Polynomial.C ((Fintype.card V₂ : ℝ) +
              lapEigenvalues₀ G₂ ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩)) := by
    rw [charpoly_lapMatrix_eq_X_mul_prod_castSucc G₂, Polynomial.mul_comp, Polynomial.X_comp,
      Polynomial.prod_comp]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_add]
    ring
  rw [hG₂, mul_pow] at hpoly
  have hne : (Polynomial.X - Polynomial.C (Fintype.card V₂ : ℝ)) ^ Fintype.card V₁ ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  refine mul_left_cancel₀ hne ?_
  calc
    (Polynomial.X - Polynomial.C (Fintype.card V₂ : ℝ)) ^ Fintype.card V₁ *
        ((graphProd G₁ G₂).lapMatrix ℝ).charpoly
      = (Polynomial.X -
            Polynomial.C ((r₁ : ℝ) * (Fintype.card V₂ : ℝ) + (Fintype.card V₂ : ℝ))) ^
            (Fintype.card V₁ * (Fintype.card V₂ - 1)) *
          ((Polynomial.X - Polynomial.C (Fintype.card V₂ : ℝ)) ^ Fintype.card V₁ *
            (∏ j : Fin (Fintype.card V₂ - 1),
              (Polynomial.X - Polynomial.C ((Fintype.card V₂ : ℝ) +
                lapEigenvalues₀ G₂ ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩))) ^
              Fintype.card V₁) *
          ∏ u : V₁, (Polynomial.X ^ 2 -
            Polynomial.C ((Fintype.card V₂ : ℝ) * (2 + lapEigenvalues G₁ u)) * Polynomial.X +
            Polynomial.C ((Fintype.card V₂ : ℝ) ^ 2 * lapEigenvalues G₁ u)) := hpoly
    _ = (Polynomial.X - Polynomial.C (Fintype.card V₂ : ℝ)) ^ Fintype.card V₁ *
          ((Polynomial.X -
              Polynomial.C ((r₁ : ℝ) * (Fintype.card V₂ : ℝ) + (Fintype.card V₂ : ℝ))) ^
              (Fintype.card V₁ * (Fintype.card V₂ - 1)) *
            (∏ j : Fin (Fintype.card V₂ - 1),
              (Polynomial.X - Polynomial.C ((Fintype.card V₂ : ℝ) +
                lapEigenvalues₀ G₂ ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩))) ^
              Fintype.card V₁ *
            ∏ u : V₁, (Polynomial.X ^ 2 -
              Polynomial.C ((Fintype.card V₂ : ℝ) * (2 + lapEigenvalues G₁ u)) * Polynomial.X +
              Polynomial.C ((Fintype.card V₂ : ℝ) ^ 2 * lapEigenvalues G₁ u))) := by ring

/-- When `V₂` is a singleton (`Unique V₂`, i.e., $n_2 = 1$) and `G₁` is `r₁`-regular, the
Laplacian characteristic polynomial of the corona `G₁.corona G₂` matches that of `graphProd G₁ G₂`
and satisfies the $n_2 = 1$ spectral formula. -/
theorem charpoly_lapMatrix_corona_of_isRegularOfDegree
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [DecidableEq V₂] [Unique V₂]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) :
    algebraMap ℝ[X] (RatFunc ℝ) ((G₁.corona G₂).lapMatrix ℝ).charpoly =
      algebraMap ℝ[X] (RatFunc ℝ) ((graphProd G₁ G₂).lapMatrix ℝ).charpoly ∧
    algebraMap ℝ[X] (RatFunc ℝ) ((G₁.corona G₂).lapMatrix ℝ).charpoly =
      algebraMap ℝ[X] (RatFunc ℝ)
        (((G₂.lapMatrix ℝ).charpoly.comp (Polynomial.X - 1)) ^ Fintype.card V₁) *
      ∏ u : V₁, ((RatFunc.X : RatFunc ℝ) - 1 - algebraMap ℝ (RatFunc ℝ) (lapEigenvalues G₁ u) -
        matrixCoronalShift (G₂.lapMatrix ℝ) 1) := by
  have heq : algebraMap ℝ[X] (RatFunc ℝ) ((G₁.corona G₂).lapMatrix ℝ).charpoly =
      algebraMap ℝ[X] (RatFunc ℝ) ((graphProd G₁ G₂).lapMatrix ℝ).charpoly := by
    congr 1
    convert (charpoly_lapMatrix_graphProd_unique G₁ G₂ ℝ).symm
  refine ⟨heq, ?_⟩
  rw [heq, charpoly_lapMatrix_graphProd_of_isRegularOfDegree_left G₂ hG₁]
  simp [Fintype.card_unique]

/-- Left factor $L$-cospectrality preservation: if `G₁` and `G₂` are regular and $L$-cospectral,
then `graphProd G₁ G` and `graphProd G₂ G` are $L$-cospectral for every finite simple graph `G`. -/
theorem areLapCospectral_graphProd_left
    {V₁ V₂ V : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Fintype V] [DecidableEq V] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {r₁ r₂ : ℕ}
    (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (hcos : AreLapCospectral G₁ G₂) (G : SimpleGraph V) [DecidableRel G.Adj] :
    AreLapCospectral (graphProd G₁ G) (graphProd G₂ G) := by
  by_cases hV : Nonempty V
  · by_cases hV₁ : Nonempty V₁
    · have hcard : Fintype.card V₁ = Fintype.card V₂ := hcos.card_eq
      have hr : r₁ = r₂ := areLapCospectral_degree_eq_of_isRegularOfDegree hcos hG₁ hG₂
      have hlist : List.ofFn (lapEigenvalues₀ G₁) = List.ofFn (lapEigenvalues₀ G₂) :=
        (areLapCospectral_iff_list_eigenvalues₀_eq G₁ G₂).mp hcos
      rw [areLapCospectral_def]
      apply FaithfulSMul.algebraMap_injective ℝ[X] (RatFunc ℝ)
      rw [charpoly_lapMatrix_graphProd_of_isRegularOfDegree_left G hG₁,
        charpoly_lapMatrix_graphProd_of_isRegularOfDegree_left G hG₂, hr, hcard]
      congr 1
      let f : ℝ → RatFunc ℝ := fun x ↦
        (RatFunc.X : RatFunc ℝ) - algebraMap ℝ (RatFunc ℝ) (Fintype.card V : ℝ) -
          algebraMap ℝ (RatFunc ℝ) ((Fintype.card V : ℝ) * x) -
          algebraMap ℝ (RatFunc ℝ) (Fintype.card V : ℝ) *
            matrixCoronalShift (G.lapMatrix ℝ) (Fintype.card V : ℝ)
      have h1 : (∏ u : V₁, f (lapEigenvalues G₁ u)) =
          ∏ i : Fin (Fintype.card V₁), f (lapEigenvalues₀ G₁ i) :=
        (Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)) _ _ fun i ↦ by
          rw [lapEigenvalues_def, lapEigenvalues₀_def, Matrix.IsHermitian.eigenvalues,
            Equiv.symm_apply_apply]).symm
      have h2 : (∏ v : V₂, f (lapEigenvalues G₂ v)) =
          ∏ j : Fin (Fintype.card V₂), f (lapEigenvalues₀ G₂ j) :=
        (Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)) _ _ fun j ↦ by
          rw [lapEigenvalues_def, lapEigenvalues₀_def, Matrix.IsHermitian.eigenvalues,
            Equiv.symm_apply_apply]).symm
      change (∏ u : V₁, f (lapEigenvalues G₁ u)) = ∏ v : V₂, f (lapEigenvalues G₂ v)
      rw [h1, h2, ← List.prod_ofFn, ← List.prod_ofFn]
      have hl :
          List.ofFn (f ∘ lapEigenvalues₀ G₁) = List.ofFn (f ∘ lapEigenvalues₀ G₂) := by
        rw [← List.map_ofFn, ← List.map_ofFn, hlist]
      exact congrArg List.prod hl
    · have : IsEmpty V₁ := not_nonempty_iff.mp hV₁
      have : IsEmpty V₂ :=
        Fintype.card_eq_zero_iff.mp (hcos.card_eq.symm.trans Fintype.card_eq_zero)
      rw [areLapCospectral_def, Matrix.charpoly_isEmpty, Matrix.charpoly_isEmpty]
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [areLapCospectral_def, Matrix.charpoly_isEmpty, Matrix.charpoly_isEmpty]

/-- Left factor $L$-cospectrality preservation from adjacency cospectrality of regular graphs. -/
theorem areLapCospectral_graphProd_left_of_areCospectral
    {V₁ V₂ V : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Fintype V] [DecidableEq V] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {r₁ r₂ : ℕ}
    (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (hcos : G₁.AreCospectral G₂) (G : SimpleGraph V) [DecidableRel G.Adj] :
    AreLapCospectral (graphProd G₁ G) (graphProd G₂ G) :=
  areLapCospectral_graphProd_left hG₁ hG₂
    ((areCospectral_iff_areLapCospectral_of_isRegularOfDegree hG₁ hG₂).mp hcos) G

/-- Right factor $L$-cospectrality preservation for arbitrary finite simple graphs `G`, `G₁`, `G₂`:
if `G₁` and `G₂` are $L$-cospectral with `lapCoronal G₁ = lapCoronal G₂`, then `graphProd G G₁`
and `graphProd G G₂` are $L$-cospectral. -/
theorem areLapCospectral_graphProd_right
    {V V₁ V₂ : Type*} [Fintype V] [DecidableEq V] [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (G : SimpleGraph V) {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} [DecidableRel G.Adj] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hcos : AreLapCospectral G₁ G₂) (hcor : lapCoronal G₁ = lapCoronal G₂) :
    AreLapCospectral (graphProd G G₁) (graphProd G G₂) := by
  have hcard : Fintype.card V₁ = Fintype.card V₂ := hcos.card_eq
  let e : V₁ ≃ V₂ := Fintype.equivOfCardEq hcard
  let E : V × V₁ ≃ V × V₂ := (Equiv.refl V).prodCongr e
  have hshift :
      matrixCoronalShift (G₁.lapMatrix ℝ) (Fintype.card V₁ : ℝ) =
        matrixCoronalShift (G₂.lapMatrix ℝ) (Fintype.card V₂ : ℝ) := by
    rw [← ratFuncShift_matrixCoronal, ← ratFuncShift_matrixCoronal, ← lapCoronal_def,
      ← lapCoronal_def, hcard, hcor]
  rw [areLapCospectral_def]
  apply FaithfulSMul.algebraMap_injective ℝ[X] (RatFunc ℝ)
  rw [ratFunc_charpoly_lapMatrix_graphProd_schur G G₁,
    ratFunc_charpoly_lapMatrix_graphProd_schur G G₂]
  have hchar : algebraMap ℝ[X] (RatFunc ℝ)
      (((G₁.lapMatrix ℝ).charpoly.comp
        (Polynomial.X - Polynomial.C (Fintype.card V₁ : ℝ))) ^ Fintype.card V) =
      algebraMap ℝ[X] (RatFunc ℝ)
        (((G₂.lapMatrix ℝ).charpoly.comp
          (Polynomial.X - Polynomial.C (Fintype.card V₂ : ℝ))) ^ Fintype.card V) := by
    rw [(areLapCospectral_def G₁ G₂).mp hcos, hcard]
  rw [hchar, hshift, hcard]
  congr 1
  rw [← Matrix.det_reindex_self E]
  congr 1
  ext ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
  by_cases hu : u₁ = u₂ <;> by_cases hw : w₁ = w₂ <;>
    simp [E, Matrix.reindex_apply, Matrix.submatrix_apply, hu, hw]

/-- Unconditional right factor $L$-cospectrality preservation: `AreLapCospectral G₁ G₂` already
implies `lapCoronal G₁ = lapCoronal G₂` since `lapCoronal G = |V| / X`. -/
theorem areLapCospectral_graphProd_right'
    {V V₁ V₂ : Type*} [Fintype V] [DecidableEq V] [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (G : SimpleGraph V) {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} [DecidableRel G.Adj] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hcos : AreLapCospectral G₁ G₂) :
    AreLapCospectral (graphProd G G₁) (graphProd G G₂) :=
  areLapCospectral_graphProd_right G hcos (by rw [lapCoronal_eq, lapCoronal_eq, hcos.card_eq])

end LaplacianSpectrum

/-! ### 2. Signless Laplacian Spectrum of `graphProd` and Corollaries -/

section SignlessLaplacianSpectrum

private lemma ratFunc_charpoly_signlessLapMatrix_graphProd_schur
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    let c : ℝ →+* RatFunc ℝ := algebraMap ℝ (RatFunc ℝ)
    let n₂ : RatFunc ℝ := (Fintype.card V₂ : RatFunc ℝ)
    let χ : RatFunc ℝ := matrixCoronalShift (G₂.signlessLapMatrix ℝ) (Fintype.card V₂ : ℝ)
    algebraMap ℝ[X] (RatFunc ℝ) ((graphProd G₁ G₂).signlessLapMatrix ℝ).charpoly =
      algebraMap ℝ[X] (RatFunc ℝ)
        (((G₂.signlessLapMatrix ℝ).charpoly.comp
          (Polynomial.X - Polynomial.C (Fintype.card V₂ : ℝ))) ^ Fintype.card V₁) *
      ((RatFunc.X : RatFunc ℝ) • (1 : Matrix (V₁ × V₂) (V₁ × V₂) (RatFunc ℝ)) -
        ((G₁.degMatrix ℝ + 1).map c) ⊗ₖ (n₂ • (1 : Matrix V₂ V₂ (RatFunc ℝ))) -
        ((G₁.adjMatrix ℝ).map c + χ • (1 : Matrix V₁ V₁ (RatFunc ℝ))) ⊗ₖ
          SimpleGraph.allOnesMatrix V₂ (RatFunc ℝ)).det := by
  intro c n₂ χ
  let K := RatFunc ℝ
  let S₁ : Matrix (V₁ × V₂) (V₁ × V₂) K :=
    (RatFunc.X : K) • 1 - ((G₁.degMatrix ℝ + 1).map c) ⊗ₖ (n₂ • (1 : Matrix V₂ V₂ K)) -
      (G₁.adjMatrix ℝ).map c ⊗ₖ SimpleGraph.allOnesMatrix V₂ K
  let S₂ : Matrix (V₁ × V₂) (V₁ × V₂) K :=
    -((1 : Matrix V₁ V₁ K) ⊗ₖ SimpleGraph.allOnesMatrix V₂ K)
  let B : Matrix V₂ V₂ K :=
    ((RatFunc.X : K) - c (Fintype.card V₂ : ℝ)) • 1 - (G₂.signlessLapMatrix ℝ).map c
  let S₄ : Matrix (V₁ × V₂) (V₁ × V₂) K := (1 : Matrix V₁ V₁ K) ⊗ₖ B
  have hblock :
      (RatFunc.X : K) • (1 : Matrix ((V₁ × V₂) ⊕ (V₁ × V₂)) ((V₁ × V₂) ⊕ (V₁ × V₂)) K) -
          ((graphProd G₁ G₂).signlessLapMatrix ℝ).map c =
        Matrix.fromBlocks S₁ S₂ S₂ S₄ := by
    rw [signlessLapMatrix_graphProd G₁ G₂ ℝ, map_fromBlocks, smul_fromBlocks_one]
    ext (⟨u₁, w₁⟩ | ⟨u₁, w₁⟩) (⟨u₂, w₂⟩ | ⟨u₂, w₂⟩)
    · by_cases hu : u₁ = u₂ <;> by_cases hw : w₁ = w₂ <;>
        simp [S₁, hu, hw, n₂, c, Matrix.kroneckerMap_apply, map_mul, map_natCast]; ring
    · by_cases hu : u₁ = u₂ <;> simp [S₂, hu]
    · by_cases hu : u₁ = u₂ <;> simp [S₂, hu]
    · by_cases hu : u₁ = u₂ <;> by_cases hw : w₁ = w₂ <;>
        simp [S₄, B, hu, hw, c, Matrix.kroneckerMap_apply, map_add, map_natCast]; ring
  have hB : IsUnit B.det :=
    isUnit_det_X_sub_smul_sub_map (G₂.signlessLapMatrix ℝ) (Fintype.card V₂ : ℝ)
  have hS₄ : IsUnit S₄.det := by
    rw [kronecker_det, Matrix.det_one, one_pow, one_mul]
    exact hB.pow _
  have hS₄_det :
      S₄.det = algebraMap ℝ[X] K
        (((G₂.signlessLapMatrix ℝ).charpoly.comp
          (Polynomial.X - Polynomial.C (Fintype.card V₂ : ℝ))) ^ Fintype.card V₁) := by
    rw [kronecker_det, Matrix.det_one, one_pow, one_mul, map_pow]
    exact congrArg (· ^ Fintype.card V₁)
      (det_X_sub_smul_sub_map (G₂.signlessLapMatrix ℝ) (Fintype.card V₂ : ℝ))
  have hschur :
      S₂ * S₄⁻¹ * S₂ = (χ • (1 : Matrix V₁ V₁ K)) ⊗ₖ SimpleGraph.allOnesMatrix V₂ K := by
    simp only [S₂, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    exact kronecker_schur_allOnesMatrix (G₂.signlessLapMatrix ℝ) (Fintype.card V₂ : ℝ)
  have hS₁ :
      S₁ - S₂ * S₄⁻¹ * S₂ =
        (RatFunc.X : K) • 1 - ((G₁.degMatrix ℝ + 1).map c) ⊗ₖ (n₂ • (1 : Matrix V₂ V₂ K)) -
          ((G₁.adjMatrix ℝ).map c + χ • 1) ⊗ₖ SimpleGraph.allOnesMatrix V₂ K := by
    rw [hschur]
    ext ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
    simp [S₁, Matrix.kroneckerMap_apply]
    ring
  rw [← det_X_smul_sub_map, hblock, det_fromBlocks_of_isUnit_det₂₂ S₁ S₂ S₂ S₄ hS₄, hS₄_det, hS₁]

/-- Signless Laplacian characteristic polynomial of `graphProd G₁ G₂` over `RatFunc ℝ` when `G₁`
is `r₁`-regular and `V₂` is nonempty (without requiring regularity of `G₂`). -/
theorem charpoly_signlessLapMatrix_graphProd_of_isRegularOfDegree_left
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) :
    algebraMap ℝ[X] (RatFunc ℝ) ((graphProd G₁ G₂).signlessLapMatrix ℝ).charpoly =
      ((RatFunc.X : RatFunc ℝ) -
          algebraMap ℝ (RatFunc ℝ) ((r₁ : ℝ) * (Fintype.card V₂ : ℝ) + (Fintype.card V₂ : ℝ))) ^
          (Fintype.card V₁ * (Fintype.card V₂ - 1)) *
        algebraMap ℝ[X] (RatFunc ℝ)
          (((G₂.signlessLapMatrix ℝ).charpoly.comp
            (Polynomial.X - Polynomial.C (Fintype.card V₂ : ℝ))) ^ Fintype.card V₁) *
        ∏ u : V₁, ((RatFunc.X : RatFunc ℝ) - algebraMap ℝ (RatFunc ℝ) (Fintype.card V₂ : ℝ) -
          algebraMap ℝ (RatFunc ℝ) ((Fintype.card V₂ : ℝ) * signlessLapEigenvalues G₁ u) -
          algebraMap ℝ (RatFunc ℝ) (Fintype.card V₂ : ℝ) *
            matrixCoronalShift (G₂.signlessLapMatrix ℝ) (Fintype.card V₂ : ℝ)) := by
  let c : ℝ →+* RatFunc ℝ := algebraMap ℝ (RatFunc ℝ)
  let s : RatFunc ℝ :=
    (RatFunc.X : RatFunc ℝ) - c ((r₁ : ℝ) * (Fintype.card V₂ : ℝ) + (Fintype.card V₂ : ℝ))
  let χ : RatFunc ℝ := matrixCoronalShift (G₂.signlessLapMatrix ℝ) (Fintype.card V₂ : ℝ)
  have hschur := ratFunc_charpoly_signlessLapMatrix_graphProd_schur G₁ G₂
  dsimp only at hschur
  have hdeg :
      (RatFunc.X : RatFunc ℝ) • (1 : Matrix (V₁ × V₂) (V₁ × V₂) (RatFunc ℝ)) -
          ((G₁.degMatrix ℝ + 1).map c) ⊗ₖ
            ((Fintype.card V₂ : RatFunc ℝ) • (1 : Matrix V₂ V₂ (RatFunc ℝ))) -
          ((G₁.adjMatrix ℝ).map c + χ • (1 : Matrix V₁ V₁ (RatFunc ℝ))) ⊗ₖ
            SimpleGraph.allOnesMatrix V₂ (RatFunc ℝ) =
        s • (1 : Matrix (V₁ × V₂) (V₁ × V₂) (RatFunc ℝ)) -
          ((G₁.adjMatrix ℝ).map c + χ • (1 : Matrix V₁ V₁ (RatFunc ℝ))) ⊗ₖ
            SimpleGraph.allOnesMatrix V₂ (RatFunc ℝ) := by
    congr 1
    ext ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
    by_cases hu : u₁ = u₂ <;> by_cases hw : w₁ = w₂
    · subst hu; subst hw
      simp [s, c, SimpleGraph.degMatrix, hG₁.degree_eq]
      ring
    · simp [s, hu, hw, Matrix.kroneckerMap_apply]
    · simp [s, hu, hw, Matrix.kroneckerMap_apply, SimpleGraph.degMatrix]
    · simp [s, hu, hw, Matrix.kroneckerMap_apply]
  have hdet1 :
      (s • (1 : Matrix (V₁ × V₂) (V₁ × V₂) (RatFunc ℝ)) -
          ((G₁.adjMatrix ℝ).map c + χ • (1 : Matrix V₁ V₁ (RatFunc ℝ))) ⊗ₖ
            SimpleGraph.allOnesMatrix V₂ (RatFunc ℝ)).det =
        s ^ (Fintype.card V₁ * (Fintype.card V₂ - 1)) *
          (s • (1 : Matrix V₁ V₁ (RatFunc ℝ)) -
            (Fintype.card V₂ : RatFunc ℝ) •
              ((G₁.adjMatrix ℝ).map c + χ • (1 : Matrix V₁ V₁ (RatFunc ℝ)))).det :=
    det_smul_one_sub_kronecker_allOnesMatrix V₂ ((G₁.adjMatrix ℝ).map c + χ • 1) s
  have hmat1 :
      s • (1 : Matrix V₁ V₁ (RatFunc ℝ)) -
          (Fintype.card V₂ : RatFunc ℝ) •
            ((G₁.adjMatrix ℝ).map c + χ • (1 : Matrix V₁ V₁ (RatFunc ℝ))) =
        ((RatFunc.X : RatFunc ℝ) - c (Fintype.card V₂ : ℝ) -
            (Fintype.card V₂ : RatFunc ℝ) * χ) •
            (1 : Matrix V₁ V₁ (RatFunc ℝ)) -
          c (Fintype.card V₂ : ℝ) • (G₁.signlessLapMatrix ℝ).map c := by
    ext u₁ u₂
    by_cases hu : u₁ = u₂
    · subst hu
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.add_apply,
        Matrix.map_apply, smul_eq_mul, mul_one, SimpleGraph.signlessLapMatrix_def,
        SimpleGraph.degMatrix, Matrix.diagonal_apply_eq, hG₁.degree_eq, map_add, map_natCast]
      simp only [s, c, RatFunc.algebraMap_eq_C, map_add, map_mul, map_natCast]
      ring
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hu, Matrix.add_apply,
        Matrix.map_apply, smul_eq_mul, mul_zero, add_zero, SimpleGraph.signlessLapMatrix_def,
        SimpleGraph.degMatrix, Matrix.diagonal_apply_ne _ hu, zero_add]
      simp [c]
  have hdet2 :
      (((RatFunc.X : RatFunc ℝ) - c (Fintype.card V₂ : ℝ) -
            (Fintype.card V₂ : RatFunc ℝ) * χ) •
            (1 : Matrix V₁ V₁ (RatFunc ℝ)) -
          c (Fintype.card V₂ : ℝ) • (G₁.signlessLapMatrix ℝ).map c).det =
        ∏ u : V₁, ((RatFunc.X : RatFunc ℝ) - c (Fintype.card V₂ : ℝ) -
          c ((Fintype.card V₂ : ℝ) * signlessLapEigenvalues G₁ u) -
          c (Fintype.card V₂ : ℝ) * χ) := by
    rw [det_smul_one_sub_smul_map_of_isHermitian (G₁.isHermitian_signlessLapMatrix ℝ)]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    simp [signlessLapEigenvalues_def, c]
    ring
  rw [hschur, hdeg, hdet1, hmat1, hdet2]
  ring

/-- Polynomial identity in `ℝ[X]` for the signless Laplacian characteristic polynomial of
`graphProd G₁ G₂` when `G₁` is `r₁`-regular, `G₂` is `r₂`-regular, and `V₂` is nonempty. -/
theorem charpoly_signlessLapMatrix_graphProd_poly_of_isRegularOfDegree
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ r₂ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂) :
    (Polynomial.X - Polynomial.C ((Fintype.card V₂ : ℝ) + 2 * (r₂ : ℝ))) ^ Fintype.card V₁ *
        ((graphProd G₁ G₂).signlessLapMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C ((r₁ : ℝ) * (Fintype.card V₂ : ℝ) + (Fintype.card V₂ : ℝ))) ^
          (Fintype.card V₁ * (Fintype.card V₂ - 1)) *
        ((G₂.signlessLapMatrix ℝ).charpoly.comp
          (Polynomial.X - Polynomial.C (Fintype.card V₂ : ℝ))) ^ Fintype.card V₁ *
        ∏ u : V₁, ((Polynomial.X - Polynomial.C ((Fintype.card V₂ : ℝ) + 2 * (r₂ : ℝ))) *
          (Polynomial.X - Polynomial.C ((Fintype.card V₂ : ℝ) *
            (1 + signlessLapEigenvalues G₁ u))) -
          Polynomial.C ((Fintype.card V₂ : ℝ) ^ 2)) := by
  apply FaithfulSMul.algebraMap_injective ℝ[X] (RatFunc ℝ)
  simp only [map_mul, map_pow, map_sub, map_add, map_prod, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C]
  rw [charpoly_signlessLapMatrix_graphProd_of_isRegularOfDegree_left G₂ hG₁,
    signlessLapCoronalShift_of_isRegularOfDegree hG₂ (Fintype.card V₂ : ℝ)]
  have hne : (RatFunc.X : RatFunc ℝ) -
      RatFunc.C ((Fintype.card V₂ : ℝ) + 2 * (r₂ : ℝ)) ≠ 0 := by
    simpa [RatFunc.algebraMap_eq_C] using
      ratFunc_X_sub_C_ne_zero ((Fintype.card V₂ : ℝ) + 2 * (r₂ : ℝ))
  have hpow :
      ((RatFunc.X : RatFunc ℝ) -
          RatFunc.C ((Fintype.card V₂ : ℝ) + 2 * (r₂ : ℝ))) ^ Fintype.card V₁ =
        ∏ _u : V₁, ((RatFunc.X : RatFunc ℝ) -
          RatFunc.C ((Fintype.card V₂ : ℝ) + 2 * (r₂ : ℝ))) :=
    (Finset.prod_const _).symm
  have hprod :
      (∏ _u : V₁, ((RatFunc.X : RatFunc ℝ) -
          RatFunc.C ((Fintype.card V₂ : ℝ) + 2 * (r₂ : ℝ)))) *
          ∏ u : V₁, ((RatFunc.X : RatFunc ℝ) - algebraMap ℝ (RatFunc ℝ) (Fintype.card V₂ : ℝ) -
            algebraMap ℝ (RatFunc ℝ) ((Fintype.card V₂ : ℝ) * signlessLapEigenvalues G₁ u) -
            algebraMap ℝ (RatFunc ℝ) (Fintype.card V₂ : ℝ) *
              ((Fintype.card V₂ : RatFunc ℝ) /
                ((RatFunc.X : RatFunc ℝ) - algebraMap ℝ (RatFunc ℝ) (Fintype.card V₂ : ℝ) -
                  2 * (r₂ : RatFunc ℝ)))) =
        ∏ u : V₁, (((RatFunc.X : RatFunc ℝ) -
            RatFunc.C ((Fintype.card V₂ : ℝ) + 2 * (r₂ : ℝ))) *
          ((RatFunc.X : RatFunc ℝ) - RatFunc.C
            ((Fintype.card V₂ : ℝ) * (1 + signlessLapEigenvalues G₁ u))) -
          RatFunc.C ((Fintype.card V₂ : ℝ) ^ 2)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    have h2 : (2 : RatFunc ℝ) = RatFunc.C (2 : ℝ) :=
      (map_ofNat (RatFunc.C : ℝ →+* RatFunc ℝ) 2).symm
    have hd : (RatFunc.X : RatFunc ℝ) - RatFunc.C ((Fintype.card V₂ : ℝ) + 2 * (r₂ : ℝ)) =
        (RatFunc.X : RatFunc ℝ) - algebraMap ℝ (RatFunc ℝ) (Fintype.card V₂ : ℝ) -
          2 * (r₂ : RatFunc ℝ) := by
      simp only [RatFunc.algebraMap_eq_C, map_add, map_mul, map_natCast, ← h2]
      ring
    have hne' : (RatFunc.X : RatFunc ℝ) - algebraMap ℝ (RatFunc ℝ) (Fintype.card V₂ : ℝ) -
        2 * (r₂ : RatFunc ℝ) ≠ 0 := hd ▸ hne
    rw [hd]
    field_simp [hne']
    simp only [RatFunc.algebraMap_eq_C, map_add, map_mul, map_pow, map_natCast, map_one]
    ring
  have h2 : (2 : RatFunc ℝ) = RatFunc.C (2 : ℝ) :=
    (map_ofNat (RatFunc.C : ℝ →+* RatFunc ℝ) 2).symm
  rw [show ((RatFunc.X : RatFunc ℝ) - (RatFunc.C (Fintype.card V₂ : ℝ) +
        RatFunc.C 2 * RatFunc.C (r₂ : ℝ))) =
      (RatFunc.X : RatFunc ℝ) - RatFunc.C ((Fintype.card V₂ : ℝ) + 2 * (r₂ : ℝ)) by
    rw [map_add, map_mul, ← h2]]
  rw [mul_left_comm (((RatFunc.X : RatFunc ℝ) -
      RatFunc.C ((Fintype.card V₂ : ℝ) + 2 * (r₂ : ℝ))) ^ Fintype.card V₁) _ (∏ u : V₁, _),
    hpow, hprod]
  simp only [RatFunc.algebraMap_eq_C, map_pow, map_add, map_mul, map_natCast]

/-- For an `r`-regular finite simple graph on a nonempty vertex set, the leading sorted signless
Laplacian eigenvalue equals `2 * r`. -/
theorem signlessLapEigenvalues₀_zero_eq_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) :
    signlessLapEigenvalues₀ G ⟨0, Fintype.card_pos⟩ = 2 * (r : ℝ) := by
  rw [signlessLapEigenvalues₀_def, ← G.signlessLapSpectralRadius_eq_eigenvalues₀_zero,
    hG.signlessLapSpectralRadius_eq]

private lemma charpoly_signlessLapMatrix_eq_sub_two_mul_prod_succ {V₂ : Type*} [Fintype V₂]
    [DecidableEq V₂] [Nonempty V₂] {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj] {r₂ : ℕ}
    (hG₂ : G₂.IsRegularOfDegree r₂) :
    (G₂.signlessLapMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (2 * (r₂ : ℝ))) *
        ∏ j : Fin (Fintype.card V₂ - 1),
          (Polynomial.X - Polynomial.C (signlessLapEigenvalues₀ G₂ ⟨j.1 + 1, by omega⟩)) := by
  rw [charpoly_signlessLapMatrix_eq_prod_eigenvalues₀]
  have hcard : 1 + (Fintype.card V₂ - 1) = Fintype.card V₂ := by
    have := Fintype.card_pos (α := V₂)
    omega
  let e : Fin (Fintype.card V₂) ≃ Fin (Fintype.card V₂ - 1 + 1) :=
    finCongr (by omega)
  have hprod :
      (∏ i : Fin (Fintype.card V₂),
          (Polynomial.X - Polynomial.C (signlessLapEigenvalues₀ G₂ i))) =
        ∏ i : Fin (Fintype.card V₂ - 1 + 1),
          (Polynomial.X - Polynomial.C (signlessLapEigenvalues₀ G₂ (e.symm i))) :=
    (Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl).symm
  rw [hprod, Fin.prod_univ_succ]
  have hzero : signlessLapEigenvalues₀ G₂ (e.symm 0) = 2 * (r₂ : ℝ) := by
    simpa [e] using signlessLapEigenvalues₀_zero_eq_of_isRegularOfDegree hG₂
  rw [hzero]
  refine congrArg ((Polynomial.X - Polynomial.C (2 * (r₂ : ℝ))) * ·)
    (Finset.prod_congr rfl fun j _ ↦ ?_)
  have heq : (⟨j.1 + 1, by omega⟩ : Fin (Fintype.card V₂)) = e.symm j.succ := by
    ext
    simp [e]
  rw [← heq]

/-- Cancelled polynomial factorization of `((graphProd G₁ G₂).signlessLapMatrix ℝ).charpoly` in
`ℝ[X]` when `G₁` is `r₁`-regular, `G₂` is `r₂`-regular, and `V₂` is nonempty. -/
theorem charpoly_signlessLapMatrix_graphProd_eq_of_isRegularOfDegree
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ r₂ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂) :
    ((graphProd G₁ G₂).signlessLapMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C ((r₁ : ℝ) * (Fintype.card V₂ : ℝ) + (Fintype.card V₂ : ℝ))) ^
          (Fintype.card V₁ * (Fintype.card V₂ - 1)) *
        (∏ j : Fin (Fintype.card V₂ - 1),
          (Polynomial.X - Polynomial.C ((Fintype.card V₂ : ℝ) +
            signlessLapEigenvalues₀ G₂
              ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩))) ^ Fintype.card V₁ *
        ∏ u : V₁, ((Polynomial.X - Polynomial.C ((Fintype.card V₂ : ℝ) + 2 * (r₂ : ℝ))) *
          (Polynomial.X - Polynomial.C ((Fintype.card V₂ : ℝ) *
            (1 + signlessLapEigenvalues G₁ u))) -
          Polynomial.C ((Fintype.card V₂ : ℝ) ^ 2)) := by
  have hpoly := charpoly_signlessLapMatrix_graphProd_poly_of_isRegularOfDegree hG₁ hG₂
  have hG₂' :
      (G₂.signlessLapMatrix ℝ).charpoly.comp (Polynomial.X - Polynomial.C (Fintype.card V₂ : ℝ)) =
        (Polynomial.X - Polynomial.C ((Fintype.card V₂ : ℝ) + 2 * (r₂ : ℝ))) *
          ∏ j : Fin (Fintype.card V₂ - 1),
            (Polynomial.X - Polynomial.C ((Fintype.card V₂ : ℝ) +
              signlessLapEigenvalues₀ G₂ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩)) := by
    rw [charpoly_signlessLapMatrix_eq_sub_two_mul_prod_succ hG₂, Polynomial.mul_comp,
      Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.prod_comp]
    have hl :
        Polynomial.X - Polynomial.C (Fintype.card V₂ : ℝ) - Polynomial.C (2 * (r₂ : ℝ)) =
          Polynomial.X - Polynomial.C ((Fintype.card V₂ : ℝ) + 2 * (r₂ : ℝ)) := by
      simp only [map_add]
      ring
    rw [hl]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_add]
    ring
  rw [hG₂', mul_pow] at hpoly
  have hne :
      (Polynomial.X - Polynomial.C ((Fintype.card V₂ : ℝ) + 2 * (r₂ : ℝ))) ^ Fintype.card V₁ ≠
        0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  refine mul_left_cancel₀ hne ?_
  calc
    (Polynomial.X - Polynomial.C ((Fintype.card V₂ : ℝ) + 2 * (r₂ : ℝ))) ^ Fintype.card V₁ *
        ((graphProd G₁ G₂).signlessLapMatrix ℝ).charpoly
      = (Polynomial.X -
            Polynomial.C ((r₁ : ℝ) * (Fintype.card V₂ : ℝ) + (Fintype.card V₂ : ℝ))) ^
            (Fintype.card V₁ * (Fintype.card V₂ - 1)) *
          ((Polynomial.X - Polynomial.C ((Fintype.card V₂ : ℝ) + 2 * (r₂ : ℝ))) ^ Fintype.card V₁ *
            (∏ j : Fin (Fintype.card V₂ - 1),
              (Polynomial.X - Polynomial.C ((Fintype.card V₂ : ℝ) +
                signlessLapEigenvalues₀ G₂
                  ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩))) ^ Fintype.card V₁) *
          ∏ u : V₁, ((Polynomial.X - Polynomial.C ((Fintype.card V₂ : ℝ) + 2 * (r₂ : ℝ))) *
            (Polynomial.X - Polynomial.C ((Fintype.card V₂ : ℝ) *
              (1 + signlessLapEigenvalues G₁ u))) -
            Polynomial.C ((Fintype.card V₂ : ℝ) ^ 2)) := hpoly
    _ = (Polynomial.X - Polynomial.C ((Fintype.card V₂ : ℝ) + 2 * (r₂ : ℝ))) ^ Fintype.card V₁ *
          ((Polynomial.X -
              Polynomial.C ((r₁ : ℝ) * (Fintype.card V₂ : ℝ) + (Fintype.card V₂ : ℝ))) ^
              (Fintype.card V₁ * (Fintype.card V₂ - 1)) *
            (∏ j : Fin (Fintype.card V₂ - 1),
              (Polynomial.X - Polynomial.C ((Fintype.card V₂ : ℝ) +
                signlessLapEigenvalues₀ G₂
                  ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩))) ^ Fintype.card V₁ *
            ∏ u : V₁, ((Polynomial.X - Polynomial.C ((Fintype.card V₂ : ℝ) + 2 * (r₂ : ℝ))) *
              (Polynomial.X - Polynomial.C ((Fintype.card V₂ : ℝ) *
                (1 + signlessLapEigenvalues G₁ u))) -
              Polynomial.C ((Fintype.card V₂ : ℝ) ^ 2))) := by ring

/-- Repaired $n_2 = 1$ corollary for the signless Laplacian: when `Unique V₂` and `G₁` is
`r₁`-regular, the signless Laplacian characteristic polynomial of `G₁.corona G₂` matches that of
`graphProd G₁ G₂` and satisfies the $n_2 = 1$ signless Laplacian formula. -/
theorem charpoly_signlessLapMatrix_corona_of_isRegularOfDegree
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [DecidableEq V₂] [Unique V₂]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) :
    algebraMap ℝ[X] (RatFunc ℝ) ((G₁.corona G₂).signlessLapMatrix ℝ).charpoly =
      algebraMap ℝ[X] (RatFunc ℝ) ((graphProd G₁ G₂).signlessLapMatrix ℝ).charpoly ∧
    algebraMap ℝ[X] (RatFunc ℝ) ((G₁.corona G₂).signlessLapMatrix ℝ).charpoly =
      algebraMap ℝ[X] (RatFunc ℝ)
        (((G₂.signlessLapMatrix ℝ).charpoly.comp (Polynomial.X - 1)) ^ Fintype.card V₁) *
      ∏ u : V₁, ((RatFunc.X : RatFunc ℝ) - 1 -
        algebraMap ℝ (RatFunc ℝ) (signlessLapEigenvalues G₁ u) -
        matrixCoronalShift (G₂.signlessLapMatrix ℝ) 1) := by
  have heq : algebraMap ℝ[X] (RatFunc ℝ) ((G₁.corona G₂).signlessLapMatrix ℝ).charpoly =
      algebraMap ℝ[X] (RatFunc ℝ) ((graphProd G₁ G₂).signlessLapMatrix ℝ).charpoly := by
    congr 1
    convert (charpoly_signlessLapMatrix_graphProd_unique G₁ G₂ ℝ).symm
  refine ⟨heq, ?_⟩
  rw [heq, charpoly_signlessLapMatrix_graphProd_of_isRegularOfDegree_left G₂ hG₁]
  simp [Fintype.card_unique]

/-- For every bipartite finite simple graph `H`, the signless Laplacian matrix and the Laplacian
matrix have the same characteristic polynomial (via a `±1` diagonal signature similarity). -/
theorem charpoly_signlessLapMatrix_eq_lapMatrix_of_isBipartite
    {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hH : H.IsBipartite) :
    (H.signlessLapMatrix ℝ).charpoly = (H.lapMatrix ℝ).charpoly := by
  classical
  obtain ⟨s, t, hst⟩ := SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mp hH
  let S : Matrix W W ℝ := Matrix.diagonal fun w ↦ if w ∈ s then (1 : ℝ) else -1
  have hS_sq : S * S = 1 := by
    ext u v
    by_cases huv : u = v
    · subst huv
      by_cases hu : u ∈ s <;> simp [S, hu]
    · simp [S, huv]
  have hconj : S * H.lapMatrix ℝ * S = H.signlessLapMatrix ℝ := by
    ext u v
    simp only [S, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases huv : u = v
    · subst huv
      by_cases hu : u ∈ s <;> simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hu]
    · by_cases hadj : H.Adj u v
      · rcases hst.mem_of_adj hadj with ⟨hus, hvt⟩ | ⟨hut, hvs⟩
        · have hvs' : v ∉ s := Set.disjoint_right.mp hst.disjoint hvt
          simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply,
            huv, hadj, hus, hvs']
        · have hus' : u ∉ s := Set.disjoint_right.mp hst.disjoint hut
          simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply,
            huv, hadj, hus', hvs]
      · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, huv, hadj]
  rw [← hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hS_sq, Matrix.one_mul]

/-- The Frucht--Harary corona `G₁.corona G₂` of a bipartite graph `G₁` with a single-vertex
graph `G₂` (`Unique V₂`) is bipartite. -/
theorem isBipartite_corona_of_unique {V₁ V₂ : Type*} [Unique V₂] {G₁ : SimpleGraph V₁}
    (G₂ : SimpleGraph V₂) (hG₁ : G₁.IsBipartite) :
    (G₁.corona G₂).IsBipartite := by
  obtain ⟨c⟩ := hG₁
  refine ⟨SimpleGraph.Coloring.mk (fun x ↦ match x with
    | .inl u => c u
    | .inr p => 1 - c p.1) ?_⟩
  intro x y hxy
  rcases x with u | ⟨u, w⟩ <;> rcases y with v | ⟨v, z⟩
  · exact c.valid (SimpleGraph.corona_adj_inl_inl.mp hxy)
  · have huv : u = v := SimpleGraph.corona_adj_inl_inr.mp hxy
    subst huv
    rcases Fin.exists_fin_two.mp ⟨c u, rfl⟩ with h | h <;> simp [h]
  · have huv : u = v := SimpleGraph.corona_adj_inr_inl.mp hxy
    subst huv
    rcases Fin.exists_fin_two.mp ⟨c u, rfl⟩ with h | h <;> simp [h]
  · have hadj := (SimpleGraph.corona_adj_inr_inr.mp hxy).2
    rw [Subsingleton.elim w z] at hadj
    exact (G₂.loopless.irrefl z hadj).elim

/-- When `G₁` is bipartite and `V₂` is a singleton (`Unique V₂`), the signless Laplacian
characteristic polynomial of `graphProd G₁ G₂` equals the Laplacian characteristic polynomial of
`G₁.corona G₂`. -/
theorem charpoly_signlessLapMatrix_graphProd_eq_lapMatrix_corona_of_isBipartite
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [DecidableEq V₂] [Unique V₂]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hG₁ : G₁.IsBipartite) :
    ((graphProd G₁ G₂).signlessLapMatrix ℝ).charpoly = ((G₁.corona G₂).lapMatrix ℝ).charpoly := by
  have heq :
      ((graphProd G₁ G₂).signlessLapMatrix ℝ).charpoly =
        ((G₁.corona G₂).signlessLapMatrix ℝ).charpoly := by
    convert charpoly_signlessLapMatrix_graphProd_unique G₁ G₂ ℝ
  rw [heq,
    charpoly_signlessLapMatrix_eq_lapMatrix_of_isBipartite (isBipartite_corona_of_unique G₂ hG₁)]

/-- Left factor $Q$-cospectrality preservation: if `G₁` and `G₂` are regular and $Q$-cospectral,
then `graphProd G₁ G` and `graphProd G₂ G` are $Q$-cospectral for every finite simple graph `G`. -/
theorem areSignlessLapCospectral_graphProd_left
    {V₁ V₂ V : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Fintype V] [DecidableEq V] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {r₁ r₂ : ℕ}
    (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (hcos : AreSignlessLapCospectral G₁ G₂) (G : SimpleGraph V) [DecidableRel G.Adj] :
    AreSignlessLapCospectral (graphProd G₁ G) (graphProd G₂ G) := by
  by_cases hV : Nonempty V
  · by_cases hV₁ : Nonempty V₁
    · have hcard : Fintype.card V₁ = Fintype.card V₂ := hcos.card_eq
      have hr : r₁ = r₂ := areSignlessLapCospectral_degree_eq_of_isRegularOfDegree hcos hG₁ hG₂
      have hlist : List.ofFn (signlessLapEigenvalues₀ G₁) =
          List.ofFn (signlessLapEigenvalues₀ G₂) :=
        (areSignlessLapCospectral_iff_list_eigenvalues₀_eq G₁ G₂).mp hcos
      rw [areSignlessLapCospectral_def]
      apply FaithfulSMul.algebraMap_injective ℝ[X] (RatFunc ℝ)
      rw [charpoly_signlessLapMatrix_graphProd_of_isRegularOfDegree_left G hG₁,
        charpoly_signlessLapMatrix_graphProd_of_isRegularOfDegree_left G hG₂, hr, hcard]
      congr 1
      let f : ℝ → RatFunc ℝ := fun x ↦
        (RatFunc.X : RatFunc ℝ) - algebraMap ℝ (RatFunc ℝ) (Fintype.card V : ℝ) -
          algebraMap ℝ (RatFunc ℝ) ((Fintype.card V : ℝ) * x) -
          algebraMap ℝ (RatFunc ℝ) (Fintype.card V : ℝ) *
            matrixCoronalShift (G.signlessLapMatrix ℝ) (Fintype.card V : ℝ)
      have h1 : (∏ u : V₁, f (signlessLapEigenvalues G₁ u)) =
          ∏ i : Fin (Fintype.card V₁), f (signlessLapEigenvalues₀ G₁ i) :=
        (Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)) _ _ fun i ↦ by
          rw [signlessLapEigenvalues_def, signlessLapEigenvalues₀_def,
            Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]).symm
      have h2 : (∏ v : V₂, f (signlessLapEigenvalues G₂ v)) =
          ∏ j : Fin (Fintype.card V₂), f (signlessLapEigenvalues₀ G₂ j) :=
        (Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)) _ _ fun j ↦ by
          rw [signlessLapEigenvalues_def, signlessLapEigenvalues₀_def,
            Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]).symm
      change (∏ u : V₁, f (signlessLapEigenvalues G₁ u)) =
        ∏ v : V₂, f (signlessLapEigenvalues G₂ v)
      rw [h1, h2, ← List.prod_ofFn, ← List.prod_ofFn]
      have hl :
          List.ofFn (f ∘ signlessLapEigenvalues₀ G₁) =
            List.ofFn (f ∘ signlessLapEigenvalues₀ G₂) := by
        rw [← List.map_ofFn, ← List.map_ofFn, hlist]
      exact congrArg List.prod hl
    · have : IsEmpty V₁ := not_nonempty_iff.mp hV₁
      have : IsEmpty V₂ :=
        Fintype.card_eq_zero_iff.mp (hcos.card_eq.symm.trans Fintype.card_eq_zero)
      rw [areSignlessLapCospectral_def, Matrix.charpoly_isEmpty, Matrix.charpoly_isEmpty]
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [areSignlessLapCospectral_def, Matrix.charpoly_isEmpty, Matrix.charpoly_isEmpty]

/-- Left factor $Q$-cospectrality preservation from adjacency cospectrality of regular graphs. -/
theorem areSignlessLapCospectral_graphProd_left_of_areCospectral
    {V₁ V₂ V : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Fintype V] [DecidableEq V] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {r₁ r₂ : ℕ}
    (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (hcos : G₁.AreCospectral G₂) (G : SimpleGraph V) [DecidableRel G.Adj] :
    AreSignlessLapCospectral (graphProd G₁ G) (graphProd G₂ G) :=
  areSignlessLapCospectral_graphProd_left hG₁ hG₂
    ((areCospectral_iff_areSignlessLapCospectral_of_isRegularOfDegree hG₁ hG₂).mp hcos) G

/-- Right factor $Q$-cospectrality preservation for arbitrary finite simple graphs `G`, `G₁`, `G₂`:
if `G₁` and `G₂` are $Q$-cospectral with `signlessLapCoronal G₁ = signlessLapCoronal G₂`, then
`graphProd G G₁` and `graphProd G G₂` are $Q$-cospectral. -/
theorem areSignlessLapCospectral_graphProd_right
    {V V₁ V₂ : Type*} [Fintype V] [DecidableEq V] [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (G : SimpleGraph V) {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} [DecidableRel G.Adj] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hcos : AreSignlessLapCospectral G₁ G₂) (hcor : signlessLapCoronal G₁ = signlessLapCoronal G₂) :
    AreSignlessLapCospectral (graphProd G G₁) (graphProd G G₂) := by
  have hcard : Fintype.card V₁ = Fintype.card V₂ := hcos.card_eq
  let e : V₁ ≃ V₂ := Fintype.equivOfCardEq hcard
  let E : V × V₁ ≃ V × V₂ := (Equiv.refl V).prodCongr e
  have hshift :
      matrixCoronalShift (G₁.signlessLapMatrix ℝ) (Fintype.card V₁ : ℝ) =
        matrixCoronalShift (G₂.signlessLapMatrix ℝ) (Fintype.card V₂ : ℝ) := by
    rw [← ratFuncShift_matrixCoronal, ← ratFuncShift_matrixCoronal, ← signlessLapCoronal_def,
      ← signlessLapCoronal_def, hcard, hcor]
  rw [areSignlessLapCospectral_def]
  apply FaithfulSMul.algebraMap_injective ℝ[X] (RatFunc ℝ)
  rw [ratFunc_charpoly_signlessLapMatrix_graphProd_schur G G₁,
    ratFunc_charpoly_signlessLapMatrix_graphProd_schur G G₂]
  have hchar : algebraMap ℝ[X] (RatFunc ℝ)
      (((G₁.signlessLapMatrix ℝ).charpoly.comp
        (Polynomial.X - Polynomial.C (Fintype.card V₁ : ℝ))) ^ Fintype.card V) =
      algebraMap ℝ[X] (RatFunc ℝ)
        (((G₂.signlessLapMatrix ℝ).charpoly.comp
          (Polynomial.X - Polynomial.C (Fintype.card V₂ : ℝ))) ^ Fintype.card V) := by
    rw [(areSignlessLapCospectral_def G₁ G₂).mp hcos, hcard]
  rw [hchar, hshift, hcard]
  congr 1
  rw [← Matrix.det_reindex_self E]
  congr 1
  ext ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
  by_cases hu : u₁ = u₂ <;> by_cases hw : w₁ = w₂ <;>
    simp [E, Matrix.reindex_apply, Matrix.submatrix_apply, hu, hw]

end SignlessLaplacianSpectrum

end Papers.arxiv_2410_13388
