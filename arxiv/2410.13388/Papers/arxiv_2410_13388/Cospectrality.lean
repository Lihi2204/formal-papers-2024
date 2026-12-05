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

public import PaperLib.Combinatorics.SpectralGraph.GeneralizedCospectral
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2410_13388.GraphProduct

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Laplacian and Signless Laplacian Eigenvalues and Cospectrality

This module formalizes in Lean with standard axioms the spectral eigenvalue enumerations and
Laplacian / signless Laplacian cospectrality infrastructure supporting Subsections 3.2 and 3.3 of
Bishal Sonar and Ravi Srivastava, *A graph product and its Application* (`arXiv:2410.13388`):

1. **Laplacian and signless Laplacian eigenvalue enumerations**:
   `lapEigenvalues`, `lapEigenvalues₀`, `signlessLapEigenvalues`, `signlessLapEigenvalues₀`,
   sortedness, nonnegativity, characteristic polynomial factorizations, and Hermitian determinant /
   power-trace identities over `RatFunc ℝ` and `ℝ`.
2. **Cospectrality (`AreLapCospectral`, `AreSignlessLapCospectral`)**:
   equivalence relations, vertex-count and integer-charpoly characterizations, equality of sorted
   eigenvalue lists and power traces, regularity degree preservation, and full equivalence with
   adjacency cospectrality (`SimpleGraph.AreCospectral`) on regular graphs.

## Main declarations

- **Eigenvalues and spectral determinants**:
  `Papers.arxiv_2410_13388.lapEigenvalues`, `Papers.arxiv_2410_13388.lapEigenvalues₀`,
  `Papers.arxiv_2410_13388.lapEigenvalues₀_antitone`,
  `Papers.arxiv_2410_13388.lapEigenvalues_nonneg`,
  `Papers.arxiv_2410_13388.charpoly_lapMatrix_eq_prod`,
  `Papers.arxiv_2410_13388.charpoly_lapMatrix_eq_prod_eigenvalues₀`,
  `Papers.arxiv_2410_13388.signlessLapEigenvalues`,
  `Papers.arxiv_2410_13388.signlessLapEigenvalues₀`,
  `Papers.arxiv_2410_13388.signlessLapEigenvalues₀_antitone`,
  `Papers.arxiv_2410_13388.signlessLapEigenvalues_nonneg`,
  `Papers.arxiv_2410_13388.charpoly_signlessLapMatrix_eq_prod`,
  `Papers.arxiv_2410_13388.charpoly_signlessLapMatrix_eq_prod_eigenvalues₀`,
  `Papers.arxiv_2410_13388.det_smul_one_sub_smul_map_of_isHermitian`,
  `Papers.arxiv_2410_13388.isHermitian_trace_pow_eq_sum_roots`.
- **Cospectrality and regular equivalences**:
  `Papers.arxiv_2410_13388.AreLapCospectral`,
  `Papers.arxiv_2410_13388.AreSignlessLapCospectral`,
  `Papers.arxiv_2410_13388.areLapCospectral_iff_charpoly_int`,
  `Papers.arxiv_2410_13388.areSignlessLapCospectral_iff_charpoly_int`,
  `Papers.arxiv_2410_13388.areLapCospectral_iff_list_eigenvalues₀_eq`,
  `Papers.arxiv_2410_13388.areSignlessLapCospectral_iff_list_eigenvalues₀_eq`,
  `Papers.arxiv_2410_13388.areCospectral_degree_eq_of_isRegularOfDegree`,
  `Papers.arxiv_2410_13388.areLapCospectral_degree_eq_of_isRegularOfDegree`,
  `Papers.arxiv_2410_13388.areSignlessLapCospectral_degree_eq_of_isRegularOfDegree`,
  `Papers.arxiv_2410_13388.charpoly_lapMatrix_of_isRegularOfDegree`,
  `Papers.arxiv_2410_13388.charpoly_signlessLapMatrix_of_isRegularOfDegree`,
  `Papers.arxiv_2410_13388.areCospectral_iff_areLapCospectral_of_isRegularOfDegree`,
  `Papers.arxiv_2410_13388.areCospectral_iff_areSignlessLapCospectral_of_isRegularOfDegree`,
  `Papers.arxiv_2410_13388.areLapCospectral_iff_areSignlessLapCospectral_of_isRegularOfDegree`.

## Source correspondence

Supports the eigenvalue and cospectrality statements in `main.tex`
Subsections 3.2 and 3.3 (lines 125--225).

## Formalization Notes

None in this module (errata counterexamples for Subsections 3.2--3.3 are formalized in
`Papers/arxiv_2410_13388/SpectralCounterexamples.lean`).
-/

public section

open scoped Finset Kronecker Matrix Polynomial

namespace Papers.arxiv_2410_13388

/-! ### 1. Eigenvalue Enumerations and Spectral Polynomials -/

section Eigenvalues

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Real Laplacian eigenvalues of a finite simple graph `G`, indexed by `V`. -/
@[expose]
noncomputable def lapEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj] : V → ℝ :=
  (G.isHermitian_lapMatrix ℝ).eigenvalues

/-- Definitional unfolding of `lapEigenvalues`. -/
theorem lapEigenvalues_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    lapEigenvalues G = (G.isHermitian_lapMatrix ℝ).eigenvalues :=
  rfl

/-- Decreasingly sorted real Laplacian eigenvalues of a finite simple graph `G`, indexed by
`Fin (Fintype.card V)`. -/
@[expose]
noncomputable def lapEigenvalues₀ (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fin (Fintype.card V) → ℝ :=
  (G.isHermitian_lapMatrix ℝ).eigenvalues₀

/-- Definitional unfolding of `lapEigenvalues₀`. -/
theorem lapEigenvalues₀_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    lapEigenvalues₀ G = (G.isHermitian_lapMatrix ℝ).eigenvalues₀ :=
  rfl

/-- `lapEigenvalues₀ G` is antitone (nonincreasing). -/
theorem lapEigenvalues₀_antitone (G : SimpleGraph V) [DecidableRel G.Adj] :
    Antitone (lapEigenvalues₀ G) :=
  (G.isHermitian_lapMatrix ℝ).eigenvalues₀_antitone

/-- Every Laplacian eigenvalue of a finite simple graph `G` is nonnegative. -/
theorem lapEigenvalues_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    0 ≤ lapEigenvalues G u := by
  rw [lapEigenvalues_def]
  exact (G.posSemidef_lapMatrix ℝ).eigenvalues_nonneg u

/-- Factorization of `(G.lapMatrix ℝ).charpoly` into linear factors over `lapEigenvalues G`. -/
theorem charpoly_lapMatrix_eq_prod (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).charpoly =
      ∏ u : V, (Polynomial.X - Polynomial.C (lapEigenvalues G u)) := by
  simpa [lapEigenvalues_def] using (G.isHermitian_lapMatrix ℝ).charpoly_eq

/-- Factorization of `(G.lapMatrix ℝ).charpoly` into linear factors over `lapEigenvalues₀ G`. -/
theorem charpoly_lapMatrix_eq_prod_eigenvalues₀ (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).charpoly =
      ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (lapEigenvalues₀ G i)) := by
  rw [charpoly_lapMatrix_eq_prod]
  exact (Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)) _ _ fun i ↦ by
    rw [lapEigenvalues_def, lapEigenvalues₀_def, Matrix.IsHermitian.eigenvalues,
      Equiv.symm_apply_apply]).symm

/-- Real signless Laplacian eigenvalues of a finite simple graph `G`, indexed by `V`. -/
@[expose]
noncomputable def signlessLapEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj] : V → ℝ :=
  (G.isHermitian_signlessLapMatrix ℝ).eigenvalues

/-- Definitional unfolding of `signlessLapEigenvalues`. -/
theorem signlessLapEigenvalues_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    signlessLapEigenvalues G = (G.isHermitian_signlessLapMatrix ℝ).eigenvalues :=
  rfl

/-- Decreasingly sorted real signless Laplacian eigenvalues of a finite simple graph `G`, indexed
by `Fin (Fintype.card V)`. -/
@[expose]
noncomputable def signlessLapEigenvalues₀ (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fin (Fintype.card V) → ℝ :=
  (G.isHermitian_signlessLapMatrix ℝ).eigenvalues₀

/-- Definitional unfolding of `signlessLapEigenvalues₀`. -/
theorem signlessLapEigenvalues₀_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    signlessLapEigenvalues₀ G = (G.isHermitian_signlessLapMatrix ℝ).eigenvalues₀ :=
  rfl

/-- `signlessLapEigenvalues₀ G` is antitone (nonincreasing). -/
theorem signlessLapEigenvalues₀_antitone (G : SimpleGraph V) [DecidableRel G.Adj] :
    Antitone (signlessLapEigenvalues₀ G) :=
  (G.isHermitian_signlessLapMatrix ℝ).eigenvalues₀_antitone

/-- Every signless Laplacian eigenvalue of a finite simple graph `G` is nonnegative. -/
theorem signlessLapEigenvalues_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    0 ≤ signlessLapEigenvalues G u := by
  rw [signlessLapEigenvalues_def]
  exact G.posSemidef_signlessLapMatrix.eigenvalues_nonneg u

/-- Factorization of `(G.signlessLapMatrix ℝ).charpoly` into linear factors over
`signlessLapEigenvalues G`. -/
theorem charpoly_signlessLapMatrix_eq_prod (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.signlessLapMatrix ℝ).charpoly =
      ∏ u : V, (Polynomial.X - Polynomial.C (signlessLapEigenvalues G u)) := by
  simpa [signlessLapEigenvalues_def] using (G.isHermitian_signlessLapMatrix ℝ).charpoly_eq

/-- Factorization of `(G.signlessLapMatrix ℝ).charpoly` into linear factors over
`signlessLapEigenvalues₀ G`. -/
theorem charpoly_signlessLapMatrix_eq_prod_eigenvalues₀ (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.signlessLapMatrix ℝ).charpoly =
      ∏ i : Fin (Fintype.card V),
        (Polynomial.X - Polynomial.C (signlessLapEigenvalues₀ G i)) := by
  rw [charpoly_signlessLapMatrix_eq_prod]
  exact (Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)) _ _ fun i ↦ by
    rw [signlessLapEigenvalues_def, signlessLapEigenvalues₀_def, Matrix.IsHermitian.eigenvalues,
      Equiv.symm_apply_apply]).symm

/-- Spectral determinant formula over `RatFunc ℝ`: for any real Hermitian matrix `M`,
`det (y • I - a • M) = ∏ i, (y - a * M.eigenvalues i)`. -/
theorem det_smul_one_sub_smul_map_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) (y : RatFunc ℝ) (a : ℝ) :
    (y • (1 : Matrix n n (RatFunc ℝ)) -
        (algebraMap ℝ (RatFunc ℝ) a) • M.map (algebraMap ℝ (RatFunc ℝ))).det =
      ∏ i : n, (y - algebraMap ℝ (RatFunc ℝ) (a * hM.eigenvalues i)) := by
  let c : ℝ →+* RatFunc ℝ := algebraMap ℝ (RatFunc ℝ)
  let U : Matrix n n ℝ := hM.eigenvectorUnitary
  let Us : Matrix n n ℝ := star (hM.eigenvectorUnitary : Matrix n n ℝ)
  have hspec : M = U * Matrix.diagonal hM.eigenvalues * Us := by
    have h := hM.spectral_theorem
    simpa [U, Us, Unitary.conjStarAlgAut_apply, Function.comp_def] using h
  have hU1 : U * Us = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hU1_map : U.map c * Us.map c = 1 := by
    rw [← Matrix.map_mul, hU1]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hUdet : (U.map c).det * (Us.map c).det = 1 := by
    rw [← Matrix.det_mul, hU1_map, Matrix.det_one]
  have hmat :
      y • (1 : Matrix n n (RatFunc ℝ)) - c a • M.map c =
        U.map c * Matrix.diagonal (fun i ↦ y - c (a * hM.eigenvalues i)) * Us.map c := by
    have hMmap : M.map c = U.map c * (Matrix.diagonal hM.eigenvalues).map c * Us.map c := by
      conv_lhs => rw [hspec]
      rw [Matrix.map_mul, Matrix.map_mul]
    rw [hMmap]
    calc
      y • (1 : Matrix n n (RatFunc ℝ)) -
          c a • (U.map c * (Matrix.diagonal hM.eigenvalues).map c * Us.map c)
        = U.map c * (y • (1 : Matrix n n (RatFunc ℝ))) * Us.map c -
            U.map c * (c a • (Matrix.diagonal hM.eigenvalues).map c) * Us.map c := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1_map]
          congr 1
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = U.map c *
            (y • (1 : Matrix n n (RatFunc ℝ)) - c a • (Matrix.diagonal hM.eigenvalues).map c) *
            Us.map c := by
          rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      _ = U.map c * Matrix.diagonal (fun i ↦ y - c (a * hM.eigenvalues i)) * Us.map c := by
          congr 2
          ext i j
          by_cases hij : i = j
          · subst hij; simp [c, map_mul]
          · simp [hij]
  rw [hmat, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hUdet, one_mul, Matrix.det_diagonal]

/-- Power-trace identity for real Hermitian matrices: `tr(M ^ k) = ∑ λ ∈ M.charpoly.roots, λ ^ k`.
-/
theorem isHermitian_trace_pow_eq_sum_roots {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) (k : ℕ) :
    (M ^ k).trace = (M.charpoly.roots.map (· ^ k)).sum := by
  let U : Matrix n n ℝ := hM.eigenvectorUnitary
  let Us : Matrix n n ℝ := star (hM.eigenvectorUnitary : Matrix n n ℝ)
  have hspec : M = Unitary.conjStarAlgAut ℝ _ hM.eigenvectorUnitary
      (Matrix.diagonal hM.eigenvalues) := by
    simpa [Function.comp_def] using hM.spectral_theorem
  have hpow : M ^ k = U * Matrix.diagonal (fun i ↦ hM.eigenvalues i ^ k) * Us := by
    conv_lhs => rw [hspec]
    rw [← map_pow, Unitary.conjStarAlgAut_apply, Matrix.diagonal_pow]
    rfl
  have htr : (M ^ k).trace = ∑ i : n, hM.eigenvalues i ^ k := by
    rw [hpow, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul,
      Matrix.trace_diagonal]
  rw [htr, hM.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  simp

end Eigenvalues

/-! ### 2. Laplacian and Signless Laplacian Cospectrality -/

section Cospectrality

variable {V₁ V₂ V₃ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  [Fintype V₃] [DecidableEq V₃]

/-- Two finite simple graphs `G₁` and `G₂` are *Laplacian cospectral* ($L$-cospectral) when
their real Laplacian characteristic polynomials coincide. -/
@[expose]
def AreLapCospectral (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] : Prop :=
  (G₁.lapMatrix ℝ).charpoly = (G₂.lapMatrix ℝ).charpoly

/-- Definitional unfolding of `AreLapCospectral`. -/
theorem areLapCospectral_def (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] :
    AreLapCospectral G₁ G₂ ↔ (G₁.lapMatrix ℝ).charpoly = (G₂.lapMatrix ℝ).charpoly :=
  Iff.rfl

/-- Characterization of `AreLapCospectral` in terms of Laplacian characteristic polynomials. -/
@[simp]
theorem areLapCospectral_iff (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] :
    AreLapCospectral G₁ G₂ ↔ (G₁.lapMatrix ℝ).charpoly = (G₂.lapMatrix ℝ).charpoly :=
  Iff.rfl

/-- Reflexivity of `AreLapCospectral`. -/
theorem AreLapCospectral.refl (G : SimpleGraph V₁) [DecidableRel G.Adj] :
    AreLapCospectral G G :=
  rfl

/-- Symmetry of `AreLapCospectral`. -/
@[symm]
theorem AreLapCospectral.symm {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] (h : AreLapCospectral G₁ G₂) : AreLapCospectral G₂ G₁ :=
  Eq.symm h

/-- Transitivity of `AreLapCospectral`. -/
@[trans]
theorem AreLapCospectral.trans {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {G₃ : SimpleGraph V₃}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    (h₁₂ : AreLapCospectral G₁ G₂) (h₂₃ : AreLapCospectral G₂ G₃) :
    AreLapCospectral G₁ G₃ :=
  Eq.trans h₁₂ h₂₃

/-- Laplacian cospectral graphs have the same number of vertices. -/
theorem AreLapCospectral.card_eq {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : AreLapCospectral G₁ G₂) :
    Fintype.card V₁ = Fintype.card V₂ := by
  simpa [Matrix.charpoly_natDegree_eq_dim] using congrArg Polynomial.natDegree h

/-- Ring-homomorphism functoriality for `SimpleGraph.lapMatrix`. -/
theorem map_lapMatrix_ringHom {V R S : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Ring R] [Ring S] (f : R →+* S) :
    (G.lapMatrix R).map f = G.lapMatrix S := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply]
  · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, hij]

/-- Laplacian cospectrality is equivalent to equality of integer Laplacian characteristic
polynomials. -/
theorem areLapCospectral_iff_charpoly_int (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    AreLapCospectral G₁ G₂ ↔ (G₁.lapMatrix ℤ).charpoly = (G₂.lapMatrix ℤ).charpoly := by
  rw [areLapCospectral_def, ← map_lapMatrix_ringHom G₁ (Int.castRingHom ℝ),
    ← map_lapMatrix_ringHom G₂ (Int.castRingHom ℝ), Matrix.charpoly_map, Matrix.charpoly_map]
  exact (Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective).eq_iff

/-- Laplacian cospectral graphs have identical sorted Laplacian eigenvalue lists. -/
theorem areLapCospectral_iff_list_eigenvalues₀_eq (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    AreLapCospectral G₁ G₂ ↔ List.ofFn (lapEigenvalues₀ G₁) = List.ofFn (lapEigenvalues₀ G₂) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [lapEigenvalues₀_def, lapEigenvalues₀_def,
      ← (G₁.isHermitian_lapMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀,
      ← (G₂.isHermitian_lapMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀]
    rw [areLapCospectral_def] at h
    rw [h]
  · rw [areLapCospectral_def, charpoly_lapMatrix_eq_prod_eigenvalues₀,
      charpoly_lapMatrix_eq_prod_eigenvalues₀, ← List.prod_ofFn, ← List.prod_ofFn]
    have hl :
        List.ofFn ((fun x : ℝ ↦ Polynomial.X - Polynomial.C x) ∘ lapEigenvalues₀ G₁) =
          List.ofFn ((fun x : ℝ ↦ Polynomial.X - Polynomial.C x) ∘ lapEigenvalues₀ G₂) := by
      rw [← List.map_ofFn, ← List.map_ofFn, h]
    exact congrArg List.prod hl

/-- Laplacian cospectral graphs have equal traces of all powers `(G.lapMatrix ℝ) ^ k`. -/
theorem AreLapCospectral.trace_lapMatrix_pow_eq {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : AreLapCospectral G₁ G₂) (k : ℕ) :
    ((G₁.lapMatrix ℝ) ^ k).trace = ((G₂.lapMatrix ℝ) ^ k).trace := by
  rw [isHermitian_trace_pow_eq_sum_roots (G₁.isHermitian_lapMatrix ℝ),
    isHermitian_trace_pow_eq_sum_roots (G₂.isHermitian_lapMatrix ℝ), h]

/-- Two finite simple graphs `G₁` and `G₂` are *signless Laplacian cospectral* ($Q$-cospectral)
when their real signless Laplacian characteristic polynomials coincide. -/
@[expose]
def AreSignlessLapCospectral (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] : Prop :=
  (G₁.signlessLapMatrix ℝ).charpoly = (G₂.signlessLapMatrix ℝ).charpoly

/-- Definitional unfolding of `AreSignlessLapCospectral`. -/
theorem areSignlessLapCospectral_def (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    AreSignlessLapCospectral G₁ G₂ ↔
      (G₁.signlessLapMatrix ℝ).charpoly = (G₂.signlessLapMatrix ℝ).charpoly :=
  Iff.rfl

/-- Characterization of `AreSignlessLapCospectral` in terms of signless Laplacian characteristic
polynomials. -/
@[simp]
theorem areSignlessLapCospectral_iff (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    AreSignlessLapCospectral G₁ G₂ ↔
      (G₁.signlessLapMatrix ℝ).charpoly = (G₂.signlessLapMatrix ℝ).charpoly :=
  Iff.rfl

/-- Reflexivity of `AreSignlessLapCospectral`. -/
theorem AreSignlessLapCospectral.refl (G : SimpleGraph V₁) [DecidableRel G.Adj] :
    AreSignlessLapCospectral G G :=
  rfl

/-- Symmetry of `AreSignlessLapCospectral`. -/
@[symm]
theorem AreSignlessLapCospectral.symm {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : AreSignlessLapCospectral G₁ G₂) :
    AreSignlessLapCospectral G₂ G₁ :=
  Eq.symm h

/-- Transitivity of `AreSignlessLapCospectral`. -/
@[trans]
theorem AreSignlessLapCospectral.trans {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {G₃ : SimpleGraph V₃} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    (h₁₂ : AreSignlessLapCospectral G₁ G₂) (h₂₃ : AreSignlessLapCospectral G₂ G₃) :
    AreSignlessLapCospectral G₁ G₃ :=
  Eq.trans h₁₂ h₂₃

/-- Signless Laplacian cospectral graphs have the same number of vertices. -/
theorem AreSignlessLapCospectral.card_eq {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : AreSignlessLapCospectral G₁ G₂) :
    Fintype.card V₁ = Fintype.card V₂ := by
  simpa [Matrix.charpoly_natDegree_eq_dim] using congrArg Polynomial.natDegree h

/-- Ring-homomorphism functoriality for `SimpleGraph.signlessLapMatrix`. -/
theorem map_signlessLapMatrix_ringHom {V R S : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Semiring R] [Semiring S] (f : R →+* S) :
    (G.signlessLapMatrix R).map f = G.signlessLapMatrix S := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Signless Laplacian cospectrality is equivalent to equality of integer signless Laplacian
characteristic polynomials. -/
theorem areSignlessLapCospectral_iff_charpoly_int (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    AreSignlessLapCospectral G₁ G₂ ↔
      (G₁.signlessLapMatrix ℤ).charpoly = (G₂.signlessLapMatrix ℤ).charpoly := by
  rw [areSignlessLapCospectral_def, ← map_signlessLapMatrix_ringHom G₁ (Int.castRingHom ℝ),
    ← map_signlessLapMatrix_ringHom G₂ (Int.castRingHom ℝ), Matrix.charpoly_map,
    Matrix.charpoly_map]
  exact (Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective).eq_iff

/-- Signless Laplacian cospectral graphs have identical sorted signless Laplacian eigenvalue
lists. -/
theorem areSignlessLapCospectral_iff_list_eigenvalues₀_eq (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    AreSignlessLapCospectral G₁ G₂ ↔
      List.ofFn (signlessLapEigenvalues₀ G₁) = List.ofFn (signlessLapEigenvalues₀ G₂) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [signlessLapEigenvalues₀_def, signlessLapEigenvalues₀_def,
      ← (G₁.isHermitian_signlessLapMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀,
      ← (G₂.isHermitian_signlessLapMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀]
    rw [areSignlessLapCospectral_def] at h
    rw [h]
  · rw [areSignlessLapCospectral_def, charpoly_signlessLapMatrix_eq_prod_eigenvalues₀,
      charpoly_signlessLapMatrix_eq_prod_eigenvalues₀, ← List.prod_ofFn, ← List.prod_ofFn]
    have hl :
        List.ofFn ((fun x : ℝ ↦ Polynomial.X - Polynomial.C x) ∘ signlessLapEigenvalues₀ G₁) =
          List.ofFn ((fun x : ℝ ↦ Polynomial.X - Polynomial.C x) ∘ signlessLapEigenvalues₀ G₂) :=
      by rw [← List.map_ofFn, ← List.map_ofFn, h]
    exact congrArg List.prod hl

/-- Signless Laplacian cospectral graphs have equal traces of all powers
`(G.signlessLapMatrix ℝ) ^ k`. -/
theorem AreSignlessLapCospectral.trace_signlessLapMatrix_pow_eq {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h : AreSignlessLapCospectral G₁ G₂) (k : ℕ) :
    ((G₁.signlessLapMatrix ℝ) ^ k).trace = ((G₂.signlessLapMatrix ℝ) ^ k).trace := by
  rw [isHermitian_trace_pow_eq_sum_roots (G₁.isHermitian_signlessLapMatrix ℝ),
    isHermitian_trace_pow_eq_sum_roots (G₂.isHermitian_signlessLapMatrix ℝ), h]

private lemma trace_lapMatrix_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r) :
    (G.lapMatrix ℝ).trace = (Fintype.card V : ℝ) * (r : ℝ) := by
  simp [Matrix.trace, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hG.degree_eq]

private lemma trace_signlessLapMatrix_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r) :
    (G.signlessLapMatrix ℝ).trace = (Fintype.card V : ℝ) * (r : ℝ) := by
  simp [Matrix.trace, hG.degree_eq]

/-- Adjacency-cospectral regular graphs on a nonempty vertex set have the same regularity degree.
-/
theorem areCospectral_degree_eq_of_isRegularOfDegree [Nonempty V₁] {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {r₁ r₂ : ℕ}
    (hcos : G₁.AreCospectral G₂) (hG₁ : G₁.IsRegularOfDegree r₁)
    (hG₂ : G₂.IsRegularOfDegree r₂) : r₁ = r₂ := by
  have hcard : Fintype.card V₁ = Fintype.card V₂ := hcos.card_eq
  have hedge : G₁.edgeFinset.card = G₂.edgeFinset.card := hcos.card_edgeFinset_eq
  have h1 : ∑ v : V₁, G₁.degree v = Fintype.card V₁ * r₁ := by simp [hG₁.degree_eq]
  have h2 : ∑ v : V₂, G₂.degree v = Fintype.card V₂ * r₂ := by simp [hG₂.degree_eq]
  rw [G₁.sum_degrees_eq_twice_card_edges] at h1
  rw [G₂.sum_degrees_eq_twice_card_edges] at h2
  have hmul : Fintype.card V₁ * r₁ = Fintype.card V₁ * r₂ := by
    calc
      Fintype.card V₁ * r₁ = 2 * G₁.edgeFinset.card := h1.symm
      _ = 2 * G₂.edgeFinset.card := by rw [hedge]
      _ = Fintype.card V₂ * r₂ := h2
      _ = Fintype.card V₁ * r₂ := by rw [hcard]
  exact Nat.mul_left_cancel Fintype.card_pos hmul

/-- Laplacian-cospectral regular graphs on a nonempty vertex set have the same regularity degree.
-/
theorem areLapCospectral_degree_eq_of_isRegularOfDegree [Nonempty V₁] {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {r₁ r₂ : ℕ}
    (hcos : AreLapCospectral G₁ G₂) (hG₁ : G₁.IsRegularOfDegree r₁)
    (hG₂ : G₂.IsRegularOfDegree r₂) : r₁ = r₂ := by
  have hcard : Fintype.card V₁ = Fintype.card V₂ := hcos.card_eq
  have hne₂ : Nonempty V₂ := Fintype.card_pos_iff.mp (hcard ▸ Fintype.card_pos)
  have htr : (G₁.lapMatrix ℝ).trace = (G₂.lapMatrix ℝ).trace := by
    rw [Matrix.trace_eq_neg_charpoly_coeff, Matrix.trace_eq_neg_charpoly_coeff,
      (areLapCospectral_def G₁ G₂).mp hcos, hcard]
  rw [trace_lapMatrix_of_isRegularOfDegree hG₁, trace_lapMatrix_of_isRegularOfDegree hG₂,
    hcard] at htr
  have hpos : (Fintype.card V₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_ne_zero)
  exact Nat.cast_injective (mul_left_cancel₀ hpos htr)

/-- Signless Laplacian-cospectral regular graphs on a nonempty vertex set have the same regularity
degree. -/
theorem areSignlessLapCospectral_degree_eq_of_isRegularOfDegree [Nonempty V₁]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ r₂ : ℕ} (hcos : AreSignlessLapCospectral G₁ G₂) (hG₁ : G₁.IsRegularOfDegree r₁)
    (hG₂ : G₂.IsRegularOfDegree r₂) : r₁ = r₂ := by
  have hcard : Fintype.card V₁ = Fintype.card V₂ := hcos.card_eq
  have hne₂ : Nonempty V₂ := Fintype.card_pos_iff.mp (hcard ▸ Fintype.card_pos)
  have htr : (G₁.signlessLapMatrix ℝ).trace = (G₂.signlessLapMatrix ℝ).trace := by
    rw [Matrix.trace_eq_neg_charpoly_coeff, Matrix.trace_eq_neg_charpoly_coeff,
      (areSignlessLapCospectral_def G₁ G₂).mp hcos, hcard]
  rw [trace_signlessLapMatrix_of_isRegularOfDegree hG₁,
    trace_signlessLapMatrix_of_isRegularOfDegree hG₂, hcard] at htr
  have hpos : (Fintype.card V₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_ne_zero)
  exact Nat.cast_injective (mul_left_cancel₀ hpos htr)

/-- Characteristic polynomial of `G.lapMatrix ℝ` for an `r`-regular graph expressed via
`(G.adjMatrix ℝ).charpoly`. -/
theorem charpoly_lapMatrix_of_isRegularOfDegree {G : SimpleGraph V₁} [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) :
    (G.lapMatrix ℝ).charpoly =
      (-1 : ℝ[X]) ^ Fintype.card V₁ *
        (G.adjMatrix ℝ).charpoly.comp (Polynomial.C (r : ℝ) - Polynomial.X) := by
  let φ : ℝ[X] →+* ℝ[X] :=
    (Polynomial.aeval (Polynomial.C (r : ℝ) - Polynomial.X : ℝ[X])).toRingHom
  have hcomp :
      (G.adjMatrix ℝ).charpoly.comp (Polynomial.C (r : ℝ) - Polynomial.X) =
        φ (G.adjMatrix ℝ).charpoly := by
    rw [Polynomial.comp_eq_aeval]
    rfl
  have hmat :
      (G.lapMatrix ℝ).charmatrix = -((G.adjMatrix ℝ).charmatrix.map φ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [φ, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hG.degree_eq, Matrix.charmatrix]
    · simp [φ, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hij, Matrix.charmatrix]
  rw [hcomp, Matrix.charpoly, hmat, Matrix.det_neg, Matrix.charpoly, RingHom.map_det,
    RingHom.mapMatrix_apply]

/-- Characteristic polynomial of `G.signlessLapMatrix ℝ` for an `r`-regular graph expressed via
`(G.adjMatrix ℝ).charpoly`. -/
theorem charpoly_signlessLapMatrix_of_isRegularOfDegree {G : SimpleGraph V₁} [DecidableRel G.Adj]
    {r : ℕ} (hG : G.IsRegularOfDegree r) :
    (G.signlessLapMatrix ℝ).charpoly =
      (G.adjMatrix ℝ).charpoly.comp (Polynomial.X - Polynomial.C (r : ℝ)) := by
  have hQ : G.signlessLapMatrix ℝ = G.adjMatrix ℝ + (r : ℝ) • (1 : Matrix V₁ V₁ ℝ) := by
    rw [SimpleGraph.signlessLapMatrix_def, add_comm]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij; simp [SimpleGraph.degMatrix, hG.degree_eq]
    · simp [SimpleGraph.degMatrix, hij]
  rw [hQ, charpoly_add_smul_one]

/-- For regular graphs, adjacency cospectrality is equivalent to Laplacian cospectrality. -/
theorem areCospectral_iff_areLapCospectral_of_isRegularOfDegree {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {r₁ r₂ : ℕ}
    (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂) :
    G₁.AreCospectral G₂ ↔ AreLapCospectral G₁ G₂ := by
  by_cases hV₁ : Nonempty V₁
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hr := areCospectral_degree_eq_of_isRegularOfDegree h hG₁ hG₂
      have hcard := h.card_eq
      rw [areLapCospectral_def, charpoly_lapMatrix_of_isRegularOfDegree hG₁,
        charpoly_lapMatrix_of_isRegularOfDegree hG₂, hr, hcard,
        (SimpleGraph.areCospectral_def G₁ G₂).mp h]
    · have hr := areLapCospectral_degree_eq_of_isRegularOfDegree h hG₁ hG₂
      have hcard := h.card_eq
      have hl := (areLapCospectral_def G₁ G₂).mp h
      rw [charpoly_lapMatrix_of_isRegularOfDegree hG₁,
        charpoly_lapMatrix_of_isRegularOfDegree hG₂, hr, hcard] at hl
      have hcomp :=
        mul_left_cancel₀ (pow_ne_zero (Fintype.card V₂) (neg_ne_zero.mpr one_ne_zero)) hl
      have hcomp' := congrArg (fun p : ℝ[X] ↦ p.comp (Polynomial.C (r₂ : ℝ) - Polynomial.X)) hcomp
      simp only [Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.C_comp, Polynomial.X_comp,
        sub_sub_cancel, Polynomial.comp_X] at hcomp'
      exact (SimpleGraph.areCospectral_def G₁ G₂).mpr hcomp'
  · have : IsEmpty V₁ := not_nonempty_iff.mp hV₁
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have : IsEmpty V₂ := Fintype.card_eq_zero_iff.mp (h.card_eq.symm.trans Fintype.card_eq_zero)
      rw [areLapCospectral_def, Matrix.charpoly_isEmpty, Matrix.charpoly_isEmpty]
    · have : IsEmpty V₂ := Fintype.card_eq_zero_iff.mp (h.card_eq.symm.trans Fintype.card_eq_zero)
      rw [SimpleGraph.areCospectral_def, Matrix.charpoly_isEmpty, Matrix.charpoly_isEmpty]

/-- For regular graphs, adjacency cospectrality is equivalent to signless Laplacian
cospectrality. -/
theorem areCospectral_iff_areSignlessLapCospectral_of_isRegularOfDegree {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {r₁ r₂ : ℕ}
    (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂) :
    G₁.AreCospectral G₂ ↔ AreSignlessLapCospectral G₁ G₂ := by
  by_cases hV₁ : Nonempty V₁
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hr := areCospectral_degree_eq_of_isRegularOfDegree h hG₁ hG₂
      rw [areSignlessLapCospectral_def, charpoly_signlessLapMatrix_of_isRegularOfDegree hG₁,
        charpoly_signlessLapMatrix_of_isRegularOfDegree hG₂, hr,
        (SimpleGraph.areCospectral_def G₁ G₂).mp h]
    · have hr := areSignlessLapCospectral_degree_eq_of_isRegularOfDegree h hG₁ hG₂
      have hl := (areSignlessLapCospectral_def G₁ G₂).mp h
      rw [charpoly_signlessLapMatrix_of_isRegularOfDegree hG₁,
        charpoly_signlessLapMatrix_of_isRegularOfDegree hG₂, hr] at hl
      have hcomp := congrArg (fun p : ℝ[X] ↦ p.comp (Polynomial.X + Polynomial.C (r₂ : ℝ))) hl
      simp only [Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.C_comp, Polynomial.X_comp,
        add_sub_cancel_right, Polynomial.comp_X] at hcomp
      exact (SimpleGraph.areCospectral_def G₁ G₂).mpr hcomp
  · have : IsEmpty V₁ := not_nonempty_iff.mp hV₁
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have : IsEmpty V₂ := Fintype.card_eq_zero_iff.mp (h.card_eq.symm.trans Fintype.card_eq_zero)
      rw [areSignlessLapCospectral_def, Matrix.charpoly_isEmpty, Matrix.charpoly_isEmpty]
    · have : IsEmpty V₂ := Fintype.card_eq_zero_iff.mp (h.card_eq.symm.trans Fintype.card_eq_zero)
      rw [SimpleGraph.areCospectral_def, Matrix.charpoly_isEmpty, Matrix.charpoly_isEmpty]

/-- For regular graphs, Laplacian cospectrality is equivalent to signless Laplacian
cospectrality. -/
theorem areLapCospectral_iff_areSignlessLapCospectral_of_isRegularOfDegree {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {r₁ r₂ : ℕ}
    (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂) :
    AreLapCospectral G₁ G₂ ↔ AreSignlessLapCospectral G₁ G₂ :=
  (areCospectral_iff_areLapCospectral_of_isRegularOfDegree hG₁ hG₂).symm.trans
    (areCospectral_iff_areSignlessLapCospectral_of_isRegularOfDegree hG₁ hG₂)

end Cospectrality

end Papers.arxiv_2410_13388
