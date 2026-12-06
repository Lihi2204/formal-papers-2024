module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Najiya V K, Chithra A V, "$A_\alpha$-energy
   of graphs formed by some unary operations", arXiv:2404.03905,
   https://arxiv.org/abs/2404.03905. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03905.BlockSpectralTools
public import Papers.arxiv_2404_03905.UnaryOps

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Secondary $A_\alpha$-Spectra and Energies of Unary Graph Operations

This module proves the characteristic polynomials, $A_\alpha$-spectra, adjacency spectra,
$A_\alpha$-energies, and adjacency energies for the remaining unary graph operations in
`unary.tex` (Sections 3.4–3.6 and the Section 3 Remark on
regular graph operations):

- Closed splitting graph $\Lambda(G)$ (`closedSplittingGraph`)
- Closed shadow graph $D_2[G]$ (`closedShadowGraph`)
- Extended bipartite double graph $\mathrm{Ebd}(G)$ (`extendedBipartiteDoubleGraph`)
- $m$-shadow graph $D_m(G)$ (`SimpleGraph.shadowGraph`, `SimpleGraph.doubleShadowGraph`), line
  graph $L(G)$ and iterated line graph $L^{k+1}(G)$ (`iteratedLineGraph`), bipartite double cover
  (`SimpleGraph.bipartiteDoubleCover`), and $m$-duplicate graph $D^m(G)$ (`mDuplicateGraph`).

## Main declarations

- **Closed splitting graph**: `convexAdjCharpoly_closedSplittingGraph`,
  `convexAdjSpectrum_closedSplittingGraph`, `adjCharpoly_closedSplittingGraph`,
  `adjSpectrum_closedSplittingGraph`, `convexAdjEnergy_closedSplittingGraph`,
  `convexAdjEnergy_closedSplittingGraph_eq_sum_max`, `energy_closedSplittingGraph`.
- **Closed shadow graph**: `convexAdjCharpoly_closedShadowGraph`,
  `convexAdjSpectrum_closedShadowGraph`, `adjCharpoly_closedShadowGraph`,
  `adjSpectrum_closedShadowGraph`, `energy_closedShadowGraph`,
  `convexAdjEnergy_closedShadowGraph`, `convexAdjEnergy_closedShadowGraph_of_le_one`.
- **Extended bipartite double graph**: `convexAdjCharpoly_extendedBipartiteDoubleGraph`,
  `convexAdjSpectrum_extendedBipartiteDoubleGraph`, `adjCharpoly_extendedBipartiteDoubleGraph`,
  `adjSpectrum_extendedBipartiteDoubleGraph`, `energy_extendedBipartiteDoubleGraph`,
  `convexAdjEnergy_extendedBipartiteDoubleGraph`,
  `convexAdjEnergy_extendedBipartiteDoubleGraph_of_le_one`.
- **Regular unary operations**: `adjCharpoly_shadowGraph`, `energy_shadowGraph`,
  `energy_doubleShadowGraph`, `convexAdjEnergy_shadowGraph`, `convexAdjEnergy_doubleShadowGraph`,
  `energy_lineGraph_of_isRegularOfDegree`, `energy_iteratedLineGraph_succ`,
  `convexAdjEnergy_iteratedLineGraph_succ`, `adjCharpoly_bipartiteDoubleCover`,
  `energy_bipartiteDoubleCover`, `convexAdjEnergy_bipartiteDoubleCover`, `energy_mDuplicateGraph`,
  `convexAdjEnergy_mDuplicateGraph`.

## Source correspondence & notes

Corresponds to `unary.tex` (Sections 3.4–3.6 and Remark).
The closed splitting $A_\alpha$-energy theorem uses the exact eigenvalue shift
$(1 - \alpha) \lambda_i$ rather than $\lambda_{\alpha_i} - 2\alpha$, and the iterated line
graph energy formulas retain the factor $(1 - \alpha)$ and the $i = 0$ product factor.
-/

public section

namespace Papers.arxiv_2404_03905

open SimpleGraph
open scoped Matrix Polynomial Kronecker

/-! ### 1. Shared Spectral and Algebraic Helpers -/

section Helpers

private lemma roots_prod_X_sub_C {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).roots = s.val.map f := by
  rw [show (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))) =
      ((s.val.map f).map fun x ↦ Polynomial.X - Polynomial.C x).prod by
    rw [Multiset.map_map]; rfl, Polynomial.roots_multiset_prod_X_sub_C]

private lemma prod_X_sub_C_ne_zero {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero (f i)

private lemma energy_eq_sum_roots_abs {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    H.energy = (((H.adjMatrix ℝ).charpoly.roots).map abs).sum := by
  rw [energy_def, H.roots_charpoly_adjMatrix_real, Multiset.map_map]; rfl

private lemma multiset_sum_map_univ {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (Finset.univ.val.map f).sum = ∑ i : ι, f i :=
  (Finset.sum_eq_multiset_sum Finset.univ f).symm

private lemma commute_affine_adjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b c d : ℝ[X]) :
    Commute (a • (1 : Matrix V V ℝ[X]) + b • (G.adjMatrix ℝ).map Polynomial.C)
      (c • (1 : Matrix V V ℝ[X]) + d • (G.adjMatrix ℝ).map Polynomial.C) := by
  rw [Commute, SemiconjBy]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul]
  rw [mul_comm c a, mul_comm d a, mul_comm c b, mul_comm d b]
  abel

private lemma one_half_mul_abs_add_add_abs_sub {u v : ℝ} (hv : 0 ≤ v) :
    (1 / 2 : ℝ) * (|u + v| + |u - v|) = max |u| v := by
  rcases le_total |u| v with huv | hvu
  · rw [abs_add_abs_of_le huv, max_eq_right huv]; ring
  · rw [max_eq_left hvu]
    rcases le_total 0 u with hu | hu
    · have hu_eq : |u| = u := abs_of_nonneg hu
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [hu_eq ▸ hvu]), hu_eq]; ring
    · have hu_eq : |u| = -u := abs_of_nonpos hu
      rw [abs_of_nonpos (by linarith [hu_eq ▸ hvu]), abs_of_nonpos (by linarith), hu_eq]; ring

private lemma map_C_smul {V : Type*} (a : ℝ) (M : Matrix V V ℝ) :
    (a • M).map Polynomial.C = Polynomial.C a • M.map Polynomial.C := by
  refine Matrix.ext fun i j ↦ ?_
  simp

private lemma map_C_add {V : Type*} (M N : Matrix V V ℝ) :
    (M + N).map Polynomial.C = M.map Polynomial.C + N.map Polynomial.C := by
  refine Matrix.ext fun i j ↦ ?_
  simp

private lemma map_C_one {V : Type*} [DecidableEq V] :
    (1 : Matrix V V ℝ).map Polynomial.C = (1 : Matrix V V ℝ[X]) :=
  Matrix.map_one Polynomial.C (map_zero _) (map_one _)

private lemma commute_smul_one {V : Type*} [Fintype V] [DecidableEq V]
    (a : ℝ[X]) (M : Matrix V V ℝ[X]) :
    Commute (a • (1 : Matrix V V ℝ[X])) M := by
  simp only [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one]

end Helpers

/-! ### 2. Closed Splitting Graph $\Lambda(G)$ -/

section ClosedSplittingSpectrum

/-- The $A_\alpha$-characteristic polynomial of `closedSplittingGraph G` for an `r`-regular
graph `G` and any `α : ℝ`. -/
theorem convexAdjCharpoly_closedSplittingGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (α : ℝ) :
    (closedSplittingGraph G).convexAdjCharpoly α =
      ∏ i : Fin (Fintype.card V),
        ((Polynomial.X - Polynomial.C (α * (1 + r))) *
            (Polynomial.X - Polynomial.C (α * (1 + 2 * r)) -
              Polynomial.C (1 - α) * Polynomial.C (G.adjEigenvalues i)) -
          Polynomial.C ((1 - α) ^ 2) * Polynomial.C (G.adjEigenvalues i + 1) ^ 2) := by
  let A_X : Matrix V V ℝ[X] := (G.adjMatrix ℝ).map Polynomial.C
  let d₁ : ℝ[X] := Polynomial.X - Polynomial.C (α * (1 + 2 * r))
  let d₂ : ℝ[X] := Polynomial.X - Polynomial.C (α * (1 + r))
  let P : Matrix V V ℝ[X] := d₁ • (1 : Matrix V V ℝ[X]) - Polynomial.C (1 - α) • A_X
  let Q : Matrix V V ℝ[X] := -(Polynomial.C (1 - α) • (A_X + 1))
  let S : Matrix V V ℝ[X] := d₂ • (1 : Matrix V V ℝ[X])
  have hcp0 : (closedSplittingGraph G).convexAdjCharpoly α =
      Matrix.det (Matrix.fromBlocks P Q Q S) := by
    rw [convexAdjCharpoly_def, IsRegularOfDegree.convexAdjMatrix_closedSplittingGraph hreg α,
      charpoly_fromBlocks_eq]
    have h1 : (Polynomial.X : ℝ[X]) • (1 : Matrix V V ℝ[X]) -
        ((α * (2 * ↑r + 1)) • (1 : Matrix V V ℝ) +
          (1 - α) • G.adjMatrix ℝ).map Polynomial.C = P := by
      rw [map_C_add, map_C_smul, map_C_smul, map_C_one]
      simp only [P, d₁, A_X, sub_smul, show α * (2 * (r : ℝ) + 1) = α * (1 + 2 * r) by ring]
      abel
    have h2 : -(((1 - α) • (G.adjMatrix ℝ + 1)).map Polynomial.C) = Q := by
      rw [map_C_smul, map_C_add, map_C_one]
    have h3 : (Polynomial.X : ℝ[X]) • (1 : Matrix V V ℝ[X]) -
        ((α * (↑r + 1)) • (1 : Matrix V V ℝ)).map Polynomial.C = S := by
      rw [map_C_smul, map_C_one]
      simp only [S, d₂, sub_smul, add_comm (r : ℝ) 1]
    rw [h1, h2, h3]
  have hcomm : Commute Q S := by
    simp only [Commute, SemiconjBy, S, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul]
  have hdet_blk : Matrix.det (Matrix.fromBlocks P Q Q S) = Matrix.det (P * S - Q * Q) :=
    Matrix.det_fromBlocks_of_commute_bottom hcomm
  let p₀ : ℝ[X] := d₁ * d₂ - Polynomial.C ((1 - α) ^ 2)
  let p₁ : ℝ[X] := -(Polynomial.C (1 - α) * d₂) - 2 * Polynomial.C ((1 - α) ^ 2)
  let p₂ : ℝ[X] := -Polynomial.C ((1 - α) ^ 2)
  have hmat : P * S - Q * Q = p₀ • (1 : Matrix V V ℝ[X]) + p₁ • A_X +
      p₂ • (G.adjMatrix ℝ * G.adjMatrix ℝ).map Polynomial.C := by
    have hAA : A_X * A_X = (G.adjMatrix ℝ * G.adjMatrix ℝ).map Polynomial.C := by
      rw [Matrix.map_mul]
    have hPS : P * S = (d₁ * d₂) • (1 : Matrix V V ℝ[X]) -
        (Polynomial.C (1 - α) * d₂) • A_X := by
      rw [show P * S = d₂ • (d₁ • (1 : Matrix V V ℝ[X]) - Polynomial.C (1 - α) • A_X) by
        simp only [P, S, Matrix.mul_smul, Matrix.mul_one]]
      rw [smul_sub, smul_smul, smul_smul, mul_comm d₂ d₁, mul_comm d₂ _]
    have hQQ : Q * Q = Polynomial.C ((1 - α) ^ 2) • (A_X * A_X + (2 : ℝ[X]) • A_X + 1) := by
      rw [show Q * Q = (Polynomial.C (1 - α) • (A_X + 1)) *
          (Polynomial.C (1 - α) • (A_X + 1)) from neg_mul_neg _ _,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, ← map_pow]
      congr 1
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.one_mul,
        Matrix.mul_one, two_smul, add_assoc]
      abel
    rw [hPS, hQQ, ← hAA]
    simp only [p₀, p₁, p₂, sub_eq_add_neg, smul_add, add_smul, neg_smul, smul_smul,
      mul_comm _ (2 : ℝ[X])]
    abel
  rw [hcp0, hdet_blk, hmat, det_poly₂_of_isHermitian G.isHermitian_adjMatrix_real p₀ p₁ p₂]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [adjEigenvalues_def, p₀, p₁, p₂, d₁, d₂, map_add, map_mul, map_pow, map_one]
  ring

/-- The $A_\alpha$-spectrum multiset of `closedSplittingGraph G` for an `r`-regular graph `G`
and any `α : ℝ`. -/
theorem convexAdjSpectrum_closedSplittingGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (α : ℝ) :
    (closedSplittingGraph G).convexAdjSpectrum α =
      (Finset.univ.val.map fun i : Fin (Fintype.card V) ↦
        (2 * α * (1 + r) + (α * r + (1 - α) * G.adjEigenvalues i) +
          Real.sqrt ((2 * α * (1 + r) + (α * r + (1 - α) * G.adjEigenvalues i)) ^ 2 -
            4 * α * (1 + r) * (α * (1 + r) + (α * r + (1 - α) * G.adjEigenvalues i)) +
            4 * (1 - α) ^ 2 * (G.adjEigenvalues i + 1) ^ 2)) / 2) +
      (Finset.univ.val.map fun i : Fin (Fintype.card V) ↦
        (2 * α * (1 + r) + (α * r + (1 - α) * G.adjEigenvalues i) -
          Real.sqrt ((2 * α * (1 + r) + (α * r + (1 - α) * G.adjEigenvalues i)) ^ 2 -
            4 * α * (1 + r) * (α * (1 + r) + (α * r + (1 - α) * G.adjEigenvalues i)) +
            4 * (1 - α) ^ 2 * (G.adjEigenvalues i + 1) ^ 2)) / 2) := by
  let lamA : Fin (Fintype.card V) → ℝ := fun i ↦ α * r + (1 - α) * G.adjEigenvalues i
  let Δ : Fin (Fintype.card V) → ℝ := fun i ↦
    (2 * α * (1 + r) + lamA i) ^ 2 - 4 * α * (1 + r) * (α * (1 + r) + lamA i) +
      4 * (1 - α) ^ 2 * (G.adjEigenvalues i + 1) ^ 2
  have hΔ_eq : ∀ i, Δ i = lamA i ^ 2 + 4 * (1 - α) ^ 2 * (G.adjEigenvalues i + 1) ^ 2 :=
    fun i ↦ by dsimp [Δ, lamA]; ring
  have hΔ_nn : ∀ i, 0 ≤ Δ i := fun i ↦ by rw [hΔ_eq i]; positivity
  let f₁ : Fin (Fintype.card V) → ℝ := fun i ↦
    (2 * α * (1 + r) + lamA i + Real.sqrt (Δ i)) / 2
  let f₂ : Fin (Fintype.card V) → ℝ := fun i ↦
    (2 * α * (1 + r) + lamA i - Real.sqrt (Δ i)) / 2
  have hcp : (closedSplittingGraph G).convexAdjCharpoly α =
      (∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (f₁ i))) *
        (∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (f₂ i))) := by
    rw [convexAdjCharpoly_closedSplittingGraph G hreg α, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hdisc : (2 * α * (1 + r) + lamA i) ^ 2 -
        4 * (α * (1 + r) * (α * (1 + r) + lamA i) -
          (1 - α) ^ 2 * (G.adjEigenvalues i + 1) ^ 2) = Δ i := by dsimp [Δ]; ring
    have hfac := quadratic_charpoly_factor (b := 2 * α * (1 + r) + lamA i)
      (c := α * (1 + r) * (α * (1 + r) + lamA i) - (1 - α) ^ 2 * (G.adjEigenvalues i + 1) ^ 2)
      (hdisc ▸ hΔ_nn i)
    rw [hdisc] at hfac
    have hpoly : (Polynomial.X - Polynomial.C (α * (1 + r))) *
        (Polynomial.X - Polynomial.C (α * (1 + 2 * r)) -
          Polynomial.C (1 - α) * Polynomial.C (G.adjEigenvalues i)) -
        Polynomial.C ((1 - α) ^ 2) * Polynomial.C (G.adjEigenvalues i + 1) ^ 2 =
        Polynomial.X ^ 2 - Polynomial.C (2 * α * (1 + r) + lamA i) * Polynomial.X +
          Polynomial.C (α * (1 + r) * (α * (1 + r) + lamA i) -
            (1 - α) ^ 2 * (G.adjEigenvalues i + 1) ^ 2) := by
      simp only [lamA, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]; ring
    rw [hpoly, hfac]
  rw [convexAdjSpectrum_def, hcp,
    Polynomial.roots_mul (mul_ne_zero (prod_X_sub_C_ne_zero Finset.univ f₁)
      (prod_X_sub_C_ne_zero Finset.univ f₂)),
    roots_prod_X_sub_C, roots_prod_X_sub_C]

/-- The adjacency characteristic polynomial of `closedSplittingGraph G` for any graph `G`. -/
theorem adjCharpoly_closedSplittingGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((closedSplittingGraph G).adjMatrix ℝ).charpoly =
      ∏ i : Fin (Fintype.card V),
        (Polynomial.X ^ 2 - Polynomial.C (G.adjEigenvalues i) * Polynomial.X -
          Polynomial.C (G.adjEigenvalues i + 1) ^ 2) := by
  let A_X : Matrix V V ℝ[X] := (G.adjMatrix ℝ).map Polynomial.C
  let P : Matrix V V ℝ[X] := (Polynomial.X : ℝ[X]) • (1 : Matrix V V ℝ[X]) - A_X
  let Q : Matrix V V ℝ[X] := -(A_X + 1)
  let S : Matrix V V ℝ[X] := (Polynomial.X : ℝ[X]) • (1 : Matrix V V ℝ[X])
  have hcp0 : ((closedSplittingGraph G).adjMatrix ℝ).charpoly =
      Matrix.det (Matrix.fromBlocks P Q Q S) := by
    rw [adjMatrix_closedSplittingGraph G ℝ, charpoly_fromBlocks_eq]
    congr 1; refine Matrix.ext fun x y ↦ ?_
    rcases x with u | u <;> rcases y with v | v <;> by_cases huv : u = v <;>
      simp [P, Q, S, A_X, huv, Matrix.map_add, map_add, map_one]
  have hcomm : Commute Q S := by
    simp only [Commute, SemiconjBy, S, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul]
  have hdet_blk : Matrix.det (Matrix.fromBlocks P Q Q S) = Matrix.det (P * S - Q * Q) :=
    Matrix.det_fromBlocks_of_commute_bottom hcomm
  have hmat : P * S - Q * Q = (Polynomial.X ^ 2 - 1 : ℝ[X]) • (1 : Matrix V V ℝ[X]) +
      (-Polynomial.X - 2 : ℝ[X]) • A_X +
      (-1 : ℝ[X]) • (G.adjMatrix ℝ * G.adjMatrix ℝ).map Polynomial.C := by
    have hAA : A_X * A_X = (G.adjMatrix ℝ * G.adjMatrix ℝ).map Polynomial.C := by
      rw [Matrix.map_mul]
    have hPS : P * S = (Polynomial.X ^ 2 : ℝ[X]) • (1 : Matrix V V ℝ[X]) -
        (Polynomial.X : ℝ[X]) • A_X := by
      simp only [P, S, Matrix.mul_smul, Matrix.mul_one, smul_sub, smul_smul, ← sq]
    have hQQ : Q * Q = A_X * A_X + (2 : ℝ[X]) • A_X + (1 : Matrix V V ℝ[X]) := by
      rw [show Q * Q = (A_X + 1) * (A_X + 1) from neg_mul_neg _ _,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.one_mul,
        Matrix.mul_one, two_smul, add_assoc]
      abel
    rw [hPS, hQQ, ← hAA]
    simp only [sub_smul, neg_smul, one_smul]
    abel
  rw [hcp0, hdet_blk, hmat, det_poly₂_of_isHermitian G.isHermitian_adjMatrix_real
    (Polynomial.X ^ 2 - 1) (-Polynomial.X - 2) (-1)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [adjEigenvalues_def, map_add, map_one]; ring

/-- The adjacency spectrum multiset of `closedSplittingGraph G` for any finite simple
graph `G`. -/
theorem adjSpectrum_closedSplittingGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((closedSplittingGraph G).adjMatrix ℝ).charpoly.roots =
      (Finset.univ.val.map fun i : Fin (Fintype.card V) ↦
        (G.adjEigenvalues i +
          Real.sqrt (5 * G.adjEigenvalues i ^ 2 + 8 * G.adjEigenvalues i + 4)) / 2) +
      (Finset.univ.val.map fun i : Fin (Fintype.card V) ↦
        (G.adjEigenvalues i -
          Real.sqrt (5 * G.adjEigenvalues i ^ 2 + 8 * G.adjEigenvalues i + 4)) / 2) := by
  let Δ : Fin (Fintype.card V) → ℝ := fun i ↦
    5 * G.adjEigenvalues i ^ 2 + 8 * G.adjEigenvalues i + 4
  have hΔ_nn : ∀ i, 0 ≤ Δ i := fun i ↦ by
    have h : Δ i = G.adjEigenvalues i ^ 2 + 4 * (G.adjEigenvalues i + 1) ^ 2 := by
      dsimp [Δ]; ring
    rw [h]; positivity
  let f₁ : Fin (Fintype.card V) → ℝ := fun i ↦ (G.adjEigenvalues i + Real.sqrt (Δ i)) / 2
  let f₂ : Fin (Fintype.card V) → ℝ := fun i ↦ (G.adjEigenvalues i - Real.sqrt (Δ i)) / 2
  have hcp : ((closedSplittingGraph G).adjMatrix ℝ).charpoly =
      (∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (f₁ i))) *
        (∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (f₂ i))) := by
    rw [adjCharpoly_closedSplittingGraph G, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hdisc : G.adjEigenvalues i ^ 2 - 4 * (-(G.adjEigenvalues i + 1) ^ 2) = Δ i := by
      dsimp [Δ]; ring
    have hfac := quadratic_charpoly_factor (b := G.adjEigenvalues i)
      (c := -(G.adjEigenvalues i + 1) ^ 2) (hdisc ▸ hΔ_nn i)
    rw [hdisc] at hfac
    have hpoly : Polynomial.X ^ 2 - Polynomial.C (G.adjEigenvalues i) * Polynomial.X -
        Polynomial.C (G.adjEigenvalues i + 1) ^ 2 =
        Polynomial.X ^ 2 - Polynomial.C (G.adjEigenvalues i) * Polynomial.X +
          Polynomial.C (-(G.adjEigenvalues i + 1) ^ 2) := by
      simp only [map_neg, map_pow]; ring
    rw [hpoly, hfac]
  rw [hcp,
    Polynomial.roots_mul (mul_ne_zero (prod_X_sub_C_ne_zero Finset.univ f₁)
      (prod_X_sub_C_ne_zero Finset.univ f₂)),
    roots_prod_X_sub_C, roots_prod_X_sub_C]

/-- The $A_\alpha$-energy of `closedSplittingGraph G` for an `r`-regular graph `G` and `α : ℝ`,
using the exact mean-degree shift $(1 - \alpha)\lambda_i$. -/
theorem convexAdjEnergy_closedSplittingGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (α : ℝ) :
    convexAdjEnergy (closedSplittingGraph G) α =
      (1 / 2 : ℝ) * ∑ i : Fin (Fintype.card V),
        (|(1 - α) * G.adjEigenvalues i +
            Real.sqrt ((2 * α * (1 + r) + (α * r + (1 - α) * G.adjEigenvalues i)) ^ 2 -
              4 * α * (1 + r) * (α * (1 + r) + (α * r + (1 - α) * G.adjEigenvalues i)) +
              4 * (1 - α) ^ 2 * (G.adjEigenvalues i + 1) ^ 2)| +
          |(1 - α) * G.adjEigenvalues i -
            Real.sqrt ((2 * α * (1 + r) + (α * r + (1 - α) * G.adjEigenvalues i)) ^ 2 -
              4 * α * (1 + r) * (α * (1 + r) + (α * r + (1 - α) * G.adjEigenvalues i)) +
              4 * (1 - α) ^ 2 * (G.adjEigenvalues i + 1) ^ 2)|) := by
  by_cases hV : Fintype.card V = 0
  · simp [convexAdjEnergy_def, convexAdjSpectrum_closedSplittingGraph G hreg α, hV]
  · have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV)
    have h2G : 2 * (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * r := by
      exact_mod_cast (by
        rw [← G.sum_degrees_eq_twice_card_edges]; simp [hreg.degree_eq] :
        2 * G.edgeFinset.card = Fintype.card V * r)
    have hmean : 2 * α * ((closedSplittingGraph G).edgeFinset.card : ℝ) /
        (Fintype.card (V ⊕ V) : ℝ) = (3 * α * r + 2 * α) / 2 := by
      rw [card_edgeFinset_closedSplittingGraph, Fintype.card_sum]
      push_cast
      have hcardV : (Fintype.card V : ℝ) ≠ 0 := hVpos.ne'
      have hG : (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * r / 2 := by linarith
      rw [hG]; field_simp; ring
    rw [convexAdjEnergy_def, convexAdjSpectrum_closedSplittingGraph G hreg α,
      Multiset.map_add, Multiset.map_map, Multiset.map_map, Multiset.sum_add,
      multiset_sum_map_univ, multiset_sum_map_univ]
    simp only [Function.comp_def, hmean]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    set Δ : ℝ := (2 * α * (1 + r) + (α * r + (1 - α) * G.adjEigenvalues i)) ^ 2 -
      4 * α * (1 + r) * (α * (1 + r) + (α * r + (1 - α) * G.adjEigenvalues i)) +
      4 * (1 - α) ^ 2 * (G.adjEigenvalues i + 1) ^ 2
    have hpos : (2 * α * (1 + r) + (α * r + (1 - α) * G.adjEigenvalues i) +
        Real.sqrt Δ) / 2 - (3 * α * r + 2 * α) / 2 =
        ((1 - α) * G.adjEigenvalues i + Real.sqrt Δ) / 2 := by ring
    have hneg : (2 * α * (1 + r) + (α * r + (1 - α) * G.adjEigenvalues i) -
        Real.sqrt Δ) / 2 - (3 * α * r + 2 * α) / 2 =
        ((1 - α) * G.adjEigenvalues i - Real.sqrt Δ) / 2 := by ring
    rw [hpos, hneg, abs_div, abs_div, abs_two]; ring

/-- Simplified maximum form of the $A_\alpha$-energy of `closedSplittingGraph G` for an
`r`-regular graph `G` and any `α : ℝ`. -/
theorem convexAdjEnergy_closedSplittingGraph_eq_sum_max {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (α : ℝ) :
    convexAdjEnergy (closedSplittingGraph G) α =
      ∑ i : Fin (Fintype.card V),
        max |(1 - α) * G.adjEigenvalues i|
          (Real.sqrt ((α * r + (1 - α) * G.adjEigenvalues i) ^ 2 +
            4 * (1 - α) ^ 2 * (G.adjEigenvalues i + 1) ^ 2)) := by
  rw [convexAdjEnergy_closedSplittingGraph G hreg α, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hΔ : (2 * α * (1 + r) + (α * r + (1 - α) * G.adjEigenvalues i)) ^ 2 -
      4 * α * (1 + r) * (α * (1 + r) + (α * r + (1 - α) * G.adjEigenvalues i)) +
      4 * (1 - α) ^ 2 * (G.adjEigenvalues i + 1) ^ 2 =
      (α * r + (1 - α) * G.adjEigenvalues i) ^ 2 +
        4 * (1 - α) ^ 2 * (G.adjEigenvalues i + 1) ^ 2 := by ring
  rw [hΔ]
  exact one_half_mul_abs_add_add_abs_sub (Real.sqrt_nonneg _)

/-- The adjacency energy of `closedSplittingGraph G` for any finite simple graph `G`:
$$\varepsilon(\Lambda(G)) = \sum_{i=1}^p \sqrt{5\lambda_i^2 + 8\lambda_i + 4}.$$ -/
theorem energy_closedSplittingGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (closedSplittingGraph G).energy =
      ∑ i : Fin (Fintype.card V),
        Real.sqrt (5 * G.adjEigenvalues i ^ 2 + 8 * G.adjEigenvalues i + 4) := by
  rw [energy_eq_sum_roots_abs, adjSpectrum_closedSplittingGraph G,
    Multiset.map_add, Multiset.map_map, Multiset.map_map, Multiset.sum_add,
    multiset_sum_map_univ, multiset_sum_map_univ]
  simp only [Function.comp_def]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hle : |G.adjEigenvalues i| ≤
      Real.sqrt (5 * G.adjEigenvalues i ^ 2 + 8 * G.adjEigenvalues i + 4) := by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    have hid : 5 * G.adjEigenvalues i ^ 2 + 8 * G.adjEigenvalues i + 4 -
        G.adjEigenvalues i ^ 2 = 4 * (G.adjEigenvalues i + 1) ^ 2 := by ring
    linarith [sq_nonneg (G.adjEigenvalues i + 1)]
  rw [abs_div, abs_div, abs_two, ← add_div, abs_add_abs_of_le hle]
  ring

end ClosedSplittingSpectrum

/-! ### 3. Closed Shadow Graph $D_2[G]$ -/

section ClosedShadowSpectrum

/-- The $A_\alpha$-characteristic polynomial of `closedShadowGraph G` for an `r`-regular graph
`G` and any `α : ℝ`. -/
theorem convexAdjCharpoly_closedShadowGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (α : ℝ) :
    (closedShadowGraph G).convexAdjCharpoly α =
      (Polynomial.X - Polynomial.C (2 * α * (r + 1) - 1)) ^ Fintype.card V *
        ∏ i : Fin (Fintype.card V),
          (Polynomial.X - Polynomial.C (2 * (1 - α) * G.adjEigenvalues i + 2 * α * r + 1)) := by
  let A_X : Matrix V V ℝ[X] := (G.adjMatrix ℝ).map Polynomial.C
  let P : Matrix V V ℝ[X] := (Polynomial.X - Polynomial.C (α * (2 * r + 1))) •
    (1 : Matrix V V ℝ[X]) - Polynomial.C (1 - α) • A_X
  let Q : Matrix V V ℝ[X] := -(Polynomial.C (1 - α) • (A_X + 1))
  have hcp0 : (closedShadowGraph G).convexAdjCharpoly α =
      Matrix.det (Matrix.fromBlocks P Q Q P) := by
    rw [convexAdjCharpoly_def, IsRegularOfDegree.convexAdjMatrix_closedShadowGraph hreg α,
      charpoly_fromBlocks_eq]
    have h1 : (Polynomial.X : ℝ[X]) • (1 : Matrix V V ℝ[X]) -
        ((α * (2 * ↑r + 1)) • (1 : Matrix V V ℝ) +
          (1 - α) • G.adjMatrix ℝ).map Polynomial.C = P := by
      rw [map_C_add, map_C_smul, map_C_smul, map_C_one]
      simp only [P, A_X, sub_smul]
      abel
    have h2 : -(((1 - α) • (G.adjMatrix ℝ + 1)).map Polynomial.C) = Q := by
      rw [map_C_smul, map_C_add, map_C_one]
    rw [h1, h2]
  have hcomm : Commute P Q := by
    have hP : P = (Polynomial.X - Polynomial.C (α * (2 * r + 1))) • (1 : Matrix V V ℝ[X]) +
        (-Polynomial.C (1 - α)) • A_X := by
      refine Matrix.ext fun u v ↦ ?_
      by_cases huv : u = v <;> simp [P, huv, sub_eq_add_neg] <;> ring
    have hQ : Q = (-Polynomial.C (1 - α)) • (1 : Matrix V V ℝ[X]) +
        (-Polynomial.C (1 - α)) • A_X := by
      refine Matrix.ext fun u v ↦ ?_; by_cases huv : u = v <;> simp [Q, huv] <;> ring
    rw [hP, hQ]
    exact commute_affine_adjMatrix G _ _ _ _
  have hdet_blk : Matrix.det (Matrix.fromBlocks P Q Q P) =
      (P + Q).det * (P - Q).det := det_fromBlocks_symm_blocks hcomm
  have hPQ_add : P + Q = (Polynomial.X - Polynomial.C (2 * α * r + 1)) • (1 : Matrix V V ℝ[X]) +
      (-Polynomial.C (2 * (1 - α))) • A_X := by
    refine Matrix.ext fun u v ↦ ?_; by_cases huv : u = v <;>
      simp [P, Q, huv, map_add, map_sub, map_mul, map_ofNat, map_one] <;> ring
  have hPQ_sub : P - Q = (Polynomial.X - Polynomial.C (2 * α * (r + 1) - 1)) •
      (1 : Matrix V V ℝ[X]) := by
    refine Matrix.ext fun u v ↦ ?_
    by_cases huv : u = v
    · simp [P, Q, huv, map_add, map_sub, map_mul, map_ofNat, map_one]; ring
    · simp [P, Q, huv, map_add, map_sub, map_mul, map_ofNat, map_one]
  have hdet_add : (P + Q).det =
      ∏ i : Fin (Fintype.card V),
        (Polynomial.X - Polynomial.C (2 * (1 - α) * G.adjEigenvalues i + 2 * α * r + 1)) := by
    rw [hPQ_add, det_smul_one_add_smul_adjMatrix]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [map_add, map_sub, map_mul, map_ofNat, map_one]; ring
  have hdet_sub : (P - Q).det =
      (Polynomial.X - Polynomial.C (2 * α * (r + 1) - 1)) ^ Fintype.card V := by
    rw [hPQ_sub, Matrix.det_smul, Matrix.det_one, mul_one]
  rw [hcp0, hdet_blk, mul_comm, hdet_add, hdet_sub]

/-- The $A_\alpha$-spectrum multiset of `closedShadowGraph G` for an `r`-regular graph `G`
and any `α : ℝ`. -/
theorem convexAdjSpectrum_closedShadowGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (α : ℝ) :
    (closedShadowGraph G).convexAdjSpectrum α =
      Multiset.replicate (Fintype.card V) (2 * α * (r + 1) - 1) +
        Finset.univ.val.map (fun i ↦ 2 * (1 - α) * G.adjEigenvalues i + 2 * α * r + 1) := by
  let f : Fin (Fintype.card V) → ℝ := fun i ↦ 2 * (1 - α) * G.adjEigenvalues i + 2 * α * r + 1
  have hnz1 : (Polynomial.X - Polynomial.C (2 * α * (r + 1) - 1)) ^ Fintype.card V ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  rw [convexAdjSpectrum_def, convexAdjCharpoly_closedShadowGraph G hreg α,
    Polynomial.roots_mul (mul_ne_zero hnz1 (prod_X_sub_C_ne_zero Finset.univ f)),
    Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton,
    roots_prod_X_sub_C]

/-- The adjacency characteristic polynomial of `closedShadowGraph G` for any graph `G`:
$$\phi(A(D_2[G]), \lambda) = (\lambda + 1)^p \prod_{i=1}^p (\lambda - (2\lambda_i + 1)).$$ -/
theorem adjCharpoly_closedShadowGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((closedShadowGraph G).adjMatrix ℝ).charpoly =
      (Polynomial.X + 1) ^ Fintype.card V *
        ∏ i : Fin (Fintype.card V),
          (Polynomial.X - Polynomial.C (2 * G.adjEigenvalues i + 1)) := by
  let A_X : Matrix V V ℝ[X] := (G.adjMatrix ℝ).map Polynomial.C
  let P : Matrix V V ℝ[X] := (Polynomial.X : ℝ[X]) • (1 : Matrix V V ℝ[X]) - A_X
  let Q : Matrix V V ℝ[X] := -(A_X + 1)
  have hcp0 : ((closedShadowGraph G).adjMatrix ℝ).charpoly =
      Matrix.det (Matrix.fromBlocks P Q Q P) := by
    rw [adjMatrix_closedShadowGraph G ℝ, charpoly_fromBlocks_eq]
    congr 1; refine Matrix.ext fun x y ↦ ?_
    rcases x with u | u <;> rcases y with v | v <;> by_cases huv : u = v <;>
      simp [P, Q, A_X, huv, Matrix.map_add, map_add, map_one]
  have hcomm : Commute P Q := by
    have hP : P = (Polynomial.X : ℝ[X]) • (1 : Matrix V V ℝ[X]) + (-1 : ℝ[X]) • A_X := by
      simp [P, sub_eq_add_neg]
    have hQ : Q = (-1 : ℝ[X]) • (1 : Matrix V V ℝ[X]) + (-1 : ℝ[X]) • A_X := by
      refine Matrix.ext fun u v ↦ ?_; by_cases huv : u = v <;> simp [Q, huv]
    rw [hP, hQ]
    exact commute_affine_adjMatrix G _ _ _ _
  have hdet_blk : Matrix.det (Matrix.fromBlocks P Q Q P) =
      (P + Q).det * (P - Q).det := det_fromBlocks_symm_blocks hcomm
  have hPQ_add : P + Q = (Polynomial.X - 1 : ℝ[X]) • (1 : Matrix V V ℝ[X]) +
      (-2 : ℝ[X]) • A_X := by
    refine Matrix.ext fun u v ↦ ?_; by_cases huv : u = v <;> simp [P, Q, huv] <;> ring
  have hPQ_sub : P - Q = (Polynomial.X + 1 : ℝ[X]) • (1 : Matrix V V ℝ[X]) := by
    refine Matrix.ext fun u v ↦ ?_
    by_cases huv : u = v
    · simp [P, Q, huv]; ring
    · simp [P, Q, huv]
  have hdet_add : (P + Q).det =
      ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (2 * G.adjEigenvalues i + 1)) := by
    rw [hPQ_add, det_smul_one_add_smul_adjMatrix]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [map_add, map_mul, map_one, map_ofNat]; ring
  have hdet_sub : (P - Q).det = (Polynomial.X + 1) ^ Fintype.card V := by
    rw [hPQ_sub, Matrix.det_smul, Matrix.det_one, mul_one]
  rw [hcp0, hdet_blk, mul_comm, hdet_add, hdet_sub]

/-- The adjacency spectrum multiset of `closedShadowGraph G` for any finite simple graph `G`. -/
theorem adjSpectrum_closedShadowGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((closedShadowGraph G).adjMatrix ℝ).charpoly.roots =
      Multiset.replicate (Fintype.card V) (-1) +
        Finset.univ.val.map (fun i ↦ 2 * G.adjEigenvalues i + 1) := by
  let f : Fin (Fintype.card V) → ℝ := fun i ↦ 2 * G.adjEigenvalues i + 1
  have hX1 : (Polynomial.X + 1 : ℝ[X]) = Polynomial.X - Polynomial.C (-1 : ℝ) := by
    simp [sub_neg_eq_add]
  have hnz1 : (Polynomial.X + 1 : ℝ[X]) ^ Fintype.card V ≠ 0 := by
    rw [hX1]; exact pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  rw [adjCharpoly_closedShadowGraph G,
    Polynomial.roots_mul (mul_ne_zero hnz1 (prod_X_sub_C_ne_zero Finset.univ f)), hX1,
    Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton,
    roots_prod_X_sub_C]

/-- The adjacency energy of `closedShadowGraph G` for any finite simple graph `G`:
$$\varepsilon(D_2[G]) = p + \sum_{i=1}^p |2\lambda_i + 1|.$$ -/
theorem energy_closedShadowGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (closedShadowGraph G).energy =
      Fintype.card V + ∑ i : Fin (Fintype.card V), |2 * G.adjEigenvalues i + 1| := by
  rw [energy_eq_sum_roots_abs, adjSpectrum_closedShadowGraph G, Multiset.map_add,
    Multiset.map_replicate, Multiset.map_map, Multiset.sum_add, Multiset.sum_replicate,
    nsmul_eq_mul, abs_neg, abs_one, mul_one, multiset_sum_map_univ]
  rfl

/-- The $A_\alpha$-energy of `closedShadowGraph G` for an `r`-regular graph `G` and `α ≤ 1`. -/
theorem convexAdjEnergy_closedShadowGraph_of_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    {α : ℝ} (hα : α ≤ 1) :
    convexAdjEnergy (closedShadowGraph G) α =
      (1 - α) * (Fintype.card V + ∑ i : Fin (Fintype.card V), |2 * G.adjEigenvalues i + 1|) := by
  rw [IsRegularOfDegree.convexAdjEnergy_eq (IsRegularOfDegree.closedShadowGraph hreg) hα,
    energy_closedShadowGraph G]

/-- The $A_\alpha$-energy of `closedShadowGraph G` for an `r`-regular graph `G` and
`α ∈ [0, 1)`. -/
theorem convexAdjEnergy_closedShadowGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    convexAdjEnergy (closedShadowGraph G) α =
      (1 - α) * (Fintype.card V + ∑ i : Fin (Fintype.card V), |2 * G.adjEigenvalues i + 1|) :=
  convexAdjEnergy_closedShadowGraph_of_le_one G hreg hα.2.le

end ClosedShadowSpectrum

/-! ### 4. Extended Bipartite Double Graph $\mathrm{Ebd}(G)$ -/

section ExtendedBipartiteDoubleSpectrum

/-- The $A_\alpha$-characteristic polynomial of `extendedBipartiteDoubleGraph G` for an
`r`-regular graph `G` and any `α : ℝ`. -/
theorem convexAdjCharpoly_extendedBipartiteDoubleGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (α : ℝ) :
    (extendedBipartiteDoubleGraph G).convexAdjCharpoly α =
      ∏ i : Fin (Fintype.card V),
        (Polynomial.X ^ 2 - Polynomial.C (2 * α * (r + 1)) * Polynomial.X +
          Polynomial.C (α ^ 2 * (r + 1) ^ 2 -
            (1 - α) ^ 2 * (G.adjEigenvalues i + 1) ^ 2)) := by
  let A_X : Matrix V V ℝ[X] := (G.adjMatrix ℝ).map Polynomial.C
  let P : Matrix V V ℝ[X] := (Polynomial.X - Polynomial.C (α * (r + 1))) • (1 : Matrix V V ℝ[X])
  let Q : Matrix V V ℝ[X] := -(Polynomial.C (1 - α) • (A_X + 1))
  have hcp0 : (extendedBipartiteDoubleGraph G).convexAdjCharpoly α =
      Matrix.det (Matrix.fromBlocks P Q Q P) := by
    rw [convexAdjCharpoly_def,
      IsRegularOfDegree.convexAdjMatrix_extendedBipartiteDoubleGraph hreg α,
      charpoly_fromBlocks_eq]
    have h1 : (Polynomial.X : ℝ[X]) • (1 : Matrix V V ℝ[X]) -
        ((α * (↑r + 1)) • (1 : Matrix V V ℝ)).map Polynomial.C = P := by
      rw [map_C_smul, map_C_one]
      simp only [P, sub_smul]
    have h2 : -(((1 - α) • (G.adjMatrix ℝ + 1)).map Polynomial.C) = Q := by
      rw [map_C_smul, map_C_add, map_C_one]
    rw [h1, h2]
  have hcomm : Commute P Q := commute_smul_one _ Q
  have hdet_blk : Matrix.det (Matrix.fromBlocks P Q Q P) =
      (P + Q).det * (P - Q).det := det_fromBlocks_symm_blocks hcomm
  have hPQ_add : P + Q = (Polynomial.X - Polynomial.C (α * (r + 1) + (1 - α))) •
      (1 : Matrix V V ℝ[X]) + (-Polynomial.C (1 - α)) • A_X := by
    refine Matrix.ext fun u v ↦ ?_; by_cases huv : u = v <;>
      simp [P, Q, huv, map_add, map_sub, map_one] <;> ring
  have hPQ_sub : P - Q = (Polynomial.X - Polynomial.C (α * (r + 1) - (1 - α))) •
      (1 : Matrix V V ℝ[X]) + Polynomial.C (1 - α) • A_X := by
    refine Matrix.ext fun u v ↦ ?_
    by_cases huv : u = v
    · simp [P, Q, huv, map_add, map_sub, map_one]; ring
    · simp [P, Q, huv, map_add, map_sub, map_one]
  rw [hcp0, hdet_blk, hPQ_add, hPQ_sub, det_smul_one_add_smul_adjMatrix,
    det_smul_one_add_smul_adjMatrix, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  ring

/-- The $A_\alpha$-spectrum multiset of `extendedBipartiteDoubleGraph G` for an `r`-regular graph
`G` and any `α : ℝ`. -/
theorem convexAdjSpectrum_extendedBipartiteDoubleGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (α : ℝ) :
    (extendedBipartiteDoubleGraph G).convexAdjSpectrum α =
      Finset.univ.val.map (fun i ↦ α * (r + 1) + (1 - α) * (G.adjEigenvalues i + 1)) +
        Finset.univ.val.map (fun i ↦ α * (r + 1) - (1 - α) * (G.adjEigenvalues i + 1)) := by
  let f₁ : Fin (Fintype.card V) → ℝ := fun i ↦ α * (r + 1) + (1 - α) * (G.adjEigenvalues i + 1)
  let f₂ : Fin (Fintype.card V) → ℝ := fun i ↦ α * (r + 1) - (1 - α) * (G.adjEigenvalues i + 1)
  have hcp : (extendedBipartiteDoubleGraph G).convexAdjCharpoly α =
      (∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (f₁ i))) *
        (∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (f₂ i))) := by
    rw [convexAdjCharpoly_extendedBipartiteDoubleGraph G hreg α, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [f₁, f₂, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]; ring
  rw [convexAdjSpectrum_def, hcp,
    Polynomial.roots_mul (mul_ne_zero (prod_X_sub_C_ne_zero Finset.univ f₁)
      (prod_X_sub_C_ne_zero Finset.univ f₂)),
    roots_prod_X_sub_C, roots_prod_X_sub_C]

/-- The adjacency characteristic polynomial of `extendedBipartiteDoubleGraph G` for any graph `G`:
$$\phi(A(\mathrm{Ebd}(G)), \lambda) = \prod_{i=1}^p (\lambda - (\lambda_i + 1))
  (\lambda - (-\lambda_i - 1)).$$ -/
theorem adjCharpoly_extendedBipartiteDoubleGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((extendedBipartiteDoubleGraph G).adjMatrix ℝ).charpoly =
      ∏ i : Fin (Fintype.card V),
        ((Polynomial.X - Polynomial.C (G.adjEigenvalues i + 1)) *
          (Polynomial.X - Polynomial.C (-G.adjEigenvalues i - 1))) := by
  let A_X : Matrix V V ℝ[X] := (G.adjMatrix ℝ).map Polynomial.C
  let P : Matrix V V ℝ[X] := (Polynomial.X : ℝ[X]) • (1 : Matrix V V ℝ[X])
  let Q : Matrix V V ℝ[X] := -(A_X + 1)
  have hcp0 : ((extendedBipartiteDoubleGraph G).adjMatrix ℝ).charpoly =
      Matrix.det (Matrix.fromBlocks P Q Q P) := by
    rw [adjMatrix_extendedBipartiteDoubleGraph G ℝ, charpoly_fromBlocks_eq]
    congr 1; refine Matrix.ext fun x y ↦ ?_
    rcases x with u | u <;> rcases y with v | v <;> by_cases huv : u = v <;>
      simp [P, Q, A_X, huv, Matrix.map_add, map_add, map_one]
  have hcomm : Commute P Q := commute_smul_one _ Q
  have hdet_blk : Matrix.det (Matrix.fromBlocks P Q Q P) =
      (P + Q).det * (P - Q).det := det_fromBlocks_symm_blocks hcomm
  have hPQ_add : P + Q = (Polynomial.X - 1 : ℝ[X]) • (1 : Matrix V V ℝ[X]) +
      (-1 : ℝ[X]) • A_X := by
    refine Matrix.ext fun u v ↦ ?_
    by_cases huv : u = v
    · simp [P, Q, huv]; ring
    · simp [P, Q, huv]
  have hPQ_sub : P - Q = (Polynomial.X + 1 : ℝ[X]) • (1 : Matrix V V ℝ[X]) +
      (1 : ℝ[X]) • A_X := by
    refine Matrix.ext fun u v ↦ ?_
    by_cases huv : u = v
    · simp [P, Q, huv]; ring
    · simp [P, Q, huv]
  rw [hcp0, hdet_blk, hPQ_add, hPQ_sub, det_smul_one_add_smul_adjMatrix,
    det_smul_one_add_smul_adjMatrix, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [map_add, map_sub, map_neg, map_one]; ring

/-- The adjacency spectrum multiset of `extendedBipartiteDoubleGraph G` for any finite simple
graph `G`. -/
theorem adjSpectrum_extendedBipartiteDoubleGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((extendedBipartiteDoubleGraph G).adjMatrix ℝ).charpoly.roots =
      Finset.univ.val.map (fun i ↦ G.adjEigenvalues i + 1) +
        Finset.univ.val.map (fun i ↦ -G.adjEigenvalues i - 1) := by
  let f₁ : Fin (Fintype.card V) → ℝ := fun i ↦ G.adjEigenvalues i + 1
  let f₂ : Fin (Fintype.card V) → ℝ := fun i ↦ -G.adjEigenvalues i - 1
  have hcp : ((extendedBipartiteDoubleGraph G).adjMatrix ℝ).charpoly =
      (∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (f₁ i))) *
        (∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (f₂ i))) := by
    rw [adjCharpoly_extendedBipartiteDoubleGraph G, Finset.prod_mul_distrib]
  rw [hcp,
    Polynomial.roots_mul (mul_ne_zero (prod_X_sub_C_ne_zero Finset.univ f₁)
      (prod_X_sub_C_ne_zero Finset.univ f₂)),
    roots_prod_X_sub_C, roots_prod_X_sub_C]

/-- The adjacency energy of `extendedBipartiteDoubleGraph G` for any finite simple graph `G`:
$$\varepsilon(\mathrm{Ebd}(G)) = 2 \sum_{i=1}^p |\lambda_i + 1|.$$ -/
theorem energy_extendedBipartiteDoubleGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (extendedBipartiteDoubleGraph G).energy =
      2 * ∑ i : Fin (Fintype.card V), |G.adjEigenvalues i + 1| := by
  rw [energy_eq_sum_roots_abs, adjSpectrum_extendedBipartiteDoubleGraph G, Multiset.map_add,
    Multiset.map_map, Multiset.map_map, Multiset.sum_add,
    multiset_sum_map_univ, multiset_sum_map_univ]
  simp only [Function.comp_def]
  have hneg : ∀ x : ℝ, |-x - 1| = |x + 1| := fun x ↦ by
    rw [show -x - 1 = -(x + 1) by ring, abs_neg]
  simp_rw [hneg, two_mul]

/-- The $A_\alpha$-energy of `extendedBipartiteDoubleGraph G` for an `r`-regular graph `G` and
`α ≤ 1`. -/
theorem convexAdjEnergy_extendedBipartiteDoubleGraph_of_le_one {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) {α : ℝ} (hα : α ≤ 1) :
    convexAdjEnergy (extendedBipartiteDoubleGraph G) α =
      2 * (1 - α) * ∑ i : Fin (Fintype.card V), |G.adjEigenvalues i + 1| := by
  rw [IsRegularOfDegree.convexAdjEnergy_eq
      (IsRegularOfDegree.extendedBipartiteDoubleGraph hreg) hα,
    energy_extendedBipartiteDoubleGraph G]
  ring

/-- The $A_\alpha$-energy of `extendedBipartiteDoubleGraph G` for an `r`-regular graph `G` and
`α ∈ [0, 1)`. -/
theorem convexAdjEnergy_extendedBipartiteDoubleGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    convexAdjEnergy (extendedBipartiteDoubleGraph G) α =
      2 * (1 - α) * ∑ i : Fin (Fintype.card V), |G.adjEigenvalues i + 1| :=
  convexAdjEnergy_extendedBipartiteDoubleGraph_of_le_one G hreg hα.2.le

end ExtendedBipartiteDoubleSpectrum

/-! ### 5. $m$-Shadow, Iterated Line, and $m$-Duplicate Graphs -/

section RegularOperationsRemark

/-- Characteristic polynomial identity for the `m`-shadow graph `G.shadowGraph m` of any
graph `G` and any `m : ℕ`:
$$\lambda^p \phi(A(D_m(G)), \lambda) = \lambda^{mp} \prod_{i=1}^p (\lambda - m\lambda_i).$$ -/
theorem adjCharpoly_shadowGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    (Polynomial.X : ℝ[X]) ^ Fintype.card V * ((G.shadowGraph m).adjMatrix ℝ).charpoly =
      Polynomial.X ^ (m * Fintype.card V) *
        ∏ i : Fin (Fintype.card V),
          (Polynomial.X - Polynomial.C ((m : ℝ) * G.adjEigenvalues i)) := by
  let M : Matrix (Fin m × V) V ℝ[X] :=
    Matrix.of fun ix y ↦ Polynomial.C (G.adjMatrix ℝ ix.2 y)
  let N : Matrix V (Fin m × V) ℝ[X] :=
    Matrix.of fun x jy ↦ if x = jy.2 then (1 : ℝ[X]) else 0
  have hsylv := det_sub_smul_one_mul_comm (Polynomial.X : ℝ[X]) M N
  have hMN : M * N = ((G.shadowGraph m).adjMatrix ℝ).map Polynomial.C := by
    refine Matrix.ext fun ⟨i, x⟩ ⟨j, y⟩ ↦ ?_
    simp only [M, N, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.map_apply, adjMatrix_apply,
      shadowGraph_adj, apply_ite Polynomial.C, map_one, map_zero]
  have hNM : N * M = (m : ℝ[X]) • (G.adjMatrix ℝ).map Polynomial.C := by
    refine Matrix.ext fun x y ↦ ?_
    simp only [M, N, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul]
  have hLHS : (Polynomial.X : ℝ[X]) • (1 : Matrix (Fin m × V) (Fin m × V) ℝ[X]) - M * N =
      ((G.shadowGraph m).adjMatrix ℝ).charmatrix := by
    rw [hMN, Matrix.charmatrix]
    refine Matrix.ext fun ⟨i, x⟩ ⟨j, y⟩ ↦ ?_
    by_cases h : (i, x) = (j, y) <;> simp [h, sub_eq_add_neg]
  have hRHS : (Polynomial.X : ℝ[X]) • (1 : Matrix V V ℝ[X]) - N * M =
      (Polynomial.X : ℝ[X]) • (1 : Matrix V V ℝ[X]) +
        (-Polynomial.C (m : ℝ)) • (G.adjMatrix ℝ).map Polynomial.C := by
    rw [hNM]
    refine Matrix.ext fun x y ↦ ?_; by_cases h : x = y <;> simp [h, sub_eq_add_neg]
  have hdet_LHS : ((G.shadowGraph m).adjMatrix ℝ).charpoly =
      Matrix.det ((Polynomial.X : ℝ[X]) • (1 : Matrix (Fin m × V) (Fin m × V) ℝ[X]) - M * N) := by
    rw [Matrix.charpoly, hLHS]
  have hdet_RHS : Matrix.det ((Polynomial.X : ℝ[X]) • (1 : Matrix V V ℝ[X]) - N * M) =
      ∏ i : Fin (Fintype.card V),
        (Polynomial.X - Polynomial.C ((m : ℝ) * G.adjEigenvalues i)) := by
    rw [hRHS, det_smul_one_add_smul_adjMatrix]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [map_mul]; ring
  rw [hdet_LHS, hsylv, Fintype.card_prod, Fintype.card_fin, hdet_RHS]

/-- The adjacency energy of `G.shadowGraph m` for any graph `G` and any `m : ℕ`:
$$\varepsilon(D_m(G)) = m \, \varepsilon(G).$$ -/
theorem energy_shadowGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    (G.shadowGraph m).energy = (m : ℝ) * G.energy := by
  rcases m with rfl | m
  · simp [energy_def]
  · have hmul := adjCharpoly_shadowGraph G (m + 1)
    have hpow : (m + 1) * Fintype.card V = Fintype.card V + m * Fintype.card V := by ring
    rw [hpow, pow_add, mul_assoc] at hmul
    have hcp : ((G.shadowGraph (m + 1)).adjMatrix ℝ).charpoly =
        (Polynomial.X - Polynomial.C (0 : ℝ)) ^ (m * Fintype.card V) *
          ∏ i : Fin (Fintype.card V),
            (Polynomial.X - Polynomial.C (((m + 1 : ℕ) : ℝ) * G.adjEigenvalues i)) := by
      have hres := mul_left_cancel₀ (pow_ne_zero (Fintype.card V) Polynomial.X_ne_zero) hmul
      simpa [sub_zero, map_zero] using hres
    let f : Fin (Fintype.card V) → ℝ := fun i ↦ ((m + 1 : ℕ) : ℝ) * G.adjEigenvalues i
    have hnz1 : (Polynomial.X - Polynomial.C (0 : ℝ)) ^ (m * Fintype.card V) ≠ 0 :=
      pow_ne_zero _ (Polynomial.X_sub_C_ne_zero 0)
    rw [energy_eq_sum_roots_abs, hcp,
      Polynomial.roots_mul (mul_ne_zero hnz1 (prod_X_sub_C_ne_zero Finset.univ f)),
      Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton,
      roots_prod_X_sub_C, Multiset.map_add, Multiset.map_replicate, Multiset.map_map,
      Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, abs_zero, mul_zero, zero_add,
      multiset_sum_map_univ]
    simp only [Function.comp_def, f, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (m + 1) : (0 : ℝ) ≤ _)]
    rw [← Finset.mul_sum, energy_def]

/-- The adjacency energy of `G.doubleShadowGraph` ($D_2(G)$ on `V ⊕ V`) for any graph `G`:
$$\varepsilon(D_2(G)) = 2 \, \varepsilon(G).$$ -/
theorem energy_doubleShadowGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.doubleShadowGraph.energy = 2 * G.energy := by
  rw [← G.shadowGraphTwoIso.energy_eq, energy_shadowGraph G 2, Nat.cast_ofNat]

/-- The $A_\alpha$-energy of `G.shadowGraph m` for an `r`-regular graph `G`, any `m : ℕ`,
and `α ∈ [0, 1)`. -/
theorem convexAdjEnergy_shadowGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (m : ℕ)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    convexAdjEnergy (G.shadowGraph m) α = (m : ℝ) * (1 - α) * G.energy := by
  rw [IsRegularOfDegree.convexAdjEnergy_eq_of_mem_Ico
      (IsRegularOfDegree.shadowGraph hreg m) hα,
    energy_shadowGraph G m]
  ring

/-- The $A_\alpha$-energy of `G.doubleShadowGraph` ($D_2(G)$ on `V ⊕ V`) for an `r`-regular
graph `G` and any `α : ℝ`. -/
theorem convexAdjEnergy_doubleShadowGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (α : ℝ) :
    convexAdjEnergy G.doubleShadowGraph α = 2 * |1 - α| * G.energy := by
  rw [IsRegularOfDegree.convexAdjEnergy_eq_abs (IsRegularOfDegree.doubleShadowGraph hreg) α,
    energy_doubleShadowGraph G]
  ring

/-- Adjacency energy of the line graph `G.lineGraph` of an `r`-regular graph `G` (`2 ≤ r`)
whenever all adjacency eigenvalues satisfy `2 - r ≤ λ_i`:
$$\varepsilon(L(G)) = 2 p (r - 2).$$ -/
theorem energy_lineGraph_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [hdec : DecidableRel G.lineGraph.Adj]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 2 ≤ r)
    (heig : ∀ i : Fin (Fintype.card V), 2 - (r : ℝ) ≤ G.adjEigenvalues i) :
    G.lineGraph.energy = 2 * (Fintype.card V : ℝ) * ((r : ℝ) - 2) := by
  obtain rfl := Subsingleton.elim hdec (instDecidableRelLineGraphAdj G)
  have hpq : Fintype.card V ≤ G.edgeFinset.card := by
    have h2 := G.sum_degrees_eq_twice_card_edges
    simp [hreg.degree_eq] at h2
    nlinarith
  have hmul := lineGraph_charpoly_eq G hreg
  have hX2 : (Polynomial.X + 2 : ℝ[X]) = Polynomial.X - Polynomial.C (-2 : ℝ) := by
    simp [sub_neg_eq_add, map_ofNat]
  have hnz2 : (Polynomial.X - Polynomial.C (-2 : ℝ)) ^ Fintype.card V ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  rw [hX2, show G.edgeFinset.card =
      Fintype.card V + (G.edgeFinset.card - Fintype.card V) by omega,
    pow_add, mul_assoc] at hmul
  have hcp : (G.lineGraph.adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (-2 : ℝ)) ^ (G.edgeFinset.card - Fintype.card V) *
        ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (G.adjEigenvalues i + r - 2)) :=
    mul_left_cancel₀ hnz2 hmul
  let f : Fin (Fintype.card V) → ℝ := fun i ↦ G.adjEigenvalues i + r - 2
  have hnz1 : (Polynomial.X - Polynomial.C (-2 : ℝ)) ^ (G.edgeFinset.card - Fintype.card V) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  rw [energy_eq_sum_roots_abs, hcp,
    Polynomial.roots_mul (mul_ne_zero hnz1 (prod_X_sub_C_ne_zero Finset.univ f)),
    Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton,
    roots_prod_X_sub_C, Multiset.map_add, Multiset.map_replicate, Multiset.map_map,
    Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, multiset_sum_map_univ]
  have habs_m2 : |(-2 : ℝ)| = 2 := by norm_num
  have hsum_abs : (∑ i : Fin (Fintype.card V), (abs ∘ f) i) =
      (Fintype.card V : ℝ) * ((r : ℝ) - 2) := by
    change (∑ i : Fin (Fintype.card V), |G.adjEigenvalues i + r - 2|) = _
    have hnn : ∀ i : Fin (Fintype.card V), 0 ≤ G.adjEigenvalues i + r - 2 := fun i ↦ by
      linarith [heig i]
    simp_rw [fun i ↦ abs_of_nonneg (hnn i), sub_eq_add_neg, add_assoc]
    rw [Finset.sum_add_distrib, G.sum_adjEigenvalues_eq_zero, zero_add, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2G : (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * r / 2 := by
    have h2 : (2 * G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * r := by
      exact_mod_cast (by
        rw [← G.sum_degrees_eq_twice_card_edges]; simp [hreg.degree_eq] :
        2 * G.edgeFinset.card = Fintype.card V * r)
    linarith
  rw [habs_m2, hsum_abs, Nat.cast_sub hpq, h2G]
  ring

/-- Adjacency energy of the `(k + 1)`-th iterated line graph `iteratedLineGraph G (k + 1)` for
an `r`-regular graph `G` with `3 ≤ r` and `1 ≤ k`:
$$\varepsilon(L^{k+1}(G)) = 2 p (r - 2) \prod_{i=0}^{k-1} (2^i r - 2^{i+1} + 2).$$ -/
theorem energy_iteratedLineGraph_succ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hr : 3 ≤ r) {k : ℕ} (hk : 1 ≤ k) :
    (iteratedLineGraph G (k + 1)).energy =
      2 * (Fintype.card V : ℝ) * ((r : ℝ) - 2) *
        ∏ i ∈ Finset.range k, ((2 : ℝ) ^ i * (r : ℝ) - (2 : ℝ) ^ (i + 1) + 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let H := iteratedLineGraph G (m + 1)
  let H₀ := iteratedLineGraph G m
  have eLine : H ≃g H₀.lineGraph := ⟨Equiv.refl _, Iff.rfl⟩
  have eNext : iteratedLineGraph G (m + 2) ≃g H.lineGraph := ⟨Equiv.refl _, Iff.rfl⟩
  have hregH : H.IsRegularOfDegree (iteratedLineDegree r (m + 1)) :=
    IsRegularOfDegree.iteratedLineGraph hreg (m + 1)
  have hdeg_eq : iteratedLineDegree r (m + 1) = 2 ^ (m + 1) * (r - 2) + 2 :=
    iteratedLineDegree_of_two_le (by omega) (m + 1)
  have hdeg_ge4 : 4 ≤ iteratedLineDegree r (m + 1) := by
    rw [hdeg_eq]
    have hpow : 2 ≤ 2 ^ (m + 1) := by
      have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ m + 1)
      simpa using this
    have hr1 : 1 ≤ r - 2 := by omega
    nlinarith
  have heig : ∀ i : Fin (Fintype.card (IteratedLineVertex G (m + 1))),
      2 - (iteratedLineDegree r (m + 1) : ℝ) ≤ H.adjEigenvalues i := fun i ↦ by
    have hm2 : (-2 : ℝ) ≤
        H₀.lineGraph.adjEigenvalues (finCongr (Fintype.card_congr eLine.toEquiv) i) :=
      neg_two_le_adjEigenvalues_lineGraph H₀ (finCongr (Fintype.card_congr eLine.toEquiv) i)
    have hiso : H.adjEigenvalues i =
        H₀.lineGraph.adjEigenvalues (finCongr (Fintype.card_congr eLine.toEquiv) i) :=
      congrFun eLine.adjEigenvalues_eq i
    have h4 : (4 : ℝ) ≤ (iteratedLineDegree r (m + 1) : ℝ) := by exact_mod_cast hdeg_ge4
    linarith
  have hEL : (iteratedLineGraph G (m + 2)).energy =
      2 * (Fintype.card (IteratedLineVertex G (m + 1)) : ℝ) *
        ((iteratedLineDegree r (m + 1) : ℝ) - 2) := by
    rw [eNext.energy_eq]
    exact energy_lineGraph_of_isRegularOfDegree H hregH (by omega) heig
  have hcard : (Fintype.card (IteratedLineVertex G (m + 1)) : ℝ) =
      (Fintype.card V : ℝ) *
        (∏ i ∈ Finset.range (m + 1), ((2 : ℝ) ^ i * ((r : ℝ) - 2) + 2)) / 2 ^ (m + 1) :=
    card_iteratedLineVertex_succ_real G hreg (by omega) m
  have hdegR : (iteratedLineDegree r (m + 1) : ℝ) - 2 = (2 : ℝ) ^ (m + 1) * ((r : ℝ) - 2) := by
    have hr2 : 2 ≤ r := by omega
    rw [hdeg_eq]
    push_cast
    rw [Nat.cast_sub hr2]
    ring
  rw [hEL, hcard, hdegR]
  have h2pow : (2 : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hprod_eq :
      (∏ i ∈ Finset.range (m + 1), ((2 : ℝ) ^ i * ((r : ℝ) - 2) + 2)) =
        ∏ i ∈ Finset.range (m + 1), ((2 : ℝ) ^ i * (r : ℝ) - (2 : ℝ) ^ (i + 1) + 2) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [pow_succ]; ring
  rw [hprod_eq, Nat.succ_eq_add_one]
  set P := ∏ i ∈ Finset.range (m + 1), ((2 : ℝ) ^ i * (r : ℝ) - (2 : ℝ) ^ (i + 1) + 2)
  field_simp

/-- The $A_\alpha$-energy of the `(k + 1)`-th iterated line graph `iteratedLineGraph G (k + 1)`
for an `r`-regular graph `G` with `3 ≤ r`, `1 ≤ k`, and `α ∈ [0, 1)`. -/
theorem convexAdjEnergy_iteratedLineGraph_succ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hr : 3 ≤ r) {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    convexAdjEnergy (iteratedLineGraph G (k + 1)) α =
      (1 - α) * (2 * (Fintype.card V : ℝ) * ((r : ℝ) - 2) *
        ∏ i ∈ Finset.range k, ((2 : ℝ) ^ i * (r : ℝ) - (2 : ℝ) ^ (i + 1) + 2)) := by
  rw [IsRegularOfDegree.convexAdjEnergy_eq_of_mem_Ico
      (IsRegularOfDegree.iteratedLineGraph hreg (k + 1)) hα,
    energy_iteratedLineGraph_succ G hreg hr hk]

/-- The adjacency characteristic polynomial of the bipartite double cover
`G.bipartiteDoubleCover` for any finite simple graph `G`:
$$\phi(A(D(G)), \lambda) = \prod_{i=1}^p (\lambda - \lambda_i)(\lambda + \lambda_i).$$ -/
theorem adjCharpoly_bipartiteDoubleCover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.bipartiteDoubleCover.adjMatrix ℝ).charpoly =
      ∏ i : Fin (Fintype.card V),
        ((Polynomial.X - Polynomial.C (G.adjEigenvalues i)) *
          (Polynomial.X - Polynomial.C (-G.adjEigenvalues i))) := by
  let A_X : Matrix V V ℝ[X] := (G.adjMatrix ℝ).map Polynomial.C
  let P : Matrix V V ℝ[X] := (Polynomial.X : ℝ[X]) • (1 : Matrix V V ℝ[X])
  let Q : Matrix V V ℝ[X] := -A_X
  have hAdj : G.bipartiteDoubleCover.adjMatrix ℝ =
      Matrix.fromBlocks 0 (G.adjMatrix ℝ) (G.adjMatrix ℝ) 0 := by
    refine Matrix.ext fun x y ↦ ?_
    rcases x with u | u <;> rcases y with v | v <;>
      (rw [adjMatrix_apply]; simp [adjMatrix_apply])
  have hcp0 : (G.bipartiteDoubleCover.adjMatrix ℝ).charpoly =
      Matrix.det (Matrix.fromBlocks P Q Q P) := by
    rw [hAdj, charpoly_fromBlocks_eq]
    congr 1; refine Matrix.ext fun x y ↦ ?_
    rcases x with u | u <;> rcases y with v | v <;> by_cases huv : u = v <;>
      simp [P, Q, A_X, huv]
  have hcomm : Commute P Q := commute_smul_one _ Q
  have hdet_blk : Matrix.det (Matrix.fromBlocks P Q Q P) =
      (P + Q).det * (P - Q).det := det_fromBlocks_symm_blocks hcomm
  have hPQ_add : P + Q = (Polynomial.X : ℝ[X]) • (1 : Matrix V V ℝ[X]) +
      (-1 : ℝ[X]) • A_X := by
    refine Matrix.ext fun u v ↦ ?_; by_cases huv : u = v <;> simp [P, Q, huv]
  have hPQ_sub : P - Q = (Polynomial.X : ℝ[X]) • (1 : Matrix V V ℝ[X]) +
      (1 : ℝ[X]) • A_X := by
    refine Matrix.ext fun u v ↦ ?_; by_cases huv : u = v <;> simp [P, Q, huv]
  rw [hcp0, hdet_blk, hPQ_add, hPQ_sub, det_smul_one_add_smul_adjMatrix,
    det_smul_one_add_smul_adjMatrix, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [map_neg]; ring

/-- The adjacency energy of the bipartite double cover `G.bipartiteDoubleCover` for any finite
simple graph `G`:
$$\varepsilon(D(G)) = 2 \, \varepsilon(G).$$ -/
theorem energy_bipartiteDoubleCover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.bipartiteDoubleCover.energy = 2 * G.energy := by
  let f₁ : Fin (Fintype.card V) → ℝ := fun i ↦ G.adjEigenvalues i
  let f₂ : Fin (Fintype.card V) → ℝ := fun i ↦ -G.adjEigenvalues i
  have hcp : (G.bipartiteDoubleCover.adjMatrix ℝ).charpoly =
      (∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (f₁ i))) *
        (∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (f₂ i))) := by
    rw [adjCharpoly_bipartiteDoubleCover G, Finset.prod_mul_distrib]
  rw [energy_eq_sum_roots_abs, hcp,
    Polynomial.roots_mul (mul_ne_zero (prod_X_sub_C_ne_zero Finset.univ f₁)
      (prod_X_sub_C_ne_zero Finset.univ f₂)),
    roots_prod_X_sub_C, roots_prod_X_sub_C, Multiset.map_add, Multiset.map_map, Multiset.map_map,
    Multiset.sum_add, multiset_sum_map_univ, multiset_sum_map_univ]
  simp only [Function.comp_def, f₁, f₂, abs_neg]
  rw [← two_mul]; rfl

/-- The $A_\alpha$-energy of `G.bipartiteDoubleCover` ($D(G)$ on `V ⊕ V`) for an `r`-regular
graph `G` and any `α : ℝ`. -/
theorem convexAdjEnergy_bipartiteDoubleCover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (α : ℝ) :
    convexAdjEnergy G.bipartiteDoubleCover α = 2 * |1 - α| * G.energy := by
  rw [IsRegularOfDegree.convexAdjEnergy_eq_abs (IsRegularOfDegree.bipartiteDoubleCover hreg) α,
    energy_bipartiteDoubleCover G]
  ring

/-- The adjacency energy of the `m`-duplicate graph `mDuplicateGraph G m` for any graph `G` and
any `m : ℕ`:
$$\varepsilon(D^m(G)) = 2^m \, \varepsilon(G).$$ -/
theorem energy_mDuplicateGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    (mDuplicateGraph G m).energy = 2 ^ m * G.energy := by
  induction m with
  | zero =>
    have e0 : mDuplicateGraph G 0 ≃g G := ⟨Equiv.refl V, Iff.rfl⟩
    rw [e0.energy_eq, pow_zero, one_mul]
  | succ m ih =>
    have es : mDuplicateGraph G (m + 1) ≃g (mDuplicateGraph G m).bipartiteDoubleCover :=
      ⟨Equiv.refl _, Iff.rfl⟩
    rw [es.energy_eq, energy_bipartiteDoubleCover (mDuplicateGraph G m), ih, pow_succ']
    ring

/-- The $A_\alpha$-energy of the `m`-duplicate graph `mDuplicateGraph G m` for an `r`-regular
graph `G`, any `m : ℕ`, and `α ∈ [0, 1)`:
$$\varepsilon_\alpha(D^m(G)) = (1 - \alpha) 2^m \, \varepsilon(G).$$ -/
theorem convexAdjEnergy_mDuplicateGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (m : ℕ)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    convexAdjEnergy (mDuplicateGraph G m) α = (1 - α) * 2 ^ m * G.energy := by
  rw [IsRegularOfDegree.convexAdjEnergy_eq_of_mem_Ico
      (IsRegularOfDegree.mDuplicateGraph hreg m) hα,
    energy_mDuplicateGraph G m]
  ring

end RegularOperationsRemark

end Papers.arxiv_2404_03905
