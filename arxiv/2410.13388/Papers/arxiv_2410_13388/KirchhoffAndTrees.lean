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

public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
public import PaperLib.Combinatorics.MatrixTree.Laplacian
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import Papers.arxiv_2410_13388.Spectra

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Kirchhoff Index and Spanning Tree Counts of the Joseph Graph Product

Formalization in Lean with standard axioms of Subsections 4.1 and 4.2 of Bishal Sonar and Ravi
Srivastava, *A graph product and its Application* (`arXiv:2410.13388`):

1. **Kirchhoff index (Subsection 4.1)**: bridges `kirchhoffIndex` via
   `SimpleGraph.effectiveResistance` to the Hermitian Moore--Penrose pseudoinverse trace of
   `lapMatrix` and the Gutman--Mohar spectral sum
   `kirchhoffIndex_eq_card_mul_sum_inv_ascLapEigenvalue`, and derives the repaired product formula
   `kirchhoffIndex_graphProd_of_connected_of_isRegularOfDegree_left` separating the `i = 1` zero
   mode `1 / (2 n₂)` from positive modes `i ≥ 2`.
2. **Spanning tree counts (Subsection 4.2)**: bridges `Nat.card G.SpanningTree` via Kirchhoff's
   Matrix-Tree Theorem (`weightedLapMatrix_one_eq_lapMatrix`) to positive Laplacian eigenvalues
   (`card_mul_card_spanningTree_eq_prod_ascLapEigenvalue`), and derives the repaired product
   formulas `card_mul_card_spanningTree_graphProd_of_isRegularOfDegree_left` and
   `card_spanningTree_graphProd_of_isRegularOfDegree_left` separating the nonzero root `2 n₂`.
3. **Witnesses and errata**: concrete witnesses `kirchhoffIndex_graphProd_top_fin_two_top_fin_one`,
   `kirchhoffIndex_graphProd_bot_fin_two_top_fin_two_ne`, and
   `card_spanningTree_graphProd_top_fin_two_top_fin_one`.

## Main declarations

- **Kirchhoff index**: `Papers.arxiv_2410_13388.kirchhoffIndex`,
  `Papers.arxiv_2410_13388.kirchhoffIndex_def`,
  `Papers.arxiv_2410_13388.kirchhoffIndex_eq_half_sum`,
  `Papers.arxiv_2410_13388.kirchhoffIndex_nonneg`,
  `Papers.arxiv_2410_13388.kirchhoffIndex_of_subsingleton`,
  `Papers.arxiv_2410_13388.kirchhoffIndex_pos_of_connected`,
  `Papers.arxiv_2410_13388.Iso.kirchhoffIndex_eq`,
  `Papers.arxiv_2410_13388.resistorNetwork_one_laplacianMatrix`,
  `Papers.arxiv_2410_13388.kirchhoffIndex_eq_card_mul_trace_hermitianPseudoInverse`,
  `Papers.arxiv_2410_13388.trace_hermitianPseudoInverse_lapMatrix_eq_sum_inv_ascLapEigenvalue`,
  `Papers.arxiv_2410_13388.kirchhoffIndex_eq_card_mul_sum_inv_ascLapEigenvalue`,
  `Papers.arxiv_2410_13388.kirchhoffIndex_graphProd_of_connected_of_isRegularOfDegree_left`.
- **Spanning trees**: `Papers.arxiv_2410_13388.weightedLapMatrix_one_eq_lapMatrix`,
  `Papers.arxiv_2410_13388.card_mul_card_spanningTree_eq_prod_ascLapEigenvalue`,
  `Papers.arxiv_2410_13388.card_spanningTree_eq_prod_ascLapEigenvalue_div`,
  `Papers.arxiv_2410_13388.card_mul_card_spanningTree_graphProd_of_isRegularOfDegree_left`,
  `Papers.arxiv_2410_13388.card_spanningTree_graphProd_of_isRegularOfDegree_left`.
- **Counterexamples and witnesses**:
  `Papers.arxiv_2410_13388.kirchhoffIndex_graphProd_top_fin_two_top_fin_one`,
  `Papers.arxiv_2410_13388.kirchhoffIndex_graphProd_bot_fin_two_top_fin_two_ne`,
  `Papers.arxiv_2410_13388.card_spanningTree_graphProd_top_fin_two_top_fin_one`.

## Source correspondence

Corresponds to `main.tex` Subsections 4.1 and 4.2 (lines 227--279):
- Subsection 4.1 (lines 227--266): `kirchhoffIndex_eq_card_mul_sum_inv_ascLapEigenvalue`,
  `kirchhoffIndex_graphProd_of_connected_of_isRegularOfDegree_left`.
- Subsection 4.2 (lines 268--279): `card_spanningTree_eq_prod_ascLapEigenvalue_div`,
  `card_spanningTree_graphProd_of_isRegularOfDegree_left`.

## Formalization Notes

Documents the `i = 1` zero-mode separation and connectedness sharpness for both Subsection 4.1
(`kirchhoffIndex_graphProd_top_fin_two_top_fin_one`,
`kirchhoffIndex_graphProd_bot_fin_two_top_fin_two_ne`) and Subsection 4.2
(`card_spanningTree_graphProd_top_fin_two_top_fin_one`); see `README.md#formalization-notes`.
-/

public section

open scoped BigOperators Finset Matrix Polynomial

namespace Papers.arxiv_2410_13388

/-! ### 1. Kirchhoff Index and the Gutman--Mohar Spectral Formula -/

section KirchhoffIndex

/-- The Kirchhoff index of a finite simple graph `G`, defined as half the sum of all unit
effective resistances `(1 / 2) * ∑ u, ∑ v, G.effectiveResistance 1 u v`. -/
@[expose]
noncomputable def kirchhoffIndex {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.effectiveResistance 1 u v

/-- Definitional unfolding of `kirchhoffIndex`. -/
theorem kirchhoffIndex_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    kirchhoffIndex G = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.effectiveResistance 1 u v := rfl

/-- Half-sum formula for `kirchhoffIndex`. -/
@[simp]
theorem kirchhoffIndex_eq_half_sum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    kirchhoffIndex G = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.effectiveResistance 1 u v := rfl

/-- The Kirchhoff index of any finite simple graph is nonnegative. -/
theorem kirchhoffIndex_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ kirchhoffIndex G := by
  rw [kirchhoffIndex_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_)
  rw [SimpleGraph.effectiveResistance_def]
  exact ElectricalNetwork.ResistorNetwork.effectiveResistance_nonneg _ u v

/-- On a subsingleton vertex type (`|V| ≤ 1`), the Kirchhoff index is `0`. -/
theorem kirchhoffIndex_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) : kirchhoffIndex G = 0 := by
  rw [kirchhoffIndex_def]
  have hz : ∀ u v : V, G.effectiveResistance 1 u v = 0 := fun u v ↦ by
    rw [Subsingleton.elim u v, SimpleGraph.effectiveResistance_def,
      ElectricalNetwork.ResistorNetwork.effectiveResistance_self]
  simp [hz]

/-- A connected finite simple graph on at least two vertices has strictly positive Kirchhoff
index. -/
theorem kirchhoffIndex_pos_of_connected {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) : 0 < kirchhoffIndex G := by
  rw [kirchhoffIndex_def]
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hreach : (G.resistorNetwork 1).supportGraph.Reachable u v := by
    rw [SimpleGraph.resistorNetwork_supportGraph_of_pos G one_pos]; exact hG.preconnected u v
  have huv_pos : 0 < G.effectiveResistance 1 u v := by
    rw [SimpleGraph.effectiveResistance_def]
    exact ElectricalNetwork.ResistorNetwork.effectiveResistance_pos_of_ne_of_reachable huv hreach
  have hnn : ∀ x y : V, 0 ≤ G.effectiveResistance 1 x y := fun x y ↦ by
    rw [SimpleGraph.effectiveResistance_def]
    exact ElectricalNetwork.ResistorNetwork.effectiveResistance_nonneg _ x y
  have hle : G.effectiveResistance 1 u v ≤ ∑ x : V, ∑ y : V, G.effectiveResistance 1 x y :=
    (Finset.single_le_sum (fun y _ ↦ hnn u y) (Finset.mem_univ v)).trans
      (Finset.single_le_sum (fun x _ ↦ Finset.sum_nonneg fun y _ ↦ hnn x y) (Finset.mem_univ u))
  linarith

/-- Isomorphic finite simple graphs have equal Kirchhoff indices. -/
theorem Iso.kirchhoffIndex_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    kirchhoffIndex G = kirchhoffIndex H := by
  rw [kirchhoffIndex_def, kirchhoffIndex_def]
  exact congrArg _ (Fintype.sum_equiv e.toEquiv _ _ fun u ↦
    Fintype.sum_equiv e.toEquiv _ _ fun v ↦
      (SimpleGraph.effectiveResistance_map_iso e 1 u v).symm)

/-- The network Laplacian matrix of `G.resistorNetwork 1` coincides with `G.lapMatrix ℝ`. -/
theorem resistorNetwork_one_laplacianMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.resistorNetwork 1).laplacianMatrix = G.lapMatrix ℝ := by
  ext i j
  by_cases hij : i = j
  · subst hij; rw [ElectricalNetwork.ResistorNetwork.laplacianMatrix_apply_diag]
    have hsum : (∑ k : V, (G.resistorNetwork 1).conductance i k) =
        ∑ k : V, if G.Adj i k then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by by_cases hadj : G.Adj i k <;> simp [hadj]
    rw [hsum, ← G.degree_eq_sum_if_adj]
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply]
  · rw [ElectricalNetwork.ResistorNetwork.laplacianMatrix_apply_ne _ hij]
    by_cases hadj : G.Adj i j <;>
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, hij, hadj]

/-- For a connected graph `G`, `kirchhoffIndex G` equals `|V| * tr((G.lapMatrix ℝ)⁺)`. -/
theorem kirchhoffIndex_eq_card_mul_trace_hermitianPseudoInverse
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    kirchhoffIndex G = (Fintype.card V : ℝ) * (G.lapMatrix ℝ).hermitianPseudoInverse.trace := by
  have : Nonempty V := hG.nonempty
  let N := G.resistorNetwork 1
  have hNconn : N.Connected := (G.resistorNetwork_connected_iff_of_pos one_pos).mpr hG
  have hNL : N.laplacianMatrix = G.lapMatrix ℝ := resistorNetwork_one_laplacianMatrix G
  let P : Matrix V V ℝ := (G.lapMatrix ℝ).hermitianPseudoInverse
  have hrow_zero : ∀ u : V, ∑ v : V, P u v = 0 := fun u ↦ by
    have hPJ : P * ElectricalNetwork.allOnesMatrix V = 0 := by
      simpa [P, hNL] using N.hermitianPseudoInverse_laplacianMatrix_mul_allOnes
    simpa [Matrix.mul_apply, ElectricalNetwork.allOnesMatrix_apply] using
      congrFun (congrFun hPJ u) u
  have hReff : ∀ u v : V, G.effectiveResistance 1 u v = P u u + P v v - 2 * P u v := fun u v ↦ by
    rw [SimpleGraph.effectiveResistance_def,
      ← N.mpEffectiveResistance_eq_effectiveResistance_of_connected hNconn u v,
      N.mpEffectiveResistance_eq_entry u v, hNL]
  have hsum :
      (∑ u : V, ∑ v : V, G.effectiveResistance 1 u v) = 2 * (Fintype.card V : ℝ) * P.trace := by
    simp_rw [hReff, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : (∑ u : V, ∑ _v : V, P u u) = (Fintype.card V : ℝ) * P.trace := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]; rfl
    have h2 : (∑ _u : V, ∑ v : V, P v v) = (Fintype.card V : ℝ) * P.trace := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
    rw [h1, h2, Finset.sum_eq_zero fun u _ ↦ hrow_zero u]; ring
  rw [kirchhoffIndex_def, hsum]; ring

@[to_additive]
private lemma prod_lapEigenvalues_eq_mul_prod_ascLapEigenvalue {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {M : Type*}
    [CommMonoid M] (f : ℝ → M) :
    (∏ u : V, f (lapEigenvalues G u)) =
      f 0 * ∏ j : Fin (Fintype.card V - 1),
        f (G.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) := by
  let e₀ : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let e : Fin (Fintype.card V) ≃ Fin (Fintype.card V - 1 + 1) :=
    finCongr (Nat.sub_add_cancel Fintype.card_pos).symm
  have h1 : (∏ u : V, f (lapEigenvalues G u)) =
      ∏ i : Fin (Fintype.card V - 1 + 1), f (G.ascLapEigenvalue (e.symm i)) :=
    (Fintype.prod_equiv ((e.symm.trans Fin.revPerm).trans e₀)
      (fun i ↦ f (G.ascLapEigenvalue (e.symm i))) (fun u ↦ f (lapEigenvalues G u))
      fun i ↦ by
        simp [lapEigenvalues_def, SimpleGraph.ascLapEigenvalue_apply,
          Matrix.IsHermitian.eigenvalues, e₀]).symm
  rw [h1, Fin.prod_univ_succ, show G.ascLapEigenvalue (e.symm 0) = 0 by
    simpa [e] using SimpleGraph.ascLapEigenvalue_zero G]
  refine congrArg (f 0 * ·) (Finset.prod_congr rfl fun j _ ↦ ?_)
  rw [show (⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ : Fin (Fintype.card V)) = e.symm j.succ by
    ext; simp [e]]

/-- Spectral trace formula for the Moore--Penrose pseudoinverse of `G.lapMatrix ℝ` in terms of
positive ascending Laplacian eigenvalues `G.ascLapEigenvalue`. -/
theorem trace_hermitianPseudoInverse_lapMatrix_eq_sum_inv_ascLapEigenvalue
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).hermitianPseudoInverse.trace =
      ∑ j : Fin (Fintype.card V - 1),
        (G.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩)⁻¹ := by
  let hH := G.isHermitian_lapMatrix ℝ
  rw [Matrix.hermitianPseudoInverse_def, hH.trace_cfc (fun x : ℝ ↦ x⁻¹)]
  simp only [RCLike.ofReal_real_eq_id, id_eq, ← lapEigenvalues_def]
  rw [sum_lapEigenvalues_eq_add_sum_ascLapEigenvalue G (fun x : ℝ ↦ x⁻¹), inv_zero, zero_add]

/-- **Gutman--Mohar / Zhu--Klein--Babic formula**: for every connected finite simple graph `G`,
`kirchhoffIndex G = |V| * ∑ j : Fin (|V| - 1), (G.ascLapEigenvalue (j + 1))⁻¹`. -/
theorem kirchhoffIndex_eq_card_mul_sum_inv_ascLapEigenvalue
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    kirchhoffIndex G =
      (Fintype.card V : ℝ) *
        ∑ j : Fin (Fintype.card V - 1),
          (G.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩)⁻¹ := by
  classical
  have : Nonempty V := hG.nonempty
  rw [kirchhoffIndex_eq_card_mul_trace_hermitianPseudoInverse hG,
    trace_hermitianPseudoInverse_lapMatrix_eq_sum_inv_ascLapEigenvalue]

end KirchhoffIndex

/-! ### 2. Polynomial Root Identities and Kirchhoff Index of `graphProd` -/

section KirchhoffGraphProd

private lemma ascLapEigenvalue_succ_pos_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (j : Fin (Fintype.card V - 1)) :
    0 < G.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ := by
  have hj := j.isLt
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact lt_of_lt_of_le hG.ascLapEigenvalue_one_pos
    (G.ascLapEigenvalue_mono (by simp only [Fin.le_def]; omega))

private lemma prod_lapEigenvalues₀_eq_prod_ascLapEigenvalue {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {M : Type*} [CommMonoid M]
    (f : ℝ → M) :
    (∏ j : Fin (Fintype.card V - 1),
        f (lapEigenvalues₀ G ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩)) =
      ∏ j : Fin (Fintype.card V - 1),
        f (G.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) := by
  refine (Fintype.prod_equiv Fin.revPerm _ _ fun j ↦ ?_).symm
  have hrev : (⟨(Fin.revPerm j).1, Nat.lt_of_lt_of_le (Fin.revPerm j).2
      (Nat.sub_le _ _)⟩ : Fin (Fintype.card V)).rev = ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ := by
    ext; simp only [Fin.revPerm_apply, Fin.val_rev]; omega
  rw [SimpleGraph.ascLapEigenvalue_apply, lapEigenvalues₀_def, ← hrev]; simp

private lemma charpoly_lapMatrix_eq_X_mul_prod_ascLapEigenvalue {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).charpoly =
      Polynomial.X * ∏ j : Fin (Fintype.card V - 1),
        (Polynomial.X -
          Polynomial.C (G.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩)) := by
  rw [charpoly_lapMatrix_eq_prod]
  have h := prod_lapEigenvalues_eq_mul_prod_ascLapEigenvalue G
    (fun x ↦ Polynomial.X - Polynomial.C x)
  simp only [Polynomial.C_0, sub_zero] at h; exact h

private lemma graphProd_lapMatrix_charpoly_div_X_eq
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₁] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] {r₁ : ℕ}
    (hG₁ : G₁.IsRegularOfDegree r₁) :
    (∏ m : Fin (Fintype.card ((V₁ × V₂) ⊕ (V₁ × V₂)) - 1),
        (Polynomial.X - Polynomial.C
          ((graphProd G₁ G₂).ascLapEigenvalue ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.2⟩))) =
      (Polynomial.X - Polynomial.C ((Fintype.card V₂ : ℝ) * (1 + (r₁ : ℝ)))) ^
          (Fintype.card V₁ * (Fintype.card V₂ - 1)) *
        (∏ k : Fin (Fintype.card V₂ - 1),
          (Polynomial.X - Polynomial.C ((Fintype.card V₂ : ℝ) +
            G₂.ascLapEigenvalue ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩))) ^ Fintype.card V₁ *
        (Polynomial.X - Polynomial.C (2 * (Fintype.card V₂ : ℝ))) *
        ∏ j : Fin (Fintype.card V₁ - 1),
          (Polynomial.X ^ 2 -
            Polynomial.C ((Fintype.card V₂ : ℝ) *
              (2 + G₁.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩)) * Polynomial.X +
            Polynomial.C ((Fintype.card V₂ : ℝ) ^ 2 *
              G₁.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩)) := by
  classical
  have hLHS := charpoly_lapMatrix_eq_X_mul_prod_ascLapEigenvalue (graphProd G₁ G₂)
  have hRHS := charpoly_lapMatrix_graphProd_eq G₂ hG₁
  have hr : (r₁ : ℝ) * (Fintype.card V₂ : ℝ) + (Fintype.card V₂ : ℝ) =
      (Fintype.card V₂ : ℝ) * (1 + (r₁ : ℝ)) := by ring
  have hG₂ := prod_lapEigenvalues₀_eq_prod_ascLapEigenvalue G₂
    (fun x ↦ Polynomial.X - Polynomial.C ((Fintype.card V₂ : ℝ) + x))
  have hG₁_prod := prod_lapEigenvalues_eq_mul_prod_ascLapEigenvalue G₁
    (fun x ↦ Polynomial.X ^ 2 - Polynomial.C ((Fintype.card V₂ : ℝ) * (2 + x)) * Polynomial.X +
      Polynomial.C ((Fintype.card V₂ : ℝ) ^ 2 * x))
  have hzero : (Polynomial.X ^ 2 - Polynomial.C ((Fintype.card V₂ : ℝ) * (2 + 0)) * Polynomial.X +
      Polynomial.C ((Fintype.card V₂ : ℝ) ^ 2 * 0) : ℝ[X]) =
      Polynomial.X * (Polynomial.X - Polynomial.C (2 * (Fintype.card V₂ : ℝ))) := by
    simp only [add_zero, mul_zero, Polynomial.C_0]; rw [mul_comm (Fintype.card V₂ : ℝ) 2]; ring
  rw [hzero] at hG₁_prod; rw [hr, hG₂, hG₁_prod] at hRHS
  refine mul_left_cancel₀ Polynomial.X_ne_zero ?_; rw [← hLHS, hRHS]; ring

private noncomputable def negDerivDivEvalZero (p : ℝ[X]) : ℝ :=
  -((Polynomial.derivative p).eval 0) / p.eval 0

private lemma negDerivDivEvalZero_mul {p q : ℝ[X]} (hp : p.eval 0 ≠ 0) (hq : q.eval 0 ≠ 0) :
    negDerivDivEvalZero (p * q) = negDerivDivEvalZero p + negDerivDivEvalZero q := by
  simp only [negDerivDivEvalZero, Polynomial.derivative_mul, Polynomial.eval_add,
    Polynomial.eval_mul]; field_simp [hp, hq]; ring

private lemma negDerivDivEvalZero_mul_four {p₁ p₂ p₃ p₄ : ℝ[X]}
    (h₁ : p₁.eval 0 ≠ 0) (h₂ : p₂.eval 0 ≠ 0) (h₃ : p₃.eval 0 ≠ 0) (h₄ : p₄.eval 0 ≠ 0) :
    negDerivDivEvalZero (p₁ * p₂ * p₃ * p₄) =
      negDerivDivEvalZero p₁ + negDerivDivEvalZero p₂ +
        negDerivDivEvalZero p₃ + negDerivDivEvalZero p₄ := by
  have h₁₂ : (p₁ * p₂).eval 0 ≠ 0 := by rw [Polynomial.eval_mul]; exact mul_ne_zero h₁ h₂
  have h₁₂₃ : (p₁ * p₂ * p₃).eval 0 ≠ 0 := by rw [Polynomial.eval_mul]; exact mul_ne_zero h₁₂ h₃
  rw [negDerivDivEvalZero_mul h₁₂₃ h₄, negDerivDivEvalZero_mul h₁₂ h₃,
    negDerivDivEvalZero_mul h₁ h₂]

private lemma negDerivDivEvalZero_pow {p : ℝ[X]} (hp : p.eval 0 ≠ 0) (k : ℕ) :
    negDerivDivEvalZero (p ^ k) = (k : ℝ) * negDerivDivEvalZero p := by
  induction k with
  | zero => simp [negDerivDivEvalZero]
  | succ k ih =>
    rw [pow_succ, negDerivDivEvalZero_mul (by simp [pow_ne_zero k hp]) hp, ih]; push_cast; ring

private lemma negDerivDivEvalZero_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ[X])
    (hf : ∀ i ∈ s, (f i).eval 0 ≠ 0) :
    negDerivDivEvalZero (∏ i ∈ s, f i) = ∑ i ∈ s, negDerivDivEvalZero (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [negDerivDivEvalZero]
  | @insert a s ha ih =>
    have hs0 : ∀ i ∈ s, (f i).eval 0 ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hp0 : (∏ i ∈ s, f i).eval 0 ≠ 0 := by
      rw [Polynomial.eval_prod]; exact Finset.prod_ne_zero_iff.mpr hs0
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      negDerivDivEvalZero_mul (hf a (Finset.mem_insert_self a s)) hp0, ih hs0]

private lemma negDerivDivEvalZero_X_sub_C {a : ℝ} (ha : a ≠ 0) :
    negDerivDivEvalZero (Polynomial.X - Polynomial.C a) = a⁻¹ := by
  simp only [negDerivDivEvalZero, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, Polynomial.eval_one, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, zero_sub]; field_simp [ha]

private lemma negDerivDivEvalZero_quadratic {c₁ c₀ : ℝ} (hc₀ : c₀ ≠ 0) :
    negDerivDivEvalZero (Polynomial.X ^ 2 - Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀) =
      c₁ / c₀ := by
  simp only [negDerivDivEvalZero, Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_mul,
    Polynomial.derivative_C, zero_mul, mul_one, zero_add, add_zero, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_pow]; field_simp [hc₀]; ring

private lemma negDerivDivEvalZero_prod_X_sub_C {ι : Type*} [Fintype ι] {a : ι → ℝ}
    (ha : ∀ i, a i ≠ 0) :
    negDerivDivEvalZero (∏ i : ι, (Polynomial.X - Polynomial.C (a i))) = ∑ i : ι, (a i)⁻¹ := by
  rw [negDerivDivEvalZero_prod _ _ fun i _ ↦ by simpa using neg_ne_zero.mpr (ha i)]
  exact Finset.sum_congr rfl fun i _ ↦ negDerivDivEvalZero_X_sub_C (ha i)

private lemma negDerivDivEvalZero_prod_quadratic {ι : Type*} [Fintype ι] {c₁ c₀ : ι → ℝ}
    (hc₀ : ∀ i, c₀ i ≠ 0) :
    negDerivDivEvalZero (∏ i : ι,
      (Polynomial.X ^ 2 - Polynomial.C (c₁ i) * Polynomial.X + Polynomial.C (c₀ i))) =
      ∑ i : ι, c₁ i / c₀ i := by
  rw [negDerivDivEvalZero_prod _ _ fun i _ ↦ by simpa using hc₀ i]
  exact Finset.sum_congr rfl fun i _ ↦ negDerivDivEvalZero_quadratic (hc₀ i)

/-- **Repaired Kirchhoff index of `graphProd G₁ G₂`**: when `G₁` is connected and `r₁`-regular
and `V₂` is nonempty (without requiring `G₂` to be regular), separating the `i = 1` zero mode
`1 / (2 * n₂)` gives the exact Kirchhoff index of `graphProd G₁ G₂`. -/
theorem kirchhoffIndex_graphProd_of_connected_of_isRegularOfDegree_left
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj]
    (hconn₁ : G₁.Connected) {r₁ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) :
    kirchhoffIndex (graphProd G₁ G₂) =
      2 * (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        ((Fintype.card V₁ : ℝ) * ((Fintype.card V₂ : ℝ) - 1) /
            ((Fintype.card V₂ : ℝ) * (1 + (r₁ : ℝ))) +
          1 / (2 * (Fintype.card V₂ : ℝ)) +
          ∑ j : Fin (Fintype.card V₁ - 1),
            (2 + G₁.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) /
              ((Fintype.card V₂ : ℝ) *
                G₁.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) +
          ∑ k : Fin (Fintype.card V₂ - 1),
            (Fintype.card V₁ : ℝ) /
              ((Fintype.card V₂ : ℝ) +
                G₂.ascLapEigenvalue ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩)) := by
  classical
  have : Nonempty V₁ := hconn₁.nonempty
  have hconn_prod : (graphProd G₁ G₂).Connected := connected_graphProd_iff.mpr hconn₁
  rw [kirchhoffIndex_eq_card_mul_sum_inv_ascLapEigenvalue hconn_prod]
  have hcard : (Fintype.card ((V₁ × V₂) ⊕ (V₁ × V₂)) : ℝ) =
      2 * (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) := by exact_mod_cast card_graphProd
  rw [hcard]; congr 1
  have hn₂_pos : (0 : ℝ) < (Fintype.card V₂ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have ha_pos : (0 : ℝ) < (Fintype.card V₂ : ℝ) * (1 + (r₁ : ℝ)) :=
    mul_pos hn₂_pos (by positivity)
  have h2n₂_pos : (0 : ℝ) < 2 * (Fintype.card V₂ : ℝ) := by positivity
  let p₁ : ℝ[X] := (Polynomial.X - Polynomial.C ((Fintype.card V₂ : ℝ) * (1 + (r₁ : ℝ)))) ^
    (Fintype.card V₁ * (Fintype.card V₂ - 1))
  let p₂ : ℝ[X] := (∏ k : Fin (Fintype.card V₂ - 1),
    (Polynomial.X - Polynomial.C ((Fintype.card V₂ : ℝ) +
      G₂.ascLapEigenvalue ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩))) ^ Fintype.card V₁
  let p₃ : ℝ[X] := Polynomial.X - Polynomial.C (2 * (Fintype.card V₂ : ℝ))
  let p₄ : ℝ[X] := ∏ j : Fin (Fintype.card V₁ - 1),
    (Polynomial.X ^ 2 -
      Polynomial.C ((Fintype.card V₂ : ℝ) *
        (2 + G₁.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩)) * Polynomial.X +
      Polynomial.C ((Fintype.card V₂ : ℝ) ^ 2 *
        G₁.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩))
  have hG₂_nz : ∀ k : Fin (Fintype.card V₂ - 1), (Fintype.card V₂ : ℝ) +
      G₂.ascLapEigenvalue ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ ≠ 0 := fun k ↦
    (add_pos_of_pos_of_nonneg hn₂_pos (G₂.ascLapEigenvalue_nonneg _)).ne'
  have hG₁_nz : ∀ j : Fin (Fintype.card V₁ - 1), (Fintype.card V₂ : ℝ) ^ 2 *
      G₁.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ ≠ 0 := fun j ↦
    (mul_pos (pow_pos hn₂_pos 2) (ascLapEigenvalue_succ_pos_of_connected hconn₁ j)).ne'
  have hp₁ : p₁.eval 0 ≠ 0 := by
    rw [Polynomial.eval_pow]; exact pow_ne_zero _ (by simp [ha_pos.ne'])
  have hp₂_base : (∏ k : Fin (Fintype.card V₂ - 1),
      (Polynomial.X - Polynomial.C ((Fintype.card V₂ : ℝ) +
        G₂.ascLapEigenvalue ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩))).eval 0 ≠ 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ by simpa using neg_ne_zero.mpr (hG₂_nz k)
  have hp₂ : p₂.eval 0 ≠ 0 := by rw [Polynomial.eval_pow]; exact pow_ne_zero _ hp₂_base
  have hp₃ : p₃.eval 0 ≠ 0 := by simp [p₃, h2n₂_pos.ne']
  have hp₄ : p₄.eval 0 ≠ 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ by simpa using hG₁_nz j
  have hlog := congrArg negDerivDivEvalZero (graphProd_lapMatrix_charpoly_div_X_eq G₂ hG₁)
  change negDerivDivEvalZero _ = negDerivDivEvalZero (p₁ * p₂ * p₃ * p₄) at hlog
  rw [negDerivDivEvalZero_prod_X_sub_C fun m ↦
        (ascLapEigenvalue_succ_pos_of_connected hconn_prod m).ne',
      negDerivDivEvalZero_mul_four hp₁ hp₂ hp₃ hp₄] at hlog
  dsimp only [p₁, p₂, p₃, p₄] at hlog
  rw [negDerivDivEvalZero_pow (by simp [ha_pos.ne']), negDerivDivEvalZero_X_sub_C ha_pos.ne',
    negDerivDivEvalZero_pow hp₂_base, negDerivDivEvalZero_prod_X_sub_C hG₂_nz,
    negDerivDivEvalZero_X_sub_C h2n₂_pos.ne', negDerivDivEvalZero_prod_quadratic hG₁_nz] at hlog
  have hG₁_sum : (∑ j : Fin (Fintype.card V₁ - 1), ((Fintype.card V₂ : ℝ) *
      (2 + G₁.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩)) /
      ((Fintype.card V₂ : ℝ) ^ 2 * G₁.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩)) =
      ∑ j : Fin (Fintype.card V₁ - 1),
        (2 + G₁.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) /
          ((Fintype.card V₂ : ℝ) * G₁.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) :=
    Finset.sum_congr rfl fun j _ ↦ by
      field_simp [hn₂_pos.ne', (ascLapEigenvalue_succ_pos_of_connected hconn₁ j).ne']
  rw [hG₁_sum] at hlog
  rw [hlog, Nat.cast_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one, Finset.mul_sum]
  simp only [div_eq_mul_inv, one_mul]; ring

end KirchhoffGraphProd

/-! ### 3. Spanning Tree Counts via the Laplacian Spectrum -/

section SpanningTrees

/-- The unit-weight combinatorial Laplacian `G.weightedLapMatrix (fun _ _ ↦ (1 : ℝ))` agrees
with Mathlib's `G.lapMatrix ℝ`. -/
theorem weightedLapMatrix_one_eq_lapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.weightedLapMatrix (fun _ _ ↦ (1 : ℝ)) = G.lapMatrix ℝ := by
  ext i j
  by_cases hij : i = j
  · subst hij; rw [SimpleGraph.weightedLapMatrix_apply_same]
    have hsum : (∑ k : V, if G.Adj k i then (1 : ℝ) else 0) =
        ∑ k : V, if G.Adj i k then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun k _ ↦ if_congr (G.adj_comm k i) rfl rfl
    rw [hsum, ← G.degree_eq_sum_if_adj]
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply]
  · rw [SimpleGraph.weightedLapMatrix_apply_of_ne _ _ hij]
    by_cases hadj : G.Adj i j <;>
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, hij, hadj]

/-- **Spectral Matrix-Tree formula**: on any nonempty finite vertex set,
`|V| * t(G) = ∏ j : Fin (|V| - 1), G.ascLapEigenvalue (j + 1)`. -/
theorem card_mul_card_spanningTree_eq_prod_ascLapEigenvalue
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    (Fintype.card V : ℝ) * (Nat.card G.SpanningTree : ℝ) =
      ∏ j : Fin (Fintype.card V - 1),
        G.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ := by
  classical
  have htree : ∀ x y : V, (G.lapMatrix ℝ).adjugate x y = (Nat.card G.SpanningTree : ℝ) := by
    intro x y
    rw [← weightedLapMatrix_one_eq_lapMatrix G,
      SimpleGraph.adjugate_weightedLapMatrix_eq_sum_spanningTree G (fun _ _ ↦ rfl) x y]
    have hones : ∀ F : G.SpanningTree, (∏ e ∈ F.toSimpleGraph.edgeFinsetClassical,
        SimpleGraph.sym2Weight (fun _ _ ↦ (1 : ℝ)) e) = 1 :=
      fun _ ↦ Finset.prod_eq_one fun _ _ ↦ rfl
    simp_rw [hones, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Nat.card_eq_fintype_card]
  have htr_lhs : ((G.lapMatrix ℝ).adjugate).trace =
      (Fintype.card V : ℝ) * (Nat.card G.SpanningTree : ℝ) := by simp [Matrix.trace, htree]
  let hH := G.isHermitian_lapMatrix ℝ
  let U : Matrix V V ℝ := hH.eigenvectorUnitary
  let Us : Matrix V V ℝ := star (hH.eigenvectorUnitary : Matrix V V ℝ)
  have hspec : G.lapMatrix ℝ = U * Matrix.diagonal hH.eigenvalues * Us := by
    simpa [U, Us, Unitary.conjStarAlgAut_apply, Function.comp_def] using hH.spectral_theorem
  have htr_spec : ((G.lapMatrix ℝ).adjugate).trace =
      (Matrix.diagonal hH.eigenvalues).adjugate.trace := by
    have hadj : (G.lapMatrix ℝ).adjugate =
        Us.adjugate * (Matrix.diagonal hH.eigenvalues).adjugate * U.adjugate := by
      conv_lhs => rw [hspec]
      rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, Matrix.mul_assoc]
    rw [hadj, Matrix.trace_mul_cycle, ← Matrix.adjugate_mul_distrib,
      Unitary.coe_star_mul_self hH.eigenvectorUnitary, Matrix.adjugate_one, Matrix.one_mul]
  rw [Matrix.adjugate_diagonal, Matrix.trace_diagonal] at htr_spec
  let e₀ : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let e' : Fin (Fintype.card V) ≃ V := Fin.revPerm.trans e₀
  have hreind : (∑ v : V, ∏ w ∈ Finset.univ.erase v, hH.eigenvalues w) =
      ∑ i : Fin (Fintype.card V), ∏ j ∈ Finset.univ.erase i, G.ascLapEigenvalue j := by
    refine (Fintype.sum_equiv e' _ _ fun i ↦ ?_).symm
    refine Finset.prod_bij (fun j _ ↦ e' j)
      (fun j hj ↦ Finset.mem_erase.mpr ⟨e'.injective.ne (Finset.mem_erase.mp hj).1,
        Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ e'.injective h)
      (fun w hw ↦ ⟨e'.symm w, Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp hw).1 (by rw [← h, e'.apply_symm_apply]),
          Finset.mem_univ _⟩, e'.apply_symm_apply w⟩)
      (fun j _ ↦ by
        simp [e', e₀, SimpleGraph.ascLapEigenvalue_apply, Matrix.IsHermitian.eigenvalues])
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hsplit := (Finset.add_sum_erase Finset.univ
    (fun i ↦ ∏ j ∈ Finset.univ.erase i, G.ascLapEigenvalue j) (Finset.mem_univ i₀)).symm
  have hrest :
      (∑ i ∈ Finset.univ.erase i₀, ∏ j ∈ Finset.univ.erase i, G.ascLapEigenvalue j) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ Finset.prod_eq_zero
      (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1.symm, Finset.mem_univ i₀⟩)
      (SimpleGraph.ascLapEigenvalue_zero G)
  have hmain : (∏ j ∈ Finset.univ.erase i₀, G.ascLapEigenvalue j) =
      ∏ j : Fin (Fintype.card V - 1), G.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ :=
    (Finset.prod_bij (fun (j : Fin (Fintype.card V - 1)) _ ↦
        (⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ : Fin (Fintype.card V)))
      (fun j _ ↦ Finset.mem_erase.mpr ⟨by simp [i₀, Fin.ext_iff], Finset.mem_univ _⟩)
      (fun _ _ _ _ hab ↦ by ext; simpa [Fin.ext_iff] using hab)
      (fun j hj ↦ ⟨⟨j.1 - 1, by
        have := Nat.pos_of_ne_zero fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h); omega⟩,
        Finset.mem_univ _, by
        ext; have := Nat.pos_of_ne_zero fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
        simp only; omega⟩)
      (fun _ _ ↦ rfl)).symm
  rw [← htr_lhs, htr_spec, hreind, hsplit, hrest, add_zero, hmain]

/-- **Divided spectral Matrix-Tree formula**: on any nonempty finite vertex set,
`t(G) = (∏ j : Fin (|V| - 1), G.ascLapEigenvalue (j + 1)) / |V|`. -/
theorem card_spanningTree_eq_prod_ascLapEigenvalue_div
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    (Nat.card G.SpanningTree : ℝ) =
      (∏ j : Fin (Fintype.card V - 1),
        G.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) / (Fintype.card V : ℝ) := by
  have hV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact (eq_div_iff hV).mpr (by linarith [card_mul_card_spanningTree_eq_prod_ascLapEigenvalue G])

/-- **Repaired spanning-tree count of `graphProd G₁ G₂` (multiplicative form)**: when `G₁` is
`r₁`-regular and `V₁, V₂` are nonempty (without requiring `G₂` to be regular), separating out the
`2 * n₂` zero-mode root from `∏_{j ≥ 2} n₂^2 μ₁ⱼ` gives `2 n₁ n₂ t(G₁ ⊛ G₂)`. -/
theorem card_mul_card_spanningTree_graphProd_of_isRegularOfDegree_left
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₁] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj]
    {r₁ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) :
    (2 * (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ)) *
        (Nat.card (graphProd G₁ G₂).SpanningTree : ℝ) =
      ((Fintype.card V₂ : ℝ) * (1 + (r₁ : ℝ))) ^ (Fintype.card V₁ * (Fintype.card V₂ - 1)) *
        (∏ k : Fin (Fintype.card V₂ - 1),
          ((Fintype.card V₂ : ℝ) +
            G₂.ascLapEigenvalue ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩)) ^ Fintype.card V₁ *
        (2 * (Fintype.card V₂ : ℝ)) *
        ∏ j : Fin (Fintype.card V₁ - 1),
          ((Fintype.card V₂ : ℝ) ^ 2 *
            G₁.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) := by
  classical
  have htree := card_mul_card_spanningTree_eq_prod_ascLapEigenvalue (graphProd G₁ G₂)
  have hcard : (Fintype.card ((V₁ × V₂) ⊕ (V₁ × V₂)) : ℝ) =
      2 * (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) := by exact_mod_cast card_graphProd
  rw [hcard] at htree; rw [htree]
  have heval := congrArg (Polynomial.eval 0) (graphProd_lapMatrix_charpoly_div_X_eq G₂ hG₁)
  simp only [Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero, zero_add] at heval
  set N : ℕ := Fintype.card ((V₁ × V₂) ⊕ (V₁ × V₂)) - 1
  set A : ℕ := Fintype.card V₁ * (Fintype.card V₂ - 1)
  set P : ℝ := ∏ m : Fin N,
    (graphProd G₁ G₂).ascLapEigenvalue ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.2⟩
  set R : ℝ :=
    ((Fintype.card V₂ : ℝ) * (1 + (r₁ : ℝ))) ^ A *
      (∏ k : Fin (Fintype.card V₂ - 1), ((Fintype.card V₂ : ℝ) +
        G₂.ascLapEigenvalue ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩)) ^ Fintype.card V₁ *
      (2 * (Fintype.card V₂ : ℝ)) *
      ∏ j : Fin (Fintype.card V₁ - 1),
        ((Fintype.card V₂ : ℝ) ^ 2 * G₁.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩)
  simp_rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin] at heval
  rw [neg_eq_neg_one_mul ((Fintype.card V₂ : ℝ) * (1 + (r₁ : ℝ))), mul_pow] at heval
  rw [mul_pow ((-1 : ℝ) ^ (Fintype.card V₂ - 1)), ← pow_mul,
    mul_comm (Fintype.card V₂ - 1) (Fintype.card V₁)] at heval
  have hmul := congrArg ((-1 : ℝ) ^ N * ·) heval
  have hsq : ∀ k : ℕ, (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := fun k ↦ by rw [← mul_pow]; norm_num
  have hsign : (-1 : ℝ) ^ N * (-1 : ℝ) = 1 := by
    have hev : Even (N + 1) := by
      have hn₁ : 1 ≤ Fintype.card V₁ := Fintype.card_pos
      have hn₂ : 1 ≤ Fintype.card V₂ := Fintype.card_pos
      have hge : 1 ≤ 2 * (Fintype.card V₁ * Fintype.card V₂) := by nlinarith
      dsimp only [N]
      rw [card_graphProd, mul_assoc 2, Nat.sub_add_cancel hge]; exact even_two_mul _
    simpa [pow_add, pow_one] using hev.neg_one_pow
  change (-1 : ℝ) ^ N * ((-1 : ℝ) ^ N * P) = _ at hmul
  calc P = ((-1 : ℝ) ^ N * (-1 : ℝ) ^ N) * P := by rw [hsq N, one_mul]
    _ = (-1 : ℝ) ^ N * ((-1 : ℝ) ^ N * P) := by ring
    _ = ((-1 : ℝ) ^ N * (-1 : ℝ)) * ((-1 : ℝ) ^ A * (-1 : ℝ) ^ A) * R := by
        rw [hmul]; dsimp only [A, R]; ring
    _ = R := by rw [hsign, hsq A, mul_one, one_mul]

/-- **Repaired spanning-tree count of `graphProd G₁ G₂`**: when `G₁` is `r₁`-regular and
`V₁, V₂` are nonempty (without requiring `G₂` to be regular), separating the `2 * n₂` zero-mode
root gives `t(G₁ ⊛ G₂)`. -/
theorem card_spanningTree_graphProd_of_isRegularOfDegree_left
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₁] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj]
    {r₁ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) :
    (Nat.card (graphProd G₁ G₂).SpanningTree : ℝ) =
      (((Fintype.card V₂ : ℝ) * (1 + (r₁ : ℝ))) ^ (Fintype.card V₁ * (Fintype.card V₂ - 1)) *
        (∏ k : Fin (Fintype.card V₂ - 1),
          ((Fintype.card V₂ : ℝ) +
            G₂.ascLapEigenvalue ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩)) ^ Fintype.card V₁ *
        (2 * (Fintype.card V₂ : ℝ)) *
        ∏ j : Fin (Fintype.card V₁ - 1),
          ((Fintype.card V₂ : ℝ) ^ 2 *
            G₁.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩)) /
      (2 * (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ)) := by
  have hn₁ : (Fintype.card V₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hn₂ : (Fintype.card V₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hden : 2 * (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) ≠ 0 := by positivity
  exact (eq_div_iff hden).mpr
    (by linarith [card_mul_card_spanningTree_graphProd_of_isRegularOfDegree_left G₂ hG₁])

end SpanningTrees

/-! ### 4. Sharpness and Zero-Mode Counterexamples -/

section WitnessesAndErrata

private noncomputable def edgeFlow {V : Type*} (u v a b : V) : ℝ :=
  @ite ℝ (a = u ∧ b = v) (Classical.propDecidable _) 1
    (@ite ℝ (a = v ∧ b = u) (Classical.propDecidable _) (-1) 0)

private lemma edgeFlow_skew {V : Type*} {u v : V} (huv : u ≠ v) (a b : V) :
    edgeFlow u v a b = -edgeFlow u v b a := by
  classical
  dsimp only [edgeFlow]; split_ifs <;> simp_all [huv.symm]

private lemma edgeFlow_support {V : Type*} {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v)
    (a b : V) (hc : (G.resistorNetwork 1).conductance a b = 0) : edgeFlow u v a b = 0 := by
  classical
  have hna : ¬ G.Adj a b := fun h ↦ by
    rw [SimpleGraph.resistorNetwork_conductance_of_adj one_pos h] at hc; norm_num at hc
  dsimp only [edgeFlow]; split_ifs with h1 h2
  · exact absurd (h1.1 ▸ h1.2 ▸ hadj) hna
  · exact absurd (h2.1 ▸ h2.2 ▸ hadj.symm) hna
  · rfl

private lemma flowDivergence_edgeFlow {V : Type*} [Fintype V] {u v : V} (huv : u ≠ v) (a : V) :
    ElectricalNetwork.flowDivergence (edgeFlow u v) a =
      ElectricalNetwork.unitDemand u v a := by
  classical
  rw [ElectricalNetwork.flowDivergence_apply, ElectricalNetwork.unitDemand_def]
  by_cases hau : a = u
  · subst hau; simp [show ∀ b : V, edgeFlow a v a b = if b = v then 1 else 0 from fun b ↦ by
      by_cases hbv : b = v <;> simp [edgeFlow, hbv, huv], huv]
  · by_cases hav : a = v
    · subst hav; simp [show ∀ b : V, edgeFlow u a a b = if b = u then -1 else 0 from fun b ↦ by
        by_cases hbu : b = u <;> simp [edgeFlow, hbu, huv.symm], huv.symm]
    · simp [show ∀ b : V, edgeFlow u v a b = 0 from fun b ↦ by
        simp [edgeFlow, hau, hav], hau, hav]

private lemma sum_sq_edgeFlow {V : Type*} [Fintype V] {u v : V} (huv : u ≠ v) :
    (∑ a : V, ∑ b : V, (edgeFlow u v a b) ^ 2) = 2 := by
  classical
  have hinner : ∀ a : V, (∑ b : V, (edgeFlow u v a b) ^ 2) = if a = u ∨ a = v then 1 else 0 :=
    fun a ↦ by
      by_cases hau : a = u
      · subst hau; simp [show ∀ b : V, (edgeFlow a v a b) ^ 2 = if b = v then 1 else 0 from
          fun b ↦ by by_cases hbv : b = v <;> simp [edgeFlow, hbv, huv]]
      · by_cases hav : a = v
        · subst hav; simp [show ∀ b : V, (edgeFlow u a a b) ^ 2 = if b = u then 1 else 0 from
            fun b ↦ by by_cases hbu : b = u <;> simp [edgeFlow, hbu, huv.symm], hau]
        · simp [show ∀ b : V, (edgeFlow u v a b) ^ 2 = 0 from fun b ↦ by
            simp [edgeFlow, hau, hav], hau, hav]
  have hpart : ∀ a : V, (if a = u ∨ a = v then (1 : ℝ) else 0) =
      (if a = u then 1 else 0) + (if a = v then 1 else 0) := fun a ↦ by
    by_cases h1 : a = u <;> by_cases h2 : a = v <;> simp_all
  simp_rw [hinner, hpart, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  norm_num

private lemma effectiveResistance_one_le_two_of_adj_adj {V : Type*} [Fintype V]
    {G : SimpleGraph V} {x y b : V} (hxy : x ≠ y) (hxb : G.Adj x b) (hby : G.Adj b y) :
    G.effectiveResistance 1 x y ≤ 2 := by
  classical
  let θ : V → V → ℝ := fun u v ↦ edgeFlow x b u v + edgeFlow b y u v
  have hflow : (G.resistorNetwork 1).IsUnitFlow x y θ := by
    refine ⟨⟨fun u v ↦ ?_, fun u v hc ↦ ?_⟩, fun a ↦ ?_⟩
    · dsimp only [θ]; rw [edgeFlow_skew hxb.ne u v, edgeFlow_skew hby.ne u v]; ring
    · dsimp only [θ]; rw [edgeFlow_support hxb u v hc, edgeFlow_support hby u v hc, add_zero]
    · rw [ElectricalNetwork.flowDivergence_apply]
      simp_rw [θ, Finset.sum_add_distrib, ← ElectricalNetwork.flowDivergence_apply,
        flowDivergence_edgeFlow hxb.ne, flowDivergence_edgeFlow hby.ne,
        ElectricalNetwork.unitDemand_def]; ring
  have hdisj : ∀ u v : V, edgeFlow x b u v * edgeFlow b y u v = 0 := fun u v ↦ by
    dsimp only [edgeFlow]; split_ifs <;> simp_all
  have henergy : (G.resistorNetwork 1).flowEnergy θ = 2 := by
    rw [ElectricalNetwork.ResistorNetwork.flowEnergy_def]
    have hterm : ∀ u v : V, (G.resistorNetwork 1).resistance u v * (θ u v) ^ 2 =
        (edgeFlow x b u v) ^ 2 + (edgeFlow b y u v) ^ 2 := fun u v ↦ by
      have hsq : (θ u v) ^ 2 = (edgeFlow x b u v) ^ 2 + (edgeFlow b y u v) ^ 2 := by
        dsimp only [θ]; linarith [hdisj u v]
      rw [hsq, ElectricalNetwork.ResistorNetwork.resistance_def]
      by_cases hc : (G.resistorNetwork 1).conductance u v = 0
      · rw [edgeFlow_support hxb u v hc, edgeFlow_support hby u v hc]; simp
      · have hadj : G.Adj u v := by
          by_contra hna; exact hc (SimpleGraph.resistorNetwork_conductance_of_not_adj 1 hna)
        rw [SimpleGraph.resistorNetwork_conductance_of_adj one_pos hadj]; norm_num
    simp_rw [hterm, Finset.sum_add_distrib, sum_sq_edgeFlow hxb.ne, sum_sq_edgeFlow hby.ne]
    norm_num
  rw [SimpleGraph.effectiveResistance_def, ← henergy]
  exact ElectricalNetwork.ResistorNetwork.effectiveResistance_le_flowEnergy hflow

private lemma kirchhoffIndex_le_add_nonadj {W : Type*} [Fintype W] [Nonempty W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (B : W → W → ℝ)
    (hB : ∀ x y, (if H.Adj x y then 0 else H.effectiveResistance 1 x y) ≤ B x y) :
    kirchhoffIndex H ≤ (Fintype.card W : ℝ) - 1 + (1 / 2 : ℝ) * ∑ x : W, ∑ y : W, B x y := by
  classical
  have hfoster := (H.resistorNetwork 1).foster_le_card_sub_one
  have hterm : ∀ x y : W, (H.resistorNetwork 1).conductance x y *
      (H.resistorNetwork 1).mpEffectiveResistance x y =
      if H.Adj x y then H.effectiveResistance 1 x y else 0 := fun x y ↦ by
    by_cases hadj : H.Adj x y
    · have hreach : (H.resistorNetwork 1).supportGraph.Reachable x y := by
        rw [SimpleGraph.resistorNetwork_supportGraph_of_pos H one_pos]; exact hadj.reachable
      rw [SimpleGraph.resistorNetwork_conductance_of_adj one_pos hadj,
        (H.resistorNetwork 1).mpEffectiveResistance_eq_effectiveResistance hreach,
        SimpleGraph.effectiveResistance_def]
      simp [hadj]
    · rw [SimpleGraph.resistorNetwork_conductance_of_not_adj 1 hadj, zero_mul]; simp [hadj]
  simp_rw [hterm] at hfoster
  have hnonadj : (1 / 2 : ℝ) * ∑ x : W, ∑ y : W,
      (if H.Adj x y then 0 else H.effectiveResistance 1 x y) ≤
      (1 / 2 : ℝ) * ∑ x : W, ∑ y : W, B x y :=
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hB x y) (by norm_num)
  have hsplit : kirchhoffIndex H =
      (1 / 2 : ℝ) * ∑ x : W, ∑ y : W, (if H.Adj x y then H.effectiveResistance 1 x y else 0) +
      (1 / 2 : ℝ) * ∑ x : W, ∑ y : W, (if H.Adj x y then 0 else H.effectiveResistance 1 x y) := by
    rw [kirchhoffIndex_def, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by by_cases hadj : H.Adj x y <;> simp [hadj]
  linarith [hfoster, hnonadj, hsplit]

private lemma fin_card_two_sub_one_univ :
    (Finset.univ : Finset (Fin (Fintype.card (Fin 2) - 1))) = {⟨0, by simp⟩} := by
  ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
  have := j.2; simp only [Fintype.card_fin] at this; omega

private lemma sum_fin_card_two (f : Fin (Fintype.card (Fin 2)) → ℝ) :
    (∑ i, f i) = f 0 + f ⟨1, by decide⟩ := by
  have h := Fintype.sum_equiv (finCongr (Fintype.card_fin 2)) f
    (fun i : Fin 2 ↦ f (finCongr (Fintype.card_fin 2).symm i)) (fun _ ↦ rfl)
  rw [h, Fin.sum_univ_two]; rfl

private lemma prod_fin_card_two (f : Fin (Fintype.card (Fin 2)) → ℝ) :
    (∏ i, f i) = f 0 * f ⟨1, by decide⟩ := by
  have h := Fintype.prod_equiv (finCongr (Fintype.card_fin 2)) f
    (fun i : Fin 2 ↦ f (finCongr (Fintype.card_fin 2).symm i)) (fun _ ↦ rfl)
  rw [h, Fin.prod_univ_two]; rfl

/-- **Zero-mode separation witness for the Kirchhoff index**: `kirchhoffIndex (K₂ ⊛ K₁) = 10`
(matching `P₄`), whereas `G₁.ascLapEigenvalue 0 = 0` makes the unseparated `i = 1` summand
undefined in standard arithmetic and gives `8 ≠ 10` under `x / 0 = 0`. -/
theorem kirchhoffIndex_graphProd_top_fin_two_top_fin_one :
    let G₁ : SimpleGraph (Fin 2) := ⊤
    let G₂ : SimpleGraph (Fin 1) := ⊤
    G₁.ascLapEigenvalue ⟨0, by decide⟩ = 0 ∧
      kirchhoffIndex (graphProd G₁ G₂) = 10 ∧
      2 * (Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 1) : ℝ) *
        ((Fintype.card (Fin 2) : ℝ) * ((Fintype.card (Fin 1) : ℝ) - 1) /
            ((Fintype.card (Fin 1) : ℝ) * (1 + (1 : ℕ))) +
          ∑ i : Fin (Fintype.card (Fin 2)),
            (2 + G₁.ascLapEigenvalue i) /
              ((Fintype.card (Fin 1) : ℝ) * G₁.ascLapEigenvalue i) +
          ∑ k : Fin (Fintype.card (Fin 1) - 1),
            (Fintype.card (Fin 2) : ℝ) /
              ((Fintype.card (Fin 1) : ℝ) +
                G₂.ascLapEigenvalue ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩)) = 8 := by
  intro G₁ G₂
  have hconn₁ : G₁.Connected := SimpleGraph.Connected.mk fun u v ↦
    if h : u = v then h ▸ .rfl else SimpleGraph.Adj.reachable h
  have hreg₁ : G₁.IsRegularOfDegree 1 := fun v ↦ by fin_cases v <;> decide
  have hmu0 : G₁.ascLapEigenvalue 0 = 0 := SimpleGraph.ascLapEigenvalue_zero G₁
  have hmu1 : ∀ h, G₁.ascLapEigenvalue ⟨1, h⟩ = 2 := fun _ ↦
    SimpleGraph.ascLapEigenvalue_top_fin_two_one
  have hmu1' : ∀ h,
      G₁.ascLapEigenvalue ⟨(⟨0, by simp⟩ : Fin (Fintype.card (Fin 2) - 1)).1 + 1, h⟩ = 2 :=
    fun _ ↦ SimpleGraph.ascLapEigenvalue_top_fin_two_one
  have hkf10 : kirchhoffIndex (graphProd G₁ G₂) = 10 := by
    rw [kirchhoffIndex_graphProd_of_connected_of_isRegularOfDegree_left G₂ hconn₁ hreg₁,
      fin_card_two_sub_one_univ, Finset.sum_singleton,
      Finset.sum_eq_zero fun k _ ↦ absurd k.2 (by simp), hmu1']
    simp only [Fintype.card_fin]; norm_num
  refine ⟨SimpleGraph.ascLapEigenvalue_zero G₁, hkf10, ?_⟩
  rw [sum_fin_card_two, Finset.sum_eq_zero fun k _ ↦ absurd k.2 (by simp), hmu0, hmu1]
  simp only [Fintype.card_fin]; norm_num

/-- **Connectivity counterexample for the Kirchhoff index of `graphProd`**: `⊥ :
SimpleGraph (Fin 2)` is `0`-regular and disconnected, `⊥₂ ⊛ K₂` has `kirchhoffIndex ≤ 11 < 14`,
whereas the formula evaluates to `14` (with `0⁻¹ = 0` at `μ₁₁ = μ₁₂ = 0`). -/
theorem kirchhoffIndex_graphProd_bot_fin_two_top_fin_two_ne :
    let G₁ : SimpleGraph (Fin 2) := ⊥
    let G₂ : SimpleGraph (Fin 2) := ⊤
    ¬ G₁.Connected ∧
      G₁.IsRegularOfDegree 0 ∧
      kirchhoffIndex (graphProd G₁ G₂) ≤ 11 ∧
      kirchhoffIndex (graphProd G₁ G₂) ≠ 14 ∧
      2 * (Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ) *
        ((Fintype.card (Fin 2) : ℝ) * ((Fintype.card (Fin 2) : ℝ) - 1) /
            ((Fintype.card (Fin 2) : ℝ) * (1 + (0 : ℕ))) +
          1 / (2 * (Fintype.card (Fin 2) : ℝ)) +
          ∑ j : Fin (Fintype.card (Fin 2) - 1),
            (2 + G₁.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) /
              ((Fintype.card (Fin 2) : ℝ) *
                G₁.ascLapEigenvalue ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) +
          ∑ k : Fin (Fintype.card (Fin 2) - 1),
            (Fintype.card (Fin 2) : ℝ) /
              ((Fintype.card (Fin 2) : ℝ) +
                G₂.ascLapEigenvalue ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩)) = 14 := by
  intro G₁ G₂
  have hnc : ¬ G₁.Connected := fun h ↦ by
    obtain ⟨w⟩ := h.preconnected 0 1; cases w with | cons hadj _ => exact hadj
  have hreg₁ : G₁.IsRegularOfDegree 0 := fun v ↦ by fin_cases v <;> decide
  let W := (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)
  let H := graphProd G₁ G₂
  let proj : W → Fin 2 | .inl p => p.1 | .inr p => p.1
  have hproj_reach : ∀ {x y : W}, H.Reachable x y → proj x = proj y := by
    intro x y ⟨w⟩
    induction w with
    | nil => rfl
    | @cons a b _ hadj _ ih =>
      have hab : proj a = proj b := by
        rcases a with p | p <;> rcases b with q | q <;>
          first | exact False.elim hadj | exact hadj | exact hadj.1
      exact hab.trans ih
  let B : W → W → ℝ := fun x y ↦
    ((if x ≠ y ∧ proj x = proj y ∧ ¬ H.Adj x y then (2 : ℕ) else 0 : ℕ) : ℝ)
  have hnonadj_bound : ∀ x y : W,
      (if H.Adj x y then 0 else H.effectiveResistance 1 x y) ≤ B x y := fun x y ↦ by
    by_cases hadj : H.Adj x y
    · simp only [hadj, ↓reduceIte]; positivity
    · by_cases hxy : x = y
      · subst hxy; simp only [hadj, ↓reduceIte, SimpleGraph.effectiveResistance_def,
          ElectricalNetwork.ResistorNetwork.effectiveResistance_self]; positivity
      · by_cases hpr : proj x = proj y
        · simp only [B, hadj, ↓reduceIte, hxy, ne_eq, not_false_eq_true, hpr, and_self,
            Nat.cast_ofNat]
          rcases x with ⟨u₁, w₁⟩ | ⟨u₁, w₁⟩ <;> rcases y with ⟨u₂, w₂⟩ | ⟨u₂, w₂⟩
          · change u₁ = u₂ at hpr; subst hpr
            exact effectiveResistance_one_le_two_of_adj_adj hxy (b := .inr (u₁, 0)) rfl rfl
          · exact absurd (show u₁ = u₂ from hpr) hadj
          · exact absurd (show u₁ = u₂ from hpr) hadj
          · change u₁ = u₂ at hpr; subst hpr
            exact absurd ⟨rfl, fun h ↦ hxy (congrArg (fun w ↦ Sum.inr (u₁, w)) h)⟩ hadj
        · have hempty : {θ | (H.resistorNetwork 1).IsUnitFlow x y θ} = ∅ :=
            Set.eq_empty_iff_forall_notMem.mpr fun θ hθ ↦ hpr <| hproj_reach <| by
              rw [← SimpleGraph.resistorNetwork_supportGraph_of_pos H one_pos]
              exact ((H.resistorNetwork 1).exists_isUnitFlow_iff_reachable x y).mp ⟨θ, hθ⟩
          rw [SimpleGraph.effectiveResistance_def,
            ElectricalNetwork.ResistorNetwork.effectiveResistance_def, hempty, Set.image_empty,
            Real.sInf_empty]; simp only [hadj, ↓reduceIte]; positivity
  have hnonadj_count : (∑ x : W, ∑ y : W,
      if x ≠ y ∧ proj x = proj y ∧ ¬ H.Adj x y then (2 : ℕ) else 0) = 8 := by decide
  have hsumB : (∑ x : W, ∑ y : W, B x y) = 8 := by
    simp only [B, ← Nat.cast_sum, hnonadj_count]; norm_num
  have hbound := kirchhoffIndex_le_add_nonadj H B hnonadj_bound
  have hcardW : (Fintype.card W : ℝ) = 8 := by
    simp only [W, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; norm_num
  have hle11 : kirchhoffIndex H ≤ 11 := by rw [hcardW, hsumB] at hbound; linarith
  have hmu1' : ∀ h,
      G₁.ascLapEigenvalue ⟨(⟨0, by simp⟩ : Fin (Fintype.card (Fin 2) - 1)).1 + 1, h⟩ = 0 :=
    fun _ ↦ SimpleGraph.ascLapEigenvalue_bot_fin_two_one
  have hmu2' : ∀ h,
      G₂.ascLapEigenvalue ⟨(⟨0, by simp⟩ : Fin (Fintype.card (Fin 2) - 1)).1 + 1, h⟩ = 2 :=
    fun _ ↦ SimpleGraph.ascLapEigenvalue_top_fin_two_one
  refine ⟨hnc, hreg₁, hle11, (hle11.trans_lt (by norm_num)).ne, ?_⟩
  simp_rw [fin_card_two_sub_one_univ, Finset.sum_singleton]
  rw [hmu1', hmu2']; simp only [Fintype.card_fin]; norm_num

/-- **Zero-mode separation witness for spanning tree counts**: `K₂ ⊛ K₁` (isomorphic to `P₄`)
has `Nat.card (K₂ ⊛ K₁).SpanningTree = 1 ≠ 0`, whereas the unseparated product
`∏ i : Fin 2, n₂^2 μ₁ᵢ` vanishes because `μ₁₁ = 0`. -/
theorem card_spanningTree_graphProd_top_fin_two_top_fin_one :
    let G₁ : SimpleGraph (Fin 2) := ⊤
    let G₂ : SimpleGraph (Fin 1) := ⊤
    Nat.card (graphProd G₁ G₂).SpanningTree = 1 ∧
      (∏ i : Fin (Fintype.card (Fin 2)),
        (Fintype.card (Fin 1) : ℝ) ^ 2 * G₁.ascLapEigenvalue i) = 0 := by
  intro G₁ G₂
  have hreg₁ : G₁.IsRegularOfDegree 1 := fun v ↦ by fin_cases v <;> decide
  have hmu1' : ∀ h,
      G₁.ascLapEigenvalue ⟨(⟨0, by simp⟩ : Fin (Fintype.card (Fin 2) - 1)).1 + 1, h⟩ = 2 :=
    fun _ ↦ SimpleGraph.ascLapEigenvalue_top_fin_two_one
  have h1R : (Nat.card (graphProd G₁ G₂).SpanningTree : ℝ) = 1 := by
    rw [card_spanningTree_graphProd_of_isRegularOfDegree_left G₂ hreg₁,
      fin_card_two_sub_one_univ, Finset.prod_singleton,
      Finset.prod_eq_one fun k _ ↦ absurd k.2 (by simp), hmu1']
    simp only [Fintype.card_fin]; norm_num
  refine ⟨by exact_mod_cast h1R, ?_⟩
  have hmu0 : G₁.ascLapEigenvalue 0 = 0 := SimpleGraph.ascLapEigenvalue_zero G₁
  rw [prod_fin_card_two, hmu0]; norm_num

end WitnessesAndErrata

end Papers.arxiv_2410_13388

end
