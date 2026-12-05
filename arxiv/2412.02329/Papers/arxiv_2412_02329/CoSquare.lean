module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofiane Azogagh, Zelma Aubin Birba, Josée
   Desharnais, Sébastien Gambs, Marc-Olivier Killijian, Nadia Tawbi, "GRAND : Graph
   Reconstruction from potential partial Adjacency and Neighborhood Data", arXiv:2412.02329,
   https://arxiv.org/abs/2412.02329. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_02329.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import PaperLib.Combinatorics.SpectralGraph.GeneralizedCospectral

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Co-Square Equivalence, Non-Uniqueness, and Structural Witnesses (`arXiv:2412.02329`)

This module formalizes Section 3.2 and Section 4.4 of Azogagh et al., *"GRAND : Graph
Reconstruction from
potential partial Adjacency and Neighborhood Data"* (`arXiv:2412.02329`).

## Main definitions

* `cycle6Graph` and `twoTrianglesGraph`: the Figure 3 pair `C₆` and `K₃ ⊔ K₃` on `Fin 6`.
* `bowtieGraph₁`, `bowtieGraph₂`, `bowtieGraph₃`: the three co-square 5-vertex bowtie graphs
  `K₁ ∨ 2K₂` of Section 4.4 (Figure 10).
* `matching4Graph₁`, `matching4Graph₂`: two distinct disconnected co-square `2K₂` graphs on `Fin 4`.

## Main results

* `areCoSquare_cycle6_twoTriangles`, `isEmpty_iso_cycle6_twoTriangles`,
  `charpoly_cycle6Graph_real`, `charpoly_twoTrianglesGraph_real`,
  `not_areCospectral_cycle6_twoTriangles`: `C₆` and `K₃ ⊔ K₃` are co-square, non-isomorphic, and
  non-cospectral with exact characteristic polynomials `(X - 2)(X - 1)²(X + 1)²(X + 2)` and
  `(X - 2)²(X + 1)⁴` (Section 3.2, Figure 3).
* `prior_knowledge_distinguishes_cycle6_twoTriangles`: knowing a single non-edge `(0, 2)`
  (corresponding to `(1, 3)` in 1-based numbering) excludes `K₃ ⊔ K₃` (Section 3.2, line 286).
* `coSquare_incomparable_iso` and `coSquare_incomparable_cospectral`: mutual incomparability of
  co-squareness, isomorphism, and cospectrality (Section 3.2, lines 269–284), reusing
  `SimpleGraph.areCospectral_completeBipartiteGraph_one_four_cycleGraph_four_sum_bot` from
  `PaperLib.Combinatorics.SpectralGraph.GeneralizedCospectral`.
* `bowtie_family_properties`, `eq_of_areCoSquare_fin3`, `areCoSquare_matching4Graph`, and
  `eq_of_areCoSquare_connected_fin4`: minimality of co-square graphs (unique on `≤ 3` vertices,
  disconnected `2K₂` pair on `4` vertices, unique among connected graphs on `4` vertices, and
  connected bowtie triple on `5` vertices; clarifying Section 4.4, line 850).
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2412_02329

section Figure3Graphs

/-- The 6-cycle `C₆` (`0 - 1 - 2 - 3 - 4 - 5 - 0`) on `Fin 6` (Figure 3, graph `G`). -/
@[expose] def cycle6Graph : SimpleGraph (Fin 6) where
  Adj u v := (u.val + 1) % 6 = v.val ∨ (v.val + 1) % 6 = u.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Decidability of adjacency in `cycle6Graph`. -/
instance instDecidableRelCycle6GraphAdj : DecidableRel cycle6Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.val + 1) % 6 = v.val ∨ (v.val + 1) % 6 = u.val))

/-- The disjoint union of two triangles `K₃ ⊔ K₃` on `{0, 2, 4}` and `{1, 3, 5}` (Figure 3,
graph `H`). -/
@[expose] def twoTrianglesGraph : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ u.val % 2 = v.val % 2
  symm := ⟨fun _ _ ⟨hne, hp⟩ ↦ ⟨hne.symm, hp.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Decidability of adjacency in `twoTrianglesGraph`. -/
instance instDecidableRelTwoTrianglesGraphAdj : DecidableRel twoTrianglesGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ u.val % 2 = v.val % 2))

/-- `C₆` and `K₃ ⊔ K₃` are co-square (`C₆² = (K₃ ⊔ K₃)²`, Section 3.2, Figure 3). -/
theorem areCoSquare_cycle6_twoTriangles : AreCoSquare cycle6Graph twoTrianglesGraph := by
  rw [areCoSquare_iff_card_commonNeighbors]
  intro u v
  fin_cases u <;> fin_cases v <;> decide

/-- `C₆` is bipartite (with parts `{0, 2, 4}` and `{1, 3, 5}`). -/
theorem cycle6Graph_isBipartite : cycle6Graph.IsBipartite := by
  refine ⟨⟨fun u ↦ ⟨u.val % 2, Nat.mod_lt _ (by decide)⟩, ?_⟩⟩
  intro u v huv
  fin_cases u <;> fin_cases v <;> simp [cycle6Graph] at huv ⊢

/-- `C₆` is connected. -/
theorem cycle6Graph_connected : cycle6Graph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h0 : ∀ w : Fin 6, cycle6Graph.Reachable 0 w := by
    intro w
    fin_cases w
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by decide : cycle6Graph.Adj 0 1)
    · exact (SimpleGraph.Adj.reachable (by decide : cycle6Graph.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide : cycle6Graph.Adj 1 2))
    · exact ((SimpleGraph.Adj.reachable (by decide : cycle6Graph.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide : cycle6Graph.Adj 1 2))).trans
        (SimpleGraph.Adj.reachable (by decide : cycle6Graph.Adj 2 3))
    · exact (SimpleGraph.Adj.reachable (by decide : cycle6Graph.Adj 0 5)).trans
        (SimpleGraph.Adj.reachable (by decide : cycle6Graph.Adj 5 4))
    · exact SimpleGraph.Adj.reachable (by decide : cycle6Graph.Adj 0 5)
  exact (h0 u).symm.trans (h0 v)

/-- `K₃ ⊔ K₃` is disconnected (no walk connects even vertex `0` to odd vertex `1`). -/
theorem twoTrianglesGraph_not_connected : ¬ twoTrianglesGraph.Connected := by
  intro hconn
  obtain ⟨w⟩ := hconn 0 1
  have hpar : ∀ {a b : Fin 6}, twoTrianglesGraph.Walk a b → a.val % 2 = b.val % 2 := by
    intro a b p
    induction p with
    | nil => rfl
    | @cons x y z hxy _ ih => exact hxy.2.trans ih
  have h01 := hpar w
  norm_num at h01

/-- `K₃ ⊔ K₃` is not bipartite (it contains the triangle `0 - 2 - 4 - 0`). -/
theorem twoTrianglesGraph_not_isBipartite : ¬ twoTrianglesGraph.IsBipartite := by
  rintro ⟨c⟩
  have h02 : c 0 ≠ c 2 := c.valid (by decide : twoTrianglesGraph.Adj 0 2)
  have h24 : c 2 ≠ c 4 := c.valid (by decide : twoTrianglesGraph.Adj 2 4)
  have h04 : c 0 ≠ c 4 := c.valid (by decide : twoTrianglesGraph.Adj 0 4)
  have hc0 := (c 0).isLt
  have hc2 := (c 2).isLt
  have hc4 := (c 4).isLt
  omega

/-- The common-neighbor support graph of `C₆` (and hence of `K₃ ⊔ K₃`) is disconnected
(Section 3.3.1, line 385). -/
theorem commonNeighborGraph_cycle6_not_connected :
    ¬ (commonNeighborGraph cycle6Graph).Connected := by
  intro hconn
  obtain ⟨w⟩ := hconn 0 1
  have hpar : ∀ {a b : Fin 6}, (commonNeighborGraph cycle6Graph).Walk a b →
      a.val % 2 = b.val % 2 := by
    intro a b p
    induction p with
    | nil => rfl
    | @cons x y z hxy _ ih =>
      obtain ⟨_, m, hxm, hmy⟩ := hxy
      have hxy_par : x.val % 2 = y.val % 2 := by
        fin_cases x <;> fin_cases m <;> fin_cases y <;> simp [cycle6Graph] at hxm hmy ⊢
      exact hxy_par.trans ih
  have h01 := hpar w
  norm_num at h01

/-- `C₆` and `K₃ ⊔ K₃` are non-isomorphic (Section 3.2, Figure 3). -/
theorem isEmpty_iso_cycle6_twoTriangles : IsEmpty (cycle6Graph ≃g twoTrianglesGraph) := by
  refine ⟨fun e ↦ twoTrianglesGraph_not_connected ?_⟩
  refine ⟨fun u v ↦ ?_⟩
  simpa using (cycle6Graph_connected (e.symm u) (e.symm v)).map e.toHom

/-- Helper: integer-scaled diagonalization `Q₀ * P₀ = c • 1` (`c ≠ 0`) and
`A₀ * P₀ = P₀ * diagonal d₀` determines the rational characteristic polynomial of `A₀`. -/
private theorem charpoly_rat_eq_diagonal_of_int_mul_eq {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (P₀ Q₀ : Matrix (Fin n) (Fin n) ℤ) (d₀ : Fin n → ℤ) (c : ℤ) (hc : c ≠ 0)
    (hQP : Q₀ * P₀ = c • (1 : Matrix (Fin n) (Fin n) ℤ))
    (hAP : G.adjMatrix ℤ * P₀ = P₀ * Matrix.diagonal d₀) :
    (G.adjMatrix ℚ).charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (d₀ i : ℚ)) := by
  let castM : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) ℚ :=
    (Int.castRingHom ℚ).mapMatrix
  let P : Matrix (Fin n) (Fin n) ℚ := castM P₀
  let Q : Matrix (Fin n) (Fin n) ℚ := ((c : ℚ)⁻¹) • castM Q₀
  let d : Fin n → ℚ := fun i ↦ (d₀ i : ℚ)
  have hcQ : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hQP_rat : Q * P = 1 := by
    have hmul : castM Q₀ * castM P₀ = (c : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
      rw [← map_mul, hQP]
      ext i j
      simp only [castM, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      split_ifs <;> simp
    calc Q * P = ((c : ℚ)⁻¹) • (castM Q₀ * castM P₀) := Matrix.smul_mul _ _ _
      _ = ((c : ℚ)⁻¹) • ((c : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ)) := by rw [hmul]
      _ = (((c : ℚ)⁻¹ * (c : ℚ)) • (1 : Matrix (Fin n) (Fin n) ℚ)) := by rw [smul_smul]
      _ = 1 := by rw [inv_mul_cancel₀ hcQ, one_smul]
  have hPQ_rat : P * Q = 1 := mul_eq_one_comm.mp hQP_rat
  have hA_cast : castM (G.adjMatrix ℤ) = G.adjMatrix ℚ := by
    ext i j
    simp only [castM, RingHom.mapMatrix_apply, Matrix.map_apply, SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp
  have hD_cast : castM (Matrix.diagonal d₀) = Matrix.diagonal d := by
    ext i j
    simp only [castM, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply, d]
    split_ifs <;> simp
  have hAP_rat : G.adjMatrix ℚ * P = P * Matrix.diagonal d := by
    rw [← hA_cast, ← hD_cast, ← map_mul, ← map_mul, hAP]
  calc (G.adjMatrix ℚ).charpoly
      = (G.adjMatrix ℚ * (P * Q)).charpoly := by rw [hPQ_rat, Matrix.mul_one]
    _ = ((G.adjMatrix ℚ * P) * Q).charpoly := by rw [Matrix.mul_assoc]
    _ = (Q * (G.adjMatrix ℚ * P)).charpoly := Matrix.charpoly_mul_comm _ _
    _ = (Q * (P * Matrix.diagonal d)).charpoly := by rw [hAP_rat]
    _ = ((Q * P) * Matrix.diagonal d).charpoly := by rw [Matrix.mul_assoc]
    _ = (Matrix.diagonal d).charpoly := by rw [hQP_rat, Matrix.one_mul]
    _ = ∏ i : Fin n, (Polynomial.X - Polynomial.C (d i)) := Matrix.charpoly_diagonal d

/-- The rational (hence real) adjacency characteristic polynomial of `C₆` is
`(X - 2)(X + 2)(X - 1)²(X + 1)²`, matching the eigenvalues `{-2, -1, -1, 1, 1, 2}` stated in
Section 3.2 (line 268). -/
theorem charpoly_cycle6Graph_rat :
    (cycle6Graph.adjMatrix ℚ).charpoly =
      (Polynomial.X - 2) * (Polynomial.X + 2) *
        (Polynomial.X - 1) ^ 2 * (Polynomial.X + 1) ^ 2 := by
  let P₀ : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of fun i j ↦
    match j with
    | 0 => 1
    | 1 => if i.val % 2 = 0 then 1 else -1
    | 2 => ![(1 : ℤ), 1, 0, -1, -1, 0] i
    | 3 => ![(0 : ℤ), 1, 1, 0, -1, -1] i
    | 4 => ![(1 : ℤ), -1, 0, 1, -1, 0] i
    | 5 => ![(0 : ℤ), 1, -1, 0, 1, -1] i
  let Q₀ : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of fun i j ↦
    match i with
    | 0 => 1
    | 1 => if j.val % 2 = 0 then 1 else -1
    | 2 => ![(2 : ℤ), 1, -1, -2, -1, 1] j
    | 3 => ![(-1 : ℤ), 1, 2, 1, -1, -2] j
    | 4 => ![(2 : ℤ), -1, -1, 2, -1, -1] j
    | 5 => ![(1 : ℤ), 1, -2, 1, 1, -2] j
  let d₀ : Fin 6 → ℤ := ![2, -2, 1, 1, -1, -1]
  have hQP : Q₀ * P₀ = (6 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hAP : cycle6Graph.adjMatrix ℤ * P₀ = P₀ * Matrix.diagonal d₀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [charpoly_rat_eq_diagonal_of_int_mul_eq cycle6Graph P₀ Q₀ d₀ 6 (by decide) hQP hAP]
  simp only [Fin.prod_univ_six, d₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Int.cast_ofNat, Int.cast_neg, Int.cast_one, map_ofNat, map_neg, map_one, sub_neg_eq_add]
  ring

/-- The rational adjacency characteristic polynomial of `K₃ ⊔ K₃` is
`(X - 2)²(X + 1)⁴`, matching the eigenvalues `{-1, -1, -1, -1, 2, 2}` stated in Section 3.2
(line 268). -/
theorem charpoly_twoTrianglesGraph_rat :
    (twoTrianglesGraph.adjMatrix ℚ).charpoly =
      (Polynomial.X - 2) ^ 2 * (Polynomial.X + 1) ^ 4 := by
  let P₀ : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of fun i j ↦
    match j with
    | 0 => ![(1 : ℤ), 0, 1, 0, 1, 0] i
    | 1 => ![(0 : ℤ), 1, 0, 1, 0, 1] i
    | 2 => ![(1 : ℤ), 0, -1, 0, 0, 0] i
    | 3 => ![(1 : ℤ), 0, 0, 0, -1, 0] i
    | 4 => ![(0 : ℤ), 1, 0, -1, 0, 0] i
    | 5 => ![(0 : ℤ), 1, 0, 0, 0, -1] i
  let Q₀ : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of fun i j ↦
    match i with
    | 0 => ![(1 : ℤ), 0, 1, 0, 1, 0] j
    | 1 => ![(0 : ℤ), 1, 0, 1, 0, 1] j
    | 2 => ![(1 : ℤ), 0, -2, 0, 1, 0] j
    | 3 => ![(1 : ℤ), 0, 1, 0, -2, 0] j
    | 4 => ![(0 : ℤ), 1, 0, -2, 0, 1] j
    | 5 => ![(0 : ℤ), 1, 0, 1, 0, -2] j
  let d₀ : Fin 6 → ℤ := ![2, 2, -1, -1, -1, -1]
  have hQP : Q₀ * P₀ = (3 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hAP : twoTrianglesGraph.adjMatrix ℤ * P₀ = P₀ * Matrix.diagonal d₀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [charpoly_rat_eq_diagonal_of_int_mul_eq twoTrianglesGraph P₀ Q₀ d₀ 3 (by decide) hQP hAP]
  simp only [Fin.prod_univ_six, d₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Int.cast_ofNat, Int.cast_neg, Int.cast_one, map_ofNat, map_neg, map_one, sub_neg_eq_add]
  ring

/-- `C₆` and `K₃ ⊔ K₃` are not cospectral (Section 3.2, Figure 3). -/
theorem not_areCospectral_cycle6_twoTriangles : ¬ cycle6Graph.AreCospectral twoTrianglesGraph := by
  rw [SimpleGraph.areCospectral_iff_charpoly_rat, charpoly_cycle6Graph_rat,
    charpoly_twoTrianglesGraph_rat]
  intro h
  have heval := congrArg (Polynomial.eval (1 : ℚ)) h
  norm_num at heval

/-- Prior knowledge that `(0, 2) ∉ E` (corresponding to `(1, 3)` in 1-based vertex labeling)
rules out `K₃ ⊔ K₃` while remaining compatible with `C₆` (Section 3.2, line 286). -/
theorem prior_knowledge_distinguishes_cycle6_twoTriangles :
    let E₀ : SimpleGraph (Fin 6) :=
      SimpleGraph.fromEdgeSet {s(0, 2)}
    IsReconstructionSolution (commonNeighborsMatrix cycle6Graph) E₀ ⊥ cycle6Graph ∧
    ¬ IsReconstructionSolution (commonNeighborsMatrix cycle6Graph) E₀ ⊥ twoTrianglesGraph := by
  intro E₀
  rw [isReconstructionSolution_iff, isReconstructionSolution_iff]
  refine ⟨⟨rfl, bot_le, ?_⟩, ?_⟩
  · rw [disjoint_iff]
    ext u v
    fin_cases u <;> fin_cases v <;> simp [E₀, cycle6Graph, SimpleGraph.fromEdgeSet_adj]
  · rintro ⟨_, _, hdisj⟩
    have hmem : (E₀ ⊓ twoTrianglesGraph).Adj 0 2 := by
      refine ⟨?_, by decide⟩
      simp [E₀, SimpleGraph.fromEdgeSet_adj]
    exact hdisj.le_bot hmem

end Figure3Graphs

section Incomparability

/-- Path `P₃` on `Fin 3` centered at vertex `0` (`1 - 0 - 2`), isomorphic to `path3Graph`
(which is centered at `1`) but with different vertex degrees at each labeled index. -/
@[expose] def path3Center0 : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> simp [h]⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Decidability of adjacency in `path3Center0`. -/
instance instDecidableRelPath3Center0Adj : DecidableRel path3Center0.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)))

/-- `path3Graph` and `path3Center0` are isomorphic via swapping vertices `0` and `1`. -/
theorem nonempty_iso_path3Graph_path3Center0 : Nonempty (path3Graph ≃g path3Center0) := by
  refine ⟨⟨Equiv.swap (0 : Fin 3) 1, ?_⟩⟩
  intro u v
  fin_cases u <;> fin_cases v <;> decide

/-- `path3Graph` and `path3Center0` are not co-square because vertex `0` has degree `1` in
`path3Graph` and degree `2` in `path3Center0`. -/
theorem not_areCoSquare_path3Graph_path3Center0 : ¬ AreCoSquare path3Graph path3Center0 := by
  intro h
  have hdeg := h.degree_eq 0
  have h1 : path3Graph.degree 0 = 1 := by decide
  have h2 : path3Center0.degree 0 = 2 := by decide
  omega

/-- Co-squareness and graph isomorphism are incomparable (Section 3.2, lines 269–271):
there exist co-square non-isomorphic graphs (`C₆` and `K₃ ⊔ K₃`), and there exist isomorphic
non-co-square graphs (`P₃` with two different labelings). -/
theorem coSquare_incomparable_iso :
    (∃ G H : SimpleGraph (Fin 6),
      ∃ (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj),
        AreCoSquare G H ∧ IsEmpty (G ≃g H)) ∧
    (∃ G H : SimpleGraph (Fin 3),
      ∃ (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj),
        Nonempty (G ≃g H) ∧ ¬ AreCoSquare G H) :=
  ⟨⟨cycle6Graph, twoTrianglesGraph, inferInstance, inferInstance,
      areCoSquare_cycle6_twoTriangles, isEmpty_iso_cycle6_twoTriangles⟩,
   ⟨path3Graph, path3Center0, inferInstance, inferInstance,
      nonempty_iso_path3Graph_path3Center0, not_areCoSquare_path3Graph_path3Center0⟩⟩

/-- Transported copy of `C₄ ⊔ K₁` on `Fin 1 ⊕ Fin 4`, sharing the same vertex type as
`completeBipartiteGraph (Fin 1) (Fin 4)` (`K_{1,4}`). -/
@[expose] def c4SumK1OnStarVerts : SimpleGraph (Fin 1 ⊕ Fin 4) :=
  (SimpleGraph.cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))).comap
    (Equiv.sumComm (Fin 1) (Fin 4)).toEmbedding

/-- Decidability of adjacency in `c4SumK1OnStarVerts`. -/
instance instDecidableRelC4SumK1Adj : DecidableRel c4SumK1OnStarVerts.Adj :=
  fun u v ↦ by
    dsimp [c4SumK1OnStarVerts, SimpleGraph.comap]
    infer_instance

/-- `K_{1,4}` and `C₄ ⊔ K₁` on the same 5-element vertex type are non-isomorphic, cospectral,
and not co-square (reusing `PaperLib.Combinatorics.SpectralGraph.GeneralizedCospectral`). -/
theorem k14_c4SumK1_cospectral_nonIso_not_coSquare :
    (completeBipartiteGraph (Fin 1) (Fin 4)).AreCospectral c4SumK1OnStarVerts ∧
    IsEmpty (completeBipartiteGraph (Fin 1) (Fin 4) ≃g c4SumK1OnStarVerts) ∧
    ¬ AreCoSquare (completeBipartiteGraph (Fin 1) (Fin 4)) c4SumK1OnStarVerts := by
  let e : c4SumK1OnStarVerts ≃g (SimpleGraph.cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))) :=
    { toEquiv := Equiv.sumComm (Fin 1) (Fin 4)
      map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  have hcospec : (completeBipartiteGraph (Fin 1) (Fin 4)).AreCospectral c4SumK1OnStarVerts :=
    SimpleGraph.areCospectral_completeBipartiteGraph_one_four_cycleGraph_four_sum_bot.trans
      e.symm.areCospectral
  have hnoniso : IsEmpty (completeBipartiteGraph (Fin 1) (Fin 4) ≃g c4SumK1OnStarVerts) :=
    ⟨fun f ↦
      SimpleGraph.isEmpty_iso_completeBipartiteGraph_one_four_cycleGraph_four_sum_bot.false
        (f.trans e)⟩
  have hnotcosq : ¬ AreCoSquare (completeBipartiteGraph (Fin 1) (Fin 4)) c4SumK1OnStarVerts := by
    intro h
    have hdeg := h.degree_eq (Sum.inl 0)
    have h1 : (completeBipartiteGraph (Fin 1) (Fin 4)).degree (Sum.inl 0) = 4 := by decide
    have h2 : c4SumK1OnStarVerts.degree (Sum.inl 0) = 0 := by decide
    omega
  exact ⟨hcospec, hnoniso, hnotcosq⟩

/-- Co-squareness and cospectrality are incomparable (Section 3.2, lines 281–284):
there exist co-square non-cospectral graphs (`C₆` and `K₃ ⊔ K₃`), and there exist cospectral
(even non-isomorphic) non-co-square graphs (`K_{1,4}` and `C₄ ⊔ K₁`). -/
theorem coSquare_incomparable_cospectral :
    (∃ G H : SimpleGraph (Fin 6),
      ∃ (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj),
        AreCoSquare G H ∧ ¬ G.AreCospectral H) ∧
    (∃ G H : SimpleGraph (Fin 1 ⊕ Fin 4),
      ∃ (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj),
        G.AreCospectral H ∧ IsEmpty (G ≃g H) ∧ ¬ AreCoSquare G H) :=
  ⟨⟨cycle6Graph, twoTrianglesGraph, inferInstance, inferInstance,
      areCoSquare_cycle6_twoTriangles, not_areCospectral_cycle6_twoTriangles⟩,
   ⟨completeBipartiteGraph (Fin 1) (Fin 4), c4SumK1OnStarVerts, inferInstance, inferInstance,
      k14_c4SumK1_cospectral_nonIso_not_coSquare⟩⟩

end Incomparability

section SmallestCoSquareAndBowtie

/-- Helper constructor for the 5-vertex bowtie graph `K₁ ∨ 2K₂` with hub `0` and a specified
perfect matching `{(a, b), (c, d)}` on `{1, 2, 3, 4}` (Section 4.4, Figure 10). -/
@[expose] def bowtieGraph (a b c d : Fin 5) : SimpleGraph (Fin 5) where
  Adj u v :=
    u ≠ v ∧
      (u = 0 ∨ v = 0 ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a) ∨ (u = c ∧ v = d) ∨ (u = d ∧ v = c))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rcases h with h | h | h | h | h | h <;> simp [h]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Decidability of adjacency in `bowtieGraph`. -/
instance instDecidableRelBowtieGraphAdj (a b c d : Fin 5) :
    DecidableRel (bowtieGraph a b c d).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧
    (u = 0 ∨ v = 0 ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a) ∨ (u = c ∧ v = d) ∨ (u = d ∧ v = c))))

/-- First Netscience-style 5-vertex bowtie (`K₁ ∨ 2K₂`, matching `(1, 2), (3, 4)`). -/
abbrev bowtieGraph₁ : SimpleGraph (Fin 5) := bowtieGraph 1 2 3 4

/-- Second 5-vertex bowtie (`K₁ ∨ 2K₂`, matching `(1, 3), (2, 4)`). -/
abbrev bowtieGraph₂ : SimpleGraph (Fin 5) := bowtieGraph 1 3 2 4

/-- Third 5-vertex bowtie (`K₁ ∨ 2K₂`, matching `(1, 4), (2, 3)`). -/
abbrev bowtieGraph₃ : SimpleGraph (Fin 5) := bowtieGraph 1 4 2 3

/-- The three 5-vertex bowtie graphs of Section 4.4 (Figure 10) are pairwise distinct, connected,
pairwise isomorphic, and pairwise co-square. -/
theorem bowtie_family_properties :
    bowtieGraph₁ ≠ bowtieGraph₂ ∧ bowtieGraph₁ ≠ bowtieGraph₃ ∧ bowtieGraph₂ ≠ bowtieGraph₃ ∧
    bowtieGraph₁.Connected ∧
    AreCoSquare bowtieGraph₁ bowtieGraph₂ ∧ AreCoSquare bowtieGraph₁ bowtieGraph₃ ∧
    Nonempty (bowtieGraph₁ ≃g bowtieGraph₂) ∧ Nonempty (bowtieGraph₁ ≃g bowtieGraph₃) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hadj : bowtieGraph₁.Adj 1 2 := by decide
    rw [h] at hadj
    exact absurd hadj (by decide)
  · intro h
    have hadj : bowtieGraph₁.Adj 1 2 := by decide
    rw [h] at hadj
    exact absurd hadj (by decide)
  · intro h
    have hadj : bowtieGraph₂.Adj 1 3 := by decide
    rw [h] at hadj
    exact absurd hadj (by decide)
  · refine ⟨fun u v ↦ ?_⟩
    have h0 : ∀ w : Fin 5, bowtieGraph₁.Reachable 0 w := fun w ↦ by
      fin_cases w
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (by decide : bowtieGraph₁.Adj 0 1)
      · exact SimpleGraph.Adj.reachable (by decide : bowtieGraph₁.Adj 0 2)
      · exact SimpleGraph.Adj.reachable (by decide : bowtieGraph₁.Adj 0 3)
      · exact SimpleGraph.Adj.reachable (by decide : bowtieGraph₁.Adj 0 4)
    exact (h0 u).symm.trans (h0 v)
  · rw [areCoSquare_iff_card_commonNeighbors]
    intro u v
    fin_cases u <;> fin_cases v <;> decide
  · rw [areCoSquare_iff_card_commonNeighbors]
    intro u v
    fin_cases u <;> fin_cases v <;> decide
  · refine ⟨⟨Equiv.swap (2 : Fin 5) 3, ?_⟩⟩
    intro u v
    fin_cases u <;> fin_cases v <;> decide
  · refine ⟨⟨Equiv.swap (2 : Fin 5) 4, ?_⟩⟩
    intro u v
    fin_cases u <;> fin_cases v <;> decide

/-- No two distinct simple graphs on `Fin 3` are co-square (vertex degrees alone uniquely
determine a simple graph on 3 vertices). -/
theorem eq_of_areCoSquare_fin3 (G H : SimpleGraph (Fin 3))
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : AreCoSquare G H) : G = H := by
  have hdeg : ∀ u : Fin 3, G.degree u = H.degree u := h.degree_eq
  have hsum : ∀ (K : SimpleGraph (Fin 3)) [DecidableRel K.Adj] (a b c : Fin 3),
      a ≠ b → a ≠ c → b ≠ c →
      K.degree a = (if K.Adj a b then 1 else 0) + (if K.Adj a c then 1 else 0) := by
    intro K _ a b c hab hac hbc
    have huniv : ({a, b, c} : Finset (Fin 3)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc, Fintype.card_fin]
    have hcard : (Finset.univ.filter fun w ↦ K.Adj a w).card =
        (if K.Adj a b then 1 else 0) + (if K.Adj a c then 1 else 0) := by
      rw [← huniv]
      simp only [Finset.filter_insert, Finset.filter_singleton, K.loopless.irrefl, ↓reduceIte]
      split_ifs <;> simp [hbc]
    have hK : K.neighborFinset a = Finset.univ.filter fun w ↦ K.Adj a w := by
      ext w
      simp [SimpleGraph.mem_neighborFinset]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hK, hcard]
  have hpair : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → (G.Adj a b ↔ H.Adj a b) := by
    intro a b c hab hac hbc
    have hGa := hsum G a b c hab hac hbc
    have hGb := hsum G b a c hab.symm hbc hac
    have hGc := hsum G c a b hac.symm hbc.symm hab
    have hHa := hsum H a b c hab hac hbc
    have hHb := hsum H b a c hab.symm hbc hac
    have hHc := hsum H c a b hac.symm hbc.symm hab
    have d0 := hdeg a
    have d1 := hdeg b
    have d2 := hdeg c
    simp only [G.adj_comm b a] at hGb
    simp only [G.adj_comm c a, G.adj_comm c b] at hGc
    simp only [H.adj_comm b a] at hHb
    simp only [H.adj_comm c a, H.adj_comm c b] at hHc
    have hite : (if G.Adj a b then (1 : ℕ) else 0) = if H.Adj a b then 1 else 0 := by omega
    by_cases hg : G.Adj a b <;> by_cases hh : H.Adj a b <;> simp_all
  ext u v
  fin_cases u <;> fin_cases v
  · exact ⟨fun h ↦ absurd h (G.loopless.irrefl 0), fun h ↦ absurd h (H.loopless.irrefl 0)⟩
  · exact hpair 0 1 2 (by decide) (by decide) (by decide)
  · exact hpair 0 2 1 (by decide) (by decide) (by decide)
  · exact hpair 1 0 2 (by decide) (by decide) (by decide)
  · exact ⟨fun h ↦ absurd h (G.loopless.irrefl 1), fun h ↦ absurd h (H.loopless.irrefl 1)⟩
  · exact hpair 1 2 0 (by decide) (by decide) (by decide)
  · exact hpair 2 0 1 (by decide) (by decide) (by decide)
  · exact hpair 2 1 0 (by decide) (by decide) (by decide)
  · exact ⟨fun h ↦ absurd h (G.loopless.irrefl 2), fun h ↦ absurd h (H.loopless.irrefl 2)⟩

/-- First perfect matching `2K₂` on `Fin 4`: edges `(0, 1)` and `(2, 3)`. -/
@[expose] def matching4Graph₁ : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> simp [h]⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Decidability of adjacency in `matching4Graph₁`. -/
instance instDecidableRelMatching4Graph₁Adj : DecidableRel matching4Graph₁.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)))

/-- Second perfect matching `2K₂` on `Fin 4`: edges `(0, 2)` and `(1, 3)`. -/
@[expose] def matching4Graph₂ : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> simp [h]⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Decidability of adjacency in `matching4Graph₂`. -/
instance instDecidableRelMatching4Graph₂Adj : DecidableRel matching4Graph₂.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable ((u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)))

/-- Clarification of Section 4.4 (line 850): on 4 vertices, there already exist distinct
(disconnected, isomorphic) co-square graphs, namely two distinct perfect matchings `2K₂`
(both having `G² = I₄`). Thus 4 is the smallest order among all simple graphs, whereas 5 is the
smallest order among connected simple graphs (see `eq_of_areCoSquare_connected_fin4`). -/
theorem areCoSquare_matching4Graph :
    matching4Graph₁ ≠ matching4Graph₂ ∧
    AreCoSquare matching4Graph₁ matching4Graph₂ ∧
    Nonempty (matching4Graph₁ ≃g matching4Graph₂) ∧
    ¬ matching4Graph₁.Connected := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hadj : matching4Graph₁.Adj 0 1 := by decide
    rw [h] at hadj
    exact absurd hadj (by decide)
  · rw [areCoSquare_iff_card_commonNeighbors]
    intro u v
    fin_cases u <;> fin_cases v <;> decide
  · refine ⟨⟨Equiv.swap (1 : Fin 4) 2, ?_⟩⟩
    intro u v
    fin_cases u <;> fin_cases v <;> decide
  · intro hconn
    obtain ⟨w⟩ := hconn 0 2
    have hcomp : ∀ {a b : Fin 4}, matching4Graph₁.Walk a b →
        (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) := by
      intro a b p
      induction p with
      | nil => exact id
      | @cons x y z hxy _ ih =>
        intro hx
        apply ih
        fin_cases x <;> fin_cases y <;> simp [matching4Graph₁] at hx hxy ⊢
    have h2 := hcomp w (Or.inl rfl)
    simp at h2

/-- Helper: in any connected simple graph on `Fin 4`, every vertex has degree at least `1`. -/
private theorem one_le_degree_of_connected_fin4 {G : SimpleGraph (Fin 4)} [DecidableRel G.Adj]
    (hG : G.Connected) (u : Fin 4) : 1 ≤ G.degree u := by
  obtain ⟨v, hv⟩ := exists_ne u
  obtain ⟨w⟩ := hG u v
  cases w with
  | nil => exact absurd rfl hv
  | @cons _ b _ hab _ =>
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨b, (G.mem_neighborFinset u b).mpr hab⟩

/-- Helper: in a connected simple graph on `Fin 4`, two vertices of degree `1` cannot be
adjacent (otherwise they would form an isolated 2-vertex component). -/
private theorem not_adj_of_degree_one_fin4 {G : SimpleGraph (Fin 4)} [DecidableRel G.Adj]
    (hG : G.Connected) {u v : Fin 4} (hu : G.degree u = 1) (hv : G.degree v = 1) :
    ¬ G.Adj u v := by
  intro huv
  have hNu : G.neighborFinset u = {v} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨(G.mem_neighborFinset u v).mpr huv, fun x hx ↦ ?_⟩
    have hcard : (G.neighborFinset u).card = 1 := by
      rwa [SimpleGraph.card_neighborFinset_eq_degree]
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard
    have hvy : v = y := Finset.mem_singleton.mp (hy ▸ (G.mem_neighborFinset u v).mpr huv)
    have hxy : x = y := Finset.mem_singleton.mp (hy ▸ hx)
    exact hxy.trans hvy.symm
  have hNv : G.neighborFinset v = {u} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨(G.mem_neighborFinset v u).mpr huv.symm, fun x hx ↦ ?_⟩
    have hcard : (G.neighborFinset v).card = 1 := by
      rwa [SimpleGraph.card_neighborFinset_eq_degree]
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard
    have huy : u = y := Finset.mem_singleton.mp (hy ▸ (G.mem_neighborFinset v u).mpr huv.symm)
    have hxy : x = y := Finset.mem_singleton.mp (hy ▸ hx)
    exact hxy.trans huy.symm
  have hclosed : ∀ {a b : Fin 4}, G.Walk a b → (a = u ∨ a = v) → (b = u ∨ b = v) := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons x y z hxy _ ih =>
      intro hx
      apply ih
      rcases hx with hxu | hxv
      · rw [hxu] at hxy
        have hy : y ∈ G.neighborFinset u := (G.mem_neighborFinset u y).mpr hxy
        rw [hNu, Finset.mem_singleton] at hy
        exact Or.inr hy
      · rw [hxv] at hxy
        have hy : y ∈ G.neighborFinset v := (G.mem_neighborFinset v y).mpr hxy
        rw [hNv, Finset.mem_singleton] at hy
        exact Or.inl hy
  have hex : ∃ w : Fin 4, w ≠ u ∧ w ≠ v := by
    fin_cases u <;> fin_cases v <;> decide
  obtain ⟨w, hwu, hwv⟩ := hex
  obtain ⟨p⟩ := hG u w
  rcases hclosed p (Or.inl rfl) with rfl | rfl
  · exact hwu rfl
  · exact hwv rfl

/-- Helper: in any simple graph on `Fin 4`, `G.degree u = 3` iff `u` is adjacent to every other
vertex. -/
private theorem degree_eq_three_iff_fin4 {G : SimpleGraph (Fin 4)} [DecidableRel G.Adj]
    (u : Fin 4) : G.degree u = 3 ↔ ∀ v : Fin 4, v ≠ u → G.Adj u v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := fun x hx ↦
    Finset.mem_erase.mpr ⟨((G.mem_neighborFinset u x).mp hx).ne', Finset.mem_univ x⟩
  have hcard : (Finset.univ.erase u : Finset (Fin 4)).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
  constructor
  · intro h v hv
    have heq : G.neighborFinset u = Finset.univ.erase u :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hmem : v ∈ G.neighborFinset u := by
      rw [heq]
      exact Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩
    exact (G.mem_neighborFinset u v).mp hmem
  · intro h
    have heq : G.neighborFinset u = Finset.univ.erase u := by
      ext x
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun hx ↦ hx.ne', fun hx ↦ h x hx⟩
    rw [heq, hcard]

/-- Helper: if two simple graphs on `Fin 4` have equal degrees and share a vertex `u` of degree
`3`, then they are equal (the induced 3-vertex graphs on `Fin 4 \ {u}` have identical degrees). -/
private theorem eq_of_degree_eq_and_exists_deg3_fin4 {G H : SimpleGraph (Fin 4)}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hdeg : ∀ x : Fin 4, G.degree x = H.degree x) (u : Fin 4) (hu : G.degree u = 3) :
    G = H := by
  have huG : ∀ v : Fin 4, v ≠ u → G.Adj u v := (degree_eq_three_iff_fin4 u).mp hu
  have huH : ∀ v : Fin 4, v ≠ u → H.Adj u v := (degree_eq_three_iff_fin4 u).mp (hdeg u ▸ hu)
  have hsum : ∀ (K : SimpleGraph (Fin 4)) [DecidableRel K.Adj] (a b c : Fin 4),
      a ≠ u → b ≠ u → c ≠ u → a ≠ b → a ≠ c → b ≠ c → K.Adj u a →
      K.degree a = 1 + (if K.Adj a b then 1 else 0) + (if K.Adj a c then 1 else 0) := by
    intro K _ a b c hau hbu hcu hab hac hbc hua
    have huniv : ({u, a, b, c} : Finset (Fin 4)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem (by simp [hau.symm, hbu.symm, hcu.symm]),
        Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_pair hbc, Fintype.card_fin]
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hK : K.neighborFinset a = Finset.univ.filter (fun w ↦ K.Adj a w) := by
      ext w; simp [SimpleGraph.mem_neighborFinset]
    rw [hK, ← huniv]
    have hau' : K.Adj a u := hua.symm
    have hnot1 : u ∉ ({b, c} : Finset (Fin 4)) := by simp [hbu.symm, hcu.symm]
    have hnot2 : u ≠ b := hbu.symm
    have hnot3 : u ≠ c := hcu.symm
    simp only [Finset.filter_insert, Finset.filter_singleton, K.loopless.irrefl, hau',
      ↓reduceIte]
    split_ifs <;> simp [hnot1, hnot2, hnot3, hbc]
  have hpair : ∀ a b c : Fin 4,
      a ≠ u → b ≠ u → c ≠ u → a ≠ b → a ≠ c → b ≠ c → (G.Adj a b ↔ H.Adj a b) := by
    intro a b c hau hbu hcu hab hac hbc
    have hGa := hsum G a b c hau hbu hcu hab hac hbc (huG a hau)
    have hGb := hsum G b a c hbu hau hcu hab.symm hbc hac (huG b hbu)
    have hGc := hsum G c a b hcu hau hbu hac.symm hbc.symm hab (huG c hcu)
    have hHa := hsum H a b c hau hbu hcu hab hac hbc (huH a hau)
    have hHb := hsum H b a c hbu hau hcu hab.symm hbc hac (huH b hbu)
    have hHc := hsum H c a b hcu hau hbu hac.symm hbc.symm hab (huH c hcu)
    have da := hdeg a
    have db := hdeg b
    have dc := hdeg c
    simp only [G.adj_comm b a] at hGb
    simp only [G.adj_comm c a, G.adj_comm c b] at hGc
    simp only [H.adj_comm b a] at hHb
    simp only [H.adj_comm c a, H.adj_comm c b] at hHc
    have hite : (if G.Adj a b then (1 : ℕ) else 0) = if H.Adj a b then 1 else 0 := by omega
    by_cases hg : G.Adj a b <;> by_cases hh : H.Adj a b <;> simp_all
  ext x y
  by_cases hxy : x = y
  · subst hxy
    exact ⟨fun h ↦ absurd h (G.loopless.irrefl x), fun h ↦ absurd h (H.loopless.irrefl x)⟩
  · by_cases hxu : x = u
    · subst hxu
      exact ⟨fun _ ↦ huH y (Ne.symm hxy), fun _ ↦ huG y (Ne.symm hxy)⟩
    · by_cases hyu : y = u
      · subst hyu
        exact ⟨fun _ ↦ (huH x hxu).symm, fun _ ↦ (huG x hxu).symm⟩
      · have hpos : 0 < (((Finset.univ : Finset (Fin 4)).erase u).erase x |>.erase y).card := by
          rw [Finset.card_erase_of_mem
              (Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_erase.mpr ⟨hyu, Finset.mem_univ y⟩⟩),
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxu, Finset.mem_univ x⟩),
            Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
          decide
        obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
        rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hz
        exact hpair x y z hxu hyu hz.2.2.1 hxy hz.2.1.symm hz.1.symm

/-- Helper: in a 2-regular simple graph on `Fin 4` (which is `C₄`), two distinct vertices are
adjacent iff they do not have `2` common neighbors. -/
private theorem adj_iff_cn_ne_two_of_two_regular_fin4 {G : SimpleGraph (Fin 4)}
    [DecidableRel G.Adj] (hreg : ∀ x : Fin 4, G.degree x = 2) {u v : Fin 4} (huv : u ≠ v) :
    G.Adj u v ↔ commonNeighborsMatrix G u v ≠ 2 := by
  rw [commonNeighborsMatrix_apply]
  constructor
  · intro hadj hcard
    have hsub : G.neighborFinset u ∩ G.neighborFinset v ⊆ (G.neighborFinset v).erase u := by
      intro w hw
      rw [Finset.mem_inter] at hw
      refine Finset.mem_erase.mpr ⟨?_, hw.2⟩
      intro hwu
      subst hwu
      exact G.loopless.irrefl w ((G.mem_neighborFinset w w).mp hw.1)
    have hle := Finset.card_le_card hsub
    have hu_mem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hadj.symm
    rw [Finset.card_erase_of_mem hu_mem, SimpleGraph.card_neighborFinset_eq_degree, hreg v] at hle
    omega
  · intro hne
    by_contra hnot
    have hNu : G.neighborFinset u = (Finset.univ.erase u).erase v := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        have hwu : w ≠ u := ((G.mem_neighborFinset u w).mp hw).ne'
        have hwv : w ≠ v := fun h ↦ hnot (h ▸ (G.mem_neighborFinset u w).mp hw)
        exact Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩⟩
      · rw [SimpleGraph.card_neighborFinset_eq_degree, hreg u,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
    have hNv : G.neighborFinset v = (Finset.univ.erase u).erase v := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        have hwv : w ≠ v := ((G.mem_neighborFinset v w).mp hw).ne'
        have hwu : w ≠ u := fun h ↦ hnot ((h ▸ (G.mem_neighborFinset v w).mp hw).symm)
        exact Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩⟩
      · rw [SimpleGraph.card_neighborFinset_eq_degree, hreg v,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
    have hcard : (G.neighborFinset u ∩ G.neighborFinset v).card = 2 := by
      rw [hNu, hNv, Finset.inter_self,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
    exact hne hcard

/-- Helper: in a connected simple graph on `Fin 4` with degrees `{2, 2, 1, 1}` (a `P₄`),
adjacency between any two vertices is uniquely determined by vertex degrees and `G²`. -/
private theorem adj_iff_of_path4_deg_fin4 {G : SimpleGraph (Fin 4)} [DecidableRel G.Adj]
    (hG : G.Connected) (hle : ∀ x : Fin 4, G.degree x ≤ 2)
    (hnot2 : ¬ ∀ x : Fin 4, G.degree x = 2) {u v : Fin 4} (huv : u ≠ v) :
    G.Adj u v ↔
      (G.degree u = 2 ∧ G.degree v = 2) ∨
      (G.degree u = 1 ∧ G.degree v = 2 ∧
        ∃ b : Fin 4, b ≠ v ∧ G.degree b = 2 ∧ 0 < commonNeighborsMatrix G u b) ∨
      (G.degree u = 2 ∧ G.degree v = 1 ∧
        ∃ b : Fin 4, b ≠ u ∧ G.degree b = 2 ∧ 0 < commonNeighborsMatrix G v b) := by
  have hge : ∀ x : Fin 4, 1 ≤ G.degree x := one_le_degree_of_connected_fin4 hG
  have hsum_even : Even (∑ x : Fin 4, G.degree x) := by
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
    exact even_two_mul _
  have hnotall1 : ¬ ∀ x : Fin 4, G.degree x = 1 := by
    intro hall1
    obtain ⟨w, hw⟩ : ∃ w : Fin 4, G.Adj 0 w := by
      have hpos : 0 < (G.neighborFinset 0).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hall1 0]; decide
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      exact ⟨w, (G.mem_neighborFinset 0 w).mp hw⟩
    exact not_adj_of_degree_one_fin4 hG (hall1 0) (hall1 w) hw
  have hcard2 : (Finset.univ.filter fun x : Fin 4 ↦ G.degree x = 2).card = 2 := by
    have hpart : ∑ x : Fin 4, G.degree x =
        4 + (Finset.univ.filter fun x : Fin 4 ↦ G.degree x = 2).card := by
      have hterm : ∀ x : Fin 4, G.degree x = 1 + if G.degree x = 2 then 1 else 0 := by
        intro x; have := hge x; have := hle x; split_ifs <;> omega
      calc ∑ x : Fin 4, G.degree x
          = ∑ x : Fin 4, (1 + if G.degree x = 2 then 1 else 0) :=
            Finset.sum_congr rfl fun x _ ↦ hterm x
        _ = (∑ _x : Fin 4, 1) + ∑ x : Fin 4, (if G.degree x = 2 then 1 else 0) :=
            Finset.sum_add_distrib
        _ = 4 + (Finset.univ.filter fun x : Fin 4 ↦ G.degree x = 2).card := by
            simp [Finset.sum_boole]
    have hlt4 : (Finset.univ.filter fun x : Fin 4 ↦ G.degree x = 2).card < 4 := by
      by_contra hge4
      have heq : Finset.univ.filter (fun x : Fin 4 ↦ G.degree x = 2) = Finset.univ :=
        Finset.eq_univ_of_card _ (by
          have hle4 : (Finset.univ.filter fun x : Fin 4 ↦ G.degree x = 2).card ≤ 4 := by
            simpa using Finset.card_filter_le (Finset.univ : Finset (Fin 4))
              (fun x ↦ G.degree x = 2)
          rw [Fintype.card_fin]; omega)
      apply hnot2
      intro x
      have hx : x ∈ Finset.univ.filter fun y : Fin 4 ↦ G.degree y = 2 := by
        rw [heq]; exact Finset.mem_univ x
      exact (Finset.mem_filter.mp hx).2
    have hpos : 0 < (Finset.univ.filter fun x : Fin 4 ↦ G.degree x = 2).card := by
      rw [Finset.card_pos]
      by_contra hnone
      rw [Finset.not_nonempty_iff_eq_empty] at hnone
      apply hnotall1
      intro x
      have := hge x; have := hle x
      have hx2 : G.degree x ≠ 2 := fun h ↦ by
        have hmem : x ∈ (∅ : Finset (Fin 4)) :=
          hnone ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩
        simp at hmem
      omega
    rcases hsum_even with ⟨k, hk⟩
    omega
  have hdeg2_adj : ∀ a b : Fin 4, a ≠ b → G.degree a = 2 → G.degree b = 2 → G.Adj a b := by
    intro a b hab ha hb
    by_contra hnot
    have hNa : G.neighborFinset a = (Finset.univ.erase a).erase b := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        have hwa : w ≠ a := ((G.mem_neighborFinset a w).mp hw).ne'
        have hwb : w ≠ b := fun h ↦ hnot (h ▸ (G.mem_neighborFinset a w).mp hw)
        exact Finset.mem_erase.mpr ⟨hwb, Finset.mem_erase.mpr ⟨hwa, Finset.mem_univ w⟩⟩
      · rw [SimpleGraph.card_neighborFinset_eq_degree, ha,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
          Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    have hNb : G.neighborFinset b = (Finset.univ.erase a).erase b := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        have hwb : w ≠ b := ((G.mem_neighborFinset b w).mp hw).ne'
        have hwa : w ≠ a := fun h ↦ hnot ((h ▸ (G.mem_neighborFinset b w).mp hw).symm)
        exact Finset.mem_erase.mpr ⟨hwb, Finset.mem_erase.mpr ⟨hwa, Finset.mem_univ w⟩⟩
      · rw [SimpleGraph.card_neighborFinset_eq_degree, hb,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
          Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    have hex : ∃ c : Fin 4, c ≠ a ∧ c ≠ b := by
      fin_cases a <;> fin_cases b <;> decide
    obtain ⟨c, hca, hcb⟩ := hex
    have hca_adj : G.Adj a c := (G.mem_neighborFinset a c).mp (by
      rw [hNa]; exact Finset.mem_erase.mpr ⟨hcb, Finset.mem_erase.mpr ⟨hca, Finset.mem_univ c⟩⟩)
    have hcb_adj : G.Adj b c := (G.mem_neighborFinset b c).mp (by
      rw [hNb]; exact Finset.mem_erase.mpr ⟨hcb, Finset.mem_erase.mpr ⟨hca, Finset.mem_univ c⟩⟩)
    have hc_ge2 : 2 ≤ G.degree c := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : ({a, b} : Finset (Fin 4)) ⊆ G.neighborFinset c := by
        intro w hw
        rcases Finset.mem_insert.mp hw with hwa | hw
        · rw [hwa]; exact (G.mem_neighborFinset c a).mpr hca_adj.symm
        · rw [Finset.mem_singleton.mp hw]
          exact (G.mem_neighborFinset c b).mpr hcb_adj.symm
      have hcard_ab : ({a, b} : Finset (Fin 4)).card = 2 := Finset.card_pair hab
      exact hcard_ab ▸ Finset.card_le_card hsub
    have hc2 : G.degree c = 2 := by have := hle c; omega
    have hsub3 : ({a, b, c} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun x ↦ G.degree x = 2) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [Finset.mem_filter]
      rcases hw with rfl | rfl | rfl <;> exact ⟨Finset.mem_univ _, by assumption⟩
    have hcard_abc : ({a, b, c} : Finset (Fin 4)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hca.symm]),
        Finset.card_pair hcb.symm]
    have := Finset.card_le_card hsub3
    omega
  have hdeg1_deg2_iff : ∀ c a : Fin 4, G.degree c = 1 → G.degree a = 2 →
      (G.Adj c a ↔ ∃ b : Fin 4, b ≠ a ∧ G.degree b = 2 ∧ 0 < commonNeighborsMatrix G c b) := by
    intro c a hc ha
    have hex_b : ∃ b : Fin 4, b ≠ a ∧ G.degree b = 2 := by
      have ha_mem : a ∈ Finset.univ.filter fun x : Fin 4 ↦ G.degree x = 2 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
      have hpos : 0 < ((Finset.univ.filter fun x : Fin 4 ↦ G.degree x = 2).erase a).card := by
        rw [Finset.card_erase_of_mem ha_mem, hcard2]; decide
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_erase, Finset.mem_filter] at hb
      exact ⟨b, hb.1, hb.2.2⟩
    constructor
    · intro hca
      obtain ⟨b, hba, hb⟩ := hex_b
      refine ⟨b, hba, hb, ?_⟩
      rw [commonNeighborsMatrix_apply, Finset.card_pos]
      exact ⟨a, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset c a).mpr hca,
        (G.mem_neighborFinset b a).mpr (hdeg2_adj b a hba hb ha)⟩⟩
    · rintro ⟨b, hba, hb, hpos⟩
      rw [commonNeighborsMatrix_apply, Finset.card_pos] at hpos
      obtain ⟨w, hw⟩ := hpos
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hw
      have hwb : w ≠ b := hw.2.ne'
      have hwd : G.degree w ≠ 1 := fun hw1 ↦ not_adj_of_degree_one_fin4 hG hc hw1 hw.1
      have hw2 : G.degree w = 2 := by have := hge w; have := hle w; omega
      have hwa : w = a := by
        by_contra hne
        have hsub3 : ({a, b, w} : Finset (Fin 4)) ⊆
            Finset.univ.filter (fun x ↦ G.degree x = 2) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Finset.mem_filter]
          rcases hx with rfl | rfl | rfl <;> exact ⟨Finset.mem_univ _, by assumption⟩
        have hcard3 : ({a, b, w} : Finset (Fin 4)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hba.symm, Ne.symm hne]),
            Finset.card_pair hwb.symm]
        have := Finset.card_le_card hsub3
        omega
      exact hwa ▸ hw.1
  have hu_cases : G.degree u = 1 ∨ G.degree u = 2 := by have := hge u; have := hle u; omega
  have hv_cases : G.degree v = 1 ∨ G.degree v = 2 := by have := hge v; have := hle v; omega
  rcases hu_cases with hu1 | hu2 <;> rcases hv_cases with hv1 | hv2
  · simp [hu1, hv1, not_adj_of_degree_one_fin4 hG hu1 hv1]
  · simp only [hu1, hv2, true_and, and_true, OfNat.one_ne_ofNat, OfNat.ofNat_ne_one,
      false_and, false_or, or_false]
    exact hdeg1_deg2_iff u v hu1 hv2
  · simp only [hu2, hv1, true_and, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat,
      false_and, false_or]
    rw [SimpleGraph.adj_comm]
    exact hdeg1_deg2_iff v u hv1 hu2
  · simp [hu2, hv2, hdeg2_adj u v huv hu2 hv2]

/-- On 4 vertices, no two distinct **connected** simple graphs are co-square, validating that the
5-vertex bowtie family (`bowtieGraph₁`, `bowtieGraph₂`, `bowtieGraph₃`) achieves the minimum
order among connected co-square graphs (Section 4.4, line 850). -/
theorem eq_of_areCoSquare_connected_fin4 (G H : SimpleGraph (Fin 4))
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.Connected) (hH : H.Connected) (h : AreCoSquare G H) : G = H := by
  have hdeg : ∀ x : Fin 4, G.degree x = H.degree x := h.degree_eq
  by_cases h3 : ∃ u : Fin 4, G.degree u = 3
  · obtain ⟨u, hu⟩ := h3
    exact eq_of_degree_eq_and_exists_deg3_fin4 hdeg u hu
  · push Not at h3
    have hleG : ∀ x : Fin 4, G.degree x ≤ 2 := fun x ↦ by
      have hlt : G.degree x < 4 := by
        simpa [Fintype.card_fin] using G.degree_lt_card_verts x
      have hne3 := h3 x
      omega
    have hleH : ∀ x : Fin 4, H.degree x ≤ 2 := fun x ↦ hdeg x ▸ hleG x
    by_cases hreg : ∀ x : Fin 4, G.degree x = 2
    · have hregH : ∀ x : Fin 4, H.degree x = 2 := fun x ↦ hdeg x ▸ hreg x
      ext u v
      by_cases huv : u = v
      · subst huv
        exact ⟨fun hc ↦ absurd hc (G.loopless.irrefl u), fun hc ↦ absurd hc (H.loopless.irrefl u)⟩
      · rw [adj_iff_cn_ne_two_of_two_regular_fin4 hreg huv,
          adj_iff_cn_ne_two_of_two_regular_fin4 hregH huv,
          (areCoSquare_iff G H).mp h]
    · have hnot2H : ¬ ∀ x : Fin 4, H.degree x = 2 := fun h2 ↦ hreg fun x ↦ (hdeg x).trans (h2 x)
      ext u v
      by_cases huv : u = v
      · subst huv
        exact ⟨fun hc ↦ absurd hc (G.loopless.irrefl u), fun hc ↦ absurd hc (H.loopless.irrefl u)⟩
      · rw [adj_iff_of_path4_deg_fin4 hG hleG hreg huv,
          adj_iff_of_path4_deg_fin4 hH hleH hnot2H huv]
        simp only [hdeg, (areCoSquare_iff G H).mp h]

end SmallestCoSquareAndBowtie

end Papers.arxiv_2412_02329
