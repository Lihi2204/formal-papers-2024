module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bilal Ahmad Rather,
"A note on the eigenvalues of zero divisor graphs associated with commutative rings",
arXiv:2401.02554 (v1), https://arxiv.org/abs/2401.02554.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2401_02554/README.md. -/

public import PaperLib.Analysis.Convex.Maclaurin
public import PaperLib.Combinatorics.SimpleGraph.Energetic
public import Papers.arxiv_2401_02554.RingStructure

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Adjacency Spectrum, Energy Bounds, and Energetic Classification of `Γ((ℤ/pℤ)[X]/⟨X⁴⟩)`

This module formalizes under standard Lean axioms Section 2 of Bilal Ahmad Rather, *"A note on
the eigenvalues of zero divisor graphs associated with commutative rings"*, arXiv:2401.02554v1, for
`SimpleGraph.zeroDivisorGraph (ModXPowFour p)`:

1. **Twin multiplicity lemmas**: Lemma 2.3, a connected `P₃` counterexample to the literal
   `\setminus` wording of Lemma 2.4, and its sharp closed-neighborhood repair.
2. **Quotient matrix `Q` and cubic factor**: `quotientMatrixModXPowFour`, quotient identification,
   `cubicPolyModXPowFour`, moments, symmetrization, and root separation.
3. **Adjacency spectrum, singularity, and non-simplicity (Theorem 2.5 & Corollary 2.7)**:
   explicit zero-sum eigenvectors on `A`, `B`, `C`, block-constant eigenvector lift from `Q`,
   full characteristic polynomial, root multiset, multiplicities of `-1` and `0`, and Corollary 2.7.
4. **Energy equation, Maclaurin bounds, and equality rigidity (Theorem 2.8)**: energy formula,
   spectral-radius bounds, 3-variable Maclaurin symmetric means, and Theorem 2.8.
5. **Johnson–Sankar `p = 3` refutation, Remark 2.9, and Proposition 2.10**: `p = 3` refutation of
   Johnson–Sankar Theorem 3.2, `24.0868 < E < 24.0870` (`23.6997 ≤ E ≤ 25.1311`), and energetic
   classifications (non-hyperenergetic for all primes `p`, hypoenergetic for `p ≥ 3` and all `p`).

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2401_02554`:

* **Twin lemmas**: `indepSet_common_neighborSet_le_rootMultiplicity_zero`,
  `counterexample_openNeighbor_sdiff_self_neg_one`,
  `closedNeighbor_eq_le_rootMultiplicity_neg_one`.
* **Maclaurin means**: `maclaurin_fin_three_rpow_one_half_le_avg`,
  `maclaurin_fin_three_rpow_one_half_eq_avg_iff`,
  `maclaurin_fin_three_rpow_one_third_le_rpow_one_half`,
  `maclaurin_fin_three_rpow_one_third_eq_rpow_one_half_iff`.
* **Spectrum, energy, and energetic classes**:
  `adjMatrix_mulVec_eq_neg_of_mem_zeroSumSubspace_partA`,
  `adjMatrix_mulVec_eq_neg_of_mem_zeroSumSubspace_partB`,
  `adjMatrix_mulVec_eq_zero_of_mem_zeroSumSubspace_partC`,
  `adjMatrix_mulVec_blockConst_eq_smul_iff`,
  `quotientMatrixModXPowFour`, `blockEquitableQuotient_modXPowFour`, `cubicPolyModXPowFour`,
  `charpoly_quotientMatrixModXPowFour`, `splits_cubicPolyModXPowFour`,
  `charpoly_adjMatrix_zeroDivisorGraph_modXPowFour`,
  `roots_charpoly_adjMatrix_zeroDivisorGraph_modXPowFour`,
  `rootMultiplicity_neg_one_zeroDivisorGraph_modXPowFour`,
  `rootMultiplicity_zero_zeroDivisorGraph_modXPowFour`, `isSingular_zeroDivisorGraph_modXPowFour`,
  `not_hasSimpleSpectrum_zeroDivisorGraph_modXPowFour`, `energy_zeroDivisorGraph_modXPowFour_eq`,
  `energy_zeroDivisorGraph_modXPowFour_lower_bound`,
  `energy_zeroDivisorGraph_modXPowFour_upper_bound`,
  `energy_zeroDivisorGraph_modXPowFour_eq_lower_bound_iff`,
  `energy_zeroDivisorGraph_modXPowFour_eq_upper_bound_iff`,
  `charpoly_adjMatrix_zeroDivisorGraph_modXPowFour_three_ne_johnson`,
  `energy_zeroDivisorGraph_modXPowFour_three_lt_johnson_bound`,
  `energy_zeroDivisorGraph_modXPowFour_three_bounds`,
  `isNonHyperenergetic_zeroDivisorGraph_modXPowFour`,
  `isHypoenergetic_zeroDivisorGraph_modXPowFour_of_three_le`,
  `isHypoenergetic_zeroDivisorGraph_modXPowFour`.

## Source correspondence

`Note_on_Adjacency_spectra_of_zero_divisor_graphs_April_2023.tex`
(arXiv:2401.02554v1):
* `\label{jhonson energy correction}` & `p = 3` refutation (lines 125–230):
  `charpoly_adjMatrix_zeroDivisorGraph_modXPowFour_three`,
  `charpoly_adjMatrix_zeroDivisorGraph_modXPowFour_three_ne_johnson`,
  `energy_zeroDivisorGraph_modXPowFour_three_lt_johnson_bound`,
  `not_forall_prime_johnson_energy_bound`.
* Lemmas 2.3–2.4 (`\label{independence eigenvalue}`, lines
  236–244): `indepSet_common_neighborSet_le_rootMultiplicity_zero`,
  `indepSet_common_neighborSet_le_count_zero_roots`,
  `counterexample_openNeighbor_sdiff_self_neg_one`,
  `closedNeighbor_eq_le_rootMultiplicity_neg_one`, `closedNeighbor_eq_le_count_neg_one_roots`.
* Theorem 2.5, Remark 2.6 (lines 319–321, prose), & Corollary 2.7
  (lines 258–332):
  `adjMatrix_mulVec_eq_neg_of_mem_zeroSumSubspace_partA`,
  `adjMatrix_mulVec_eq_neg_of_mem_zeroSumSubspace_partB`,
  `adjMatrix_mulVec_eq_zero_of_mem_zeroSumSubspace_partC`,
  `adjMatrix_mulVec_blockConst_eq_smul_iff`,
  `quotientMatrixModXPowFour`, `blockEquitableQuotient_modXPowFour`, `cubicPolyModXPowFour`,
  `charpoly_quotientMatrixModXPowFour`, `monic_cubicPolyModXPowFour`, `degree_cubicPolyModXPowFour`,
  `natDegree_cubicPolyModXPowFour`, `splits_cubicPolyModXPowFour`,
  `card_roots_cubicPolyModXPowFour`, `eval_zero_cubicPolyModXPowFour_pos`,
  `eval_neg_one_cubicPolyModXPowFour_pos`, `zero_notMem_roots_cubicPolyModXPowFour`,
  `neg_one_notMem_roots_cubicPolyModXPowFour`, `charpoly_adjMatrix_zeroDivisorGraph_modXPowFour`,
  `roots_charpoly_adjMatrix_zeroDivisorGraph_modXPowFour`,
  `count_neg_one_roots_zeroDivisorGraph_modXPowFour`,
  `rootMultiplicity_neg_one_zeroDivisorGraph_modXPowFour`,
  `count_zero_roots_zeroDivisorGraph_modXPowFour`,
  `rootMultiplicity_zero_zeroDivisorGraph_modXPowFour`, `isSingular_zeroDivisorGraph_modXPowFour`,
  `not_hasSimpleSpectrum_zeroDivisorGraph_modXPowFour_of_three_le`,
  `not_hasSimpleSpectrum_zeroDivisorGraph_modXPowFour`.
* `\label{energy equation}`, & Theorem 2.8 (`\label{energy theorem}`,
  lines 336–420): `maclaurin_fin_three_rpow_one_half_le_avg`,
  `maclaurin_fin_three_rpow_one_half_eq_avg_iff`,
  `maclaurin_fin_three_rpow_one_third_le_rpow_one_half`,
  `maclaurin_fin_three_rpow_one_third_eq_rpow_one_half_iff`, `trace_quotientMatrixModXPowFour`,
  `det_quotientMatrixModXPowFour`, `det_quotientMatrixModXPowFour_neg`,
  `trace_sq_quotientMatrixModXPowFour`, `energy_zeroDivisorGraph_modXPowFour_eq`,
  `sq_sub_three_le_energy_zeroDivisorGraph_modXPowFour`,
  `spectralRadius_mem_roots_cubicPolyModXPowFour`,
  `sq_sub_three_add_spectralRadius_le_energy_zeroDivisorGraph_modXPowFour`,
  `spectralRadius_lt_maxDegree_zeroDivisorGraph_modXPowFour`,
  `energy_zeroDivisorGraph_modXPowFour_lower_bound`,
  `energy_zeroDivisorGraph_modXPowFour_upper_bound`,
  `energy_zeroDivisorGraph_modXPowFour_eq_lower_bound_iff`,
  `energy_zeroDivisorGraph_modXPowFour_eq_upper_bound_iff`.
* Remark 2.9 & Proposition 2.10 (lines 421–469): `energy_zeroDivisorGraph_modXPowFour_three_approx`,
  `energy_zeroDivisorGraph_modXPowFour_three_bounds`,
  `energy_zeroDivisorGraph_modXPowFour_lt_two_mul_card_sub_one`,
  `isNonHyperenergetic_zeroDivisorGraph_modXPowFour`,
  `energy_zeroDivisorGraph_modXPowFour_lt_card_of_three_le`,
  `isHypoenergetic_zeroDivisorGraph_modXPowFour_of_three_le`,
  `isHypoenergetic_zeroDivisorGraph_modXPowFour`.

## Formalization Notes

* Lemma 2.4 (`\label{eigenvalue of clique number}`, arXiv:2401.02554v1, line 243): the displayed
  condition writes `N(v_i) \setminus \{v_i\} = N(v_j) \setminus \{v_j\}` instead of closed
  neighborhoods `N(v_i) \cup \{v_i\} = N(v_j) \cup \{v_j\}` (false twins vs true twins). On the
  connected graph `pathGraph 3` (`K_{1, 2}`, `n = 3`) with `S = {0, 2}` (`k = 2 < 3`),
  `N(0) \ {0} = {1} = N(2) \ {2}`, while `charpoly A(P₃) = X³ - 2X` has multiplicity `0` at `-1`
  (`counterexample_openNeighbor_sdiff_self_neg_one`). Closed neighborhoods
  `insert v (G.neighborSet v)` (satisfied on `A` and `B` in Theorem 2.5) restore the sharp bound
  `k - 1 ≤ rootMultiplicity (-1)` (`closedNeighbor_eq_le_rootMultiplicity_neg_one`). -/

@[expose] public section
open scoped Finset Matrix Polynomial

namespace Papers.arxiv_2401_02554

/-! ### 1. General Twin Eigenvalue Multiplicity Lemmas (False Twins and True Twins) -/
section TwinLemmas
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An independent set `S : Finset V` sharing a common open neighborhood satisfies
`S.card - 1 ≤ (G.adjMatrix ℝ).charpoly.rootMultiplicity 0`. -/
theorem indepSet_common_neighborSet_le_rootMultiplicity_zero (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} (hindep : G.IsIndepSet (S : Set V))
    (hneigh : ∀ u ∈ S, ∀ v ∈ S, G.neighborSet u = G.neighborSet v) :
    S.card - 1 ≤ (G.adjMatrix ℝ).charpoly.rootMultiplicity 0 := by
  refine G.le_rootMultiplicity_zero_charpoly_adjMatrix_of_falseTwins fun u hu v hv ↦ ?_
  ext w; simp only [SimpleGraph.mem_neighborFinset]; by_cases hw : w ∈ S
  · have hnu : ¬ G.Adj u w := fun hadj ↦ hindep hu hw hadj.ne hadj
    have hnv : ¬ G.Adj v w := fun hadj ↦ hindep hv hw hadj.ne hadj; simp [hnu, hnv]
  · simp only [← SimpleGraph.mem_neighborSet, hneigh u hu v hv]
/-- Root-count form of `indepSet_common_neighborSet_le_rootMultiplicity_zero`. -/
theorem indepSet_common_neighborSet_le_count_zero_roots (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (hindep : G.IsIndepSet (S : Set V))
    (hneigh : ∀ u ∈ S, ∀ v ∈ S, G.neighborSet u = G.neighborSet v) :
    S.card - 1 ≤ Multiset.count (0 : ℝ) (G.adjMatrix ℝ).charpoly.roots := by
  rw [Polynomial.count_roots]
  exact indepSet_common_neighborSet_le_rootMultiplicity_zero G hindep hneigh
/-- Counterexample to the open-neighborhood-difference multiplicity claim at eigenvalue `-1`: on
`G = pathGraph 3` (`K_{1, 2}`, order `3`) with `S = {0, 2}` (`k = 2 < 3`), `G` is connected and
`G.neighborSet u \ {u} = G.neighborSet v \ {v}` on `S`, yet `-1` has multiplicity `0`. -/
theorem counterexample_openNeighbor_sdiff_self_neg_one :
    let G := SimpleGraph.pathGraph 3; let S : Finset (Fin 3) := {0, 2}
    G.Connected ∧ S.card = 2 ∧ S.card < Fintype.card (Fin 3) ∧
      (∀ u ∈ S, ∀ v ∈ S, G.neighborSet u \ {u} = G.neighborSet v \ {v}) ∧
      (G.adjMatrix ℝ).charpoly.rootMultiplicity (-1) = 0 ∧
      ¬ (S.card - 1 ≤ (G.adjMatrix ℝ).charpoly.rootMultiplicity (-1)) := by
  dsimp only; have hconn : (SimpleGraph.pathGraph 3).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]; refine ⟨1, fun v ↦ ?_⟩; fin_cases v
    exacts [(by decide : (SimpleGraph.pathGraph 3).Adj 1 0).reachable, SimpleGraph.Reachable.rfl,
      (by decide : (SimpleGraph.pathGraph 3).Adj 1 2).reachable]
  have hcard : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
  have hsdiff : ∀ w ∈ ({0, 2} : Finset (Fin 3)),
      (SimpleGraph.pathGraph 3).neighborSet w \ {w} = {1} := by
    intro w hw; ext x; simp only [Set.mem_sdiff, SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
    fin_cases w <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    exacts [by fin_cases x <;> decide, absurd hw (by decide), by fin_cases x <;> decide]
  have hcp : ((SimpleGraph.pathGraph 3).adjMatrix ℝ).charpoly =
      Polynomial.X ^ 3 - 2 * Polynomial.X := by
    rw [SimpleGraph.charpoly_adjMatrix_pathGraph_add_two ℝ 1,
      SimpleGraph.charpoly_adjMatrix_pathGraph_add_two ℝ 0,
      SimpleGraph.charpoly_adjMatrix_pathGraph_one,
      SimpleGraph.charpoly_adjMatrix_pathGraph_zero]; ring
  have hmult : ((SimpleGraph.pathGraph 3).adjMatrix ℝ).charpoly.rootMultiplicity (-1) = 0 := by
    apply Polynomial.rootMultiplicity_eq_zero; rw [Polynomial.IsRoot, hcp]; norm_num
  refine ⟨hconn, hcard, by decide, fun u hu v hv ↦ (hsdiff u hu).trans (hsdiff v hv).symm, hmult,
    by rw [hcard, hmult]; omega⟩
/-- Vertices `S : Finset V` sharing a common closed neighborhood `insert u (G.neighborSet u)`
satisfy `S.card - 1 ≤ (G.adjMatrix ℝ).charpoly.rootMultiplicity (-1)`. -/
theorem closedNeighbor_eq_le_rootMultiplicity_neg_one (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V}
    (hS : ∀ u ∈ S, ∀ v ∈ S, insert u (G.neighborSet u) = insert v (G.neighborSet v)) :
    S.card - 1 ≤ (G.adjMatrix ℝ).charpoly.rootMultiplicity (-1) :=
  G.le_rootMultiplicity_neg_one_charpoly_adjMatrix_of_closedNeighbor_eq hS
/-- Root-count form of `closedNeighbor_eq_le_rootMultiplicity_neg_one`. -/
theorem closedNeighbor_eq_le_count_neg_one_roots (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V}
    (hS : ∀ u ∈ S, ∀ v ∈ S, insert u (G.neighborSet u) = insert v (G.neighborSet v)) :
    S.card - 1 ≤ Multiset.count (-1 : ℝ) (G.adjMatrix ℝ).charpoly.roots :=
  G.le_count_neg_one_roots_charpoly_adjMatrix_of_closedNeighbor_eq hS
end TwinLemmas

/-! ### 2. Three-Variable Maclaurin Symmetric-Mean Inequalities -/
private lemma esymmSum_univ_two_fin_three (x : Fin 3 → ℝ) :
    (Finset.univ : Finset (Fin 3)).esymmSum 2 x = x 0 * x 1 + x 0 * x 2 + x 1 * x 2 := by
  have hdecomp := Finset.esymmSum_pair_decomp (s := (Finset.univ : Finset (Fin 3)))
    (i := (0 : Fin 3)) (j := (1 : Fin 3)) (Finset.mem_univ _) (Finset.mem_univ _)
    (by decide) le_rfl x
  have hrem : ((Finset.univ : Finset (Fin 3)).erase 0).erase 1 = {2} := by decide
  rw [hdecomp, hrem, Finset.esymmSum_of_gt ({2} : Finset (Fin 3)) (by simp) x,
    Finset.esymmSum_one, Finset.esymmSum_zero, Finset.sum_singleton]; ring
private lemma esymmSum_univ_three_fin_three (x : Fin 3 → ℝ) :
    (Finset.univ : Finset (Fin 3)).esymmSum 3 x = x 0 * x 1 * x 2 := by
  simpa only [Finset.card_univ, Fintype.card_fin, Fin.prod_univ_three] using
    Finset.esymmSum_card (Finset.univ : Finset (Fin 3)) x
private lemma fin_three_const_iff {x : Fin 3 → ℝ} :
    (∀ i j : Fin 3, x i = x j) ↔ x 0 = x 1 ∧ x 1 = x 2 :=
  ⟨fun h ↦ ⟨h 0 1, h 1 2⟩, fun ⟨h01, h12⟩ i j ↦ by fin_cases i <;> fin_cases j <;> simp [h01, h12]⟩
/-- **First 3-variable Maclaurin inequality**: for positive `q : Fin 3 → ℝ`, `Π₂^{1/2} ≤ Π₁`. -/
theorem maclaurin_fin_three_rpow_one_half_le_avg {q : Fin 3 → ℝ} (hq : ∀ i, 0 < q i) :
    ((q 0 * q 1 + q 0 * q 2 + q 1 * q 2) / 3) ^ ((1 : ℝ) / 2) ≤ (q 0 + q 1 + q 2) / 3 := by
  simpa only [esymmSum_univ_two_fin_three, Finset.card_univ, Fintype.card_fin,
    show (Nat.choose 3 2 : ℝ) = 3 by norm_num, Fin.sum_univ_three, Nat.cast_ofNat, one_div] using
    Finset.esymmSum_div_choose_rpow_le_avg (Finset.univ : Finset (Fin 3))
      (k := 2) (by omega) (by simp) fun i _ ↦ (hq i).le
/-- For positive `q : Fin 3 → ℝ`, `Π₂^{1/2} = Π₁` if and only if `q 0 = q 1 ∧ q 1 = q 2`. -/
theorem maclaurin_fin_three_rpow_one_half_eq_avg_iff {q : Fin 3 → ℝ} (hq : ∀ i, 0 < q i) :
    ((q 0 * q 1 + q 0 * q 2 + q 1 * q 2) / 3) ^ ((1 : ℝ) / 2) = (q 0 + q 1 + q 2) / 3 ↔
      q 0 = q 1 ∧ q 1 = q 2 := by
  have h0 := hq 0; have h1 := hq 1; have h2 := hq 2
  have hp2_pos : 0 < (q 0 * q 1 + q 0 * q 2 + q 1 * q 2) / 3 := by positivity
  have hp1_pos : 0 < (q 0 + q 1 + q 2) / 3 := by positivity
  have hpow : (((q 0 * q 1 + q 0 * q 2 + q 1 * q 2) / 3) ^ ((1 : ℝ) / 2) =
      (q 0 + q 1 + q 2) / 3) ↔
      q 0 * q 1 + q 0 * q 2 + q 1 * q 2 = 3 * ((q 0 + q 1 + q 2) / 3) ^ 2 := by
    rw [← Real.rpow_left_inj (Real.rpow_nonneg hp2_pos.le _) hp1_pos.le
      (by norm_num : (2 : ℝ) ≠ 0), ← Real.rpow_mul hp2_pos.le,
      show ((1 : ℝ) / 2) * 2 = 1 by norm_num, Real.rpow_one, Real.rpow_two]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hmac := Finset.esymmSum_univ_eq_choose_mul_avg_pow_iff (n := 3) (k := 2) le_rfl (by omega) hq
  simp only [esymmSum_univ_two_fin_three, show (Nat.choose 3 2 : ℝ) = 3 by norm_num,
    Fin.sum_univ_three, Nat.cast_ofNat, fin_three_const_iff] at hmac; exact hpow.trans hmac
private lemma maclaurin_fin_three_prod_sq_le_cube {q : Fin 3 → ℝ} (hq : ∀ i, 0 < q i) :
    (q 0 * q 1 * q 2) ^ 2 ≤ ((q 0 * q 1 + q 0 * q 2 + q 1 * q 2) / 3) ^ 3 := by
  let r : Fin 3 → ℝ := ![q 0 * q 1, q 0 * q 2, q 1 * q 2]
  have hr : ∀ i : Fin 3, 0 ≤ r i := fun i ↦ by fin_cases i <;> exact mul_nonneg (hq _).le (hq _).le
  have hle := Finset.esymmSum_univ_le_choose_mul_avg_pow (n := 3) (k := 3) (by omega) le_rfl hr
  simp only [esymmSum_univ_three_fin_three, Nat.choose_self, Nat.cast_one, one_mul,
    Fin.sum_univ_three, Nat.cast_ofNat, r, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hle
  linarith [show q 0 * q 1 * (q 0 * q 2) * (q 1 * q 2) = (q 0 * q 1 * q 2) ^ 2 by ring]
private lemma maclaurin_fin_three_prod_sq_eq_cube_iff {q : Fin 3 → ℝ} (hq : ∀ i, 0 < q i) :
    (q 0 * q 1 * q 2) ^ 2 = ((q 0 * q 1 + q 0 * q 2 + q 1 * q 2) / 3) ^ 3 ↔
      q 0 = q 1 ∧ q 1 = q 2 := by
  let r : Fin 3 → ℝ := ![q 0 * q 1, q 0 * q 2, q 1 * q 2]
  have hr : ∀ i : Fin 3, 0 < r i := fun i ↦ by fin_cases i <;> exact mul_pos (hq _) (hq _)
  have hmac := Finset.esymmSum_univ_eq_choose_mul_avg_pow_iff (n := 3) (k := 3) (by omega) le_rfl hr
  simp only [esymmSum_univ_three_fin_three, Nat.choose_self, Nat.cast_one, one_mul,
    Fin.sum_univ_three, Nat.cast_ofNat, fin_three_const_iff, r, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at hmac
  rw [show q 0 * q 1 * (q 0 * q 2) * (q 1 * q 2) = (q 0 * q 1 * q 2) ^ 2 by ring] at hmac
  exact hmac.trans ⟨fun ⟨h01, h12⟩ ↦ ⟨mul_right_cancel₀ (hq 2).ne' h12,
    mul_left_cancel₀ (hq 0).ne' h01⟩, fun ⟨h01, h12⟩ ↦ by rw [h01, h12]; exact ⟨rfl, rfl⟩⟩
/-- **Second 3-variable Maclaurin inequality**: `Π₃^{1/3} ≤ Π₂^{1/2}` for positive `q`. -/
theorem maclaurin_fin_three_rpow_one_third_le_rpow_one_half {q : Fin 3 → ℝ} (hq : ∀ i, 0 < q i) :
    (q 0 * q 1 * q 2) ^ ((1 : ℝ) / 3) ≤
      ((q 0 * q 1 + q 0 * q 2 + q 1 * q 2) / 3) ^ ((1 : ℝ) / 2) := by
  have h0 := hq 0; have h1 := hq 1; have h2 := hq 2
  have hp3_nn : 0 ≤ q 0 * q 1 * q 2 := by positivity
  have hp2_nn : 0 ≤ (q 0 * q 1 + q 0 * q 2 + q 1 * q 2) / 3 := by positivity
  have hle := Real.rpow_le_rpow (sq_nonneg _) (maclaurin_fin_three_prod_sq_le_cube hq)
    (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 6)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hp3_nn,
    show (2 : ℕ) * ((1 : ℝ) / 6) = 1 / 3 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul hp2_nn,
    show (3 : ℕ) * ((1 : ℝ) / 6) = 1 / 2 by norm_num] at hle
/-- For positive `q : Fin 3 → ℝ`, `Π₃^{1/3} = Π₂^{1/2}` iff `q 0 = q 1 ∧ q 1 = q 2`. -/
theorem maclaurin_fin_three_rpow_one_third_eq_rpow_one_half_iff {q : Fin 3 → ℝ}
    (hq : ∀ i, 0 < q i) : (q 0 * q 1 * q 2) ^ ((1 : ℝ) / 3) =
      ((q 0 * q 1 + q 0 * q 2 + q 1 * q 2) / 3) ^ ((1 : ℝ) / 2) ↔ q 0 = q 1 ∧ q 1 = q 2 := by
  have h0 := hq 0; have h1 := hq 1; have h2 := hq 2
  have hp3_nn : 0 ≤ q 0 * q 1 * q 2 := by positivity
  have hp2_nn : 0 ≤ (q 0 * q 1 + q 0 * q 2 + q 1 * q 2) / 3 := by positivity
  rw [← Real.rpow_left_inj (Real.rpow_nonneg hp3_nn _) (Real.rpow_nonneg hp2_nn _)
    (by norm_num : (6 : ℝ) ≠ 0), ← Real.rpow_mul hp3_nn, ← Real.rpow_mul hp2_nn,
    show ((1 : ℝ) / 3) * 6 = (2 : ℕ) by norm_num, show ((1 : ℝ) / 2) * 6 = (3 : ℕ) by norm_num,
    Real.rpow_natCast, Real.rpow_natCast]; exact maclaurin_fin_three_prod_sq_eq_cube_iff hq

/-! ### 3. Quotient Matrix `Q`, Cubic Factor, and Real Symmetrization -/
private lemma prime_nat_bounds (p : ℕ) [Fact p.Prime] :
    2 ≤ p ∧ p + 1 ≤ p ^ 2 ∧ p ^ 2 + 4 ≤ p ^ 3 ∧ 8 ≤ p ^ 3 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  exact ⟨hp2, by nlinarith, by nlinarith, Nat.pow_le_pow_left hp2 3⟩
private lemma prime_block_sub_casts (p : ℕ) [Fact p.Prime] :
    ((p - 1 - 1 : ℕ) : ℝ) = (p : ℝ) - 2 ∧ ((p ^ 2 - p - 1 : ℕ) : ℝ) = (p : ℝ) ^ 2 - (p : ℝ) - 1 ∧
      ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 ∧ ((p ^ 2 - p : ℕ) : ℝ) = (p : ℝ) ^ 2 - (p : ℝ) ∧
      ((p ^ 3 - p ^ 2 : ℕ) : ℝ) = (p : ℝ) ^ 3 - (p : ℝ) ^ 2 := by
  obtain ⟨hp2, hp_sq, hp_cube, -⟩ := prime_nat_bounds p
  refine ⟨by rw [show p - 1 - 1 = p - 2 by omega, Nat.cast_sub hp2, Nat.cast_ofNat],
    by rw [Nat.cast_sub (by omega : 1 ≤ p ^ 2 - p), Nat.cast_sub (by omega : p ≤ p ^ 2),
      Nat.cast_pow, Nat.cast_one], by rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one],
    by rw [Nat.cast_sub (by omega : p ≤ p ^ 2), Nat.cast_pow],
    by rw [Nat.cast_sub (by omega : p ^ 2 ≤ p ^ 3), Nat.cast_pow, Nat.cast_pow]⟩
/-- The `3 × 3` equitable quotient matrix of the `(A, B, C)` partition of `Γ(ModXPowFour p)`. -/
def quotientMatrixModXPowFour (p : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (p : ℝ) - 2
    | 0, 1 => (p : ℝ) ^ 2 - (p : ℝ)
    | 0, 2 => (p : ℝ) ^ 3 - (p : ℝ) ^ 2
    | 1, 0 => (p : ℝ) - 1
    | 1, 1 => (p : ℝ) ^ 2 - (p : ℝ) - 1
    | 1, 2 => 0
    | 2, 0 => (p : ℝ) - 1
    | 2, 1 => 0
    | 2, 2 => 0
theorem quotientMatrixModXPowFour_def (p : ℕ) :
    quotientMatrixModXPowFour p = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (p : ℝ) - 2
      | 0, 1 => (p : ℝ) ^ 2 - (p : ℝ)
      | 0, 2 => (p : ℝ) ^ 3 - (p : ℝ) ^ 2
      | 1, 0 => (p : ℝ) - 1
      | 1, 1 => (p : ℝ) ^ 2 - (p : ℝ) - 1
      | 1, 2 => 0
      | 2, 0 => (p : ℝ) - 1
      | 2, 1 => 0
      | 2, 2 => 0 := rfl
@[simp, grind =] theorem quotientMatrixModXPowFour_zero_zero (p : ℕ) :
    quotientMatrixModXPowFour p 0 0 = (p : ℝ) - 2 := rfl
@[simp, grind =] theorem quotientMatrixModXPowFour_zero_one (p : ℕ) :
    quotientMatrixModXPowFour p 0 1 = (p : ℝ) ^ 2 - (p : ℝ) := rfl
@[simp, grind =] theorem quotientMatrixModXPowFour_zero_two (p : ℕ) :
    quotientMatrixModXPowFour p 0 2 = (p : ℝ) ^ 3 - (p : ℝ) ^ 2 := rfl
@[simp, grind =] theorem quotientMatrixModXPowFour_one_zero (p : ℕ) :
    quotientMatrixModXPowFour p 1 0 = (p : ℝ) - 1 := rfl
@[simp, grind =] theorem quotientMatrixModXPowFour_one_one (p : ℕ) :
    quotientMatrixModXPowFour p 1 1 = (p : ℝ) ^ 2 - (p : ℝ) - 1 := rfl
@[simp, grind =] theorem quotientMatrixModXPowFour_one_two (p : ℕ) :
    quotientMatrixModXPowFour p 1 2 = 0 := rfl
@[simp, grind =] theorem quotientMatrixModXPowFour_two_zero (p : ℕ) :
    quotientMatrixModXPowFour p 2 0 = (p : ℝ) - 1 := rfl
@[simp, grind =] theorem quotientMatrixModXPowFour_two_one (p : ℕ) :
    quotientMatrixModXPowFour p 2 1 = 0 := rfl
@[simp, grind =] theorem quotientMatrixModXPowFour_two_two (p : ℕ) :
    quotientMatrixModXPowFour p 2 2 = 0 := rfl
/-- `Matrix.blockEquitableQuotient` for `(A, B, C)` equals `quotientMatrixModXPowFour p`. -/
theorem blockEquitableQuotient_modXPowFour (p : ℕ) [Fact p.Prime] :
    Matrix.blockEquitableQuotient (modXPowFourBlockSizes p)
        modXPowFourIntraWeight modXPowFourInterWeight = quotientMatrixModXPowFour p := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := prime_block_sub_casts p
  ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, h2, h3, h4]
/-- Monic cubic factor of the adjacency characteristic polynomial of `Γ(ModXPowFour p)`. -/
noncomputable def cubicPolyModXPowFour (p : ℕ) : Polynomial ℝ :=
  Polynomial.X ^ 3 - Polynomial.C ((p : ℝ) ^ 2 - 3) * Polynomial.X ^ 2 +
    Polynomial.C (2 - 2 * (p : ℝ) ^ 2 + 2 * (p : ℝ) ^ 3 - (p : ℝ) ^ 4) * Polynomial.X +
    Polynomial.C ((p : ℝ) ^ 6 - 3 * (p : ℝ) ^ 5 + 2 * (p : ℝ) ^ 4 + (p : ℝ) ^ 3 - (p : ℝ) ^ 2)
theorem cubicPolyModXPowFour_def (p : ℕ) : cubicPolyModXPowFour p =
    Polynomial.X ^ 3 - Polynomial.C ((p : ℝ) ^ 2 - 3) * Polynomial.X ^ 2 +
      Polynomial.C (2 - 2 * (p : ℝ) ^ 2 + 2 * (p : ℝ) ^ 3 - (p : ℝ) ^ 4) * Polynomial.X +
      Polynomial.C
        ((p : ℝ) ^ 6 - 3 * (p : ℝ) ^ 5 + 2 * (p : ℝ) ^ 4 + (p : ℝ) ^ 3 - (p : ℝ) ^ 2) := rfl
/-- `(quotientMatrixModXPowFour p).charpoly` equals `cubicPolyModXPowFour p`. -/
theorem charpoly_quotientMatrixModXPowFour (p : ℕ) :
    (quotientMatrixModXPowFour p).charpoly = cubicPolyModXPowFour p := by
  rw [Matrix.charpoly, Matrix.det_fin_three, cubicPolyModXPowFour_def]; simp [map_ofNat]; ring
/-- `cubicPolyModXPowFour p` is monic. -/
theorem monic_cubicPolyModXPowFour (p : ℕ) : (cubicPolyModXPowFour p).Monic :=
  charpoly_quotientMatrixModXPowFour p ▸ (quotientMatrixModXPowFour p).charpoly_monic
/-- `cubicPolyModXPowFour p` has polynomial degree `3`. -/
theorem degree_cubicPolyModXPowFour (p : ℕ) : (cubicPolyModXPowFour p).degree = 3 := by
  rw [← charpoly_quotientMatrixModXPowFour, Matrix.charpoly_degree_eq_dim, Fintype.card_fin]; rfl
/-- `cubicPolyModXPowFour p` has natural degree `3`. -/
theorem natDegree_cubicPolyModXPowFour (p : ℕ) : (cubicPolyModXPowFour p).natDegree = 3 := by
  rw [← charpoly_quotientMatrixModXPowFour, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
/-- Trace of `quotientMatrixModXPowFour p` equals `p ^ 2 - 3`. -/
theorem trace_quotientMatrixModXPowFour (p : ℕ) :
    (quotientMatrixModXPowFour p).trace = (p : ℝ) ^ 2 - 3 := by
  rw [Matrix.trace_fin_three]; simp; ring
/-- Determinant of `quotientMatrixModXPowFour p`. -/
theorem det_quotientMatrixModXPowFour (p : ℕ) : (quotientMatrixModXPowFour p).det =
    (p : ℝ) ^ 2 - (p : ℝ) ^ 3 - 2 * (p : ℝ) ^ 4 + 3 * (p : ℝ) ^ 5 - (p : ℝ) ^ 6 := by
  rw [Matrix.det_fin_three]; simp; ring
/-- Trace of `(quotientMatrixModXPowFour p) ^ 2`. -/
theorem trace_sq_quotientMatrixModXPowFour (p : ℕ) : ((quotientMatrixModXPowFour p) ^ 2).trace =
    3 * (p : ℝ) ^ 4 - 4 * (p : ℝ) ^ 3 - 2 * (p : ℝ) ^ 2 + 5 := by
  rw [sq, Matrix.trace_fin_three]; simp [Matrix.mul_apply, Fin.sum_univ_three]; ring
private noncomputable def symmScaleVec (p : ℕ) : Fin 3 → ℝ := fun i ↦ match i with
  | 0 => Real.sqrt ((p : ℝ) - 1)
  | 1 => Real.sqrt ((p : ℝ) ^ 2 - (p : ℝ))
  | 2 => Real.sqrt ((p : ℝ) ^ 3 - (p : ℝ) ^ 2)
private noncomputable def symmQuotientModXPowFour (p : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal (symmScaleVec p) * quotientMatrixModXPowFour p *
    Matrix.diagonal fun i ↦ (symmScaleVec p i)⁻¹
private lemma symmScaleVec_pos (p : ℕ) [Fact p.Prime] (i : Fin 3) : 0 < symmScaleVec p i := by
  have hp : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  fin_cases i <;> exact Real.sqrt_pos_of_pos (by nlinarith)
private lemma diagonal_inv_mul_symmScaleVec (p : ℕ) [Fact p.Prime] :
    Matrix.diagonal (fun i ↦ (symmScaleVec p i)⁻¹) * Matrix.diagonal (symmScaleVec p) = 1 := by
  ext i j; obtain rfl | hij := eq_or_ne i j <;> simp [*, (symmScaleVec_pos p _).ne']
private lemma sqrt_mul_inv_sqrt_symm {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.sqrt x * y * (Real.sqrt y)⁻¹ = Real.sqrt y * x * (Real.sqrt x)⁻¹ := by
  have hx0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hy0 : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  rw [inv_eq_one_div, inv_eq_one_div]; field_simp; rw [Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]; ring
private lemma isHermitian_symmQuotientModXPowFour (p : ℕ) [Fact p.Prime] :
    (symmQuotientModXPowFour p).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  have hp : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have h0 : 0 < (p : ℝ) - 1 := by linarith
  have h1 : 0 < (p : ℝ) ^ 2 - (p : ℝ) := by nlinarith
  have h2 : 0 < (p : ℝ) ^ 3 - (p : ℝ) ^ 2 := by nlinarith
  ext i j; by_cases hij : i = j
  · subst hij; rfl
  · simp only [symmQuotientModXPowFour, Matrix.transpose_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal]; fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, sqrt_mul_inv_sqrt_symm h1 h0, sqrt_mul_inv_sqrt_symm h2 h0,
      sqrt_mul_inv_sqrt_symm h0 h1, absurd rfl hij,
      by dsimp [symmScaleVec, quotientMatrixModXPowFour]; ring, sqrt_mul_inv_sqrt_symm h0 h2,
      by dsimp [symmScaleVec, quotientMatrixModXPowFour]; ring, absurd rfl hij]
private lemma charpoly_symmQuotientModXPowFour (p : ℕ) [Fact p.Prime] :
    (symmQuotientModXPowFour p).charpoly = (quotientMatrixModXPowFour p).charpoly := by
  dsimp only [symmQuotientModXPowFour]
  rw [mul_assoc, Matrix.charpoly_mul_comm, mul_assoc, diagonal_inv_mul_symmScaleVec, mul_one]
private lemma trace_sq_symmQuotientModXPowFour (p : ℕ) [Fact p.Prime] :
    ((symmQuotientModXPowFour p) ^ 2).trace = ((quotientMatrixModXPowFour p) ^ 2).trace := by
  have hinv := diagonal_inv_mul_symmScaleVec p
  have hsq : symmQuotientModXPowFour p ^ 2 = Matrix.diagonal (symmScaleVec p) *
      (quotientMatrixModXPowFour p ^ 2 * Matrix.diagonal fun i ↦ (symmScaleVec p i)⁻¹) := by
    dsimp only [symmQuotientModXPowFour]
    calc _ = Matrix.diagonal (symmScaleVec p) * quotientMatrixModXPowFour p *
          (Matrix.diagonal (fun i ↦ (symmScaleVec p i)⁻¹) * Matrix.diagonal (symmScaleVec p)) *
          quotientMatrixModXPowFour p * Matrix.diagonal (fun i ↦ (symmScaleVec p i)⁻¹) := by
          rw [sq]; simp only [mul_assoc]
      _ = _ := by rw [hinv, mul_one, sq]; simp only [mul_assoc]
  rw [hsq, Matrix.trace_mul_comm, mul_assoc, hinv, mul_one]
private lemma det_symmQuotientModXPowFour (p : ℕ) [Fact p.Prime] :
    (symmQuotientModXPowFour p).det = (quotientMatrixModXPowFour p).det := by
  have hdet1 : (Matrix.diagonal (fun i ↦ (symmScaleVec p i)⁻¹) *
      Matrix.diagonal (symmScaleVec p)).det = 1 := by
    rw [diagonal_inv_mul_symmScaleVec, Matrix.det_one]
  rw [Matrix.det_mul] at hdet1; dsimp only [symmQuotientModXPowFour]
  rw [Matrix.det_mul, Matrix.det_mul]; linear_combination (quotientMatrixModXPowFour p).det * hdet1

/-- For prime `p`, `cubicPolyModXPowFour p` splits into linear factors over `ℝ`. -/
theorem splits_cubicPolyModXPowFour (p : ℕ) [Fact p.Prime] : (cubicPolyModXPowFour p).Splits := by
  rw [← charpoly_quotientMatrixModXPowFour, ← charpoly_symmQuotientModXPowFour,
    (isHermitian_symmQuotientModXPowFour p).charpoly_eq]
  exact Polynomial.Splits.prod fun _ _ ↦ Polynomial.Splits.X_sub_C _
/-- For prime `p`, `cubicPolyModXPowFour p` has `3` real roots counted with multiplicity. -/
theorem card_roots_cubicPolyModXPowFour (p : ℕ) [Fact p.Prime] :
    (cubicPolyModXPowFour p).roots.card = 3 := by
  rw [← charpoly_quotientMatrixModXPowFour, ← charpoly_symmQuotientModXPowFour,
    (isHermitian_symmQuotientModXPowFour p).roots_charpoly_eq_eigenvalues,
    Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]

/-- For prime `p`, `(cubicPolyModXPowFour p).eval 0 > 0`. -/
theorem eval_zero_cubicPolyModXPowFour_pos (p : ℕ) [Fact p.Prime] :
    0 < (cubicPolyModXPowFour p).eval 0 := by
  rw [cubicPolyModXPowFour_def]; simp only [Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  have hq : 0 ≤ (p : ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast (Fact.out : p.Prime).two_le)
  rw [show 0 ^ 3 - ((p : ℝ) ^ 2 - 3) * 0 ^ 2 +
      (2 - 2 * (p : ℝ) ^ 2 + 2 * (p : ℝ) ^ 3 - (p : ℝ) ^ 4) * 0 +
      ((p : ℝ) ^ 6 - 3 * (p : ℝ) ^ 5 + 2 * (p : ℝ) ^ 4 + (p : ℝ) ^ 3 - (p : ℝ) ^ 2) =
      ((p : ℝ) - 2 + 2) ^ 2 * ((p : ℝ) - 2 + 1) ^ 2 *
        (((p : ℝ) - 2) ^ 2 + 3 * ((p : ℝ) - 2) + 1) by ring]; positivity
/-- For prime `p`, `(cubicPolyModXPowFour p).eval (-1) = p ^ 3 * (p - 1) ^ 3 > 0`. -/
theorem eval_neg_one_cubicPolyModXPowFour_pos (p : ℕ) [Fact p.Prime] :
    0 < (cubicPolyModXPowFour p).eval (-1) := by
  rw [cubicPolyModXPowFour_def]; simp only [Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  have hp : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp0 : 0 < (p : ℝ) := by linarith
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  rw [show (-1 : ℝ) ^ 3 - ((p : ℝ) ^ 2 - 3) * (-1) ^ 2 +
      (2 - 2 * (p : ℝ) ^ 2 + 2 * (p : ℝ) ^ 3 - (p : ℝ) ^ 4) * (-1) +
      ((p : ℝ) ^ 6 - 3 * (p : ℝ) ^ 5 + 2 * (p : ℝ) ^ 4 + (p : ℝ) ^ 3 - (p : ℝ) ^ 2) =
      (p : ℝ) ^ 3 * ((p : ℝ) - 1) ^ 3 by ring]; positivity
/-- For prime `p`, `0` is not a root of `cubicPolyModXPowFour p`. -/
theorem zero_notMem_roots_cubicPolyModXPowFour (p : ℕ) [Fact p.Prime] :
    (0 : ℝ) ∉ (cubicPolyModXPowFour p).roots :=
  Polynomial.mem_roots (monic_cubicPolyModXPowFour p).ne_zero |>.not.mpr
    (eval_zero_cubicPolyModXPowFour_pos p).ne'
/-- For prime `p`, `-1` is not a root of `cubicPolyModXPowFour p`. -/
theorem neg_one_notMem_roots_cubicPolyModXPowFour (p : ℕ) [Fact p.Prime] :
    (-1 : ℝ) ∉ (cubicPolyModXPowFour p).roots :=
  Polynomial.mem_roots (monic_cubicPolyModXPowFour p).ne_zero |>.not.mpr
    (eval_neg_one_cubicPolyModXPowFour_pos p).ne'
/-- For prime `p`, `(quotientMatrixModXPowFour p).det < 0`. -/
theorem det_quotientMatrixModXPowFour_neg (p : ℕ) [Fact p.Prime] :
    (quotientMatrixModXPowFour p).det < 0 := by
  have hpos := eval_zero_cubicPolyModXPowFour_pos p
  rw [cubicPolyModXPowFour_def] at hpos; simp only [Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hpos
  rw [det_quotientMatrixModXPowFour]; linarith
/-! ### 4. Adjacency Spectrum, Singularity, and Non-Simplicity -/
private lemma adjMatrix_mulVec_eq_neg_of_closedNeighbor_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (hS : ∀ u ∈ S, ∀ v ∈ S, insert u (G.neighborSet u) = insert v (G.neighborSet v))
    {x : V → ℝ} (hx : x ∈ SimpleGraph.zeroSumSubspace S) : G.adjMatrix ℝ *ᵥ x = -x := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · rw [SimpleGraph.zeroSumSubspace_empty, Submodule.mem_bot] at hx; simp [hx]
  · rw [← G.weightedAdjMatrix_adjWeight_eq_adjMatrix,
      G.weightedAdjMatrix_mulVec_eq_neg_smul_of_trueTwins SimpleGraph.adjWeight hu₀
        (fun u hu v hv huv ↦ G.adj_of_insert_neighborSet_eq (hS u hu v hv) huv)
        (fun u hu v hv _ ↦
          G.neighborFinset_sdiff_singleton_eq_of_insert_neighborSet_eq (hS u hu v hv))
        hx, SimpleGraph.adjWeight_def, neg_one_smul]
/-- For prime `p`, every vector in `SimpleGraph.zeroSumSubspace (zeroDivisorPartA p)` is a
`(-1)`-eigenvector of `(SimpleGraph.zeroDivisorGraph (ModXPowFour p)).adjMatrix ℝ`. -/
theorem adjMatrix_mulVec_eq_neg_of_mem_zeroSumSubspace_partA (p : ℕ) [Fact p.Prime]
    {x : Ring.nonZeroZeroDivisors (ModXPowFour p) → ℝ}
    (hx : x ∈ SimpleGraph.zeroSumSubspace (zeroDivisorPartA p)) :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).adjMatrix ℝ *ᵥ x = -x :=
  adjMatrix_mulVec_eq_neg_of_closedNeighbor_eq _ (fun _ hu _ hv ↦
    (closedNeighbor_eq_univ_of_mem_partA hu).trans (closedNeighbor_eq_univ_of_mem_partA hv).symm) hx
/-- For prime `p`, every vector in `SimpleGraph.zeroSumSubspace (zeroDivisorPartB p)` is a
`(-1)`-eigenvector of `(SimpleGraph.zeroDivisorGraph (ModXPowFour p)).adjMatrix ℝ`. -/
theorem adjMatrix_mulVec_eq_neg_of_mem_zeroSumSubspace_partB (p : ℕ) [Fact p.Prime]
    {x : Ring.nonZeroZeroDivisors (ModXPowFour p) → ℝ}
    (hx : x ∈ SimpleGraph.zeroSumSubspace (zeroDivisorPartB p)) :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).adjMatrix ℝ *ᵥ x = -x :=
  adjMatrix_mulVec_eq_neg_of_closedNeighbor_eq _ (fun _ hu _ hv ↦
    (closedNeighbor_eq_of_mem_partB hu).trans (closedNeighbor_eq_of_mem_partB hv).symm) hx
/-- For prime `p`, every vector in `SimpleGraph.zeroSumSubspace (zeroDivisorPartC p)` lies in the
kernel of `(SimpleGraph.zeroDivisorGraph (ModXPowFour p)).adjMatrix ℝ`. -/
theorem adjMatrix_mulVec_eq_zero_of_mem_zeroSumSubspace_partC (p : ℕ) [Fact p.Prime]
    {x : Ring.nonZeroZeroDivisors (ModXPowFour p) → ℝ}
    (hx : x ∈ SimpleGraph.zeroSumSubspace (zeroDivisorPartC p)) :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).adjMatrix ℝ *ᵥ x = 0 := by
  let G := SimpleGraph.zeroDivisorGraph (ModXPowFour p)
  rw [← G.weightedAdjMatrix_adjWeight_eq_adjMatrix]
  exact G.weightedAdjMatrix_mulVec_eq_zero_of_falseTwins SimpleGraph.adjWeight (fun _ hu _ hv ↦
    (neighborFinset_eq_partA_of_mem_partC hu).trans
      (neighborFinset_eq_partA_of_mem_partC hv).symm) hx
/-- For prime `p`, a block-constant vector `fun u ↦ y (modXPowFourVertexBlockEquiv p u).1` on
`(A, B, C)` satisfies `A(G) *ᵥ x = μ • x` iff `quotientMatrixModXPowFour p *ᵥ y = μ • y`. -/
theorem adjMatrix_mulVec_blockConst_eq_smul_iff (p : ℕ) [Fact p.Prime] (y : Fin 3 → ℝ) (μ : ℝ) :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).adjMatrix ℝ *ᵥ
        (fun u ↦ y (modXPowFourVertexBlockEquiv p u).1) =
      μ • (fun u ↦ y (modXPowFourVertexBlockEquiv p u).1) ↔
      quotientMatrixModXPowFour p *ᵥ y = μ • y := by
  set e := modXPowFourVertexBlockEquiv p
  have hz := (Matrix.mem_blockConstSubspace_iff (modXPowFourBlockSizes p) fun w ↦ y w.1).mpr
    fun _ _ _ ↦ rfl
  have hmul (u : Ring.nonZeroZeroDivisors (ModXPowFour p)) :
      ((SimpleGraph.zeroDivisorGraph (ModXPowFour p)).adjMatrix ℝ *ᵥ fun v ↦ y (e v).1) u =
        (quotientMatrixModXPowFour p *ᵥ y) (e u).1 := by
    rw [← blockEquitableQuotient_modXPowFour,
      ← Matrix.mulVec_blockEquitableMatrix_of_mem_blockConstSubspace _
        (one_le_modXPowFourBlockSizes p) _ _ hz (e u).1 (e u).2,
      ← reindex_adjMatrix_zeroDivisorGraph_modXPowFour]
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply, Sigma.eta]
    refine (e.symm.sum_comp (fun v ↦
      (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).adjMatrix ℝ u v * y (e v).1)).symm.trans
      (Finset.sum_congr rfl fun w _ ↦ ?_)
    have hu : (modXPowFourVertexBlockEquiv p).symm (e u) = u := e.symm_apply_apply u
    rw [e.apply_symm_apply, hu]
  simp only [funext_iff, hmul, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun h i ↦ ?_, fun h u ↦ h (e u).1⟩
  have hi := h (e.symm ⟨i, ⟨0, one_le_modXPowFourBlockSizes p i⟩⟩)
  rwa [e.apply_symm_apply] at hi
/-- For prime `p`, the adjacency characteristic polynomial of `Γ(ModXPowFour p)` equals
`(X + 1) ^ (p ^ 2 - 3) * X ^ (p ^ 3 - p ^ 2 - 1) * cubicPolyModXPowFour p`. -/
theorem charpoly_adjMatrix_zeroDivisorGraph_modXPowFour (p : ℕ) [Fact p.Prime] :
    ((SimpleGraph.zeroDivisorGraph (ModXPowFour p)).adjMatrix ℝ).charpoly =
      (Polynomial.X + 1) ^ (p ^ 2 - 3) * Polynomial.X ^ (p ^ 3 - p ^ 2 - 1) *
        cubicPolyModXPowFour p := by
  rw [← Matrix.charpoly_reindex (modXPowFourVertexBlockEquiv p),
    reindex_adjMatrix_zeroDivisorGraph_modXPowFour,
    Matrix.charpoly_blockEquitableMatrix _ (one_le_modXPowFourBlockSizes p),
    blockEquitableQuotient_modXPowFour, charpoly_quotientMatrixModXPowFour, Fin.prod_univ_three]
  simp only [modXPowFourIntraWeight_zero, modXPowFourIntraWeight_one, modXPowFourIntraWeight_two,
    modXPowFourBlockSizes_zero, modXPowFourBlockSizes_one, modXPowFourBlockSizes_two,
    map_one, map_zero, add_zero]
  obtain ⟨hp2, hp_sq, -⟩ := prime_nat_bounds p
  rw [← pow_add, show (p - 1 - 1) + (p ^ 2 - p - 1) = p ^ 2 - 3 by omega]; ring
private lemma roots_X_add_one_pow_real (k : ℕ) :
    ((Polynomial.X + (1 : ℝ[X])) ^ k).roots = Multiset.replicate k (-1 : ℝ) := by
  rw [show (Polynomial.X + (1 : ℝ[X])) = Polynomial.X - Polynomial.C (-1 : ℝ) by
    simp [sub_neg_eq_add], Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]
/-- Adjacency eigenvalue multiset of `Γ(ModXPowFour p)` for prime `p`. -/
theorem roots_charpoly_adjMatrix_zeroDivisorGraph_modXPowFour (p : ℕ) [Fact p.Prime] :
    ((SimpleGraph.zeroDivisorGraph (ModXPowFour p)).adjMatrix ℝ).charpoly.roots =
      Multiset.replicate (p ^ 2 - 3) (-1 : ℝ) + Multiset.replicate (p ^ 3 - p ^ 2 - 1) (0 : ℝ) +
        (cubicPolyModXPowFour p).roots := by
  have h1 : (Polynomial.X + (1 : ℝ[X])) ^ (p ^ 2 - 3) ≠ 0 := by
    simpa only [map_one] using ((Polynomial.monic_X_add_C (1 : ℝ)).pow (p ^ 2 - 3)).ne_zero
  have h2 : (Polynomial.X : ℝ[X]) ^ (p ^ 3 - p ^ 2 - 1) ≠ 0 := (Polynomial.monic_X.pow _).ne_zero
  have h3 : cubicPolyModXPowFour p ≠ 0 := (monic_cubicPolyModXPowFour p).ne_zero
  rw [charpoly_adjMatrix_zeroDivisorGraph_modXPowFour,
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3),
    Polynomial.roots_mul (mul_ne_zero h1 h2), roots_X_add_one_pow_real,
    Polynomial.roots_X_pow, Multiset.nsmul_singleton]
/-- Exact root-multiset count of `-1` in `Γ(ModXPowFour p)` is `p ^ 2 - 3`. -/
theorem count_neg_one_roots_zeroDivisorGraph_modXPowFour (p : ℕ) [Fact p.Prime] :
    Multiset.count (-1 : ℝ)
        ((SimpleGraph.zeroDivisorGraph (ModXPowFour p)).adjMatrix ℝ).charpoly.roots =
      p ^ 2 - 3 := by
  have h0 : (-1 : ℝ) ∉ Multiset.replicate (p ^ 3 - p ^ 2 - 1) (0 : ℝ) := fun h ↦ by
    have := Multiset.eq_of_mem_replicate h; norm_num at this
  rw [roots_charpoly_adjMatrix_zeroDivisorGraph_modXPowFour, Multiset.count_add, Multiset.count_add,
    Multiset.count_replicate_self, Multiset.count_eq_zero.mpr h0,
    Multiset.count_eq_zero.mpr (neg_one_notMem_roots_cubicPolyModXPowFour p)]; omega
/-- Algebraic multiplicity of `-1` in `Γ(ModXPowFour p)` is `p ^ 2 - 3` for prime `p`. -/
theorem rootMultiplicity_neg_one_zeroDivisorGraph_modXPowFour (p : ℕ) [Fact p.Prime] :
    ((SimpleGraph.zeroDivisorGraph (ModXPowFour p)).adjMatrix ℝ).charpoly.rootMultiplicity (-1) =
      p ^ 2 - 3 := by
  rw [← Polynomial.count_roots, count_neg_one_roots_zeroDivisorGraph_modXPowFour]
/-- Exact root-multiset count of `0` in `Γ(ModXPowFour p)` is `p ^ 3 - p ^ 2 - 1`. -/
theorem count_zero_roots_zeroDivisorGraph_modXPowFour (p : ℕ) [Fact p.Prime] :
    Multiset.count (0 : ℝ)
        ((SimpleGraph.zeroDivisorGraph (ModXPowFour p)).adjMatrix ℝ).charpoly.roots =
      p ^ 3 - p ^ 2 - 1 := by
  have h1 : (0 : ℝ) ∉ Multiset.replicate (p ^ 2 - 3) (-1 : ℝ) := fun h ↦ by
    have := Multiset.eq_of_mem_replicate h; norm_num at this
  rw [roots_charpoly_adjMatrix_zeroDivisorGraph_modXPowFour, Multiset.count_add, Multiset.count_add,
    Multiset.count_eq_zero.mpr h1, Multiset.count_replicate_self,
    Multiset.count_eq_zero.mpr (zero_notMem_roots_cubicPolyModXPowFour p)]; omega
/-- Algebraic multiplicity of `0` in `Γ(ModXPowFour p)` is `p ^ 3 - p ^ 2 - 1` for prime `p`. -/
theorem rootMultiplicity_zero_zeroDivisorGraph_modXPowFour (p : ℕ) [Fact p.Prime] :
    ((SimpleGraph.zeroDivisorGraph (ModXPowFour p)).adjMatrix ℝ).charpoly.rootMultiplicity 0 =
      p ^ 3 - p ^ 2 - 1 := by
  rw [← Polynomial.count_roots, count_zero_roots_zeroDivisorGraph_modXPowFour]
/-- For every prime `p`, `SimpleGraph.zeroDivisorGraph (ModXPowFour p)` is singular. -/
theorem isSingular_zeroDivisorGraph_modXPowFour (p : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).IsSingular := by
  apply SimpleGraph.isSingular_of_pos_rootMultiplicity_zero
  obtain ⟨-, -, hp_cube, -⟩ := prime_nat_bounds p
  rw [rootMultiplicity_zero_zeroDivisorGraph_modXPowFour]; omega
/-- For every prime `p ≥ 3`, `Γ(ModXPowFour p)` does not have simple adjacency spectrum. -/
theorem not_hasSimpleSpectrum_zeroDivisorGraph_modXPowFour_of_three_le (p : ℕ) [Fact p.Prime]
    (hp : 3 ≤ p) : ¬ (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).HasSimpleSpectrum := by
  apply SimpleGraph.not_hasSimpleSpectrum_of_two_le_rootMultiplicity (r := -1)
  have hsq : 9 ≤ p ^ 2 := by nlinarith
  rw [rootMultiplicity_neg_one_zeroDivisorGraph_modXPowFour]; omega
/-- For every prime `p`, `Γ(ModXPowFour p)` does not have simple adjacency spectrum. -/
theorem not_hasSimpleSpectrum_zeroDivisorGraph_modXPowFour (p : ℕ) [Fact p.Prime] :
    ¬ (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).HasSimpleSpectrum := by
  apply SimpleGraph.not_hasSimpleSpectrum_of_two_le_rootMultiplicity (r := 0)
  obtain ⟨-, -, hp_cube, -⟩ := prime_nat_bounds p
  rw [rootMultiplicity_zero_zeroDivisorGraph_modXPowFour]; omega
/-! ### 5. Energy Decomposition, Elementary Bounds, and Maclaurin Energy Bounds -/
/-- For prime `p`, `(SimpleGraph.zeroDivisorGraph (ModXPowFour p)).energy` equals
`(p ^ 2 - 3) + (quotientMatrixModXPowFour p).charpolyEnergy`. -/
theorem energy_zeroDivisorGraph_modXPowFour_eq (p : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).energy =
      ((p : ℝ) ^ 2 - 3) + (quotientMatrixModXPowFour p).charpolyEnergy := by
  obtain ⟨hsub0, hsub1, -⟩ := prime_block_sub_casts p
  rw [(SimpleGraph.zeroDivisorGraph (ModXPowFour p)).energy_eq_charpolyEnergy,
    ← Matrix.charpolyEnergy_reindex (modXPowFourVertexBlockEquiv p),
    reindex_adjMatrix_zeroDivisorGraph_modXPowFour,
    Matrix.charpolyEnergy_blockEquitableMatrix _ (one_le_modXPowFourBlockSizes p),
    blockEquitableQuotient_modXPowFour, Fin.sum_univ_three]
  simp only [modXPowFourBlockSizes_zero, modXPowFourBlockSizes_one, modXPowFourBlockSizes_two,
    modXPowFourIntraWeight_zero, modXPowFourIntraWeight_one, modXPowFourIntraWeight_two,
    abs_one, abs_zero, mul_one, mul_zero, add_zero, hsub0, hsub1]; ring
/-- Trivial energy lower bound `p ^ 2 - 3 ≤ E(Γ(ModXPowFour p))`. -/
theorem sq_sub_three_le_energy_zeroDivisorGraph_modXPowFour (p : ℕ) [Fact p.Prime] :
    (p : ℝ) ^ 2 - 3 ≤ (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).energy := by
  rw [energy_zeroDivisorGraph_modXPowFour_eq]
  linarith [(quotientMatrixModXPowFour p).charpolyEnergy_nonneg]
/-- For prime `p`, the spectral radius `λ₁(G)` is a root of `cubicPolyModXPowFour p`. -/
theorem spectralRadius_mem_roots_cubicPolyModXPowFour (p : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).spectralRadius ∈
      (cubicPolyModXPowFour p).roots := by
  let G := SimpleGraph.zeroDivisorGraph (ModXPowFour p)
  have hpos : 0 < G.spectralRadius := G.spectralRadius_pos_iff_card_edgeFinset_pos.mpr
    (lt_of_lt_of_le (by decide : 0 < 7) (seven_le_card_edgeFinset_zeroDivisorGraph_modXPowFour p))
  have hmem : G.spectralRadius ∈ (G.adjMatrix ℝ).charpoly.roots := by
    rw [G.spectralRadius_eq_adjEigenvalues_zero, G.roots_charpoly_adjMatrix_real]
    exact Multiset.mem_map.mpr ⟨⟨0, Fintype.card_pos⟩, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
  rw [roots_charpoly_adjMatrix_zeroDivisorGraph_modXPowFour, Multiset.mem_add, Multiset.mem_add]
    at hmem; rcases hmem with (h1 | h2) | h3
  exacts [(by have := Multiset.eq_of_mem_replicate h1; linarith),
    (by have := Multiset.eq_of_mem_replicate h2; linarith), h3]
/-- Spectral-radius lower bound `(p ^ 2 - 3) + λ₁(G) ≤ E(G)`. -/
theorem sq_sub_three_add_spectralRadius_le_energy_zeroDivisorGraph_modXPowFour
    (p : ℕ) [Fact p.Prime] :
    ((p : ℝ) ^ 2 - 3) + (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).spectralRadius ≤
      (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).energy := by
  let G := SimpleGraph.zeroDivisorGraph (ModXPowFour p)
  have hmem : |G.spectralRadius| ∈ ((quotientMatrixModXPowFour p).charpoly.roots.map abs) := by
    rw [charpoly_quotientMatrixModXPowFour]
    exact Multiset.mem_map_of_mem abs (spectralRadius_mem_roots_cubicPolyModXPowFour p)
  have hle : |G.spectralRadius| ≤ (quotientMatrixModXPowFour p).charpolyEnergy := by
    rw [Matrix.charpolyEnergy_def]; refine Multiset.single_le_sum (fun x hx ↦ ?_) _ hmem
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hx; exact abs_nonneg r
  rw [abs_of_nonneg G.spectralRadius_nonneg] at hle
  rw [energy_zeroDivisorGraph_modXPowFour_eq]; linarith
/-- Strict maximum-degree bound `λ₁(Γ(ModXPowFour p)) < p ^ 3 - 2`. -/
theorem spectralRadius_lt_maxDegree_zeroDivisorGraph_modXPowFour (p : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).spectralRadius < (p : ℝ) ^ 3 - 2 := by
  let G := SimpleGraph.zeroDivisorGraph (ModXPowFour p)
  have hne : G.spectralRadius ≠ (G.maxDegree : ℝ) := fun heq ↦
    not_isRegular_zeroDivisorGraph_modXPowFour p
      ((connected_zeroDivisorGraph_modXPowFour p).spectralRadius_eq_maxDegree_iff_isRegular.mp heq)
  have hlt := lt_of_le_of_ne G.spectralRadius_le_maxDegree hne
  obtain ⟨-, -, -, hp8⟩ := prime_nat_bounds p
  rwa [maxDegree_zeroDivisorGraph_modXPowFour, Nat.cast_sub (by omega : 2 ≤ p ^ 3),
    Nat.cast_pow, Nat.cast_ofNat] at hlt

private lemma charpolyEnergy_quotient_bounds_and_eq_iff (p : ℕ) [Fact p.Prime] :
    let Q := quotientMatrixModXPowFour p
    let eqRoots := ∀ ξ₁ ∈ Q.charpoly.roots, ∀ ξ₂ ∈ Q.charpoly.roots, |ξ₁| = |ξ₂|
    0 < (Q ^ 2).trace ∧ ((Q ^ 2).trace + 6 * |Q.det| ^ ((2 : ℝ) / 3) ≤ Q.charpolyEnergy ^ 2 ∧
      (Q.charpolyEnergy ^ 2 = (Q ^ 2).trace + 6 * |Q.det| ^ ((2 : ℝ) / 3) ↔ eqRoots)) ∧
      (Q.charpolyEnergy ^ 2 ≤ 3 * (Q ^ 2).trace ∧
        (Q.charpolyEnergy ^ 2 = 3 * (Q ^ 2).trace ↔ eqRoots)) := by
  let Q := quotientMatrixModXPowFour p; let hS := isHermitian_symmQuotientModXPowFour p
  let q : Fin 3 → ℝ := fun i ↦ |hS.eigenvalues i|
  have hprod_eig : ∏ i : Fin 3, hS.eigenvalues i = Q.det := by
    have hd := hS.det_eq_prod_eigenvalues; simp only [RCLike.ofReal_real_eq_id, id_eq] at hd
    rw [← det_symmQuotientModXPowFour, hd]
  have hq_pos : ∀ i : Fin 3, 0 < q i := fun i ↦ abs_pos.mpr fun hi0 ↦
    (det_quotientMatrixModXPowFour_neg p).ne
      (hprod_eig ▸ Finset.prod_eq_zero (Finset.mem_univ i) hi0)
  have hsum : q 0 + q 1 + q 2 = Q.charpolyEnergy := by
    have he := hS.energy_eq_charpolyEnergy; rwa [Matrix.IsHermitian.energy_def, Fin.sum_univ_three,
      Matrix.charpolyEnergy_eq_of_charpoly_eq (charpoly_symmQuotientModXPowFour p)] at he
  have hsq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = (Q ^ 2).trace := by
    have htr : ((symmQuotientModXPowFour p) ^ 2).trace = ∑ i : Fin 3, hS.eigenvalues i ^ 2 := by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using hS.trace_pow_eq_sum_eigenvalues_pow 2
    rw [← trace_sq_symmQuotientModXPowFour, htr, Fin.sum_univ_three]; simp only [q, sq_abs]
  have hprod : q 0 * q 1 * q 2 = |Q.det| := by
    rw [← hprod_eig, Fin.prod_univ_three, abs_mul, abs_mul]
  have hroots : Q.charpoly.roots = Multiset.map hS.eigenvalues Finset.univ.val := by
    rw [← charpoly_symmQuotientModXPowFour, hS.roots_charpoly_eq_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, Function.id_comp]
  have heq_iff : (∀ ξ₁ ∈ Q.charpoly.roots, ∀ ξ₂ ∈ Q.charpoly.roots, |ξ₁| = |ξ₂|) ↔
      q 0 = q 1 ∧ q 1 = q 2 := by
    rw [hroots]; simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and,
      forall_exists_index, forall_apply_eq_imp_iff, q]
    exact ⟨fun h ↦ ⟨h 0 1, h 1 2⟩, fun ⟨h01, h12⟩ i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [h01, h12]⟩
  have h0 := hq_pos 0; have h1 := hq_pos 1; have h2 := hq_pos 2
  have hp1_nn : 0 ≤ (q 0 + q 1 + q 2) / 3 := by positivity
  have hp2_nn : 0 ≤ (q 0 * q 1 + q 0 * q 2 + q 1 * q 2) / 3 := by positivity
  have hp3_nn : 0 ≤ q 0 * q 1 * q 2 := by positivity
  have hexp : (q 0 + q 1 + q 2) ^ 2 =
      (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) + 2 * (q 0 * q 1 + q 0 * q 2 + q 1 * q 2) := by ring
  have hmac1_le := pow_le_pow_left₀ (Real.rpow_nonneg hp2_nn _)
    (maclaurin_fin_three_rpow_one_half_le_avg hq_pos) 2
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp2_nn, show ((1 : ℝ) / 2) * (2 : ℕ) = 1 by norm_num,
    Real.rpow_one] at hmac1_le
  have hmac2_le := pow_le_pow_left₀ (Real.rpow_nonneg hp3_nn _)
    (maclaurin_fin_three_rpow_one_third_le_rpow_one_half hq_pos) 2
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hp3_nn, ← Real.rpow_mul hp2_nn,
    show ((1 : ℝ) / 3) * (2 : ℕ) = (2 : ℝ) / 3 by norm_num,
    show ((1 : ℝ) / 2) * (2 : ℕ) = 1 by norm_num, Real.rpow_one] at hmac2_le
  have hmac1_eq : Q.charpolyEnergy ^ 2 = 3 * (Q ^ 2).trace ↔ q 0 = q 1 ∧ q 1 = q 2 := by
    rw [← maclaurin_fin_three_rpow_one_half_eq_avg_iff hq_pos, ← hsum, ← hsq,
      ← Real.rpow_left_inj (Real.rpow_nonneg hp2_nn _) hp1_nn (by norm_num : (2 : ℝ) ≠ 0),
      ← Real.rpow_mul hp2_nn, show ((1 : ℝ) / 2) * 2 = 1 by norm_num, Real.rpow_one, Real.rpow_two]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hmac2_eq : Q.charpolyEnergy ^ 2 = (Q ^ 2).trace + 6 * |Q.det| ^ ((2 : ℝ) / 3) ↔
      q 0 = q 1 ∧ q 1 = q 2 := by
    rw [← maclaurin_fin_three_rpow_one_third_eq_rpow_one_half_iff hq_pos, ← hsum, ← hsq,
      ← hprod, ← Real.rpow_left_inj (Real.rpow_nonneg hp3_nn _) (Real.rpow_nonneg hp2_nn _)
      (by norm_num : (2 : ℝ) ≠ 0), ← Real.rpow_mul hp3_nn, ← Real.rpow_mul hp2_nn,
      show ((1 : ℝ) / 3) * 2 = (2 : ℝ) / 3 by norm_num,
      show ((1 : ℝ) / 2) * 2 = 1 by norm_num, Real.rpow_one]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  refine ⟨by rw [← hsq]; positivity,
    ⟨by rw [← hsum, ← hsq, ← hprod]; linarith, hmac2_eq.trans heq_iff.symm⟩,
    ⟨by rw [← hsum, ← hsq]; linarith, hmac1_eq.trans heq_iff.symm⟩⟩
private lemma add_eq_add_sqrt_iff {c x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) :
    c + x = c + Real.sqrt r ↔ x ^ 2 = r :=
  ⟨fun h ↦ by rw [add_left_cancel h, Real.sq_sqrt hr], fun h ↦ by rw [← Real.sqrt_sq hx, h]⟩
/-- Maclaurin energy lower bound for `SimpleGraph.zeroDivisorGraph (ModXPowFour p)`. -/
theorem energy_zeroDivisorGraph_modXPowFour_lower_bound (p : ℕ) [Fact p.Prime] :
    (p : ℝ) ^ 2 - 3 + Real.sqrt (3 * (p : ℝ) ^ 4 - 4 * (p : ℝ) ^ 3 - 2 * (p : ℝ) ^ 2 + 5 +
      6 * |(p : ℝ) ^ 2 - (p : ℝ) ^ 3 - 2 * (p : ℝ) ^ 4 + 3 * (p : ℝ) ^ 5 -
        (p : ℝ) ^ 6| ^ ((2 : ℝ) / 3)) ≤
      (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).energy := by
  obtain ⟨-, ⟨hle, -⟩, -⟩ := charpolyEnergy_quotient_bounds_and_eq_iff p
  rw [trace_sq_quotientMatrixModXPowFour, det_quotientMatrixModXPowFour] at hle
  have hsqrt := Real.sqrt_le_sqrt hle
  rw [Real.sqrt_sq (quotientMatrixModXPowFour p).charpolyEnergy_nonneg] at hsqrt
  rw [energy_zeroDivisorGraph_modXPowFour_eq]; linarith
/-- Maclaurin energy upper bound for `SimpleGraph.zeroDivisorGraph (ModXPowFour p)`. -/
theorem energy_zeroDivisorGraph_modXPowFour_upper_bound (p : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).energy ≤
      (p : ℝ) ^ 2 - 3 + Real.sqrt (9 * (p : ℝ) ^ 4 - 12 * (p : ℝ) ^ 3 - 6 * (p : ℝ) ^ 2 + 15) := by
  obtain ⟨-, -, ⟨hle, -⟩⟩ := charpolyEnergy_quotient_bounds_and_eq_iff p
  rw [trace_sq_quotientMatrixModXPowFour] at hle
  have hsqrt := Real.le_sqrt_of_sq_le (by linarith :
    (quotientMatrixModXPowFour p).charpolyEnergy ^ 2 ≤
      9 * (p : ℝ) ^ 4 - 12 * (p : ℝ) ^ 3 - 6 * (p : ℝ) ^ 2 + 15)
  rw [energy_zeroDivisorGraph_modXPowFour_eq]; linarith
/-- Equality characterization for the Maclaurin energy lower bound on
`SimpleGraph.zeroDivisorGraph (ModXPowFour p)`. -/
theorem energy_zeroDivisorGraph_modXPowFour_eq_lower_bound_iff (p : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).energy =
      (p : ℝ) ^ 2 - 3 + Real.sqrt (3 * (p : ℝ) ^ 4 - 4 * (p : ℝ) ^ 3 - 2 * (p : ℝ) ^ 2 + 5 +
        6 * |(p : ℝ) ^ 2 - (p : ℝ) ^ 3 - 2 * (p : ℝ) ^ 4 + 3 * (p : ℝ) ^ 5 -
          (p : ℝ) ^ 6| ^ ((2 : ℝ) / 3)) ↔
      ∀ ξ₁ ∈ (quotientMatrixModXPowFour p).charpoly.roots,
        ∀ ξ₂ ∈ (quotientMatrixModXPowFour p).charpoly.roots, |ξ₁| = |ξ₂| := by
  obtain ⟨htr_pos, ⟨-, heq_lo⟩, -⟩ := charpolyEnergy_quotient_bounds_and_eq_iff p
  have hrad_nn : 0 ≤ ((quotientMatrixModXPowFour p) ^ 2).trace +
      6 * |(quotientMatrixModXPowFour p).det| ^ ((2 : ℝ) / 3) := by
    linarith [Real.rpow_nonneg (abs_nonneg (quotientMatrixModXPowFour p).det) ((2 : ℝ) / 3)]
  rw [energy_zeroDivisorGraph_modXPowFour_eq, ← trace_sq_quotientMatrixModXPowFour,
    ← det_quotientMatrixModXPowFour,
    add_eq_add_sqrt_iff (quotientMatrixModXPowFour p).charpolyEnergy_nonneg hrad_nn, heq_lo]
/-- Equality characterization for the Maclaurin energy upper bound on
`SimpleGraph.zeroDivisorGraph (ModXPowFour p)`. -/
theorem energy_zeroDivisorGraph_modXPowFour_eq_upper_bound_iff (p : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).energy =
      (p : ℝ) ^ 2 - 3 + Real.sqrt (9 * (p : ℝ) ^ 4 - 12 * (p : ℝ) ^ 3 - 6 * (p : ℝ) ^ 2 + 15) ↔
      ∀ ξ₁ ∈ (quotientMatrixModXPowFour p).charpoly.roots,
        ∀ ξ₂ ∈ (quotientMatrixModXPowFour p).charpoly.roots, |ξ₁| = |ξ₂| := by
  obtain ⟨htr_pos, -, ⟨-, heq_hi⟩⟩ := charpolyEnergy_quotient_bounds_and_eq_iff p
  have hrad_eq : 3 * ((quotientMatrixModXPowFour p) ^ 2).trace =
      9 * (p : ℝ) ^ 4 - 12 * (p : ℝ) ^ 3 - 6 * (p : ℝ) ^ 2 + 15 := by
    rw [trace_sq_quotientMatrixModXPowFour]; ring
  rw [energy_zeroDivisorGraph_modXPowFour_eq, ← hrad_eq, add_eq_add_sqrt_iff
    (quotientMatrixModXPowFour p).charpolyEnergy_nonneg (by linarith), heq_hi]
/-! ### 6. Refutation of Johnson–Sankar Formulae and `p = 3` Energy Enclosure -/
/-- Exact characteristic polynomial of `SimpleGraph.zeroDivisorGraph (ModXPowFour 3)`. -/
theorem charpoly_adjMatrix_zeroDivisorGraph_modXPowFour_three :
    ((SimpleGraph.zeroDivisorGraph (ModXPowFour 3)).adjMatrix ℝ).charpoly =
      (Polynomial.X ^ 3 - 6 * Polynomial.X ^ 2 - 43 * Polynomial.X + 180) *
        (Polynomial.X + 1) ^ 6 * Polynomial.X ^ 17 := by
  rw [charpoly_adjMatrix_zeroDivisorGraph_modXPowFour 3, cubicPolyModXPowFour_def]
  norm_num; simp only [map_ofNat]; ring
/-- Refutation of Johnson–Sankar's characteristic polynomial for `Γ(ModXPowFour 3)`. -/
theorem charpoly_adjMatrix_zeroDivisorGraph_modXPowFour_three_ne_johnson :
    ((SimpleGraph.zeroDivisorGraph (ModXPowFour 3)).adjMatrix ℝ).charpoly ≠
      (Polynomial.X - 26) * (Polynomial.X - 2) ^ 17 * (Polynomial.X - 18) ^ 5 *
        (Polynomial.X ^ 3 - 38 * Polynomial.X ^ 2 + 312 * Polynomial.X - 120) := by
  intro h; have h0 := congrArg (Polynomial.eval 0) h
  rw [charpoly_adjMatrix_zeroDivisorGraph_modXPowFour_three] at h0; norm_num at h0
/-- Refutation of Johnson–Sankar's energy lower bound at `p = 3`. -/
theorem energy_zeroDivisorGraph_modXPowFour_three_lt_johnson_bound :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour 3)).energy <
      (1 / 2 : ℝ) * ((3 : ℝ) ^ 5 + (3 : ℝ) ^ 4 - 4 * (3 : ℝ) ^ 3 + 3 * (3 : ℝ) ^ 2 -
        5 * (3 : ℝ) + 4) := by
  have hup := energy_zeroDivisorGraph_modXPowFour_upper_bound 3
  have hsqrt : Real.sqrt (9 * (3 : ℝ) ^ 4 - 12 * (3 : ℝ) ^ 3 - 6 * (3 : ℝ) ^ 2 + 15) < 20 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 20)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  norm_num at hup hsqrt ⊢; linarith
/-- Disproof of the universally quantified Johnson–Sankar energy lower bound over primes `p`. -/
theorem not_forall_prime_johnson_energy_bound : ¬ ∀ (p : ℕ) [Fact p.Prime],
    (1 / 2 : ℝ) * ((p : ℝ) ^ 5 + (p : ℝ) ^ 4 - 4 * (p : ℝ) ^ 3 + 3 * (p : ℝ) ^ 2 -
      5 * (p : ℝ) + 4) ≤ (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).energy :=
  fun hall ↦ (not_le_of_gt energy_zeroDivisorGraph_modXPowFour_three_lt_johnson_bound) (hall 3)
private lemma exists_ordered_triple (a b c : ℝ) : ∃ r₁ r₂ r₃ : ℝ, r₃ ≤ r₂ ∧ r₂ ≤ r₁ ∧
    (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
        (Polynomial.X - Polynomial.C c) =
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
        (Polynomial.X - Polynomial.C r₃) := by
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact ⟨c, b, a, hab, hbc, by ring⟩
    · rcases le_total a c with hac | hca
      exacts [⟨b, c, a, hac, hcb, by ring⟩, ⟨b, a, c, hca, hab, by ring⟩]
  · rcases le_total a c with hac | hca
    · exact ⟨c, a, b, hba, hac, by ring⟩
    · rcases le_total b c with hbc | hcb
      exacts [⟨a, c, b, hbc, hca, by ring⟩, ⟨a, b, c, hcb, hba, by ring⟩]
private lemma exists_ordered_roots_quotient (p : ℕ) [Fact p.Prime] {x₀ : ℝ}
    (hx₀_pos : 0 < x₀) (heval_neg : (cubicPolyModXPowFour p).eval x₀ < 0) :
    ∃ r₃ : ℝ, r₃ < 0 ∧
      (quotientMatrixModXPowFour p).charpolyEnergy = ((p : ℝ) ^ 2 - 3) - 2 * r₃ ∧
      (∀ a : ℝ, a < 0 → (cubicPolyModXPowFour p).eval a < 0 → a < r₃) ∧
      (∀ b : ℝ, b ≤ 0 → 0 < (cubicPolyModXPowFour p).eval b → r₃ < b) := by
  let hS := isHermitian_symmQuotientModXPowFour p
  obtain ⟨r₁, r₂, r₃, h32, h21, hprod_eq⟩ :=
    exists_ordered_triple (hS.eigenvalues 0) (hS.eigenvalues 1) (hS.eigenvalues 2)
  have hcp_cubic : cubicPolyModXPowFour p =
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
        (Polynomial.X - Polynomial.C r₃) := by
    rw [← charpoly_quotientMatrixModXPowFour, ← charpoly_symmQuotientModXPowFour, hS.charpoly_eq,
      Fin.prod_univ_three]; simpa only [RCLike.ofReal_real_eq_id, id_eq] using hprod_eq
  have h0_pos := eval_zero_cubicPolyModXPowFour_pos p; rw [hcp_cubic] at h0_pos heval_neg
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    at h0_pos heval_neg
  have hr₁_pos : 0 < r₁ := hx₀_pos.trans <| by
    by_contra hle; push Not at hle
    nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ x₀ - r₁) (by linarith : 0 ≤ x₀ - r₂))
      (by linarith : 0 ≤ x₀ - r₃)]
  have hr23_neg : r₂ * r₃ < 0 := by nlinarith
  have hr₃_neg : r₃ < 0 := by by_contra hnn; push Not at hnn; nlinarith
  have hr₂_pos : 0 < r₂ := by by_contra hnp; push Not at hnp; nlinarith
  have hcpQ : (quotientMatrixModXPowFour p).charpoly =
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
        (Polynomial.X - Polynomial.C r₃) := by rw [charpoly_quotientMatrixModXPowFour, hcp_cubic]
  have h12 : (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero r₁) (Polynomial.X_sub_C_ne_zero r₂)
  have hsum : r₁ + r₂ + r₃ = (p : ℝ) ^ 2 - 3 := by
    rw [← trace_quotientMatrixModXPowFour, Matrix.trace_eq_sum_roots_charpoly_of_splits
      (charpoly_quotientMatrixModXPowFour p ▸ splits_cubicPolyModXPowFour p),
      hcpQ, Polynomial.roots_mul (mul_ne_zero h12 (Polynomial.X_sub_C_ne_zero r₃)),
      Polynomial.roots_mul h12, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C]; simp [add_assoc]
  have hQE : (quotientMatrixModXPowFour p).charpolyEnergy = ((p : ℝ) ^ 2 - 3) - 2 * r₃ := by
    rw [Matrix.charpolyEnergy_eq_add_of_charpoly_eq_mul h12 (Polynomial.X_sub_C_ne_zero r₃) hcpQ,
      Matrix.sum_abs_roots_mul (Polynomial.X_sub_C_ne_zero r₁) (Polynomial.X_sub_C_ne_zero r₂),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    simp only [Multiset.map_singleton, Multiset.sum_singleton, abs_of_pos hr₁_pos,
      abs_of_pos hr₂_pos, abs_of_neg hr₃_neg]; linarith
  refine ⟨r₃, hr₃_neg, hQE, fun a ha hev ↦ ?_, fun b hb hev ↦ ?_⟩ <;>
    (rw [hcp_cubic] at hev; simp only [Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] at hev)
  · nlinarith [mul_pos_of_neg_of_neg (by linarith : a - r₁ < 0) (by linarith : a - r₂ < 0)]
  · nlinarith [mul_pos_of_neg_of_neg (by linarith : b - r₁ < 0) (by linarith : b - r₂ < 0)]
/-- Four-decimal enclosure `24.0868 < E(Γ(ModXPowFour 3)) < 24.0870`. -/
theorem energy_zeroDivisorGraph_modXPowFour_three_approx :
    (240868 / 10000 : ℝ) < (SimpleGraph.zeroDivisorGraph (ModXPowFour 3)).energy ∧
      (SimpleGraph.zeroDivisorGraph (ModXPowFour 3)).energy < (240870 / 10000 : ℝ) := by
  have heval4 : (cubicPolyModXPowFour 3).eval 4 < 0 := by rw [cubicPolyModXPowFour_def]; norm_num
  obtain ⟨r₃, -, hQE, hlo, hhi⟩ := exists_ordered_roots_quotient 3 (by norm_num) heval4
  have hr₃_lo := hlo (-60435 / 10000) (by norm_num) (by rw [cubicPolyModXPowFour_def]; norm_num)
  have hr₃_hi := hhi (-60434 / 10000) (by norm_num) (by rw [cubicPolyModXPowFour_def]; norm_num)
  rw [energy_zeroDivisorGraph_modXPowFour_eq 3, hQE]; exact ⟨by linarith, by linarith⟩
/-- Numerical enclosure `23.6997 ≤ E(Γ(ModXPowFour 3)) ≤ 25.1311`. -/
theorem energy_zeroDivisorGraph_modXPowFour_three_bounds :
    (236997 / 10000 : ℝ) ≤ (SimpleGraph.zeroDivisorGraph (ModXPowFour 3)).energy ∧
      (SimpleGraph.zeroDivisorGraph (ModXPowFour 3)).energy ≤ (251311 / 10000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := energy_zeroDivisorGraph_modXPowFour_three_approx
  exact ⟨by linarith, by linarith⟩
/-! ### 7. Non-Hyperenergeticity and Hypoenergeticity -/
private lemma sqrt_lt_of_pos_of_sq_gt {a b : ℝ} (hb : 0 < b) (h : a < b ^ 2) : Real.sqrt a < b := by
  rcases le_or_gt a 0 with ha | ha
  exacts [by rwa [Real.sqrt_eq_zero_of_nonpos ha],
    by rw [← Real.sqrt_sq hb.le]; exact Real.sqrt_lt_sqrt ha.le h]
/-- Energy inequality `E(Γ(ModXPowFour p)) < 2 * (p ^ 3 - 2)` for every prime `p`. -/
theorem energy_zeroDivisorGraph_modXPowFour_lt_two_mul_card_sub_one (p : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).energy < 2 * ((p : ℝ) ^ 3 - 2) := by
  have hup := energy_zeroDivisorGraph_modXPowFour_upper_bound p
  have hq : 0 ≤ (p : ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast (Fact.out : p.Prime).two_le)
  have hrhs_pos : 0 < 2 * (p : ℝ) ^ 3 - (p : ℝ) ^ 2 - 1 := by
    rw [show 2 * (p : ℝ) ^ 3 - (p : ℝ) ^ 2 - 1 =
      2 * ((p : ℝ) - 2) ^ 3 + 11 * ((p : ℝ) - 2) ^ 2 + 20 * ((p : ℝ) - 2) + 11 by ring]; positivity
  have hf_pos : 0 < 2 * ((p : ℝ) - 2) ^ 6 + 22 * ((p : ℝ) - 2) ^ 5 + 96 * ((p : ℝ) - 2) ^ 4 +
      212 * ((p : ℝ) - 2) ^ 3 + 252 * ((p : ℝ) - 2) ^ 2 + 160 * ((p : ℝ) - 2) + 41 := by positivity
  have hsqrt_lt : Real.sqrt (9 * (p : ℝ) ^ 4 - 12 * (p : ℝ) ^ 3 - 6 * (p : ℝ) ^ 2 + 15) <
      2 * (p : ℝ) ^ 3 - (p : ℝ) ^ 2 - 1 := sqrt_lt_of_pos_of_sq_gt hrhs_pos <| by
    linarith [show (2 * (p : ℝ) ^ 3 - (p : ℝ) ^ 2 - 1) ^ 2 -
        (9 * (p : ℝ) ^ 4 - 12 * (p : ℝ) ^ 3 - 6 * (p : ℝ) ^ 2 + 15) =
      2 * (2 * ((p : ℝ) - 2) ^ 6 + 22 * ((p : ℝ) - 2) ^ 5 + 96 * ((p : ℝ) - 2) ^ 4 +
        212 * ((p : ℝ) - 2) ^ 3 + 252 * ((p : ℝ) - 2) ^ 2 + 160 * ((p : ℝ) - 2) + 41) by ring]
  linarith
/-- For every prime `p`, `SimpleGraph.zeroDivisorGraph (ModXPowFour p)` is non-hyperenergetic. -/
theorem isNonHyperenergetic_zeroDivisorGraph_modXPowFour (p : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).IsNonHyperenergetic := by
  obtain ⟨-, -, -, hp8⟩ := prime_nat_bounds p
  rw [SimpleGraph.isNonHyperenergetic_iff_of_nonempty, card_nonZeroZeroDivisors_modXPowFour,
    Nat.cast_sub (by omega : 1 ≤ p ^ 3), Nat.cast_pow, Nat.cast_one]
  exact (energy_zeroDivisorGraph_modXPowFour_lt_two_mul_card_sub_one p).trans_eq (by ring)
/-- Energy inequality `E(Γ(ModXPowFour p)) < p ^ 3 - 1` for every prime `p ≥ 3`. -/
theorem energy_zeroDivisorGraph_modXPowFour_lt_card_of_three_le (p : ℕ) [Fact p.Prime]
    (hp : 3 ≤ p) : (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).energy < (p : ℝ) ^ 3 - 1 := by
  have hup := energy_zeroDivisorGraph_modXPowFour_upper_bound p
  have hr : 0 ≤ (p : ℝ) - 3 := sub_nonneg.mpr (by exact_mod_cast hp)
  have hrhs_pos : 0 < (p : ℝ) ^ 3 - (p : ℝ) ^ 2 + 2 := by
    rw [show (p : ℝ) ^ 3 - (p : ℝ) ^ 2 + 2 =
      ((p : ℝ) - 3) ^ 3 + 8 * ((p : ℝ) - 3) ^ 2 + 21 * ((p : ℝ) - 3) + 20 by ring]; positivity
  have hg_pos : 0 < ((p : ℝ) - 3) ^ 6 + 16 * ((p : ℝ) - 3) ^ 5 + 97 * ((p : ℝ) - 3) ^ 4 +
      280 * ((p : ℝ) - 3) ^ 3 + 389 * ((p : ℝ) - 3) ^ 2 + 228 * ((p : ℝ) - 3) + 34 := by positivity
  have hsqrt_lt : Real.sqrt (9 * (p : ℝ) ^ 4 - 12 * (p : ℝ) ^ 3 - 6 * (p : ℝ) ^ 2 + 15) <
      (p : ℝ) ^ 3 - (p : ℝ) ^ 2 + 2 := sqrt_lt_of_pos_of_sq_gt hrhs_pos <| by
    linarith [show ((p : ℝ) ^ 3 - (p : ℝ) ^ 2 + 2) ^ 2 -
        (9 * (p : ℝ) ^ 4 - 12 * (p : ℝ) ^ 3 - 6 * (p : ℝ) ^ 2 + 15) =
      ((p : ℝ) - 3) ^ 6 + 16 * ((p : ℝ) - 3) ^ 5 + 97 * ((p : ℝ) - 3) ^ 4 +
        280 * ((p : ℝ) - 3) ^ 3 + 389 * ((p : ℝ) - 3) ^ 2 + 228 * ((p : ℝ) - 3) + 34 by ring]
  linarith
/-- For every prime `p ≥ 3`, `SimpleGraph.zeroDivisorGraph (ModXPowFour p)` is hypoenergetic. -/
theorem isHypoenergetic_zeroDivisorGraph_modXPowFour_of_three_le (p : ℕ) [Fact p.Prime]
    (hp : 3 ≤ p) : (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).IsHypoenergetic := by
  obtain ⟨-, -, -, hp8⟩ := prime_nat_bounds p
  rw [SimpleGraph.isHypoenergetic_iff, card_nonZeroZeroDivisors_modXPowFour,
    Nat.cast_sub (by omega : 1 ≤ p ^ 3), Nat.cast_pow, Nat.cast_one]
  exact energy_zeroDivisorGraph_modXPowFour_lt_card_of_three_le p hp
/-- For every prime `p` (including `p = 2`), `SimpleGraph.zeroDivisorGraph (ModXPowFour p)` is
hypoenergetic. -/
theorem isHypoenergetic_zeroDivisorGraph_modXPowFour (p : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).IsHypoenergetic := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le; by_cases hp3 : 3 ≤ p
  · exact isHypoenergetic_zeroDivisorGraph_modXPowFour_of_three_le p hp3
  · obtain rfl : p = 2 := by omega
    have heval1 : (cubicPolyModXPowFour 2).eval 1 < 0 := by rw [cubicPolyModXPowFour_def]; norm_num
    obtain ⟨r₃, -, hQE, hlo, -⟩ := exists_ordered_roots_quotient 2 zero_lt_one heval1
    have hr₃_lo := hlo (-5 / 2) (by norm_num) (by rw [cubicPolyModXPowFour_def]; norm_num)
    rw [SimpleGraph.isHypoenergetic_iff, card_nonZeroZeroDivisors_modXPowFour,
      energy_zeroDivisorGraph_modXPowFour_eq 2, hQE]; norm_num; linarith
end Papers.arxiv_2401_02554
