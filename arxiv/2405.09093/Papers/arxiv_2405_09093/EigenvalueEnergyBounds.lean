module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saieed Akbari, Irena M. Jovanović, Johnny
   Lim, "Line graphs and Nordhaus-Gaddum-type bounds for self-loop graphs", arXiv:2405.09093,
   https://arxiv.org/abs/2405.09093. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum
public import Papers.arxiv_2405_09093.Defs

import PaperLib.Combinatorics.SpectralGraph.Hofmeister
import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
import PaperLib.Combinatorics.TopologicalIndex.Irregularity
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Eigenvalue Shift Bounds and Energy Lower Bounds for Self-Loop Graphs

Eigenvalue shift inequalities, spectral-radius upper and lower bounds, and Gutman self-loop graph
energy lower bounds under standard Lean axioms from `arXiv:2405.09093` (*Line graphs and
Nordhaus-Gaddum-type bounds for self-loop graphs*, by Saieed Akbari, Irena M. Jovanović, and
Johnny Lim).

## Main declarations

- **Courant–Weyl self-loop eigenvalue shifts & maximum-degree bound**:
  `adjEigenvalues_le_withLoops`, `adjEigenvalues_withLoops_le_add_one`,
  `adjEigenvalues_withLoops_bounds`, `adjEigenvalues_withLoops_of_ncard_eq_zero`,
  `adjEigenvalues_withLoops_empty`, `adjEigenvalues_withLoops_of_ncard_eq_card`,
  `adjEigenvalues_withLoops_univ`, `adjSpectralRadius_le_selfLoopSpectralRadius`,
  `selfLoopSpectralRadius_le_adjSpectralRadius_add_one`,
  `selfLoopSpectralRadius_of_ncard_eq_zero`, `selfLoopSpectralRadius_of_ncard_eq_card`,
  `selfLoopSpectralRadius_univ`, `selfLoopSpectralRadius_le_maxDegree_add_one`.
- **Stanley's spectral-radius inequalities**: `adjSpectralRadius_le_stanley`,
  `selfLoopSpectralRadius_le_stanley_add_one`.
- **Average-degree plus loop-density bound & `(k, k + 1)`-bidegreed attainment**:
  `avgDegree_add_loopDensity_le_selfLoopSpectralRadius`,
  `Connected.avgDegree_add_loopDensity_le_selfLoopSpectralRadius`,
  `selfLoopSpectralRadius_eq_of_bidegreed`, `Connected.selfLoopSpectralRadius_eq_of_bidegreed`.
- **Self-loop energy lower bounds & `(K_n)_S` attainment**:
  `two_mul_selfLoopSpectralRadius_sub_le_selfLoopEnergy_of_nonempty`,
  `two_mul_selfLoopSpectralRadius_sub_le_selfLoopEnergy`,
  `selfLoopEnergy_top_eq_two_mul_selfLoopSpectralRadius_sub`,
  `four_mul_card_edgeFinset_div_le_selfLoopEnergy_unconditional`,
  `four_mul_card_edgeFinset_div_le_selfLoopEnergy`,
  `Connected.four_mul_card_edgeFinset_div_le_selfLoopEnergy`.
- **Degree-regularity characterizations, Smith's theorem & regular complete multipartite energy**:
  `avgDegree_le_adjSpectralRadius_and_le_maxDegree`,
  `avgDegree_eq_adjSpectralRadius_iff_isRegular`,
  `Connected.adjSpectralRadius_eq_maxDegree_iff_isRegular`,
  `card_pos_adjEigenvalues_eq_one_iff_induce_support`,
  `energy_eq_two_mul_adjSpectralRadius_of_isCompleteMultipartite`,
  `energy_le_selfLoopEnergy_of_isRegular_isCompleteMultipartite`,
  `energy_completeEquipartiteGraph_le_selfLoopEnergy`.
- **Non-clique loop sets & general complete multipartite energy comparison**:
  `induce_eq_top_iff_isClique`, `two_mul_selfLoopSpectralRadius_le_selfLoopEnergy_of_not_isClique`,
  `two_mul_selfLoopSpectralRadius_le_selfLoopEnergy_of_induce_ne_top`,
  `energy_le_selfLoopEnergy_of_isCompleteMultipartite_of_not_isClique`,
  `energy_le_selfLoopEnergy_of_isCompleteMultipartite_of_induce_ne_top`.
- **Intended-domain non-vacuity witnesses**:
  `selfLoopSpectralRadius_pathGraph_four_endpoints`,
  `energy_le_selfLoopEnergy_completeBipartite_two_three`.

## Source correspondence

Corresponds to `main5.5_accepted_ver_May2024.tex`, Section 3
(`\label{Sec3}`, lines 587–780):
- Theorem 3.1: `adjEigenvalues_le_withLoops`,
  `adjEigenvalues_withLoops_le_add_one`, `adjEigenvalues_withLoops_bounds`,
  `adjEigenvalues_withLoops_of_ncard_eq_zero`, `adjEigenvalues_withLoops_empty`,
  `adjEigenvalues_withLoops_of_ncard_eq_card`, `adjEigenvalues_withLoops_univ`,
  `adjSpectralRadius_le_selfLoopSpectralRadius`,
  `selfLoopSpectralRadius_le_adjSpectralRadius_add_one`,
  `selfLoopSpectralRadius_of_ncard_eq_zero`, `selfLoopSpectralRadius_of_ncard_eq_card`,
  `selfLoopSpectralRadius_univ`.
- Remark 3.2: `selfLoopSpectralRadius_le_maxDegree_add_one`.
- Corollary 3.3: `adjSpectralRadius_le_stanley`,
  `selfLoopSpectralRadius_le_stanley_add_one`.
- Theorem 3.4: `avgDegree_add_loopDensity_le_selfLoopSpectralRadius`,
  `Connected.avgDegree_add_loopDensity_le_selfLoopSpectralRadius`,
  `selfLoopSpectralRadius_eq_of_bidegreed`, `Connected.selfLoopSpectralRadius_eq_of_bidegreed`.
- Theorem 3.5:
  `two_mul_selfLoopSpectralRadius_sub_le_selfLoopEnergy_of_nonempty`,
  `two_mul_selfLoopSpectralRadius_sub_le_selfLoopEnergy`,
  `selfLoopEnergy_top_eq_two_mul_selfLoopSpectralRadius_sub`.
- Corollary 3.6:
  `four_mul_card_edgeFinset_div_le_selfLoopEnergy_unconditional`,
  `four_mul_card_edgeFinset_div_le_selfLoopEnergy`,
  `Connected.four_mul_card_edgeFinset_div_le_selfLoopEnergy`.
- Theorem 3.7: `avgDegree_le_adjSpectralRadius_and_le_maxDegree`,
  `avgDegree_eq_adjSpectralRadius_iff_isRegular`,
  `Connected.adjSpectralRadius_eq_maxDegree_iff_isRegular`.
- Theorem 3.8: `card_pos_adjEigenvalues_eq_one_iff_induce_support`.
- Corollary 3.9:
  `energy_eq_two_mul_adjSpectralRadius_of_isCompleteMultipartite`,
  `energy_le_selfLoopEnergy_of_isRegular_isCompleteMultipartite`,
  `energy_completeEquipartiteGraph_le_selfLoopEnergy`.
- Theorem 3.10: `induce_eq_top_iff_isClique`,
  `two_mul_selfLoopSpectralRadius_le_selfLoopEnergy_of_not_isClique`,
  `two_mul_selfLoopSpectralRadius_le_selfLoopEnergy_of_induce_ne_top`.
- Corollary 3.11: `energy_le_selfLoopEnergy_of_isCompleteMultipartite_of_not_isClique`,
  `energy_le_selfLoopEnergy_of_isCompleteMultipartite_of_induce_ne_top`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2405_09093

/-! ### 1. Courant–Weyl Eigenvalue Shift Bounds and Maximum-Degree Corollary -/

section EigenvalueShiftBounds

private lemma eigenvalues₀_congr_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  subst h; rfl

private lemma diagonal_indicator_eigenvalues₀_mem_unit {V : Type*} [Fintype V] [DecidableEq V]
    (S : Set V) (j : Fin (Fintype.card V)) :
    let d : V → ℝ := S.indicator fun _ ↦ (1 : ℝ)
    0 ≤ (Matrix.isHermitian_diagonal d).eigenvalues₀ j ∧
      (Matrix.isHermitian_diagonal d).eigenvalues₀ j ≤ 1 := by
  intro d
  let hD : (Matrix.diagonal d).IsHermitian := Matrix.isHermitian_diagonal d
  let k : V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) j
  have heig : hD.eigenvalues k = hD.eigenvalues₀ j := hD.eigenvalues_apply_equivOfCardEq j
  have hb_ne : (⇑(hD.eigenvectorBasis k) : V → ℝ) ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hD.eigenvectorBasis.orthonormal.ne_zero k)
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hb_ne
  have hmul := congrFun (hD.mulVec_eigenvectorBasis k) v
  simp only [Matrix.mulVec_diagonal, Pi.smul_apply, RCLike.real_smul_eq_coe_mul,
    RCLike.ofReal_real_eq_id, id_eq] at hmul
  have hdv : hD.eigenvalues₀ j = d v := by
    rw [← heig]
    exact mul_right_cancel₀ hv hmul.symm
  rw [hdv]
  dsimp only [d]
  by_cases hvS : v ∈ S
  · simp [Set.indicator_of_mem hvS]
  · simp [Set.indicator_of_notMem hvS]

/-- Attaching self-loops at any subset `S : Set V` does not decrease any sorted adjacency
eigenvalue: `λ_i(G) ≤ λ_i(G_S)` for all `i`. -/
theorem adjEigenvalues_le_withLoops {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) (i : Fin (Fintype.card V)) :
    G.adjEigenvalues i ≤ (G.withLoops S).adjEigenvalues i := by
  let d : V → ℝ := S.indicator fun _ ↦ (1 : ℝ)
  have hA : (G.adjMatrix ℝ).IsHermitian := G.isHermitian_adjMatrix_real
  have hD : (Matrix.diagonal d).IsHermitian := Matrix.isHermitian_diagonal d
  have hmat : (G.withLoops S).adjMatrix ℝ = G.adjMatrix ℝ + Matrix.diagonal d := by
    rw [G.adjMatrix_withLoops S ℝ, add_comm]
  have heq : (G.withLoops S).adjEigenvalues = (hA.add hD).eigenvalues₀ := by
    rw [LoopedGraph.adjEigenvalues_def]
    exact eigenvalues₀_congr_eq (G.withLoops S).isHermitian_adjMatrix_real (hA.add hD) hmat
  have hweyl := weyl_le_eigenvalues₀_add hA hD (le_rfl : i ≤ i)
  have hnn : 0 ≤ hD.eigenvalues₀ ⟨i.1 + Fintype.card V - 1 - i.1, by omega⟩ :=
    (diagonal_indicator_eigenvalues₀_mem_unit S _).1
  rw [heq, SimpleGraph.adjEigenvalues_def]
  linarith

/-- Attaching self-loops at any subset `S : Set V` increases each sorted adjacency eigenvalue by at
most `1`: `λ_i(G_S) ≤ λ_i(G) + 1` for all `i`. -/
theorem adjEigenvalues_withLoops_le_add_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) (i : Fin (Fintype.card V)) :
    (G.withLoops S).adjEigenvalues i ≤ G.adjEigenvalues i + 1 := by
  let d : V → ℝ := S.indicator fun _ ↦ (1 : ℝ)
  have hA : (G.adjMatrix ℝ).IsHermitian := G.isHermitian_adjMatrix_real
  have hD : (Matrix.diagonal d).IsHermitian := Matrix.isHermitian_diagonal d
  have hmat : (G.withLoops S).adjMatrix ℝ = G.adjMatrix ℝ + Matrix.diagonal d := by
    rw [G.adjMatrix_withLoops S ℝ, add_comm]
  have heq : (G.withLoops S).adjEigenvalues = (hA.add hD).eigenvalues₀ := by
    rw [LoopedGraph.adjEigenvalues_def]
    exact eigenvalues₀_congr_eq (G.withLoops S).isHermitian_adjMatrix_real (hA.add hD) hmat
  have hweyl := weyl_eigenvalues₀_add_le hA hD (le_rfl : i ≤ i)
  have hle1 : hD.eigenvalues₀ ⟨i.1 - i.1, by omega⟩ ≤ 1 :=
    (diagonal_indicator_eigenvalues₀_mem_unit S _).2
  rw [heq, SimpleGraph.adjEigenvalues_def]
  linarith

/-- Combined two-sided Courant–Weyl sandwich for the eigenvalues of `G.withLoops S`:
`λ_i(G) ≤ λ_i(G_S) ≤ λ_i(G) + 1` for every `i`. -/
theorem adjEigenvalues_withLoops_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) (i : Fin (Fintype.card V)) :
    G.adjEigenvalues i ≤ (G.withLoops S).adjEigenvalues i ∧
      (G.withLoops S).adjEigenvalues i ≤ G.adjEigenvalues i + 1 :=
  ⟨adjEigenvalues_le_withLoops G S i, adjEigenvalues_withLoops_le_add_one G S i⟩

/-- When `S.ncard = 0`, the lower eigenvalue bound is attained at every index:
`λ_i(G_S) = λ_i(G)`. -/
theorem adjEigenvalues_withLoops_of_ncard_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Set V} (hS : S.ncard = 0)
    (i : Fin (Fintype.card V)) :
    (G.withLoops S).adjEigenvalues i = G.adjEigenvalues i := by
  have hsum : ∑ j : Fin (Fintype.card V), G.adjEigenvalues j =
      ∑ j : Fin (Fintype.card V), (G.withLoops S).adjEigenvalues j := by
    rw [G.sum_adjEigenvalues_eq_zero, sum_adjEigenvalues_withLoops, hS, Nat.cast_zero]
  exact ((Finset.sum_eq_sum_iff_of_le fun j _ ↦ adjEigenvalues_le_withLoops G S j).mp hsum
    i (Finset.mem_univ i)).symm

/-- Attaching no self-loops (`S = ∅`) leaves every sorted adjacency eigenvalue unchanged. -/
@[simp]
theorem adjEigenvalues_withLoops_empty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (Fintype.card V)) :
    (G.withLoops ∅).adjEigenvalues i = G.adjEigenvalues i :=
  adjEigenvalues_withLoops_of_ncard_eq_zero G (Set.ncard_empty V) i

/-- When `S.ncard = Fintype.card V`, the upper eigenvalue bound is attained at every index:
`λ_i(G_S) = λ_i(G) + 1`. -/
theorem adjEigenvalues_withLoops_of_ncard_eq_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Set V} (hS : S.ncard = Fintype.card V)
    (i : Fin (Fintype.card V)) :
    (G.withLoops S).adjEigenvalues i = G.adjEigenvalues i + 1 := by
  have hsum : ∑ j : Fin (Fintype.card V), (G.withLoops S).adjEigenvalues j =
      ∑ j : Fin (Fintype.card V), (G.adjEigenvalues j + 1) := by
    rw [sum_adjEigenvalues_withLoops, hS, Finset.sum_add_distrib, G.sum_adjEigenvalues_eq_zero,
      zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact (Finset.sum_eq_sum_iff_of_le fun j _ ↦ adjEigenvalues_withLoops_le_add_one G S j).mp hsum
    i (Finset.mem_univ i)

/-- Attaching self-loops at all vertices (`S = Set.univ`) shifts every sorted adjacency eigenvalue
upward by `1`. -/
@[simp]
theorem adjEigenvalues_withLoops_univ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (Fintype.card V)) :
    (G.withLoops Set.univ).adjEigenvalues i = G.adjEigenvalues i + 1 :=
  adjEigenvalues_withLoops_of_ncard_eq_card G
    (by rw [Set.ncard_univ, Nat.card_eq_fintype_card]) i

/-- Attaching self-loops at `S` does not decrease the adjacency spectral radius:
`ρ(G) ≤ ρ(G_S)`. -/
theorem adjSpectralRadius_le_selfLoopSpectralRadius {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) :
    G.adjSpectralRadius ≤ selfLoopSpectralRadius G S := by
  classical
  rcases isEmpty_or_nonempty V with _ | _
  · simp
  · rw [G.adjSpectralRadius_eq_adjEigenvalues_zero, selfLoopSpectralRadius_eq_adjEigenvalues_zero]
    exact adjEigenvalues_le_withLoops G S _

/-- Attaching self-loops at `S` increases the adjacency spectral radius by at most `1`:
`ρ(G_S) ≤ ρ(G) + 1`. -/
theorem selfLoopSpectralRadius_le_adjSpectralRadius_add_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) :
    selfLoopSpectralRadius G S ≤ G.adjSpectralRadius + 1 := by
  classical
  rcases isEmpty_or_nonempty V with _ | _
  · simp
  · rw [G.adjSpectralRadius_eq_adjEigenvalues_zero, selfLoopSpectralRadius_eq_adjEigenvalues_zero]
    exact adjEigenvalues_withLoops_le_add_one G S _

/-- When `S.ncard = 0`, `selfLoopSpectralRadius G S` equals `G.adjSpectralRadius`. -/
theorem selfLoopSpectralRadius_of_ncard_eq_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Set V} (hS : S.ncard = 0) :
    selfLoopSpectralRadius G S = G.adjSpectralRadius := by
  have hempty : S = ∅ := (Set.ncard_eq_zero (s := S)).mp hS
  subst hempty; exact selfLoopSpectralRadius_empty G

/-- On a nonempty finite vertex type, when `S.ncard = Fintype.card V`,
`selfLoopSpectralRadius G S = G.adjSpectralRadius + 1`. -/
theorem selfLoopSpectralRadius_of_ncard_eq_card {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Set V} (hS : S.ncard = Fintype.card V) :
    selfLoopSpectralRadius G S = G.adjSpectralRadius + 1 := by
  classical
  rw [selfLoopSpectralRadius_eq_adjEigenvalues_zero, G.adjSpectralRadius_eq_adjEigenvalues_zero,
    adjEigenvalues_withLoops_of_ncard_eq_card G hS]

/-- On a nonempty finite vertex type, attaching a self-loop at every vertex shifts the spectral
radius upward by `1`. -/
@[simp]
theorem selfLoopSpectralRadius_univ {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    selfLoopSpectralRadius G Set.univ = G.adjSpectralRadius + 1 :=
  selfLoopSpectralRadius_of_ncard_eq_card G (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])

/-- Maximum-degree upper bound for the spectral radius of a self-loop graph:
`ρ(G_S) ≤ Δ(G) + 1`. -/
theorem selfLoopSpectralRadius_le_maxDegree_add_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) :
    selfLoopSpectralRadius G S ≤ (G.maxDegree : ℝ) + 1 := by
  linarith [selfLoopSpectralRadius_le_adjSpectralRadius_add_one G S,
    G.adjSpectralRadius_le_maxDegree]

end EigenvalueShiftBounds

/-! ### 2. Stanley's Spectral-Radius Inequalities -/

section StanleyInequality

/-- **Stanley's inequality** (1987) for a finite simple graph `G` with `m` edges:
`ρ(G) ≤ (-1 + √(1 + 8 m)) / 2`. -/
theorem adjSpectralRadius_le_stanley {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjSpectralRadius ≤ (-1 + Real.sqrt (1 + 8 * (G.edgeFinset.card : ℝ))) / 2 := by
  have h := G.adjSpectralRadius_le_hongShuFang (r := 0) (fun _ ↦ Nat.zero_le _)
  have hrad : (((0 : ℕ) : ℝ) + 1) ^ 2 +
      4 * (2 * (G.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) * ((0 : ℕ) : ℝ)) =
      1 + 8 * (G.edgeFinset.card : ℝ) := by
    push_cast; ring
  rw [hrad] at h
  linarith [show (((0 : ℕ) : ℝ) - 1) = -1 by norm_num]

/-- Self-loop analogue of Stanley's inequality for `G.withLoops S` on a graph `G` with `m` edges:
`ρ(G_S) ≤ (1 + √(1 + 8 m)) / 2`. -/
theorem selfLoopSpectralRadius_le_stanley_add_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) :
    selfLoopSpectralRadius G S ≤ (1 + Real.sqrt (1 + 8 * (G.edgeFinset.card : ℝ))) / 2 := by
  linarith [selfLoopSpectralRadius_le_adjSpectralRadius_add_one G S, adjSpectralRadius_le_stanley G]

end StanleyInequality

/-! ### 3. Average-Degree Plus Loop-Density Bound and Bidegreed Attainment -/

section AverageDegreeAndBidegreed

private lemma adjMatrix_withLoops_mulVec_ones_apply {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) (u : V) :
    ((G.withLoops S).adjMatrix ℝ *ᵥ (fun _ ↦ (1 : ℝ))) u =
      (G.degree u : ℝ) + S.indicator (fun _ ↦ (1 : ℝ)) u := by
  classical
  rw [G.adjMatrix_withLoops S ℝ, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal]
  have hrow : (G.adjMatrix ℝ *ᵥ (fun _ : V ↦ (1 : ℝ))) u = (G.degree u : ℝ) := by simp
  rw [hrow]; ring

private lemma sum_indicator_ones_eq_ncard {V : Type*} [Fintype V] (S : Set V) :
    ∑ u : V, S.indicator (fun _ ↦ (1 : ℝ)) u = (S.ncard : ℝ) := by
  classical
  have hind : ∑ u : V, S.indicator (fun _ ↦ (1 : ℝ)) u =
      ∑ u : V, if u ∈ S then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun u _ ↦ Set.indicator_apply S _ u
  have hcard : (Finset.univ.filter (· ∈ S)).card = S.ncard := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext u; simp
  rw [hind, Finset.sum_boole, hcard]

private lemma ones_dotProduct_adjMatrix_withLoops_mulVec_ones {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) :
    (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ ((G.withLoops S).adjMatrix ℝ *ᵥ (fun _ ↦ (1 : ℝ))) =
      2 * (G.edgeFinset.card : ℝ) + (S.ncard : ℝ) := by
  simp only [dotProduct, one_mul, adjMatrix_withLoops_mulVec_ones_apply G S,
    Finset.sum_add_distrib, sum_indicator_ones_eq_ncard]
  have hdeg : ∑ u : V, (G.degree u : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hdeg]

/-- On any nonempty finite vertex type, the spectral radius of `G.withLoops S` is bounded below by
the sum of the average degree `2 |E(G)| / |V|` and the loop density `|S| / |V|`. -/
theorem avgDegree_add_loopDensity_le_selfLoopSpectralRadius {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) :
    2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) +
      (S.ncard : ℝ) / (Fintype.card V : ℝ) ≤ selfLoopSpectralRadius G S := by
  let c : V → ℝ := fun _ ↦ 1
  have hc : c ≠ 0 := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact Function.ne_iff.mpr ⟨v₀, one_ne_zero⟩
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine le_selfLoopSpectralRadius_of_dotProduct_mulVec hc ?_
  have hcc : c ⬝ᵥ c = (Fintype.card V : ℝ) := by simp [c, dotProduct]
  rw [hcc, ones_dotProduct_adjMatrix_withLoops_mulVec_ones G S, add_mul,
    div_mul_cancel₀ _ hn_ne, div_mul_cancel₀ _ hn_ne]

/-- Connected-graph specialization of the average-degree plus loop-density lower bound:
`2 |E(G)| / |V| + |S| / |V| ≤ ρ(G_S)`. -/
theorem Connected.avgDegree_add_loopDensity_le_selfLoopSpectralRadius {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (S : Set V) :
    2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) +
      (S.ncard : ℝ) / (Fintype.card V : ℝ) ≤ selfLoopSpectralRadius G S := by
  let _ : Nonempty V := hG.nonempty
  exact Papers.arxiv_2405_09093.avgDegree_add_loopDensity_le_selfLoopSpectralRadius G S

/-- If every vertex in `S` has degree `k` in `G` and every vertex outside `S` has degree `k + 1` in
`G`, then every row of `(G.withLoops S).adjMatrix ℝ` sums to `k + 1`, so
`selfLoopSpectralRadius G S = k + 1 = 2 |E(G)| / |V| + |S| / |V|`. -/
theorem selfLoopSpectralRadius_eq_of_bidegreed {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) {k : ℕ}
    (hS : ∀ v ∈ S, G.degree v = k) (hSc : ∀ v ∉ S, G.degree v = k + 1) :
    selfLoopSpectralRadius G S = (k : ℝ) + 1 ∧
      selfLoopSpectralRadius G S =
        2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) +
          (S.ncard : ℝ) / (Fintype.card V : ℝ) := by
  have hrow : ∀ u : V,
      ((G.withLoops S).adjMatrix ℝ *ᵥ (fun _ ↦ (1 : ℝ))) u = (k : ℝ) + 1 := fun u ↦ by
    rw [adjMatrix_withLoops_mulVec_ones_apply G S u]
    by_cases hu : u ∈ S
    · rw [hS u hu, Set.indicator_of_mem hu]
    · rw [hSc u hu, Set.indicator_of_notMem hu, Nat.cast_add, Nat.cast_one, add_zero]
  have heig : (G.withLoops S).adjMatrix ℝ *ᵥ (fun _ ↦ (1 : ℝ)) =
      ((k : ℝ) + 1) • (fun _ ↦ (1 : ℝ)) := by
    ext u; simp [hrow u]
  have hρ : selfLoopSpectralRadius G S = (k : ℝ) + 1 := by
    rw [selfLoopSpectralRadius_def, loopedSpectralRadius_def]
    exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
      (adjMatrix_loopedGraph_nonneg (G.withLoops S)) (fun _ ↦ zero_lt_one) heig
  have htot := ones_dotProduct_adjMatrix_withLoops_mulVec_ones G S
  simp only [dotProduct, one_mul, hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htot
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have havg : 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) +
      (S.ncard : ℝ) / (Fintype.card V : ℝ) = (k : ℝ) + 1 := by
    rw [← add_div, ← htot, mul_div_cancel_left₀ _ hn_ne]
  exact ⟨hρ, hρ.trans havg.symm⟩

/-- Connected `(k, k + 1)`-bidegreed equality attainment for `selfLoopSpectralRadius G S`. -/
theorem Connected.selfLoopSpectralRadius_eq_of_bidegreed {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (S : Set V) {k : ℕ}
    (hS : ∀ v ∈ S, G.degree v = k) (hSc : ∀ v ∉ S, G.degree v = k + 1) :
    selfLoopSpectralRadius G S =
      2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) +
        (S.ncard : ℝ) / (Fintype.card V : ℝ) := by
  let _ : Nonempty V := hG.nonempty
  exact (Papers.arxiv_2405_09093.selfLoopSpectralRadius_eq_of_bidegreed G S hS hSc).2

end AverageDegreeAndBidegreed

/-! ### 4. Spectral-Radius and Edge-Density Lower Bounds for Self-Loop Energy -/

section SelfLoopEnergyBounds

private lemma two_mul_sum_le_sum_abs_of_sum_eq_zero {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hsum : ∑ i : ι, x i = 0) (T : Finset ι) :
    2 * ∑ i ∈ T, x i ≤ ∑ i : ι, |x i| := by
  classical
  have hsplit_x : (∑ i ∈ T, x i) + (∑ i ∈ Tᶜ, x i) = 0 := by
    rwa [Finset.sum_add_sum_compl]
  have hsplit_abs : (∑ i ∈ T, |x i|) + (∑ i ∈ Tᶜ, |x i|) = ∑ i : ι, |x i| :=
    Finset.sum_add_sum_compl T fun i ↦ |x i|
  have h1 : ∑ i ∈ T, x i ≤ ∑ i ∈ T, |x i| := Finset.sum_le_sum fun i _ ↦ le_abs_self (x i)
  have h2 : ∑ i ∈ Tᶜ, (-x i) ≤ ∑ i ∈ Tᶜ, |x i| := Finset.sum_le_sum fun i _ ↦ neg_le_abs (x i)
  rw [Finset.sum_neg_distrib] at h2
  linarith

private lemma sum_abs_eq_two_mul_sum_of_sum_eq_zero {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hsum : ∑ i : ι, x i = 0) (T : Finset ι)
    (hpos : ∀ i ∈ T, 0 ≤ x i) (hneg : ∀ i ∉ T, x i ≤ 0) :
    ∑ i : ι, |x i| = 2 * ∑ i ∈ T, x i := by
  classical
  have hsplit_x : (∑ i ∈ T, x i) + (∑ i ∈ Tᶜ, x i) = 0 := by
    rwa [Finset.sum_add_sum_compl]
  have hsplit_abs : ∑ i : ι, |x i| = (∑ i ∈ T, |x i|) + (∑ i ∈ Tᶜ, |x i|) :=
    (Finset.sum_add_sum_compl T fun i ↦ |x i|).symm
  have h1 : ∑ i ∈ T, |x i| = ∑ i ∈ T, x i :=
    Finset.sum_congr rfl fun i hi ↦ abs_of_nonneg (hpos i hi)
  have h2 : ∑ i ∈ Tᶜ, |x i| = -∑ i ∈ Tᶜ, x i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ abs_of_nonpos (hneg i (Finset.mem_compl.mp hi))
  linarith

private lemma sum_shifted_adjEigenvalues_withLoops_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) (S : Set V) :
    ∑ i : Fin (Fintype.card V),
      ((G.withLoops S).adjEigenvalues i - (S.ncard : ℝ) / (Fintype.card V : ℝ)) = 0 := by
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib, sum_adjEigenvalues_withLoops, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hn_ne, sub_self]

/-- On any nonempty finite vertex type, the Gutman self-loop energy satisfies
`2 ρ(G_S) - 2 |S| / |V| ≤ E(G_S)`. -/
theorem two_mul_selfLoopSpectralRadius_sub_le_selfLoopEnergy_of_nonempty {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) (S : Set V) :
    2 * selfLoopSpectralRadius G S - 2 * (S.ncard : ℝ) / (Fintype.card V : ℝ) ≤
      G.selfLoopEnergy S := by
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have h := two_mul_sum_le_sum_abs_of_sum_eq_zero
    (sum_shifted_adjEigenvalues_withLoops_eq_zero G S) {i₀}
  rw [Finset.sum_singleton] at h
  rw [SimpleGraph.selfLoopEnergy_def, LoopedGraph.energy_def, G.loopSet_withLoops,
    selfLoopSpectralRadius_eq_adjEigenvalues_zero]
  change 2 * (G.withLoops S).adjEigenvalues i₀ - 2 * (S.ncard : ℝ) / (Fintype.card V : ℝ) ≤ _
  linarith [mul_div_assoc (2 : ℝ) (S.ncard : ℝ) (Fintype.card V : ℝ)]

/-- For any finite simple graph `G` of order `n ≥ 2` and loop subset `S`,
`2 ρ(G_S) - 2 |S| / n ≤ E(G_S)`. -/
theorem two_mul_selfLoopSpectralRadius_sub_le_selfLoopEnergy {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (S : Set V) (hn : 2 ≤ Fintype.card V) :
    2 * selfLoopSpectralRadius G S - 2 * (S.ncard : ℝ) / (Fintype.card V : ℝ) ≤
      G.selfLoopEnergy S := by
  let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact two_mul_selfLoopSpectralRadius_sub_le_selfLoopEnergy_of_nonempty G S

/-- Equality attainment on complete self-loop graphs `(K_n)_S`: for `2 ≤ Fintype.card V` and every
`S : Set V`, `E((K_n)_S) = 2 ρ((K_n)_S) - 2 |S| / n`. -/
theorem selfLoopEnergy_top_eq_two_mul_selfLoopSpectralRadius_sub {V : Type*} [Fintype V]
    [DecidableEq V] (S : Set V) (hn : 2 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).selfLoopEnergy S =
      2 * selfLoopSpectralRadius (⊤ : SimpleGraph V) S -
        2 * (S.ncard : ℝ) / (Fintype.card V : ℝ) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have h0_ge : (S.ncard : ℝ) / (Fintype.card V : ℝ) ≤
      ((⊤ : SimpleGraph V).withLoops S).adjEigenvalues i₀ := by
    rw [← selfLoopSpectralRadius_eq_adjEigenvalues_zero]
    have havg := avgDegree_add_loopDensity_le_selfLoopSpectralRadius (⊤ : SimpleGraph V) S
    have hnn : 0 ≤ 2 * ((⊤ : SimpleGraph V).edgeFinset.card : ℝ) / (Fintype.card V : ℝ) := by
      positivity
    linarith
  have htail_le : ∀ i : Fin (Fintype.card V), i ∉ ({i₀} : Finset _) →
      ((⊤ : SimpleGraph V).withLoops S).adjEigenvalues i ≤
        (S.ncard : ℝ) / (Fintype.card V : ℝ) := by
    intro i hi
    have hi_ne : i.1 ≠ 0 := fun h0 ↦ hi (Finset.mem_singleton.mpr (Fin.ext h0))
    have htop_i : (⊤ : SimpleGraph V).adjEigenvalues i = -1 := by
      rw [← adjEigenvalues_withLoops_empty (⊤ : SimpleGraph V) i,
        adjEigenvalues_top_withLoops_empty i]
      simp [hi_ne]
    have hle0 : ((⊤ : SimpleGraph V).withLoops S).adjEigenvalues i ≤ 0 := by
      linarith [adjEigenvalues_withLoops_le_add_one (⊤ : SimpleGraph V) S i, htop_i]
    exact hle0.trans (by positivity)
  have heq := sum_abs_eq_two_mul_sum_of_sum_eq_zero
    (sum_shifted_adjEigenvalues_withLoops_eq_zero (⊤ : SimpleGraph V) S) {i₀}
    (fun i hi ↦ by rw [Finset.mem_singleton.mp hi]; linarith)
    (fun i hi ↦ sub_nonpos.mpr (htail_le i hi))
  rw [Finset.sum_singleton] at heq
  rw [SimpleGraph.selfLoopEnergy_def, LoopedGraph.energy_def,
    (⊤ : SimpleGraph V).loopSet_withLoops, selfLoopSpectralRadius_eq_adjEigenvalues_zero]
  change ∑ i : Fin (Fintype.card V), _ = 2 * ((⊤ : SimpleGraph V).withLoops S).adjEigenvalues i₀ -
    2 * (S.ncard : ℝ) / (Fintype.card V : ℝ)
  linarith [mul_div_assoc (2 : ℝ) (S.ncard : ℝ) (Fintype.card V : ℝ)]

/-- Unconditional edge-density lower bound on Gutman self-loop energy: for every finite simple
graph `G` and loop subset `S`, `4 |E(G)| / |V| ≤ E(G_S)`. -/
theorem four_mul_card_edgeFinset_div_le_selfLoopEnergy_unconditional {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) :
    4 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ≤ G.selfLoopEnergy S := by
  rcases isEmpty_or_nonempty V with _ | _
  · simp only [Fintype.card_eq_zero, Nat.cast_zero, div_zero]
    exact (G.withLoops S).energy_nonneg
  · have h1 := avgDegree_add_loopDensity_le_selfLoopSpectralRadius G S
    have h2 := two_mul_selfLoopSpectralRadius_sub_le_selfLoopEnergy_of_nonempty G S
    linarith [show 2 * (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) +
      (S.ncard : ℝ) / (Fintype.card V : ℝ)) - 2 * (S.ncard : ℝ) / (Fintype.card V : ℝ) =
      4 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) by ring]

/-- For any finite simple graph `G` of order `n ≥ 2` and loop subset `S`,
`4 |E(G)| / n ≤ E(G_S)`. -/
theorem four_mul_card_edgeFinset_div_le_selfLoopEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) (hn : 2 ≤ Fintype.card V) :
    4 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ≤ G.selfLoopEnergy S := by
  let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h1 := avgDegree_add_loopDensity_le_selfLoopSpectralRadius G S
  have h2 := two_mul_selfLoopSpectralRadius_sub_le_selfLoopEnergy G S hn
  linarith [show 2 * (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) +
    (S.ncard : ℝ) / (Fintype.card V : ℝ)) - 2 * (S.ncard : ℝ) / (Fintype.card V : ℝ) =
    4 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) by ring]

/-- Connected-graph edge-density lower bound on Gutman self-loop energy for order `n ≥ 2`:
`4 |E(G)| / n ≤ E(G_S)`. -/
theorem Connected.four_mul_card_edgeFinset_div_le_selfLoopEnergy {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (S : Set V)
    (hn : 2 ≤ Fintype.card V) :
    4 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ≤ G.selfLoopEnergy S := by
  have h1 := Connected.avgDegree_add_loopDensity_le_selfLoopSpectralRadius hG S
  have h2 := two_mul_selfLoopSpectralRadius_sub_le_selfLoopEnergy G S hn
  linarith [show 2 * (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) +
    (S.ncard : ℝ) / (Fintype.card V : ℝ)) - 2 * (S.ncard : ℝ) / (Fintype.card V : ℝ) =
    4 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) by ring]

end SelfLoopEnergyBounds

/-! ### 5. Regularity, Smith's Theorem, and Regular Complete Multipartite Energy Comparison -/

section RegularCompleteMultipartite

/-- On a nonempty finite vertex type, the adjacency spectral radius lies between the average degree
`2 |E(G)| / |V|` and the maximum degree `Δ(G)`. -/
theorem avgDegree_le_adjSpectralRadius_and_le_maxDegree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ≤ G.adjSpectralRadius ∧
      G.adjSpectralRadius ≤ (G.maxDegree : ℝ) := by
  refine ⟨?_, G.adjSpectralRadius_le_maxDegree⟩
  have hdeg : (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [← hdeg]
  exact G.avgDegree_le_adjSpectralRadius

/-- On a nonempty finite vertex type, the average degree `2 |E(G)| / |V|` equals
`G.adjSpectralRadius` if and only if `G` is regular. -/
theorem avgDegree_eq_adjSpectralRadius_iff_isRegular {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) = G.adjSpectralRadius ↔ G.IsRegular := by
  rw [← G.averageDegree_def]
  constructor
  · intro h
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hzag : G.firstZagrebIndex ≤ (Fintype.card V : ℝ) * G.averageDegree ^ 2 := by
      rw [G.firstZagrebIndex_eq_sum_degree_sq, h]
      exact G.sum_sq_degree_le_card_mul_adjSpectralRadius_sq
    have hvar_mul := G.card_mul_degreeVariance_eq_firstZagrebIndex_sub
    have hvar_nn := G.degreeVariance_nonneg
    have hvar0 : G.degreeVariance = 0 := by
      have hle : (Fintype.card V : ℝ) * G.degreeVariance ≤ 0 := by linarith
      exact le_antisymm (nonpos_of_mul_nonpos_right hle hn_pos) hvar_nn
    exact G.degreeVariance_eq_zero_iff_isRegular.mp hvar0
  · intro hreg
    obtain ⟨d, hd⟩ := G.isRegular_iff.mp hreg
    rw [hd.averageDegree_eq, hd.adjSpectralRadius_eq]

/-- For a connected finite simple graph `G`, `G.adjSpectralRadius = G.maxDegree` if and only if
`G` is regular. -/
theorem Connected.adjSpectralRadius_eq_maxDegree_iff_isRegular {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    G.adjSpectralRadius = (G.maxDegree : ℝ) ↔ G.IsRegular := by
  have : Nonempty V := hG.nonempty
  constructor
  · intro hρ
    obtain ⟨x, hx_pos, -, heig⟩ := hG.exists_pos_unit_eigenvector_adjSpectralRadius
    obtain ⟨u₀, -, hmax⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
    have hx_u0_pos : 0 < x u₀ := hx_pos u₀
    have hstep : ∀ u : V, x u = x u₀ →
        G.degree u = G.maxDegree ∧ ∀ v : V, G.Adj u v → x v = x u₀ := by
      intro u hxu
      have hrow := congrFun heig u
      simp only [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, hρ, hxu] at hrow
      have hsum_le : ∑ v ∈ G.neighborFinset u, x v ≤ (G.degree u : ℝ) * x u₀ := by
        calc
          ∑ v ∈ G.neighborFinset u, x v ≤ ∑ _v ∈ G.neighborFinset u, x u₀ :=
            Finset.sum_le_sum fun v _ ↦ hmax v (Finset.mem_univ v)
          _ = (G.degree u : ℝ) * x u₀ := by
            rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
      have hdeg_le : (G.degree u : ℝ) * x u₀ ≤ (G.maxDegree : ℝ) * x u₀ :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (G.degree_le_maxDegree u)) hx_u0_pos.le
      have hdeg_eq_real : (G.degree u : ℝ) = (G.maxDegree : ℝ) :=
        mul_right_cancel₀ hx_u0_pos.ne' (le_antisymm hdeg_le (by linarith))
      have hdiff_zero : ∑ v ∈ G.neighborFinset u, (x u₀ - x v) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul,
          hrow, hdeg_eq_real, sub_self]
      have hnbr_eq := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦
        sub_nonneg.mpr (hmax v (Finset.mem_univ v))).mp hdiff_zero
      exact ⟨Nat.cast_injective hdeg_eq_real, fun v huv ↦
        (sub_eq_zero.mp (hnbr_eq v ((G.mem_neighborFinset u v).mpr huv))).symm⟩
    have hwalk : ∀ {a b : V}, G.Walk a b → x a = x u₀ → x b = x u₀ := by
      intro a b p
      induction p with
      | nil => exact id
      | cons hab _ ih => exact fun hxa ↦ ih ((hstep _ hxa).2 _ hab)
    have hall_eq : ∀ w : V, x w = x u₀ := fun w ↦ hwalk (hG u₀ w).some rfl
    exact G.isRegular_iff.mpr ⟨G.maxDegree, fun w ↦ (hstep w (hall_eq w)).1⟩
  · intro hreg
    obtain ⟨d, hd⟩ := G.isRegular_iff.mp hreg
    obtain ⟨w, hw⟩ := G.exists_maximal_degree_vertex
    rw [hd.adjSpectralRadius_eq, hw, hd w]

/-- **Smith's theorem**: a finite simple graph `G` has exactly one positive adjacency eigenvalue if
and only if its non-isolated vertices (`G.support`) are nonempty and induce a complete multipartite
subgraph. -/
theorem card_pos_adjEigenvalues_eq_one_iff_induce_support {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Finset.univ.filter fun i ↦ 0 < G.adjEigenvalues i).card = 1 ↔
      G.support.Nonempty ∧ (G.induce G.support).IsCompleteMultipartite :=
  G.card_pos_adjEigenvalues_eq_one_iff

private lemma energy_eq_two_mul_adjSpectralRadius_of_card_pos_le_one {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : (Finset.univ.filter fun i ↦ 0 < G.adjEigenvalues i).card ≤ 1) :
    G.energy = 2 * G.adjSpectralRadius := by
  rcases isEmpty_or_nonempty V with _ | _
  · rw [SimpleGraph.energy_def, G.adjSpectralRadius_isEmpty, mul_zero]
    have h0 : Fintype.card V = 0 := Fintype.card_eq_zero
    exact Finset.sum_eq_zero fun i _ ↦ Fin.elim0 (h0 ▸ i)
  · let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
    have h0_nn : 0 ≤ G.adjEigenvalues i₀ := by
      rw [← G.adjSpectralRadius_eq_adjEigenvalues_zero]
      exact G.adjSpectralRadius_nonneg
    have htail : ∀ i : Fin (Fintype.card V), i ∉ ({i₀} : Finset _) → G.adjEigenvalues i ≤ 0 := by
      intro i hi
      by_contra hpos; push Not at hpos
      have hi_ne : i₀ ≠ i := fun heq ↦ hi (Finset.mem_singleton.mpr heq.symm)
      have h0_pos : 0 < G.adjEigenvalues i₀ :=
        lt_of_lt_of_le hpos (G.adjEigenvalues_antitone (Fin.zero_le i))
      have hsub : ({i₀, i} : Finset (Fin (Fintype.card V))) ⊆
          Finset.univ.filter fun j ↦ 0 < G.adjEigenvalues j := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_pos⟩
        · rw [Finset.mem_singleton.mp hj']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
      have htwo : 2 ≤ (Finset.univ.filter fun j ↦ 0 < G.adjEigenvalues j).card := by
        simpa [Finset.card_pair hi_ne] using Finset.card_le_card hsub
      omega
    have heq := sum_abs_eq_two_mul_sum_of_sum_eq_zero G.sum_adjEigenvalues_eq_zero {i₀}
      (fun i hi ↦ (Finset.mem_singleton.mp hi) ▸ h0_nn) htail
    rw [Finset.sum_singleton] at heq
    rw [SimpleGraph.energy_def, G.adjSpectralRadius_eq_adjEigenvalues_zero]
    exact heq

private lemma isCompleteMultipartite_induce {V : Type*} {G : SimpleGraph V}
    (hcm : G.IsCompleteMultipartite) (U : Set V) :
    (G.induce U).IsCompleteMultipartite :=
  (G.induce U).isCompleteMultipartite_iff_forall.mpr fun _ _ _ hab hbc ↦
    (G.isCompleteMultipartite_iff_forall.mp hcm) hab hbc

/-- Every finite complete multipartite graph `G` satisfies `E(G) = 2 ρ(G)`. -/
theorem energy_eq_two_mul_adjSpectralRadius_of_isCompleteMultipartite {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hcm : G.IsCompleteMultipartite) :
    G.energy = 2 * G.adjSpectralRadius := by
  by_cases hbot : G = ⊥
  · subst hbot
    rw [SimpleGraph.energy_bot, SimpleGraph.adjSpectralRadius_bot, mul_zero]
  · have hsupp : G.support.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      refine hbot ?_
      ext u v
      simp only [SimpleGraph.bot_adj]
      exact ⟨fun huv ↦ False.elim (Set.eq_empty_iff_forall_notMem.mp hemp u ⟨v, huv⟩), False.elim⟩
    have hcard : (Finset.univ.filter fun i ↦ 0 < G.adjEigenvalues i).card = 1 :=
      G.card_pos_adjEigenvalues_eq_one_iff.mpr ⟨hsupp, isCompleteMultipartite_induce hcm G.support⟩
    exact energy_eq_two_mul_adjSpectralRadius_of_card_pos_le_one hcard.le

/-- Attaching self-loops at any vertex subset `S` of a regular complete multipartite graph `G`
never decreases its energy: `E(G) ≤ E(G_S)`. -/
theorem energy_le_selfLoopEnergy_of_isRegular_isCompleteMultipartite {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegular)
    (hcm : G.IsCompleteMultipartite) (S : Set V) :
    G.energy ≤ G.selfLoopEnergy S := by
  rcases isEmpty_or_nonempty V with _ | _
  · rw [SimpleGraph.energy_def]
    have h0 : Fintype.card V = 0 := Fintype.card_eq_zero
    rw [Finset.sum_eq_zero fun i _ ↦ Fin.elim0 (h0 ▸ i)]
    exact (G.withLoops S).energy_nonneg
  · have he := energy_eq_two_mul_adjSpectralRadius_of_isCompleteMultipartite hcm
    have hρ := (avgDegree_eq_adjSpectralRadius_iff_isRegular G).mpr hreg
    have hbound := four_mul_card_edgeFinset_div_le_selfLoopEnergy_unconditional G S
    linarith [show 2 * (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) =
      4 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) by ring]

/-- Specialization to canonical complete equipartite graphs `K_{k × p}`: for all `k, p : ℕ` and
every loop subset `S`, `E(K_{k × p}) ≤ E((K_{k × p})_S)`. -/
theorem energy_completeEquipartiteGraph_le_selfLoopEnergy (k p : ℕ)
    (S : Set (Fin k × Fin p)) :
    (SimpleGraph.completeEquipartiteGraph k p).energy ≤
      (SimpleGraph.completeEquipartiteGraph k p).selfLoopEnergy S := by
  have hreg : (SimpleGraph.completeEquipartiteGraph k p).IsRegular :=
    (SimpleGraph.isRegularOfDegree_completeEquipartiteGraph k p).isRegular
  have hcm : (SimpleGraph.completeEquipartiteGraph k p).IsCompleteMultipartite :=
    (SimpleGraph.completeEquipartiteGraph k p).isCompleteMultipartite_iff_forall.mpr
      fun a b c hab hbc ↦ by simp_all [SimpleGraph.completeEquipartiteGraph]
  exact energy_le_selfLoopEnergy_of_isRegular_isCompleteMultipartite hreg hcm S

end RegularCompleteMultipartite

/-! ### 6. Non-Clique Loop Sets and General Complete Multipartite Energy Comparison -/

section NonCliqueLoopSets

/-- The induced subgraph `G.induce S` is the complete graph `⊤` if and only if `S` is a clique in
`G`. -/
theorem induce_eq_top_iff_isClique {V : Type*} (G : SimpleGraph V) (S : Set V) :
    G.induce S = ⊤ ↔ G.IsClique S := by
  constructor
  · intro htop u hu v hv huv
    have hadj : (⊤ : SimpleGraph ↥S).Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
      (SimpleGraph.top_adj _ _).mpr (Subtype.coe_ne_coe.mp huv)
    rwa [← htop] at hadj
  · intro hcl
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, SimpleGraph.top_adj,
      ne_eq, Subtype.mk.injEq]
    exact ⟨fun h ↦ G.ne_of_adj h, fun hne ↦ hcl hu hv hne⟩

/-- For any finite simple graph `G` of order `n ≥ 4` and loop subset `S` with `1 ≤ |S| ≤ n / 2`
that is not a clique in `G`, the Gutman self-loop energy satisfies `2 ρ(G_S) ≤ E(G_S)`. -/
theorem two_mul_selfLoopSpectralRadius_le_selfLoopEnergy_of_not_isClique {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) {S : Set V} (hn : 4 ≤ Fintype.card V)
    (hσ₁ : 1 ≤ S.ncard) (hσ₂ : (S.ncard : ℝ) ≤ (Fintype.card V : ℝ) / 2)
    (hS : ¬ G.IsClique S) :
    2 * selfLoopSpectralRadius G S ≤ G.selfLoopEnergy S := by
  have hσ_pos : (0 : ℝ) < (S.ncard : ℝ) := Nat.cast_pos.mpr hσ₁
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by linarith [hσ_pos, hσ₂]
  have hdiv_le : 2 * (S.ncard : ℝ) / (Fintype.card V : ℝ) ≤ 1 :=
    (div_le_one hn_pos).mpr (by linarith [hσ₂])
  have hnot_cl : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ¬ G.Adj u v := by
    rw [SimpleGraph.isClique_iff, Set.Pairwise] at hS
    push Not at hS
    exact hS
  obtain ⟨u, huS, v, hvS, huv_ne, hnadj⟩ := hnot_cl
  let f : Fin 2 ↪ V :=
    { toFun := ![u, v]
      inj' := fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> simp_all }
  have hf0 : f 0 = u := rfl
  have hf1 : f 1 = v := rfl
  have hH_mat : (loopedComap (G.withLoops S) f).adjMatrix ℝ = 1 := by
    ext a b
    fin_cases a <;> fin_cases b
    · change (loopedComap (G.withLoops S) f).adjMatrix ℝ 0 0 = 1
      exact LoopedGraph.adjMatrix_apply_of_adj
        (by rw [loopedComap_adj, hf0, G.withLoops_adj_self]; exact huS)
    · change (loopedComap (G.withLoops S) f).adjMatrix ℝ 0 1 = 0
      exact LoopedGraph.adjMatrix_apply_of_not_adj
        (by rw [loopedComap_adj, hf0, hf1, G.withLoops_adj_of_ne S huv_ne]; exact hnadj)
    · change (loopedComap (G.withLoops S) f).adjMatrix ℝ 1 0 = 0
      exact LoopedGraph.adjMatrix_apply_of_not_adj
        (by rw [loopedComap_adj, hf1, hf0, G.withLoops_adj_of_ne S huv_ne.symm]
            exact fun h ↦ hnadj h.symm)
    · change (loopedComap (G.withLoops S) f).adjMatrix ℝ 1 1 = 1
      exact LoopedGraph.adjMatrix_apply_of_adj
        (by rw [loopedComap_adj, hf1, G.withLoops_adj_self]; exact hvS)
  have hH_eig : ∀ j : Fin (Fintype.card (Fin 2)),
      (loopedComap (G.withLoops S) f).adjEigenvalues j = 1 := by
    intro j
    have hmem : (loopedComap (G.withLoops S) f).adjEigenvalues j ∈
        (((loopedComap (G.withLoops S) f).adjMatrix ℝ).charpoly).roots := by
      rw [(loopedComap (G.withLoops S) f).roots_charpoly_adjMatrix_real]
      exact Multiset.mem_map.mpr ⟨j, Finset.mem_val.mpr (Finset.mem_univ j), rfl⟩
    rw [hH_mat, Matrix.charpoly_one, Fintype.card_fin, Polynomial.roots_pow,
      show (1 : ℝ[X]) = Polynomial.C 1 from rfl, Polynomial.roots_X_sub_C,
      Multiset.nsmul_singleton] at hmem
    exact (Multiset.mem_replicate.mp hmem).2
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let i₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
  let i₁ : Fin (Fintype.card V) := ⟨1, by omega⟩
  have h1_le : 1 ≤ (G.withLoops S).adjEigenvalues i₁ := by
    have hint := (interlacing_submatrix_loopedGraph (G.withLoops S) f ⟨1, by decide⟩).2
    rw [hH_eig] at hint
    exact hint
  have hsum := two_mul_sum_le_sum_abs_of_sum_eq_zero
    (sum_shifted_adjEigenvalues_withLoops_eq_zero G S) {i₀, i₁}
  have hpair : i₀ ≠ i₁ := by simp [i₀, i₁]
  rw [Finset.sum_pair hpair] at hsum
  rw [SimpleGraph.selfLoopEnergy_def, LoopedGraph.energy_def, G.loopSet_withLoops,
    selfLoopSpectralRadius_eq_adjEigenvalues_zero]
  change 2 * (G.withLoops S).adjEigenvalues i₀ ≤ _
  linarith [show (G.withLoops S).adjEigenvalues i₀ - (S.ncard : ℝ) / (Fintype.card V : ℝ) +
      ((G.withLoops S).adjEigenvalues i₁ - (S.ncard : ℝ) / (Fintype.card V : ℝ)) =
      (G.withLoops S).adjEigenvalues i₀ + (G.withLoops S).adjEigenvalues i₁ -
        2 * (S.ncard : ℝ) / (Fintype.card V : ℝ) by ring]

/-- Induced-subgraph formulation of
`two_mul_selfLoopSpectralRadius_le_selfLoopEnergy_of_not_isClique` assuming `G.induce S ≠ ⊤`. -/
theorem two_mul_selfLoopSpectralRadius_le_selfLoopEnergy_of_induce_ne_top {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) {S : Set V} (hn : 4 ≤ Fintype.card V)
    (hσ₁ : 1 ≤ S.ncard) (hσ₂ : (S.ncard : ℝ) ≤ (Fintype.card V : ℝ) / 2)
    (hS : G.induce S ≠ ⊤) :
    2 * selfLoopSpectralRadius G S ≤ G.selfLoopEnergy S :=
  two_mul_selfLoopSpectralRadius_le_selfLoopEnergy_of_not_isClique G hn hσ₁ hσ₂
    (mt (induce_eq_top_iff_isClique G S).mpr hS)

/-- For any complete multipartite graph `G` of order `n ≥ 4` and non-clique loop subset `S` with
`1 ≤ |S| ≤ n / 2`, `E(G) ≤ E(G_S)`. -/
theorem energy_le_selfLoopEnergy_of_isCompleteMultipartite_of_not_isClique {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hcm : G.IsCompleteMultipartite)
    {S : Set V} (hn : 4 ≤ Fintype.card V) (hσ₁ : 1 ≤ S.ncard)
    (hσ₂ : (S.ncard : ℝ) ≤ (Fintype.card V : ℝ) / 2) (hS : ¬ G.IsClique S) :
    G.energy ≤ G.selfLoopEnergy S := by
  have he := energy_eq_two_mul_adjSpectralRadius_of_isCompleteMultipartite hcm
  have hρ := adjSpectralRadius_le_selfLoopSpectralRadius G S
  have hE := two_mul_selfLoopSpectralRadius_le_selfLoopEnergy_of_not_isClique G hn hσ₁ hσ₂ hS
  linarith

/-- Induced-subgraph formulation of
`energy_le_selfLoopEnergy_of_isCompleteMultipartite_of_not_isClique` assuming `G.induce S ≠ ⊤`. -/
theorem energy_le_selfLoopEnergy_of_isCompleteMultipartite_of_induce_ne_top {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hcm : G.IsCompleteMultipartite)
    {S : Set V} (hn : 4 ≤ Fintype.card V) (hσ₁ : 1 ≤ S.ncard)
    (hσ₂ : (S.ncard : ℝ) ≤ (Fintype.card V : ℝ) / 2) (hS : G.induce S ≠ ⊤) :
    G.energy ≤ G.selfLoopEnergy S :=
  energy_le_selfLoopEnergy_of_isCompleteMultipartite_of_not_isClique hcm hn hσ₁ hσ₂
    (mt (induce_eq_top_iff_isClique G S).mpr hS)

end NonCliqueLoopSets

/-! ### 7. Concrete Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

/-- Intended-domain `(1, 2)`-bidegreed connected witness on the `4`-vertex path `pathGraph 4` with
self-loops attached at its two endpoints `{0, 3}`: `ρ((P_4)_{{0, 3}}) = 2`. -/
theorem selfLoopSpectralRadius_pathGraph_four_endpoints :
    selfLoopSpectralRadius (SimpleGraph.pathGraph 4) ({0, 3} : Set (Fin 4)) = 2 := by
  have hS : ∀ v ∈ ({0, 3} : Set (Fin 4)), (SimpleGraph.pathGraph 4).degree v = 1 := by
    intro v hv
    rcases hv with rfl | rfl <;> decide
  have hSc : ∀ v ∉ ({0, 3} : Set (Fin 4)), (SimpleGraph.pathGraph 4).degree v = 1 + 1 := by
    intro v hv
    fin_cases v
    · exact absurd (Or.inl rfl) hv
    · decide
    · decide
    · exact absurd (Or.inr rfl) hv
  have h := (selfLoopSpectralRadius_eq_of_bidegreed (SimpleGraph.pathGraph 4)
    ({0, 3} : Set (Fin 4)) hS hSc).1
  norm_num at h ⊢
  exact h

/-- Intended-domain witness on the irregular complete bipartite graph `K_{2, 3}`
(`completeMultipartiteGraphFin ![2, 3]`, order `5 ≥ 4`) with two non-adjacent loop vertices in the
first part (`|S| = 2 ≤ 5 / 2`): `K_{2, 3}` is not regular, `S` is not a clique, and
`E(K_{2, 3}) ≤ E((K_{2, 3})_S)`. -/
theorem energy_le_selfLoopEnergy_completeBipartite_two_three :
    let G := SimpleGraph.completeMultipartiteGraphFin ![2, 3]
    let u₀ : Σ i : Fin 2, Fin (![2, 3] i) := ⟨0, ⟨0, by decide⟩⟩
    let u₁ : Σ i : Fin 2, Fin (![2, 3] i) := ⟨0, ⟨1, by decide⟩⟩
    let S : Set (Σ i : Fin 2, Fin (![2, 3] i)) := {u₀, u₁}
    ¬ G.IsRegular ∧ ¬ G.IsClique S ∧ G.energy ≤ G.selfLoopEnergy S := by
  intro G u₀ u₁ S
  let v₀ : Σ i : Fin 2, Fin (![2, 3] i) := ⟨1, ⟨0, by decide⟩⟩
  have hnot_reg : ¬ G.IsRegular := by
    rintro ⟨d, hd⟩
    have hd0 : G.degree u₀ = 3 := by
      rw [SimpleGraph.degree_completeMultipartiteGraphFin]
      decide
    have hd1 : G.degree v₀ = 2 := by
      rw [SimpleGraph.degree_completeMultipartiteGraphFin]
      decide
    have h1 := hd u₀
    have h2 := hd v₀
    omega
  have hnot_cl : ¬ G.IsClique S := by
    intro hcl
    have hadj := hcl (Or.inl rfl) (Or.inr rfl) (by decide : u₀ ≠ u₁)
    exact hadj rfl
  have hcm : G.IsCompleteMultipartite :=
    SimpleGraph.completeMultipartiteGraph.isCompleteMultipartite _
  have hcardV : Fintype.card (Σ i : Fin 2, Fin (![2, 3] i)) = 5 := by decide
  have hcardS : S.ncard = 2 := by
    dsimp only [S]
    rw [Set.ncard_pair (by decide : u₀ ≠ u₁)]
  refine ⟨hnot_reg, hnot_cl,
    energy_le_selfLoopEnergy_of_isCompleteMultipartite_of_not_isClique hcm
      (by rw [hcardV]; decide) (by rw [hcardS]; decide)
      (by rw [hcardS, hcardV]; norm_num) hnot_cl⟩

end Witnesses

end Papers.arxiv_2405_09093
