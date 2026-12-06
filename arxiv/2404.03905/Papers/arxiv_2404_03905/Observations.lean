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

public import PaperLib.Combinatorics.SimpleGraph.Energetic
public import Papers.arxiv_2404_03905.SecondarySpectrum
public import Papers.arxiv_2404_03905.Spectrum

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Borderenergetic Comparisons, Unary-Operation Observations, and Benchmark $A_\alpha$-Energies

Borderenergetic comparison theorems, common $2p$-vertex spectral cardinalities, exact adjacency
spectra and energies of $K_{p,p}$, $K_{3,3}$, $C_4$, $C_5$, and $C_6$, the $A_\alpha$-equienergetic,
$A_\alpha$-borderenergetic, and high-$\alpha$ $A_\alpha$-hyperenergetic results on unary graph
operations, and exact closed-form $A_\alpha$-energies for all compiled benchmark rows in Najiya V K
and Chithra A V (`arXiv:2404.03905v1`) under standard Lean axioms.

## Main declarations

- **Borderenergetic comparisons**: `isConvexAdjBorderenergeticAt_zero_of_isBorderenergetic`,
  `isConvexAdjBorderenergetic_of_isBorderenergetic`,
  `IsRegularOfDegree.isConvexAdjBorderenergeticAt_of_isBorderenergetic`,
  `IsRegularOfDegree.isConvexAdjBorderenergeticForAll_of_isBorderenergetic`.
- **$2p$-vertex spectral counts & benchmark spectra ($K_{p,p}, K_{3,3}, C_4, C_6, C_5$)**:
  `card_six_unary_operations`, `convexAdjEnergy_top_sum_self`,
  `extendedBipartiteDoubleGraph_top_eq_completeBipartiteGraph`,
  `isRegularOfDegree_completeBipartiteGraph_same`, `adjSpectrum_completeBipartiteGraph_same`,
  `energy_completeBipartiteGraph_same`, `isRegularOfDegree_completeBipartiteGraph_three`,
  `adjSpectrum_completeBipartiteGraph_three`, `energy_completeBipartiteGraph_three`,
  `cycleGraphFourIsoCompleteBipartite`, `isRegularOfDegree_cycleGraph_four`,
  `adjSpectrum_cycleGraph_four`, `energy_cycleGraph_four`,
  `cycleGraphSixIsoBipartiteDoubleCoverTop`, `isRegularOfDegree_cycleGraph_six`,
  `adjSpectrum_cycleGraph_six`, `energy_cycleGraph_six`, `isRegularOfDegree_cycleGraph_five`,
  `adjCharpoly_cycleGraph_five`, `adjSpectrum_cycleGraph_five`, `energy_cycleGraph_five`.
- **Equienergetic, borderenergetic, and hyperenergetic unary operations**:
  `areConvexAdjEquienergeticAt_doubleShadowGraph_bipartiteDoubleCover`,
  `areConvexAdjEquienergetic_doubleShadowGraph_bipartiteDoubleCover`,
  `energy_closedShadowGraph_completeBipartiteGraph_same`,
  `isConvexAdjBorderenergeticAt_closedShadowGraph_completeBipartiteGraph`,
  `isConvexAdjBorderenergeticForAll_closedShadowGraph_completeBipartiteGraph`,
  `isConvexAdjBorderenergeticAt_closedShadowGraph_cycleGraph_four`,
  `isConvexAdjBorderenergeticForAll_closedShadowGraph_cycleGraph_four`,
  `isConvexAdjBorderenergeticAt_closedShadowGraph_cycleGraph_six`,
  `isConvexAdjBorderenergeticForAll_closedShadowGraph_cycleGraph_six`,
  `isConvexAdjBorderenergeticAt_closedShadowGraph_completeBipartite_three`,
  `isConvexAdjBorderenergeticForAll_closedShadowGraph_completeBipartite_three`,
  `areConvexAdjEquienergeticAt_closedShadowGraph_cycleSix_completeBipartiteThree`,
  `areConvexAdjEquienergeticAt_extendedBipartiteDouble_doubleShadow_cycleGraph_six`,
  `areConvexAdjEquienergeticAt_extendedBipartiteDouble_bipartiteDouble_cycleSix`,
  `isConvexAdjHyperenergeticAt_splittingGraph_of_mem_Ico`,
  `isConvexAdjHyperenergeticAt_splittingGraph_of_ge_threshold`,
  `isConvexAdjHyperenergetic_splittingGraph`,
  `isConvexAdjHyperenergeticAt_splittingGraph_cycleGraph_four`,
  `isConvexAdjHyperenergeticAt_splittingGraph_cycleGraph_four_nineTenths`.
- **Closed-form benchmark $A_\alpha$-energies**: `convexAdjEnergy_top_fin_eight`,
  `convexAdjEnergy_top_fin_ten`, `convexAdjEnergy_top_fin_twelve`, and closed-form theorems for
  `splittingGraph`, `closedSplittingGraph`, `closedShadowGraph`, `extendedBipartiteDoubleGraph`,
  `doubleShadowGraph`, and `bipartiteDoubleCover` on $C_4$, $C_5$, $C_6$, and $K_{3,3}$.

## Source correspondence

Corresponds to `unary.tex` (`arXiv:2404.03905v1`), Section 1
(line 125) and Section 4 (lines 1000–1063).

## Formalization Notes

In `unary.tex` (Section 4), the first bullet omits the standing
regularity hypothesis needed for $\alpha \ne 0$ when comparing $D_2(G)$ and $D(G)$, and the sixth
bullet claims $\mathrm{Spl}(G)$ is hyperenergetic for $\alpha \ge 0.3$ from the Section 3.3
discriminant typo; we prove both the general regular high-$\alpha$ threshold theorem and the
sufficient interval $\alpha \in [3/5, 1)$ for $\mathrm{Spl}(C_4)$.
See `README.md#formalization-notes`.
-/

public section

open Matrix Polynomial SimpleGraph

namespace Papers.arxiv_2404_03905

/-- Computable decidability of adjacency on `completeBipartiteGraph U W`. -/
scoped instance instDecidableRelCompleteBipartiteGraphAdj {U W : Type*} :
    DecidableRel (completeBipartiteGraph U W).Adj := fun u v ↦
  inferInstanceAs (Decidable ((u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)))

/-! ### 1. Borderenergetic Comparison Theorems -/

section BorderenergeticComparison

/-- Every borderenergetic finite simple graph is $A_\alpha$-borderenergetic at $\alpha = 0$. -/
theorem isConvexAdjBorderenergeticAt_zero_of_isBorderenergetic {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.IsBorderenergetic) :
    IsConvexAdjBorderenergeticAt G 0 := by
  obtain ⟨hcard, hen⟩ := G.isBorderenergetic_iff.mp h
  have : Nonempty V := Fintype.card_pos_iff.mp hcard
  rw [isConvexAdjBorderenergeticAt_iff, convexAdjEnergy_zero, convexAdjEnergy_zero, hen,
    SimpleGraph.energy_top_of_nonempty]

/-- Every borderenergetic finite simple graph is $A_\alpha$-borderenergetic (at $\alpha = 0$). -/
theorem isConvexAdjBorderenergetic_of_isBorderenergetic {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.IsBorderenergetic) :
    IsConvexAdjBorderenergetic G := by
  rw [isConvexAdjBorderenergetic_iff]
  exact ⟨0, ⟨le_rfl, zero_lt_one⟩, (isConvexAdjBorderenergeticAt_iff G 0).mp
    (isConvexAdjBorderenergeticAt_zero_of_isBorderenergetic h)⟩

/-- Every $r$-regular borderenergetic finite simple graph is $A_\alpha$-borderenergetic at every
$\alpha \in \mathbb{R}$. -/
theorem IsRegularOfDegree.isConvexAdjBorderenergeticAt_of_isBorderenergetic {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hb : G.IsBorderenergetic) (α : ℝ) :
    IsConvexAdjBorderenergeticAt G α := by
  obtain ⟨hcard, hen⟩ := G.isBorderenergetic_iff.mp hb
  have : Nonempty V := Fintype.card_pos_iff.mp hcard
  rw [isConvexAdjBorderenergeticAt_iff, IsRegularOfDegree.convexAdjEnergy_eq_abs hreg α, hen,
    convexAdjEnergy_top_abs α]; ring

/-- Every $r$-regular borderenergetic finite simple graph is $A_\alpha$-borderenergetic for all
$\alpha \in [0, 1)$. -/
theorem IsRegularOfDegree.isConvexAdjBorderenergeticForAll_of_isBorderenergetic {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hb : G.IsBorderenergetic) :
    IsConvexAdjBorderenergeticForAll G := by
  rw [isConvexAdjBorderenergeticForAll_iff]
  exact fun α _ ↦ (isConvexAdjBorderenergeticAt_iff G α).mp
    (IsRegularOfDegree.isConvexAdjBorderenergeticAt_of_isBorderenergetic hreg hb α)

end BorderenergeticComparison

/-! ### 2. $2p$-Vertex Spectral Cardinalities and Shared Helpers -/

section VertexCountsAndHelpers

private lemma sum_adjEigenvalues_eq_roots_map {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℝ → ℝ) :
    (∑ i : Fin (Fintype.card V), f (G.adjEigenvalues i)) =
      (((G.adjMatrix ℝ).charpoly.roots).map f).sum := by
  rw [G.roots_charpoly_adjMatrix_real, Multiset.map_map, Finset.sum_eq_multiset_sum]; rfl

private lemma roots_sum_pair_rep (f : ℝ → ℝ) (a b : ℝ) (k : ℕ) :
    (({a, b} + Multiset.replicate k 0 : Multiset ℝ).map f).sum = f a + f b + (k : ℝ) * f 0 := by
  simp [Multiset.insert_eq_cons, nsmul_eq_mul]; ring

private lemma roots_sum_five (f : ℝ → ℝ) (a b c : ℝ) :
    (({a, b, b, c, c} : Multiset ℝ).map f).sum = f a + 2 * f b + 2 * f c := by
  simp [Multiset.insert_eq_cons]; ring

private lemma roots_sum_six (f : ℝ → ℝ) (a b c d : ℝ) :
    (({a, b, b, c, c, d} : Multiset ℝ).map f).sum = f a + 2 * f b + 2 * f c + f d := by
  simp [Multiset.insert_eq_cons]; ring

private lemma roots_charpoly_adjMatrix_top_fin {p : ℕ} (hp : 1 ≤ p) :
    ((⊤ : SimpleGraph (Fin p)).adjMatrix ℝ).charpoly.roots =
      {(p : ℝ) - 1} + Multiset.replicate (p - 1) (-1 : ℝ) := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  rw [SimpleGraph.charpoly_adjMatrix_top_real, Fintype.card_fin]
  have hX1 : (Polynomial.X + 1 : ℝ[X]) = Polynomial.X - Polynomial.C (-1 : ℝ) := by
    simp [sub_neg_eq_add]
  have h1 : Polynomial.X - Polynomial.C ((p : ℝ) - 1) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have h2 : (Polynomial.X + (1 : ℝ[X])) ^ (p - 1) ≠ 0 := by
    rw [hX1]; exact pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  rw [Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_X_sub_C, hX1,
    Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]

private lemma convexAdjEnergy_eq_zero_of_isEmpty {W : Type*} [Fintype W] [DecidableEq W]
    [IsEmpty W] (H : SimpleGraph W) [DecidableRel H.Adj] (α : ℝ) :
    convexAdjEnergy H α = 0 := by
  simp [convexAdjEnergy_eq_sum_eigenvalues₀]

private lemma closedSplitting_term_eq_sqrt {α r μ : ℝ}
    (hsq : ((1 - α) * μ) ^ 2 ≤ (α * r + (1 - α) * μ) ^ 2 + 4 * (1 - α) ^ 2 * (μ + 1) ^ 2) :
    max |(1 - α) * μ|
        (Real.sqrt ((α * r + (1 - α) * μ) ^ 2 + 4 * (1 - α) ^ 2 * (μ + 1) ^ 2)) =
      Real.sqrt ((α * r + (1 - α) * μ) ^ 2 + 4 * (1 - α) ^ 2 * (μ + 1) ^ 2) := by
  refine max_eq_right ?_
  rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
  exact Real.sqrt_le_sqrt hsq

private lemma closedSplitting_two_two (α : ℝ) :
    max |(1 - α) * 2|
        (Real.sqrt ((α * (2 : ℕ) + (1 - α) * 2) ^ 2 + 4 * (1 - α) ^ 2 * (2 + 1) ^ 2)) =
      Real.sqrt (4 + 36 * (1 - α) ^ 2) := by
  rw [closedSplitting_term_eq_sqrt (by push_cast; nlinarith [sq_nonneg (1 - α)])]
  congr 1; push_cast; ring

private lemma closedSplitting_two_neg_two (α : ℝ) :
    max |(1 - α) * (-2)|
        (Real.sqrt ((α * (2 : ℕ) + (1 - α) * (-2)) ^ 2 + 4 * (1 - α) ^ 2 * (-2 + 1) ^ 2)) =
      Real.sqrt ((4 * α - 2) ^ 2 + 4 * (1 - α) ^ 2) := by
  rw [closedSplitting_term_eq_sqrt (by push_cast; nlinarith [sq_nonneg (4 * α - 2)])]
  congr 1; push_cast; ring

private lemma one_lt_sqrt_five : (1 : ℝ) < Real.sqrt 5 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- All six unary graph operations on `V ⊕ V` (`splittingGraph`, `closedSplittingGraph`,
`closedShadowGraph`, `extendedBipartiteDoubleGraph`, `doubleShadowGraph`, and
`bipartiteDoubleCover`) have $A_\alpha$-spectrum cardinality `2 * Fintype.card V`. -/
theorem card_six_unary_operations {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    (G.splittingGraph.convexAdjSpectrum α).card = 2 * Fintype.card V ∧
      ((closedSplittingGraph G).convexAdjSpectrum α).card = 2 * Fintype.card V ∧
      ((closedShadowGraph G).convexAdjSpectrum α).card = 2 * Fintype.card V ∧
      ((extendedBipartiteDoubleGraph G).convexAdjSpectrum α).card = 2 * Fintype.card V ∧
      (G.doubleShadowGraph.convexAdjSpectrum α).card = 2 * Fintype.card V ∧
      (G.bipartiteDoubleCover.convexAdjSpectrum α).card = 2 * Fintype.card V := by
  have hcard : Fintype.card (V ⊕ V) = 2 * Fintype.card V := by rw [Fintype.card_sum, two_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [SimpleGraph.card_convexAdjSpectrum, hcard]

/-- On `V ⊕ V` for nonempty finite `V` and $\alpha \le 1$, the complete graph has $A_\alpha$-energy
$2(1 - \alpha)(2|V| - 1)$. -/
theorem convexAdjEnergy_top_sum_self {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {α : ℝ} (hα : α ≤ 1) :
    convexAdjEnergy (⊤ : SimpleGraph (V ⊕ V)) α =
      2 * (1 - α) * (2 * (Fintype.card V : ℝ) - 1) := by
  have : Nonempty (V ⊕ V) := ⟨.inl (Classical.arbitrary V)⟩
  rw [convexAdjEnergy_top hα, Fintype.card_sum]; push_cast; ring

end VertexCountsAndHelpers

/-! ### 3. Exact Spectra and Adjacency Energies of Benchmark Graphs -/

section BenchmarkGraphs

private def extendedBipartiteDoubleGraphTopIso (p : ℕ) :
    extendedBipartiteDoubleGraph (⊤ : SimpleGraph (Fin p)) ≃g
      completeBipartiteGraph (Fin p) (Fin p) where
  toEquiv := Equiv.refl (Fin p ⊕ Fin p)
  map_rel_iff' {x y} := by rcases x with u | u <;> rcases y with v | v <;> simp [em]

/-- `extendedBipartiteDoubleGraph (⊤ : SimpleGraph (Fin p))` equals
`completeBipartiteGraph (Fin p) (Fin p)`. -/
theorem extendedBipartiteDoubleGraph_top_eq_completeBipartiteGraph (p : ℕ) :
    extendedBipartiteDoubleGraph (⊤ : SimpleGraph (Fin p)) =
      completeBipartiteGraph (Fin p) (Fin p) := by
  ext (u | u) (v | v) <;> simp [em]

/-- For every `p : ℕ`, `completeBipartiteGraph (Fin p) (Fin p)` is `p`-regular. -/
theorem isRegularOfDegree_completeBipartiteGraph_same (p : ℕ) :
    (completeBipartiteGraph (Fin p) (Fin p)).IsRegularOfDegree p := by
  rcases p with _ | p
  · intro x; exact Fin.elim0 (Sum.rec id id x)
  · have htop : (⊤ : SimpleGraph (Fin (p + 1))).IsRegularOfDegree p := by
      simpa [Fintype.card_fin] using SimpleGraph.IsRegularOfDegree.top (V := Fin (p + 1))
    intro x
    rw [← (extendedBipartiteDoubleGraphTopIso (p + 1)).symm.degree_eq x]
    exact IsRegularOfDegree.extendedBipartiteDoubleGraph htop x

/-- For `1 ≤ p`, the real adjacency spectrum multiset of `completeBipartiteGraph (Fin p) (Fin p)`
is `{p, -p} + Multiset.replicate (2 * p - 2) 0`. -/
theorem adjSpectrum_completeBipartiteGraph_same {p : ℕ} (hp : 1 ≤ p) :
    ((completeBipartiteGraph (Fin p) (Fin p)).adjMatrix ℝ).charpoly.roots =
      {(p : ℝ), -(p : ℝ)} + Multiset.replicate (2 * p - 2) 0 := by
  rw [← (extendedBipartiteDoubleGraphTopIso p).charpoly_adjMatrix_eq ℝ,
    adjSpectrum_extendedBipartiteDoubleGraph (⊤ : SimpleGraph (Fin p))]
  have hm1 : (Finset.univ.val.map fun i ↦ (⊤ : SimpleGraph (Fin p)).adjEigenvalues i + 1) =
      (((⊤ : SimpleGraph (Fin p)).adjMatrix ℝ).charpoly.roots).map (· + 1) := by
    rw [(⊤ : SimpleGraph (Fin p)).roots_charpoly_adjMatrix_real, Multiset.map_map]; rfl
  have hm2 : (Finset.univ.val.map fun i ↦ -(⊤ : SimpleGraph (Fin p)).adjEigenvalues i - 1) =
      (((⊤ : SimpleGraph (Fin p)).adjMatrix ℝ).charpoly.roots).map (fun x ↦ -x - 1) := by
    rw [(⊤ : SimpleGraph (Fin p)).roots_charpoly_adjMatrix_real, Multiset.map_map]; rfl
  rw [hm1, hm2, roots_charpoly_adjMatrix_top_fin hp]
  simp only [Multiset.map_add, Multiset.map_singleton, Multiset.map_replicate]
  rw [show (p : ℝ) - 1 + 1 = (p : ℝ) by ring, show -1 + (1 : ℝ) = 0 by ring,
    show -((p : ℝ) - 1) - 1 = -(p : ℝ) by ring, show -(-1 : ℝ) - 1 = 0 by ring,
    show ({(p : ℝ), -(p : ℝ)} : Multiset ℝ) = {(p : ℝ)} + {-(p : ℝ)} from rfl,
    show Multiset.replicate (2 * p - 2) (0 : ℝ) =
      Multiset.replicate (p - 1) 0 + Multiset.replicate (p - 1) 0 by
      rw [← Multiset.replicate_add, show 2 * p - 2 = (p - 1) + (p - 1) by omega]]
  abel

/-- For every `p : ℕ`, `completeBipartiteGraph (Fin p) (Fin p)` has adjacency energy `2 * p`. -/
theorem energy_completeBipartiteGraph_same (p : ℕ) :
    (completeBipartiteGraph (Fin p) (Fin p)).energy = 2 * (p : ℝ) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [SimpleGraph.energy_def]
  · rw [SimpleGraph.energy_def, sum_adjEigenvalues_eq_roots_map _ abs,
      adjSpectrum_completeBipartiteGraph_same hp, roots_sum_pair_rep, abs_neg, abs_zero,
      abs_of_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ (p : ℝ))]; ring

/-- The complete bipartite graph `completeBipartiteGraph (Fin 3) (Fin 3)` is `3`-regular. -/
theorem isRegularOfDegree_completeBipartiteGraph_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).IsRegularOfDegree 3 :=
  isRegularOfDegree_completeBipartiteGraph_same 3

/-- The real adjacency spectrum multiset of `completeBipartiteGraph (Fin 3) (Fin 3)` is
`{3, -3} + Multiset.replicate 4 0`. -/
theorem adjSpectrum_completeBipartiteGraph_three :
    ((completeBipartiteGraph (Fin 3) (Fin 3)).adjMatrix ℝ).charpoly.roots =
      {(3 : ℝ), -3} + Multiset.replicate 4 0 := by
  simpa using adjSpectrum_completeBipartiteGraph_same (p := 3) (by omega)

/-- The complete bipartite graph `completeBipartiteGraph (Fin 3) (Fin 3)` has adjacency energy `6`.
-/
theorem energy_completeBipartiteGraph_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).energy = 6 := by
  rw [energy_completeBipartiteGraph_same 3]; norm_num

/-- Explicit graph isomorphism between `cycleGraph 4` and
`completeBipartiteGraph (Fin 2) (Fin 2)`. -/
def cycleGraphFourIsoCompleteBipartite :
    cycleGraph 4 ≃g completeBipartiteGraph (Fin 2) (Fin 2) where
  toFun | 0 => .inl 0 | 1 => .inr 0 | 2 => .inl 1 | 3 => .inr 1
  invFun | .inl 0 => 0 | .inr 0 => 1 | .inl 1 => 2 | .inr 1 => 3
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by decide

/-- The `4`-cycle `cycleGraph 4` is `2`-regular. -/
theorem isRegularOfDegree_cycleGraph_four : (cycleGraph 4).IsRegularOfDegree 2 := fun v ↦ by
  have h := isRegularOfDegree_completeBipartiteGraph_same 2 (cycleGraphFourIsoCompleteBipartite v)
  rwa [cycleGraphFourIsoCompleteBipartite.degree_eq v] at h

/-- The real adjacency spectrum multiset of `cycleGraph 4` is `{2, -2} + Multiset.replicate 2 0`. -/
theorem adjSpectrum_cycleGraph_four :
    ((cycleGraph 4).adjMatrix ℝ).charpoly.roots = {(2 : ℝ), -2} + Multiset.replicate 2 0 := by
  rw [cycleGraphFourIsoCompleteBipartite.charpoly_adjMatrix_eq ℝ]
  simpa using adjSpectrum_completeBipartiteGraph_same (p := 2) (by omega)

/-- The `4`-cycle `cycleGraph 4` has adjacency energy `4`. -/
theorem energy_cycleGraph_four : (cycleGraph 4).energy = 4 := by
  rw [cycleGraphFourIsoCompleteBipartite.energy_eq, energy_completeBipartiteGraph_same 2]; norm_num

/-- Explicit graph isomorphism between `cycleGraph 6` and
`(⊤ : SimpleGraph (Fin 3)).bipartiteDoubleCover`. -/
def cycleGraphSixIsoBipartiteDoubleCoverTop :
    cycleGraph 6 ≃g (⊤ : SimpleGraph (Fin 3)).bipartiteDoubleCover where
  toFun | 0 => .inl 0 | 1 => .inr 1 | 2 => .inl 2 | 3 => .inr 0 | 4 => .inl 1 | 5 => .inr 2
  invFun | .inl 0 => 0 | .inr 1 => 1 | .inl 2 => 2 | .inr 0 => 3 | .inl 1 => 4 | .inr 2 => 5
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by decide

/-- The `6`-cycle `cycleGraph 6` is `2`-regular. -/
theorem isRegularOfDegree_cycleGraph_six : (cycleGraph 6).IsRegularOfDegree 2 := fun v ↦ by
  have htop : (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 := by
    simpa [Fintype.card_fin] using SimpleGraph.IsRegularOfDegree.top (V := Fin 3)
  have hcov :=
    IsRegularOfDegree.bipartiteDoubleCover htop (cycleGraphSixIsoBipartiteDoubleCoverTop v)
  rwa [cycleGraphSixIsoBipartiteDoubleCoverTop.degree_eq v] at hcov

/-- The real adjacency spectrum multiset of `cycleGraph 6` is `{2, 1, 1, -1, -1, -2}`. -/
theorem adjSpectrum_cycleGraph_six :
    ((cycleGraph 6).adjMatrix ℝ).charpoly.roots = {(2 : ℝ), 1, 1, -1, -1, -2} := by
  rw [cycleGraphSixIsoBipartiteDoubleCoverTop.charpoly_adjMatrix_eq ℝ]
  let G : SimpleGraph (Fin 3) := ⊤
  let f₁ : Fin (Fintype.card (Fin 3)) → ℝ := fun i ↦ G.adjEigenvalues i
  let f₂ : Fin (Fintype.card (Fin 3)) → ℝ := fun i ↦ -G.adjEigenvalues i
  have hcp : (G.bipartiteDoubleCover.adjMatrix ℝ).charpoly =
      (∏ i, (Polynomial.X - Polynomial.C (f₁ i))) *
        (∏ i, (Polynomial.X - Polynomial.C (f₂ i))) := by
    rw [adjCharpoly_bipartiteDoubleCover G, Finset.prod_mul_distrib]
  have hnz1 : (∏ i, (Polynomial.X - Polynomial.C (f₁ i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero (f₁ i)
  have hnz2 : (∏ i, (Polynomial.X - Polynomial.C (f₂ i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero (f₂ i)
  have hr1 : (∏ i, (Polynomial.X - Polynomial.C (f₁ i))).roots =
      (G.adjMatrix ℝ).charpoly.roots := by
    rw [G.roots_charpoly_adjMatrix_real,
      show (∏ i, (Polynomial.X - Polynomial.C (f₁ i))) =
        ((Finset.univ.val.map f₁).map fun x ↦ Polynomial.X - Polynomial.C x).prod by
        rw [Multiset.map_map]; rfl,
      Polynomial.roots_multiset_prod_X_sub_C]
  have hr2 : (∏ i, (Polynomial.X - Polynomial.C (f₂ i))).roots =
      ((G.adjMatrix ℝ).charpoly.roots).map Neg.neg := by
    rw [G.roots_charpoly_adjMatrix_real, Multiset.map_map,
      show (∏ i, (Polynomial.X - Polynomial.C (f₂ i))) =
        ((Finset.univ.val.map f₂).map fun x ↦ Polynomial.X - Polynomial.C x).prod by
        rw [Multiset.map_map]; rfl,
      Polynomial.roots_multiset_prod_X_sub_C]; rfl
  rw [hcp, Polynomial.roots_mul (mul_ne_zero hnz1 hnz2), hr1, hr2,
    roots_charpoly_adjMatrix_top_fin (p := 3) (by omega)]
  simp only [Nat.reduceSub, Multiset.replicate_succ, Multiset.replicate_zero, Multiset.map_add,
    Multiset.map_cons, Multiset.map_singleton, Multiset.map_zero, neg_neg]
  norm_num
  simp only [← Multiset.singleton_add]
  abel

/-- The `6`-cycle `cycleGraph 6` has adjacency energy `8`. -/
theorem energy_cycleGraph_six : (cycleGraph 6).energy = 8 := by
  rw [cycleGraphSixIsoBipartiteDoubleCoverTop.energy_eq, energy_bipartiteDoubleCover,
    SimpleGraph.energy_top_of_nonempty, Fintype.card_fin]; norm_num

/-- The `5`-cycle `cycleGraph 5` is `2`-regular. -/
theorem isRegularOfDegree_cycleGraph_five : (cycleGraph 5).IsRegularOfDegree 2 := by
  intro v; fin_cases v <;> decide

private lemma cycleGraph_five_eigenvalue_trichotomy (i : Fin (Fintype.card (Fin 5))) :
    (cycleGraph 5).adjEigenvalues i = 2 ∨
      (cycleGraph 5).adjEigenvalues i = (-1 + Real.sqrt 5) / 2 ∨
      (cycleGraph 5).adjEigenvalues i = (-1 - Real.sqrt 5) / 2 := by
  let A : Matrix (Fin 5) (Fin 5) ℝ := (cycleGraph 5).adjMatrix ℝ
  have hadj : ∀ x y : Fin 5, (cycleGraph 5).Adj x y ↔
      (x.val + 1) % 5 = y.val ∨ (y.val + 1) % 5 = x.val := by
    intro x y; fin_cases x <;> fin_cases y <;> decide
  have hR : (A - (2 : ℝ) • 1) * (A * A + A - 1) = 0 := by
    ext x y
    fin_cases x <;> fin_cases y <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_five, Matrix.one_apply,
        SimpleGraph.adjMatrix_apply, hadj] <;>
      norm_num
  obtain ⟨v, hv_norm, heig⟩ :=
    exists_unit_eigenvector_of_isHermitian (cycleGraph 5).isHermitian_adjMatrix_real i
  set μ : ℝ := (cycleGraph 5).adjEigenvalues i
  have hAv : A *ᵥ v = μ • v := by simpa [A, μ, SimpleGraph.adjEigenvalues_def] using heig
  have hAAv : (A * A) *ᵥ v = (μ ^ 2) • v := by
    rw [← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_smul, hAv, smul_smul, sq]
  have hq : (A * A + A - 1) *ᵥ v = (μ ^ 2 + μ - 1) • v := by
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, hAAv, hAv, Matrix.one_mulVec]
    ext x; simp [Pi.smul_apply, smul_eq_mul]; ring
  have h0 : ((μ - 2) * (μ ^ 2 + μ - 1)) • v = 0 := by
    have hmv := congrArg (· *ᵥ v) hR
    rw [← Matrix.mulVec_mulVec, hq, Matrix.mulVec_smul, Matrix.sub_mulVec, hAv,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec] at hmv
    ext x; have hx := congrFun hmv x
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul] at hx ⊢; linarith
  have hdot : (μ - 2) * (μ ^ 2 + μ - 1) = 0 := by
    have hd := congrArg (v ⬝ᵥ ·) h0
    simpa [dotProduct_smul, smul_eq_mul, hv_norm] using hd
  rcases mul_eq_zero.mp hdot with h1 | h2
  · exact Or.inl (by linarith)
  · right
    have hsq : (2 * μ + 1) ^ 2 = Real.sqrt 5 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; linarith
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).imp (fun hp ↦ by linarith) (fun hm ↦ by linarith)

private lemma adjEigenvalues_cycleGraph_five_values :
    let e := (finCongr (Fintype.card_fin 5)).symm
    (cycleGraph 5).adjEigenvalues (e 0) = 2 ∧
      (cycleGraph 5).adjEigenvalues (e 1) = (-1 + Real.sqrt 5) / 2 ∧
      (cycleGraph 5).adjEigenvalues (e 2) = (-1 + Real.sqrt 5) / 2 ∧
      (cycleGraph 5).adjEigenvalues (e 3) = (-1 - Real.sqrt 5) / 2 ∧
      (cycleGraph 5).adjEigenvalues (e 4) = (-1 - Real.sqrt 5) / 2 := by
  intro e
  let r₁ : ℝ := (-1 + Real.sqrt 5) / 2
  let r₂ : ℝ := (-1 - Real.sqrt 5) / 2
  have h5_gt2 : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h5_lt : Real.sqrt 5 < 12 / 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr21 : r₂ < r₁ := by dsimp [r₁, r₂]; linarith
  have hr12 : r₁ < 2 := by dsimp [r₁]; linarith
  have he0 : e 0 = ⟨0, Fintype.card_pos⟩ := Fin.ext rfl
  have h0 : (cycleGraph 5).adjEigenvalues (e 0) = 2 := by
    rw [he0]; simpa using adjEigenvalues_zero_of_isRegularOfDegree isRegularOfDegree_cycleGraph_five
  have hsum : ∑ i : Fin 5, (cycleGraph 5).adjEigenvalues (e i) = 0 := by
    rw [e.sum_comp]; exact (cycleGraph 5).sum_adjEigenvalues_eq_zero
  rw [Fin.sum_univ_five, h0] at hsum
  have ha12 : (cycleGraph 5).adjEigenvalues (e 2) ≤ (cycleGraph 5).adjEigenvalues (e 1) :=
    (cycleGraph 5).adjEigenvalues_antitone (by decide)
  have ha23 : (cycleGraph 5).adjEigenvalues (e 3) ≤ (cycleGraph 5).adjEigenvalues (e 2) :=
    (cycleGraph 5).adjEigenvalues_antitone (by decide)
  have ha34 : (cycleGraph 5).adjEigenvalues (e 4) ≤ (cycleGraph 5).adjEigenvalues (e 3) :=
    (cycleGraph 5).adjEigenvalues_antitone (by decide)
  have hge : ∀ k : Fin 5, r₂ ≤ (cycleGraph 5).adjEigenvalues (e k) := fun k ↦ by
    rcases cycleGraph_five_eigenvalue_trichotomy (e k) with hk | hk | hk
    · rw [hk]; dsimp [r₂]; linarith
    · rw [hk]; exact hr21.le
    · rw [hk]
  have h4ge := hge 4; have h3ge := hge 3; have h2ge := hge 2
  have h1 : (cycleGraph 5).adjEigenvalues (e 1) = r₁ := by
    rcases cycleGraph_five_eigenvalue_trichotomy (e 1) with hk | hk | hk
    · exfalso
      rw [hk] at hsum
      rcases cycleGraph_five_eigenvalue_trichotomy (e 2) with hk2 | hk2 | hk2
      · rw [hk2] at hsum; dsimp [r₂] at h3ge h4ge; linarith
      · rw [hk2] at hsum; dsimp [r₂] at h3ge h4ge; linarith
      · have h2r : (cycleGraph 5).adjEigenvalues (e 2) = r₂ := hk2
        rw [h2r] at hsum ha23
        dsimp [r₂] at hsum ha23 ha34 h3ge h4ge; linarith
    · exact hk
    · exfalso
      have : (cycleGraph 5).adjEigenvalues (e 1) = r₂ := hk
      dsimp [r₂] at this hsum ha12 ha23 ha34; linarith
  have h2 : (cycleGraph 5).adjEigenvalues (e 2) = r₁ := by
    rcases cycleGraph_five_eigenvalue_trichotomy (e 2) with hk | hk | hk
    · exfalso; rw [h1, hk] at ha12; linarith
    · exact hk
    · exfalso
      have : (cycleGraph 5).adjEigenvalues (e 2) = r₂ := hk
      rw [h1, this] at hsum; rw [this] at ha23
      dsimp [r₁, r₂] at hsum ha23 ha34; linarith
  have h3 : (cycleGraph 5).adjEigenvalues (e 3) = r₂ := by
    rcases cycleGraph_five_eigenvalue_trichotomy (e 3) with hk | hk | hk
    · exfalso; rw [h2, hk] at ha23; linarith
    · exfalso
      have : (cycleGraph 5).adjEigenvalues (e 3) = r₁ := hk
      rw [h1, h2, this] at hsum; dsimp [r₁, r₂] at hsum h4ge; linarith
    · exact hk
  have h4 : (cycleGraph 5).adjEigenvalues (e 4) = r₂ := by
    rcases cycleGraph_five_eigenvalue_trichotomy (e 4) with hk | hk | hk
    · exfalso; rw [h3, hk] at ha34; linarith
    · exfalso
      have : (cycleGraph 5).adjEigenvalues (e 4) = r₁ := hk
      rw [h3, this] at ha34; linarith
    · exact hk
  exact ⟨h0, h1, h2, h3, h4⟩

/-- The real adjacency characteristic polynomial of `cycleGraph 5` factors as
`(Polynomial.X - 2) * (Polynomial.X ^ 2 + Polynomial.X - 1) ^ 2`. -/
theorem adjCharpoly_cycleGraph_five :
    ((cycleGraph 5).adjMatrix ℝ).charpoly =
      (Polynomial.X - 2) * (Polynomial.X ^ 2 + Polynomial.X - 1) ^ 2 := by
  let e := (finCongr (Fintype.card_fin 5)).symm
  obtain ⟨h0, h1, h2, h3, h4⟩ := adjEigenvalues_cycleGraph_five_values
  rw [(cycleGraph 5).charpoly_adjMatrix_real_eq_prod, ← e.prod_comp, Fin.prod_univ_five,
    h0, h1, h2, h3, h4, show Polynomial.X - Polynomial.C (2 : ℝ) = Polynomial.X - 2 by
      rw [map_ofNat]]
  have hquad : (Polynomial.X - Polynomial.C ((-1 + Real.sqrt 5) / 2)) *
      (Polynomial.X - Polynomial.C ((-1 - Real.sqrt 5) / 2)) =
      Polynomial.X ^ 2 + Polynomial.X - 1 := by
    have hfac := quadratic_charpoly_factor (b := -1) (c := -1) (by norm_num)
    rw [show (-1 : ℝ) ^ 2 - 4 * (-1) = 5 by norm_num] at hfac
    simpa [sub_eq_add_neg] using hfac.symm
  linear_combination (Polynomial.X - 2) *
    ((Polynomial.X - Polynomial.C ((-1 + Real.sqrt 5) / 2)) *
      (Polynomial.X - Polynomial.C ((-1 - Real.sqrt 5) / 2)) +
      Polynomial.X ^ 2 + Polynomial.X - 1) * hquad

/-- The real adjacency spectrum multiset of `cycleGraph 5` is
`{2, (-1 + √5) / 2, (-1 + √5) / 2, (-1 - √5) / 2, (-1 - √5) / 2}`. -/
theorem adjSpectrum_cycleGraph_five :
    ((cycleGraph 5).adjMatrix ℝ).charpoly.roots =
      {2, (-1 + Real.sqrt 5) / 2, (-1 + Real.sqrt 5) / 2,
        (-1 - Real.sqrt 5) / 2, (-1 - Real.sqrt 5) / 2} := by
  let e := (finCongr (Fintype.card_fin 5)).symm
  obtain ⟨h0, h1, h2, h3, h4⟩ := adjEigenvalues_cycleGraph_five_values
  have huniv : (Finset.univ : Finset (Fin (Fintype.card (Fin 5)))).val =
      (Finset.univ : Finset (Fin 5)).val.map e := by simp
  have hfin5 : (Finset.univ : Finset (Fin 5)).val = {0, 1, 2, 3, 4} := by decide
  rw [(cycleGraph 5).roots_charpoly_adjMatrix_real, huniv, hfin5]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
  rw [h0, h1, h2, h3, h4]

/-- The `5`-cycle `cycleGraph 5` has adjacency energy `2 + 2 * Real.sqrt 5`. -/
theorem energy_cycleGraph_five : (cycleGraph 5).energy = 2 + 2 * Real.sqrt 5 := by
  have h5 := one_lt_sqrt_five
  rw [SimpleGraph.energy_def, sum_adjEigenvalues_eq_roots_map _ abs, adjSpectrum_cycleGraph_five,
    roots_sum_five, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ (-1 + Real.sqrt 5) / 2),
    abs_of_nonpos (by linarith : (-1 - Real.sqrt 5) / 2 ≤ 0)]
  ring

end BenchmarkGraphs

/-! ### 4. $A_\alpha$-Equienergetic and $A_\alpha$-Borderenergetic Unary Operations -/

section ObservationsOneToFive

/-- For every $r$-regular finite simple graph `G` and every $\alpha \in \mathbb{R}$,
`G.doubleShadowGraph` and `G.bipartiteDoubleCover` are $A_\alpha$-equienergetic at `α`. -/
theorem areConvexAdjEquienergeticAt_doubleShadowGraph_bipartiteDoubleCover {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (α : ℝ) :
    AreConvexAdjEquienergeticAt G.doubleShadowGraph G.bipartiteDoubleCover α := by
  rw [areConvexAdjEquienergeticAt_iff, convexAdjEnergy_doubleShadowGraph G hreg α,
    convexAdjEnergy_bipartiteDoubleCover G hreg α]

/-- For every finite simple graph `G` (without regularity), `G.doubleShadowGraph` and
`G.bipartiteDoubleCover` are $A_\alpha$-equienergetic (witnessed at $\alpha = 0$). -/
theorem areConvexAdjEquienergetic_doubleShadowGraph_bipartiteDoubleCover {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    AreConvexAdjEquienergetic G.doubleShadowGraph G.bipartiteDoubleCover := by
  rw [areConvexAdjEquienergetic_iff]
  exact ⟨0, ⟨le_rfl, zero_lt_one⟩, by
    rw [convexAdjEnergy_zero, convexAdjEnergy_zero, energy_doubleShadowGraph,
      energy_bipartiteDoubleCover]⟩

/-- For `1 ≤ p`, `closedShadowGraph (completeBipartiteGraph (Fin p) (Fin p))` has adjacency energy
`2 * (4 * p - 1)`. -/
theorem energy_closedShadowGraph_completeBipartiteGraph_same {p : ℕ} (hp : 1 ≤ p) :
    (closedShadowGraph (completeBipartiteGraph (Fin p) (Fin p))).energy =
      2 * (4 * (p : ℝ) - 1) := by
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  rw [energy_closedShadowGraph, sum_adjEigenvalues_eq_roots_map _ (fun x ↦ |2 * x + 1|),
    adjSpectrum_completeBipartiteGraph_same hp, roots_sum_pair_rep, Fintype.card_sum,
    Fintype.card_fin, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * (p : ℝ) + 1),
    abs_of_nonpos (by linarith : 2 * -(p : ℝ) + 1 ≤ 0),
    show |(2 : ℝ) * 0 + 1| = 1 by norm_num, Nat.cast_sub (by omega : 2 ≤ 2 * p)]
  push_cast; ring

/-- For every `p : ℕ` and $\alpha \in \mathbb{R}$,
`closedShadowGraph (completeBipartiteGraph (Fin p) (Fin p))` is $A_\alpha$-borderenergetic at `α`.
-/
theorem isConvexAdjBorderenergeticAt_closedShadowGraph_completeBipartiteGraph (p : ℕ) (α : ℝ) :
    IsConvexAdjBorderenergeticAt
      (closedShadowGraph (completeBipartiteGraph (Fin p) (Fin p))) α := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have : IsEmpty ((Fin 0 ⊕ Fin 0) ⊕ (Fin 0 ⊕ Fin 0)) := by infer_instance
    rw [isConvexAdjBorderenergeticAt_iff, convexAdjEnergy_eq_zero_of_isEmpty,
      convexAdjEnergy_eq_zero_of_isEmpty]
  · have hreg := IsRegularOfDegree.closedShadowGraph
      (isRegularOfDegree_completeBipartiteGraph_same p)
    have hb : (closedShadowGraph (completeBipartiteGraph (Fin p) (Fin p))).IsBorderenergetic := by
      rw [SimpleGraph.isBorderenergetic_iff,
        energy_closedShadowGraph_completeBipartiteGraph_same hp]
      refine ⟨by simp [Fintype.card_sum]; omega, ?_⟩
      simp only [Fintype.card_sum, Fintype.card_fin]; push_cast; ring
    exact IsRegularOfDegree.isConvexAdjBorderenergeticAt_of_isBorderenergetic hreg hb α

/-- For every `p : ℕ`, `closedShadowGraph (completeBipartiteGraph (Fin p) (Fin p))` is
$A_\alpha$-borderenergetic for all $\alpha \in [0, 1)$. -/
theorem isConvexAdjBorderenergeticForAll_closedShadowGraph_completeBipartiteGraph (p : ℕ) :
    IsConvexAdjBorderenergeticForAll
      (closedShadowGraph (completeBipartiteGraph (Fin p) (Fin p))) := by
  rw [isConvexAdjBorderenergeticForAll_iff]
  exact fun α _ ↦ (isConvexAdjBorderenergeticAt_iff _ α).mp
    (isConvexAdjBorderenergeticAt_closedShadowGraph_completeBipartiteGraph p α)

private lemma energy_closedShadowGraph_cycleGraph_four :
    (closedShadowGraph (cycleGraph 4)).energy = 14 := by
  rw [energy_closedShadowGraph, sum_adjEigenvalues_eq_roots_map _ (fun x ↦ |2 * x + 1|),
    adjSpectrum_cycleGraph_four, roots_sum_pair_rep, Fintype.card_fin]; norm_num

/-- For every $\alpha \in \mathbb{R}$, `closedShadowGraph (cycleGraph 4)` is
$A_\alpha$-borderenergetic at `α`. -/
theorem isConvexAdjBorderenergeticAt_closedShadowGraph_cycleGraph_four (α : ℝ) :
    IsConvexAdjBorderenergeticAt (closedShadowGraph (cycleGraph 4)) α := by
  have hreg := IsRegularOfDegree.closedShadowGraph isRegularOfDegree_cycleGraph_four
  have hb : (closedShadowGraph (cycleGraph 4)).IsBorderenergetic := by
    rw [SimpleGraph.isBorderenergetic_iff, energy_closedShadowGraph_cycleGraph_four]
    simp [Fintype.card_sum]; norm_num
  exact IsRegularOfDegree.isConvexAdjBorderenergeticAt_of_isBorderenergetic hreg hb α

/-- `closedShadowGraph (cycleGraph 4)` is $A_\alpha$-borderenergetic for all $\alpha \in [0, 1)$. -/
theorem isConvexAdjBorderenergeticForAll_closedShadowGraph_cycleGraph_four :
    IsConvexAdjBorderenergeticForAll (closedShadowGraph (cycleGraph 4)) := by
  rw [isConvexAdjBorderenergeticForAll_iff]
  exact fun α _ ↦ (isConvexAdjBorderenergeticAt_iff _ α).mp
    (isConvexAdjBorderenergeticAt_closedShadowGraph_cycleGraph_four α)

private lemma energy_closedShadowGraph_cycleGraph_six :
    (closedShadowGraph (cycleGraph 6)).energy = 22 := by
  rw [energy_closedShadowGraph, sum_adjEigenvalues_eq_roots_map _ (fun x ↦ |2 * x + 1|),
    adjSpectrum_cycleGraph_six, roots_sum_six, Fintype.card_fin]; norm_num

/-- For every $\alpha \in \mathbb{R}$, `closedShadowGraph (cycleGraph 6)` is
$A_\alpha$-borderenergetic at `α`. -/
theorem isConvexAdjBorderenergeticAt_closedShadowGraph_cycleGraph_six (α : ℝ) :
    IsConvexAdjBorderenergeticAt (closedShadowGraph (cycleGraph 6)) α := by
  have hreg := IsRegularOfDegree.closedShadowGraph isRegularOfDegree_cycleGraph_six
  have hb : (closedShadowGraph (cycleGraph 6)).IsBorderenergetic := by
    rw [SimpleGraph.isBorderenergetic_iff, energy_closedShadowGraph_cycleGraph_six]
    simp [Fintype.card_sum]; norm_num
  exact IsRegularOfDegree.isConvexAdjBorderenergeticAt_of_isBorderenergetic hreg hb α

/-- `closedShadowGraph (cycleGraph 6)` is $A_\alpha$-borderenergetic for all $\alpha \in [0, 1)$. -/
theorem isConvexAdjBorderenergeticForAll_closedShadowGraph_cycleGraph_six :
    IsConvexAdjBorderenergeticForAll (closedShadowGraph (cycleGraph 6)) := by
  rw [isConvexAdjBorderenergeticForAll_iff]
  exact fun α _ ↦ (isConvexAdjBorderenergeticAt_iff _ α).mp
    (isConvexAdjBorderenergeticAt_closedShadowGraph_cycleGraph_six α)

/-- For every $\alpha \in \mathbb{R}$,
`closedShadowGraph (completeBipartiteGraph (Fin 3) (Fin 3))` is $A_\alpha$-borderenergetic at `α`.
-/
theorem isConvexAdjBorderenergeticAt_closedShadowGraph_completeBipartite_three (α : ℝ) :
    IsConvexAdjBorderenergeticAt
      (closedShadowGraph (completeBipartiteGraph (Fin 3) (Fin 3))) α :=
  isConvexAdjBorderenergeticAt_closedShadowGraph_completeBipartiteGraph 3 α

/-- `closedShadowGraph (completeBipartiteGraph (Fin 3) (Fin 3))` is $A_\alpha$-borderenergetic for
all $\alpha \in [0, 1)$. -/
theorem isConvexAdjBorderenergeticForAll_closedShadowGraph_completeBipartite_three :
    IsConvexAdjBorderenergeticForAll
      (closedShadowGraph (completeBipartiteGraph (Fin 3) (Fin 3))) :=
  isConvexAdjBorderenergeticForAll_closedShadowGraph_completeBipartiteGraph 3

/-- For every $\alpha \in \mathbb{R}$, `closedShadowGraph (cycleGraph 6)` and
`closedShadowGraph (completeBipartiteGraph (Fin 3) (Fin 3))` are $A_\alpha$-equienergetic at `α`.
-/
theorem areConvexAdjEquienergeticAt_closedShadowGraph_cycleSix_completeBipartiteThree (α : ℝ) :
    AreConvexAdjEquienergeticAt (closedShadowGraph (cycleGraph 6))
      (closedShadowGraph (completeBipartiteGraph (Fin 3) (Fin 3))) α := by
  rw [areConvexAdjEquienergeticAt_iff,
    IsRegularOfDegree.convexAdjEnergy_eq_abs
      (IsRegularOfDegree.closedShadowGraph isRegularOfDegree_cycleGraph_six) α,
    IsRegularOfDegree.convexAdjEnergy_eq_abs
      (IsRegularOfDegree.closedShadowGraph isRegularOfDegree_completeBipartiteGraph_three) α,
    energy_closedShadowGraph_cycleGraph_six,
    energy_closedShadowGraph_completeBipartiteGraph_same (by omega : 1 ≤ 3)]; norm_num

private lemma energy_extendedBipartiteDoubleGraph_cycleGraph_six :
    (extendedBipartiteDoubleGraph (cycleGraph 6)).energy = 16 := by
  rw [energy_extendedBipartiteDoubleGraph, sum_adjEigenvalues_eq_roots_map _ (fun x ↦ |x + 1|),
    adjSpectrum_cycleGraph_six, roots_sum_six]; norm_num

/-- For every $\alpha \in \mathbb{R}$, `extendedBipartiteDoubleGraph (cycleGraph 6)` and
`(cycleGraph 6).doubleShadowGraph` are $A_\alpha$-equienergetic at `α`. -/
theorem areConvexAdjEquienergeticAt_extendedBipartiteDouble_doubleShadow_cycleGraph_six (α : ℝ) :
    AreConvexAdjEquienergeticAt (extendedBipartiteDoubleGraph (cycleGraph 6))
      (cycleGraph 6).doubleShadowGraph α := by
  rw [areConvexAdjEquienergeticAt_iff,
    IsRegularOfDegree.convexAdjEnergy_eq_abs
      (IsRegularOfDegree.extendedBipartiteDoubleGraph isRegularOfDegree_cycleGraph_six) α,
    energy_extendedBipartiteDoubleGraph_cycleGraph_six,
    convexAdjEnergy_doubleShadowGraph (cycleGraph 6) isRegularOfDegree_cycleGraph_six α,
    energy_cycleGraph_six]; ring

/-- For every $\alpha \in \mathbb{R}$, `extendedBipartiteDoubleGraph (cycleGraph 6)` and
`(cycleGraph 6).bipartiteDoubleCover` are $A_\alpha$-equienergetic at `α`. -/
theorem areConvexAdjEquienergeticAt_extendedBipartiteDouble_bipartiteDouble_cycleSix (α : ℝ) :
    AreConvexAdjEquienergeticAt (extendedBipartiteDoubleGraph (cycleGraph 6))
      (cycleGraph 6).bipartiteDoubleCover α := by
  rw [areConvexAdjEquienergeticAt_iff,
    (areConvexAdjEquienergeticAt_iff _ _ α).mp
      (areConvexAdjEquienergeticAt_extendedBipartiteDouble_doubleShadow_cycleGraph_six α),
    (areConvexAdjEquienergeticAt_iff _ _ α).mp
      (areConvexAdjEquienergeticAt_doubleShadowGraph_bipartiteDoubleCover (cycleGraph 6)
        isRegularOfDegree_cycleGraph_six α)]

end ObservationsOneToFive

/-! ### 5. High-$\alpha$ $A_\alpha$-Hyperenergeticity of Splitting Graphs -/

section SplittingHyperenergetic

private lemma splitting_radicand_ge_four_fifths {a x : ℝ} (ha : 0 ≤ a) :
    4 / 5 * a ≤ Real.sqrt (a ^ 2 + 5 * x ^ 2 + 2 * a * x) := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 / 5 * a)]
  refine Real.sqrt_le_sqrt ?_
  have hid : a ^ 2 + 5 * x ^ 2 + 2 * a * x - (4 / 5 * a) ^ 2 =
      4 / 25 * a ^ 2 + (a + 5 * x) ^ 2 / 5 := by ring
  linarith [sq_nonneg a, sq_nonneg (a + 5 * x)]

/-- For every nonempty $r$-regular finite simple graph `G` (`p = Fintype.card V`) and every
$\alpha \in \bigl[\frac{5(2p - 1)}{5(2p - 1) + 2pr}, 1\bigr)$, `G.splittingGraph` is
$A_\alpha$-hyperenergetic at `α`. -/
theorem isConvexAdjHyperenergeticAt_splittingGraph_of_mem_Ico {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) {α : ℝ}
    (hα : α ∈ Set.Ico
      ((5 * (2 * (Fintype.card V : ℝ) - 1)) /
        (5 * (2 * (Fintype.card V : ℝ) - 1) + 2 * (Fintype.card V : ℝ) * (r : ℝ))) 1) :
    IsConvexAdjHyperenergeticAt G.splittingGraph α := by
  set p : ℝ := (Fintype.card V : ℝ)
  have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr (Nat.succ_le_of_lt (Fintype.card_pos (α := V)))
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hnum : 0 < 5 * (2 * p - 1) := by linarith
  have hden : 0 < 5 * (2 * p - 1) + 2 * p * (r : ℝ) := by nlinarith
  have hα0 : 0 ≤ α := le_trans (by positivity) hα.1
  rw [isConvexAdjHyperenergeticAt_iff, convexAdjEnergy_top_sum_self hα.2.le,
    convexAdjEnergy_splittingGraph G hreg α]
  have hsum_ge : 4 / 5 * p * α * (r : ℝ) ≤
      ∑ i : Fin (Fintype.card V),
        Real.sqrt ((α * r) ^ 2 + 5 * (1 - α) ^ 2 * G.adjEigenvalues i ^ 2 +
          2 * α * r * (1 - α) * G.adjEigenvalues i) := by
    calc 4 / 5 * p * α * (r : ℝ)
        = ∑ _i : Fin (Fintype.card V), (4 / 5 * (α * (r : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp [p]; ring
      _ ≤ ∑ i : Fin (Fintype.card V),
            Real.sqrt ((α * r) ^ 2 + 5 * (1 - α) ^ 2 * G.adjEigenvalues i ^ 2 +
              2 * α * r * (1 - α) * G.adjEigenvalues i) :=
          Finset.sum_le_sum fun i _ ↦ by
            have hb := splitting_radicand_ge_four_fifths
              (a := α * (r : ℝ)) (x := (1 - α) * G.adjEigenvalues i) (by positivity)
            convert hb using 2; ring
  have hlin : 5 * (2 * p - 1) ≤ α * (5 * (2 * p - 1) + 2 * p * (r : ℝ)) :=
    (div_le_iff₀ hden).mp hα.1
  change 2 * (1 - α) * (2 * p - 1) ≤ _
  linarith

/-- Conservative-interval corollary on $\alpha \in \bigl[\frac{5(2p - 1)}{5(2p - 1) + pr}, 1\bigr)$
for any nonempty $r$-regular graph `G`. -/
theorem isConvexAdjHyperenergeticAt_splittingGraph_of_ge_threshold {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) {α : ℝ}
    (hα : α ∈ Set.Ico
      ((5 * (2 * (Fintype.card V : ℝ) - 1)) /
        (5 * (2 * (Fintype.card V : ℝ) - 1) + (Fintype.card V : ℝ) * (r : ℝ))) 1) :
    IsConvexAdjHyperenergeticAt G.splittingGraph α := by
  refine isConvexAdjHyperenergeticAt_splittingGraph_of_mem_Ico G hreg ⟨?_, hα.2⟩
  set p : ℝ := (Fintype.card V : ℝ)
  have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr (Nat.succ_le_of_lt (Fintype.card_pos (α := V)))
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hnum : 0 ≤ 5 * (2 * p - 1) := by linarith
  have hd1 : 0 < 5 * (2 * p - 1) + p * (r : ℝ) := by nlinarith
  exact le_trans (div_le_div_of_nonneg_left hnum hd1 (by nlinarith)) hα.1

/-- For every nonempty $r$-regular finite simple graph `G` with `1 ≤ r`, `G.splittingGraph` is
$A_\alpha$-hyperenergetic. -/
theorem isConvexAdjHyperenergetic_splittingGraph {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hr : 1 ≤ r) :
    IsConvexAdjHyperenergetic G.splittingGraph := by
  set p : ℝ := (Fintype.card V : ℝ)
  have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr (Nat.succ_le_of_lt (Fintype.card_pos (α := V)))
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  let α₀ : ℝ := (5 * (2 * p - 1)) / (5 * (2 * p - 1) + 2 * p * (r : ℝ))
  have hden : 0 < 5 * (2 * p - 1) + 2 * p * (r : ℝ) := by nlinarith
  have hα₀_lt_one : α₀ < 1 := (div_lt_one hden).mpr (by nlinarith)
  rw [isConvexAdjHyperenergetic_iff]
  exact ⟨α₀, ⟨div_nonneg (by linarith) hden.le, hα₀_lt_one⟩,
    (isConvexAdjHyperenergeticAt_iff _ α₀).mp
      (isConvexAdjHyperenergeticAt_splittingGraph_of_mem_Ico G hreg ⟨le_rfl, hα₀_lt_one⟩)⟩

/-- Closed-form $A_\alpha$-energy of `(cycleGraph 4).splittingGraph` for $\alpha \in [0, 1)$. -/
theorem convexAdjEnergy_splittingGraph_cycleGraph_four {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    convexAdjEnergy (cycleGraph 4).splittingGraph α =
      Real.sqrt (4 * α ^ 2 + 20 * (1 - α) ^ 2 + 8 * α * (1 - α)) + 4 * α +
        Real.sqrt (4 * α ^ 2 + 20 * (1 - α) ^ 2 - 8 * α * (1 - α)) := by
  rw [convexAdjEnergy_splittingGraph (cycleGraph 4) isRegularOfDegree_cycleGraph_four α,
    sum_adjEigenvalues_eq_roots_map _ (fun x ↦
      Real.sqrt ((α * (2 : ℕ)) ^ 2 + 5 * (1 - α) ^ 2 * x ^ 2 + 2 * α * (2 : ℕ) * (1 - α) * x)),
    adjSpectrum_cycleGraph_four, roots_sum_pair_rep]
  push_cast
  rw [show (α * 2) ^ 2 + 5 * (1 - α) ^ 2 * 0 ^ 2 + 2 * α * 2 * (1 - α) * 0 = (2 * α) ^ 2 by ring,
    Real.sqrt_sq (by linarith [hα.1]),
    show (α * 2) ^ 2 + 5 * (1 - α) ^ 2 * 2 ^ 2 + 2 * α * 2 * (1 - α) * 2 =
      4 * α ^ 2 + 20 * (1 - α) ^ 2 + 8 * α * (1 - α) by ring,
    show (α * 2) ^ 2 + 5 * (1 - α) ^ 2 * (-2) ^ 2 + 2 * α * 2 * (1 - α) * (-2) =
      4 * α ^ 2 + 20 * (1 - α) ^ 2 - 8 * α * (1 - α) by ring]
  ring

/-- For every $\alpha \in [3/5, 1)$, `(cycleGraph 4).splittingGraph` is $A_\alpha$-hyperenergetic
at `α`. -/
theorem isConvexAdjHyperenergeticAt_splittingGraph_cycleGraph_four {α : ℝ}
    (hα : α ∈ Set.Ico (3 / 5 : ℝ) 1) :
    IsConvexAdjHyperenergeticAt (cycleGraph 4).splittingGraph α := by
  rw [isConvexAdjHyperenergeticAt_iff, convexAdjEnergy_top_sum_self hα.2.le, Fintype.card_fin,
    convexAdjEnergy_splittingGraph_cycleGraph_four ⟨by linarith [hα.1], hα.2⟩]
  have h1 : 2 ≤ Real.sqrt (4 * α ^ 2 + 20 * (1 - α) ^ 2 + 8 * α * (1 - α)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    refine Real.sqrt_le_sqrt ?_
    have hid : 4 * α ^ 2 + 20 * (1 - α) ^ 2 + 8 * α * (1 - α) - 2 ^ 2 =
        16 * (1 - α) ^ 2 := by ring
    linarith [sq_nonneg (1 - α)]
  have h2 : 12 - 18 * α ≤ Real.sqrt (4 * α ^ 2 + 20 * (1 - α) ^ 2 - 8 * α * (1 - α)) := by
    rcases le_or_gt (12 - 18 * α) 0 with hle | hgt
    · exact le_trans hle (Real.sqrt_nonneg _)
    · rw [← Real.sqrt_sq hgt.le]
      refine Real.sqrt_le_sqrt ?_
      have hid : 4 * α ^ 2 + 20 * (1 - α) ^ 2 - 8 * α * (1 - α) - (12 - 18 * α) ^ 2 =
          292 * (α - 3 / 5) * (2 / 3 - α) + 96 / 5 * (2 / 3 - α) + 100 / 3 * (α - 3 / 5) := by
        ring
      have hprod : 0 ≤ (α - 3 / 5) * (2 / 3 - α) :=
        mul_nonneg (by linarith [hα.1]) (by linarith)
      linarith [hα.1]
  push_cast; linarith

/-- At $\alpha = 9/10$, `(cycleGraph 4).splittingGraph` is $A_\alpha$-hyperenergetic. -/
theorem isConvexAdjHyperenergeticAt_splittingGraph_cycleGraph_four_nineTenths :
    IsConvexAdjHyperenergeticAt (cycleGraph 4).splittingGraph (9 / 10 : ℝ) :=
  isConvexAdjHyperenergeticAt_splittingGraph_cycleGraph_four ⟨by norm_num, by norm_num⟩

end SplittingHyperenergetic

/-! ### 6. Closed-Form $A_\alpha$-Energies for Benchmark Complete and Unary Graphs -/

section BenchmarkTableEnergies

/-- For $\alpha \in [0, 1)$, the complete graph on `Fin 8` has $A_\alpha$-energy $14(1 - \alpha)$.
-/
theorem convexAdjEnergy_top_fin_eight {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    convexAdjEnergy (⊤ : SimpleGraph (Fin 8)) α = 14 * (1 - α) := by
  rw [convexAdjEnergy_top_of_mem_Ico hα, Fintype.card_fin]; push_cast; ring

/-- For $\alpha \in [0, 1)$, the complete graph on `Fin 10` has $A_\alpha$-energy $18(1 - \alpha)$.
-/
theorem convexAdjEnergy_top_fin_ten {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    convexAdjEnergy (⊤ : SimpleGraph (Fin 10)) α = 18 * (1 - α) := by
  rw [convexAdjEnergy_top_of_mem_Ico hα, Fintype.card_fin]; push_cast; ring

/-- For $\alpha \in [0, 1)$, the complete graph on `Fin 12` has $A_\alpha$-energy $22(1 - \alpha)$.
-/
theorem convexAdjEnergy_top_fin_twelve {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    convexAdjEnergy (⊤ : SimpleGraph (Fin 12)) α = 22 * (1 - α) := by
  rw [convexAdjEnergy_top_of_mem_Ico hα, Fintype.card_fin]; push_cast; ring

/-- Closed-form $A_\alpha$-energy of `closedSplittingGraph (cycleGraph 4)` for any
$\alpha \in \mathbb{R}$. -/
theorem convexAdjEnergy_closedSplittingGraph_cycleGraph_four (α : ℝ) :
    convexAdjEnergy (closedSplittingGraph (cycleGraph 4)) α =
      Real.sqrt (4 + 36 * (1 - α) ^ 2) + 2 * Real.sqrt (4 * α ^ 2 + 4 * (1 - α) ^ 2) +
        Real.sqrt ((4 * α - 2) ^ 2 + 4 * (1 - α) ^ 2) := by
  rw [convexAdjEnergy_closedSplittingGraph_eq_sum_max (cycleGraph 4)
      isRegularOfDegree_cycleGraph_four α,
    sum_adjEigenvalues_eq_roots_map _ (fun x ↦ max |(1 - α) * x|
      (Real.sqrt ((α * (2 : ℕ) + (1 - α) * x) ^ 2 + 4 * (1 - α) ^ 2 * (x + 1) ^ 2))),
    adjSpectrum_cycleGraph_four, roots_sum_pair_rep,
    closedSplitting_two_two α, closedSplitting_two_neg_two α,
    closedSplitting_term_eq_sqrt (μ := 0)
      (by push_cast; nlinarith [sq_nonneg α, sq_nonneg (1 - α)]),
    show (α * (2 : ℕ) + (1 - α) * 0) ^ 2 + 4 * (1 - α) ^ 2 * (0 + 1) ^ 2 =
      4 * α ^ 2 + 4 * (1 - α) ^ 2 by push_cast; ring]
  push_cast; ring

/-- Closed-form $A_\alpha$-energy of `closedShadowGraph (cycleGraph 4)` for $\alpha \in [0, 1)$. -/
theorem convexAdjEnergy_closedShadowGraph_cycleGraph_four {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    convexAdjEnergy (closedShadowGraph (cycleGraph 4)) α = 14 * (1 - α) := by
  rw [IsRegularOfDegree.convexAdjEnergy_eq
      (IsRegularOfDegree.closedShadowGraph isRegularOfDegree_cycleGraph_four) hα.2.le,
    energy_closedShadowGraph_cycleGraph_four]; ring

/-- Closed-form $A_\alpha$-energy of `extendedBipartiteDoubleGraph (cycleGraph 4)` for
$\alpha \in [0, 1)$. -/
theorem convexAdjEnergy_extendedBipartiteDoubleGraph_cycleGraph_four {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    convexAdjEnergy (extendedBipartiteDoubleGraph (cycleGraph 4)) α = 12 * (1 - α) := by
  rw [convexAdjEnergy_extendedBipartiteDoubleGraph (cycleGraph 4)
      isRegularOfDegree_cycleGraph_four hα,
    sum_adjEigenvalues_eq_roots_map _ (fun x ↦ |x + 1|), adjSpectrum_cycleGraph_four,
    roots_sum_pair_rep]; norm_num; ring

/-- Closed-form $A_\alpha$-energy of `(cycleGraph 4).doubleShadowGraph` for $\alpha \in [0, 1)$. -/
theorem convexAdjEnergy_doubleShadowGraph_cycleGraph_four {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    convexAdjEnergy (cycleGraph 4).doubleShadowGraph α = 8 * (1 - α) := by
  rw [convexAdjEnergy_doubleShadowGraph (cycleGraph 4) isRegularOfDegree_cycleGraph_four α,
    abs_of_nonneg (sub_nonneg.mpr hα.2.le), energy_cycleGraph_four]; ring

/-- Closed-form $A_\alpha$-energy of `(cycleGraph 4).bipartiteDoubleCover` for $\alpha \in [0, 1)$.
-/
theorem convexAdjEnergy_bipartiteDoubleCover_cycleGraph_four {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    convexAdjEnergy (cycleGraph 4).bipartiteDoubleCover α = 8 * (1 - α) := by
  rw [convexAdjEnergy_bipartiteDoubleCover (cycleGraph 4) isRegularOfDegree_cycleGraph_four α,
    abs_of_nonneg (sub_nonneg.mpr hα.2.le), energy_cycleGraph_four]; ring

/-- Closed-form $A_\alpha$-energy of `(cycleGraph 5).splittingGraph` for any
$\alpha \in \mathbb{R}$. -/
theorem convexAdjEnergy_splittingGraph_cycleGraph_five (α : ℝ) :
    convexAdjEnergy (cycleGraph 5).splittingGraph α =
      Real.sqrt (4 * α ^ 2 + 20 * (1 - α) ^ 2 + 8 * α * (1 - α)) +
        2 * Real.sqrt (4 * α ^ 2 + 5 * (1 - α) ^ 2 * ((-1 + Real.sqrt 5) / 2) ^ 2 +
          4 * α * (1 - α) * ((-1 + Real.sqrt 5) / 2)) +
        2 * Real.sqrt (4 * α ^ 2 + 5 * (1 - α) ^ 2 * ((-1 - Real.sqrt 5) / 2) ^ 2 +
          4 * α * (1 - α) * ((-1 - Real.sqrt 5) / 2)) := by
  rw [convexAdjEnergy_splittingGraph (cycleGraph 5) isRegularOfDegree_cycleGraph_five α,
    sum_adjEigenvalues_eq_roots_map _ (fun x ↦
      Real.sqrt ((α * (2 : ℕ)) ^ 2 + 5 * (1 - α) ^ 2 * x ^ 2 + 2 * α * (2 : ℕ) * (1 - α) * x)),
    adjSpectrum_cycleGraph_five, roots_sum_five]
  push_cast
  congr 1
  · congr 1
    · congr 1; ring
    · congr 1; congr 1; ring
  · congr 1; congr 1; ring

/-- Closed-form $A_\alpha$-energy of `closedSplittingGraph (cycleGraph 5)` for $\alpha \in [0, 1)$.
-/
theorem convexAdjEnergy_closedSplittingGraph_cycleGraph_five {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    convexAdjEnergy (closedSplittingGraph (cycleGraph 5)) α =
      Real.sqrt (4 + 36 * (1 - α) ^ 2) +
        2 * Real.sqrt ((2 * α + (1 - α) * ((-1 + Real.sqrt 5) / 2)) ^ 2 +
          4 * (1 - α) ^ 2 * ((1 + Real.sqrt 5) / 2) ^ 2) +
        2 * max ((1 - α) * ((1 + Real.sqrt 5) / 2))
          (Real.sqrt ((2 * α + (1 - α) * ((-1 - Real.sqrt 5) / 2)) ^ 2 +
            4 * (1 - α) ^ 2 * ((1 - Real.sqrt 5) / 2) ^ 2)) := by
  have h1a : 0 ≤ 1 - α := sub_nonneg.mpr hα.2.le
  have h5 := one_lt_sqrt_five
  rw [convexAdjEnergy_closedSplittingGraph_eq_sum_max (cycleGraph 5)
      isRegularOfDegree_cycleGraph_five α,
    sum_adjEigenvalues_eq_roots_map _ (fun x ↦ max |(1 - α) * x|
      (Real.sqrt ((α * (2 : ℕ) + (1 - α) * x) ^ 2 + 4 * (1 - α) ^ 2 * (x + 1) ^ 2))),
    adjSpectrum_cycleGraph_five, roots_sum_five, closedSplitting_two_two α,
    closedSplitting_term_eq_sqrt (μ := (-1 + Real.sqrt 5) / 2) (by
      have hd : ((-1 + Real.sqrt 5) / 2 + 1) ^ 2 - ((-1 + Real.sqrt 5) / 2) ^ 2 = Real.sqrt 5 := by
        ring
      push_cast; nlinarith [sq_nonneg (α * 2 + (1 - α) * ((-1 + Real.sqrt 5) / 2)),
        sq_nonneg (1 - α)]),
    show (1 - α) * ((-1 - Real.sqrt 5) / 2) = -((1 - α) * ((1 + Real.sqrt 5) / 2)) by ring,
    abs_neg, abs_of_nonneg (mul_nonneg h1a (by linarith))]
  congr 1
  · congr 1; congr 1; congr 1; push_cast; ring
  · congr 1; congr 1; congr 1; push_cast; ring

/-- Closed-form $A_\alpha$-energy of `closedShadowGraph (cycleGraph 5)` for $\alpha \in [0, 1)$. -/
theorem convexAdjEnergy_closedShadowGraph_cycleGraph_five {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    convexAdjEnergy (closedShadowGraph (cycleGraph 5)) α = (10 + 4 * Real.sqrt 5) * (1 - α) := by
  rw [convexAdjEnergy_closedShadowGraph (cycleGraph 5) isRegularOfDegree_cycleGraph_five hα,
    sum_adjEigenvalues_eq_roots_map _ (fun x ↦ |2 * x + 1|), adjSpectrum_cycleGraph_five,
    roots_sum_five, Fintype.card_fin,
    show 2 * ((-1 + Real.sqrt 5) / 2) + 1 = Real.sqrt 5 by ring,
    show 2 * ((-1 - Real.sqrt 5) / 2) + 1 = -Real.sqrt 5 by ring,
    abs_neg, abs_of_nonneg (Real.sqrt_nonneg 5), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 * 2 + 1)]
  push_cast; ring

/-- Closed-form $A_\alpha$-energy of `extendedBipartiteDoubleGraph (cycleGraph 5)` for
$\alpha \in [0, 1)$. -/
theorem convexAdjEnergy_extendedBipartiteDoubleGraph_cycleGraph_five {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    convexAdjEnergy (extendedBipartiteDoubleGraph (cycleGraph 5)) α =
      (6 + 4 * Real.sqrt 5) * (1 - α) := by
  have h5 := one_lt_sqrt_five
  rw [convexAdjEnergy_extendedBipartiteDoubleGraph (cycleGraph 5)
      isRegularOfDegree_cycleGraph_five hα,
    sum_adjEigenvalues_eq_roots_map _ (fun x ↦ |x + 1|), adjSpectrum_cycleGraph_five,
    roots_sum_five, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 + 1),
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ (-1 + Real.sqrt 5) / 2 + 1),
    abs_of_nonpos (by linarith : (-1 - Real.sqrt 5) / 2 + 1 ≤ 0)]
  ring

/-- Closed-form $A_\alpha$-energy of `(cycleGraph 5).doubleShadowGraph` for $\alpha \in [0, 1)$. -/
theorem convexAdjEnergy_doubleShadowGraph_cycleGraph_five {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    convexAdjEnergy (cycleGraph 5).doubleShadowGraph α = (4 + 4 * Real.sqrt 5) * (1 - α) := by
  rw [convexAdjEnergy_doubleShadowGraph (cycleGraph 5) isRegularOfDegree_cycleGraph_five α,
    abs_of_nonneg (sub_nonneg.mpr hα.2.le), energy_cycleGraph_five]; ring

/-- Closed-form $A_\alpha$-energy of `(cycleGraph 5).bipartiteDoubleCover` for $\alpha \in [0, 1)$.
-/
theorem convexAdjEnergy_bipartiteDoubleCover_cycleGraph_five {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    convexAdjEnergy (cycleGraph 5).bipartiteDoubleCover α = (4 + 4 * Real.sqrt 5) * (1 - α) := by
  rw [convexAdjEnergy_bipartiteDoubleCover (cycleGraph 5) isRegularOfDegree_cycleGraph_five α,
    abs_of_nonneg (sub_nonneg.mpr hα.2.le), energy_cycleGraph_five]; ring

/-- Closed-form $A_\alpha$-energy of `(cycleGraph 6).splittingGraph` for any
$\alpha \in \mathbb{R}$. -/
theorem convexAdjEnergy_splittingGraph_cycleGraph_six (α : ℝ) :
    convexAdjEnergy (cycleGraph 6).splittingGraph α =
      Real.sqrt (4 * α ^ 2 + 20 * (1 - α) ^ 2 + 8 * α * (1 - α)) +
        2 * Real.sqrt (4 * α ^ 2 + 5 * (1 - α) ^ 2 + 4 * α * (1 - α)) +
        2 * Real.sqrt (4 * α ^ 2 + 5 * (1 - α) ^ 2 - 4 * α * (1 - α)) +
        Real.sqrt (4 * α ^ 2 + 20 * (1 - α) ^ 2 - 8 * α * (1 - α)) := by
  rw [convexAdjEnergy_splittingGraph (cycleGraph 6) isRegularOfDegree_cycleGraph_six α,
    sum_adjEigenvalues_eq_roots_map _ (fun x ↦
      Real.sqrt ((α * (2 : ℕ)) ^ 2 + 5 * (1 - α) ^ 2 * x ^ 2 + 2 * α * (2 : ℕ) * (1 - α) * x)),
    adjSpectrum_cycleGraph_six, roots_sum_six]
  push_cast
  rw [show (α * 2) ^ 2 + 5 * (1 - α) ^ 2 * 2 ^ 2 + 2 * α * 2 * (1 - α) * 2 =
      4 * α ^ 2 + 20 * (1 - α) ^ 2 + 8 * α * (1 - α) by ring,
    show (α * 2) ^ 2 + 5 * (1 - α) ^ 2 * 1 ^ 2 + 2 * α * 2 * (1 - α) * 1 =
      4 * α ^ 2 + 5 * (1 - α) ^ 2 + 4 * α * (1 - α) by ring,
    show (α * 2) ^ 2 + 5 * (1 - α) ^ 2 * (-1) ^ 2 + 2 * α * 2 * (1 - α) * (-1) =
      4 * α ^ 2 + 5 * (1 - α) ^ 2 - 4 * α * (1 - α) by ring,
    show (α * 2) ^ 2 + 5 * (1 - α) ^ 2 * (-2) ^ 2 + 2 * α * 2 * (1 - α) * (-2) =
      4 * α ^ 2 + 20 * (1 - α) ^ 2 - 8 * α * (1 - α) by ring]

/-- Closed-form $A_\alpha$-energy of `closedSplittingGraph (cycleGraph 6)` for $\alpha \in [0, 1)$.
-/
theorem convexAdjEnergy_closedSplittingGraph_cycleGraph_six {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    convexAdjEnergy (closedSplittingGraph (cycleGraph 6)) α =
      Real.sqrt (4 + 36 * (1 - α) ^ 2) +
        2 * Real.sqrt ((1 + α) ^ 2 + 16 * (1 - α) ^ 2) +
        2 * max (1 - α) |3 * α - 1| +
        Real.sqrt ((4 * α - 2) ^ 2 + 4 * (1 - α) ^ 2) := by
  have h1a : 0 ≤ 1 - α := sub_nonneg.mpr hα.2.le
  rw [convexAdjEnergy_closedSplittingGraph_eq_sum_max (cycleGraph 6)
      isRegularOfDegree_cycleGraph_six α,
    sum_adjEigenvalues_eq_roots_map _ (fun x ↦ max |(1 - α) * x|
      (Real.sqrt ((α * (2 : ℕ) + (1 - α) * x) ^ 2 + 4 * (1 - α) ^ 2 * (x + 1) ^ 2))),
    adjSpectrum_cycleGraph_six, roots_sum_six, closedSplitting_two_two α,
    closedSplitting_two_neg_two α,
    closedSplitting_term_eq_sqrt (μ := 1)
      (by push_cast; nlinarith [sq_nonneg (1 + α), sq_nonneg (1 - α)]),
    mul_neg, mul_one, abs_neg, abs_of_nonneg h1a,
    show (α * (2 : ℕ) + -(1 - α)) ^ 2 + 4 * (1 - α) ^ 2 * (-1 + 1) ^ 2 =
      (3 * α - 1) ^ 2 by push_cast; ring, Real.sqrt_sq_eq_abs,
    show (α * (2 : ℕ) + (1 - α)) ^ 2 + 4 * (1 - α) ^ 2 * (1 + 1) ^ 2 =
      (1 + α) ^ 2 + 16 * (1 - α) ^ 2 by push_cast; ring]

/-- Closed-form $A_\alpha$-energy of `closedShadowGraph (cycleGraph 6)` for $\alpha \in [0, 1)$. -/
theorem convexAdjEnergy_closedShadowGraph_cycleGraph_six {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    convexAdjEnergy (closedShadowGraph (cycleGraph 6)) α = 22 * (1 - α) := by
  rw [IsRegularOfDegree.convexAdjEnergy_eq
      (IsRegularOfDegree.closedShadowGraph isRegularOfDegree_cycleGraph_six) hα.2.le,
    energy_closedShadowGraph_cycleGraph_six]; ring

/-- Closed-form $A_\alpha$-energy of `extendedBipartiteDoubleGraph (cycleGraph 6)` for
$\alpha \in [0, 1)$. -/
theorem convexAdjEnergy_extendedBipartiteDoubleGraph_cycleGraph_six {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    convexAdjEnergy (extendedBipartiteDoubleGraph (cycleGraph 6)) α = 16 * (1 - α) := by
  rw [IsRegularOfDegree.convexAdjEnergy_eq
      (IsRegularOfDegree.extendedBipartiteDoubleGraph isRegularOfDegree_cycleGraph_six) hα.2.le,
    energy_extendedBipartiteDoubleGraph_cycleGraph_six]; ring

/-- Closed-form $A_\alpha$-energy of `(cycleGraph 6).doubleShadowGraph` for $\alpha \in [0, 1)$. -/
theorem convexAdjEnergy_doubleShadowGraph_cycleGraph_six {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    convexAdjEnergy (cycleGraph 6).doubleShadowGraph α = 16 * (1 - α) := by
  rw [convexAdjEnergy_doubleShadowGraph (cycleGraph 6) isRegularOfDegree_cycleGraph_six α,
    abs_of_nonneg (sub_nonneg.mpr hα.2.le), energy_cycleGraph_six]; ring

/-- Closed-form $A_\alpha$-energy of `(cycleGraph 6).bipartiteDoubleCover` for $\alpha \in [0, 1)$.
-/
theorem convexAdjEnergy_bipartiteDoubleCover_cycleGraph_six {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    convexAdjEnergy (cycleGraph 6).bipartiteDoubleCover α = 16 * (1 - α) := by
  rw [convexAdjEnergy_bipartiteDoubleCover (cycleGraph 6) isRegularOfDegree_cycleGraph_six α,
    abs_of_nonneg (sub_nonneg.mpr hα.2.le), energy_cycleGraph_six]; ring

/-- Closed-form $A_\alpha$-energy of `(completeBipartiteGraph (Fin 3) (Fin 3)).splittingGraph` for
$\alpha \in [0, 1)$. -/
theorem convexAdjEnergy_splittingGraph_completeBipartite_three {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    convexAdjEnergy (completeBipartiteGraph (Fin 3) (Fin 3)).splittingGraph α =
      Real.sqrt (9 * α ^ 2 + 45 * (1 - α) ^ 2 + 18 * α * (1 - α)) + 12 * α +
        Real.sqrt (9 * α ^ 2 + 45 * (1 - α) ^ 2 - 18 * α * (1 - α)) := by
  rw [convexAdjEnergy_splittingGraph _ isRegularOfDegree_completeBipartiteGraph_three α,
    sum_adjEigenvalues_eq_roots_map _ (fun x ↦
      Real.sqrt ((α * (3 : ℕ)) ^ 2 + 5 * (1 - α) ^ 2 * x ^ 2 + 2 * α * (3 : ℕ) * (1 - α) * x)),
    adjSpectrum_completeBipartiteGraph_three, roots_sum_pair_rep]
  push_cast
  rw [show (α * 3) ^ 2 + 5 * (1 - α) ^ 2 * 0 ^ 2 + 2 * α * 3 * (1 - α) * 0 = (3 * α) ^ 2 by ring,
    Real.sqrt_sq (by linarith [hα.1]),
    show (α * 3) ^ 2 + 5 * (1 - α) ^ 2 * 3 ^ 2 + 2 * α * 3 * (1 - α) * 3 =
      9 * α ^ 2 + 45 * (1 - α) ^ 2 + 18 * α * (1 - α) by ring,
    show (α * 3) ^ 2 + 5 * (1 - α) ^ 2 * (-3) ^ 2 + 2 * α * 3 * (1 - α) * (-3) =
      9 * α ^ 2 + 45 * (1 - α) ^ 2 - 18 * α * (1 - α) by ring]
  ring

/-- Closed-form $A_\alpha$-energy of
`closedSplittingGraph (completeBipartiteGraph (Fin 3) (Fin 3))` defined for any
$\alpha \in \mathbb{R}$. -/
theorem convexAdjEnergy_closedSplittingGraph_completeBipartite_three (α : ℝ) :
    convexAdjEnergy (closedSplittingGraph (completeBipartiteGraph (Fin 3) (Fin 3))) α =
      Real.sqrt (9 + 64 * (1 - α) ^ 2) + 4 * Real.sqrt (9 * α ^ 2 + 4 * (1 - α) ^ 2) +
        Real.sqrt ((6 * α - 3) ^ 2 + 16 * (1 - α) ^ 2) := by
  rw [convexAdjEnergy_closedSplittingGraph_eq_sum_max _
      isRegularOfDegree_completeBipartiteGraph_three α,
    sum_adjEigenvalues_eq_roots_map _ (fun x ↦ max |(1 - α) * x|
      (Real.sqrt ((α * (3 : ℕ) + (1 - α) * x) ^ 2 + 4 * (1 - α) ^ 2 * (x + 1) ^ 2))),
    adjSpectrum_completeBipartiteGraph_three, roots_sum_pair_rep,
    closedSplitting_term_eq_sqrt (μ := 3) (by push_cast; nlinarith [sq_nonneg (1 - α)]),
    closedSplitting_term_eq_sqrt (μ := -3)
      (by push_cast; nlinarith [sq_nonneg (6 * α - 3), sq_nonneg (1 - α)]),
    closedSplitting_term_eq_sqrt (μ := 0)
      (by push_cast; nlinarith [sq_nonneg α, sq_nonneg (1 - α)]),
    show (α * (3 : ℕ) + (1 - α) * 3) ^ 2 + 4 * (1 - α) ^ 2 * (3 + 1) ^ 2 =
      9 + 64 * (1 - α) ^ 2 by push_cast; ring,
    show (α * (3 : ℕ) + (1 - α) * (-3)) ^ 2 + 4 * (1 - α) ^ 2 * (-3 + 1) ^ 2 =
      (6 * α - 3) ^ 2 + 16 * (1 - α) ^ 2 by push_cast; ring,
    show (α * (3 : ℕ) + (1 - α) * 0) ^ 2 + 4 * (1 - α) ^ 2 * (0 + 1) ^ 2 =
      9 * α ^ 2 + 4 * (1 - α) ^ 2 by push_cast; ring]
  push_cast; ring

/-- Closed-form $A_\alpha$-energy of `closedShadowGraph (completeBipartiteGraph (Fin 3) (Fin 3))`
for $\alpha \in [0, 1)$. -/
theorem convexAdjEnergy_closedShadowGraph_completeBipartite_three {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    convexAdjEnergy (closedShadowGraph (completeBipartiteGraph (Fin 3) (Fin 3))) α =
      22 * (1 - α) := by
  rw [IsRegularOfDegree.convexAdjEnergy_eq
      (IsRegularOfDegree.closedShadowGraph isRegularOfDegree_completeBipartiteGraph_three) hα.2.le,
    energy_closedShadowGraph_completeBipartiteGraph_same (by omega : 1 ≤ 3)]
  norm_num; ring

/-- Closed-form $A_\alpha$-energy of
`extendedBipartiteDoubleGraph (completeBipartiteGraph (Fin 3) (Fin 3))` for $\alpha \in [0, 1)$. -/
theorem convexAdjEnergy_extendedBipartiteDoubleGraph_completeBipartite_three {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    convexAdjEnergy (extendedBipartiteDoubleGraph (completeBipartiteGraph (Fin 3) (Fin 3))) α =
      20 * (1 - α) := by
  rw [convexAdjEnergy_extendedBipartiteDoubleGraph _
      isRegularOfDegree_completeBipartiteGraph_three hα,
    sum_adjEigenvalues_eq_roots_map _ (fun x ↦ |x + 1|), adjSpectrum_completeBipartiteGraph_three,
    roots_sum_pair_rep]; norm_num; ring

/-- Closed-form $A_\alpha$-energy of `(completeBipartiteGraph (Fin 3) (Fin 3)).doubleShadowGraph`
for $\alpha \in [0, 1)$. -/
theorem convexAdjEnergy_doubleShadowGraph_completeBipartite_three {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    convexAdjEnergy (completeBipartiteGraph (Fin 3) (Fin 3)).doubleShadowGraph α =
      12 * (1 - α) := by
  rw [convexAdjEnergy_doubleShadowGraph _ isRegularOfDegree_completeBipartiteGraph_three α,
    abs_of_nonneg (sub_nonneg.mpr hα.2.le), energy_completeBipartiteGraph_three]; ring

/-- Closed-form $A_\alpha$-energy of
`(completeBipartiteGraph (Fin 3) (Fin 3)).bipartiteDoubleCover` for $\alpha \in [0, 1)$. -/
theorem convexAdjEnergy_bipartiteDoubleCover_completeBipartite_three {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    convexAdjEnergy (completeBipartiteGraph (Fin 3) (Fin 3)).bipartiteDoubleCover α =
      12 * (1 - α) := by
  rw [convexAdjEnergy_bipartiteDoubleCover _ isRegularOfDegree_completeBipartiteGraph_three α,
    abs_of_nonneg (sub_nonneg.mpr hα.2.le), energy_completeBipartiteGraph_three]; ring

end BenchmarkTableEnergies

end Papers.arxiv_2404_03905
