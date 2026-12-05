module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giusy Monzillo, Safet Penić, "On
   combinatorial structure and algebraic characterizations of distance-regular digraphs",
   arXiv:2404.03910, https://arxiv.org/abs/2404.03910. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03910.Defs
public import Papers.arxiv_2404_03910.Preliminaries

import Mathlib.Tactic.Linarith

/-!
# Distance-Regular Digraphs, Damerell's Theory, and First Algebraic Characterizations

This module formalizes Sections 4 and 5 of Monzillo and Penjić (arXiv:2404.03910v1), covering
distance-faithful equitable partitions from Bose--Mesner algebras, Damerell's association-scheme
and girth-diameter theorems, symmetry of the in-sphere partition, polynomial generation and
commutativity of distance-$i$ matrices, Characterization A (attached commutative association
scheme), spectral diameter equality ($d = D$), $P$-polynomial association-scheme realizations,
and Characterization B (adjacency algebra as a Bose--Mesner algebra), all proved in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2404_03910.exists_distanceFaithful_equitable_of_mem_boseMesner`: uniform
  $x$-distance-faithful equitable partitions for $(0, 1)$-matrices in a commutative Bose--Mesner
  algebra.
- `Papers.arxiv_2404_03910.isCommAssociationScheme_of_isDamerellDistanceRegular`,
  `Papers.arxiv_2404_03910.isCommRelAssociationScheme_of_isDamerellDistanceRegular`: Damerell's
  theorem that every Damerell distance-regular digraph generates a commutative association scheme on
  its distance matrices/relations.
- `Papers.arxiv_2404_03910.dist_symm_const_of_isDistanceRegularDigraph`,
  `Papers.arxiv_2404_03910.inSphere_equitable_and_set_eq_of_isDistanceRegularDigraph`: constancy
  of reverse distance on out-spheres and equitability/coincidence of the in-sphere partition.
- `Papers.arxiv_2404_03910.damerell_transpose_and_diam_eq_girth_or_pred`,
  `Papers.arxiv_2404_03910.transpose_distMatrixFam_mem_range_of_isDistanceRegularDigraph`:
  Damerell's transpose-girth relation $A_i^{\mathsf{T}} = A_{g-i}$ ($1 \le i \le g - 1$),
  $D \in \{g, g - 1\}$ for $g \ge 3$, and transpose closure of distance matrices.
- `Papers.arxiv_2404_03910.exists_distMatrixFam_mul_adjMatrix_eq_sum`,
  `Papers.arxiv_2404_03910.isDistanceRegularDigraph_polynomial_and_comm`: right-multiplication
  recurrence $A_i A = \sum_h p^h_{i1} A_h$, distance-$i$ polynomial representation, intersection
  vanishing/positivity, and commutativity $A_i A_j = A_j A_i$.
- `Papers.arxiv_2404_03910.isDistanceRegularDigraph_iff_isCommRelAssociationScheme`,
  `Papers.arxiv_2404_03910.isDistanceRegularDigraph_iff_isCommAssociationScheme`:
  Characterization A.
- `Papers.arxiv_2404_03910.numDistinctEigenvalues_eq_diam_add_one_of_isDistanceRegularDigraph`:
  equality between the number of distinct eigenvalues and $D + 1$.
- `Papers.arxiv_2404_03910.adjDigraph`,
  `Papers.arxiv_2404_03910.pPolynomialOrdering_diam_and_distMatrix`,
  `Papers.arxiv_2404_03910.isDistanceRegularDigraph_of_isPPolynomialOrdering`: digraph realization
  of $P$-polynomial orderings of commutative association schemes.
- `Papers.arxiv_2404_03910.isDistanceRegularDigraph_iff_adjAlgebra_eq_boseMesner`:
  Characterization B.

## Source correspondence

`directed-distance-regular-graphs_v41.tex`:
- `\label{pi}`: `exists_distanceFaithful_equitable_of_mem_boseMesner`,
  `exists_equitable_params_of_mem_boseMesner`.
- `\label{PI}`: `isCommAssociationScheme_of_isDamerellDistanceRegular`,
  `isCommRelAssociationScheme_of_isDamerellDistanceRegular`.
- `\label{dE}`: `dist_symm_const_of_isDistanceRegularDigraph`.
- `\label{dF}`: `inSphere_equitable_and_set_eq_of_isDistanceRegularDigraph`,
  `exists_perm_inSphere_eq_outSphere_of_isDistanceRegularDigraph`.
- `\label{zk}`: `damerell_transpose_and_diam_eq_girth_or_pred`.
- `\label{dH}`: `transpose_distMatrixFam_mem_range_of_isDistanceRegularDigraph`.
- `\label{dI}`: `exists_distMatrixFam_mul_adjMatrix_eq_sum`.
- `\label{jE}`: `exists_poly_degree_eq_distMatrixFam_of_isDistanceRegularDigraph`,
  `isDistanceRegularDigraph_polynomial_and_comm`.
- `\label{dJ}`: `isDistanceRegularDigraph_iff_isCommRelAssociationScheme`,
  `isDistanceRegularDigraph_iff_isCommAssociationScheme`.
- `\label{oD}`: `numDistinctEigenvalues_eq_diam_add_one_of_isDistanceRegularDigraph`.
- `\label{oC}`: `pPolynomialOrdering_diam_and_distMatrix`,
  `pPolynomialOrdering_adjDigraph_diam_and_distMatrix`.
- `\label{Oc}`: `isDistanceRegularDigraph_of_isPPolynomialOrdering`,
  `isDistanceRegularDigraph_adjDigraph_of_isPPolynomialOrdering`.
- `\label{eB}`: `isDistanceRegularDigraph_iff_adjAlgebra_eq_boseMesner`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Polynomial
open scoped Matrix

namespace Papers.arxiv_2404_03910

/-! ### Private Matrix, Walk, and Distance Helpers -/

section Helpers

private lemma isZeroOneMatrix_adjMatrix {X : Type*} (G : Digraph X) :
    AssociationScheme.IsZeroOneMatrix (G.adjMatrix ℂ) := by
  intro x y
  classical
  rw [Digraph.adjMatrix_apply]
  split_ifs <;> simp

private lemma adjMatrix_apply_eq_one_iff {X : Type*} {G : Digraph X} {x y : X} :
    G.adjMatrix ℂ x y = 1 ↔ G.Adj x y := by
  classical
  rw [Digraph.adjMatrix_apply]
  split_ifs with h <;> simp [h]

private lemma distMatrix_apply_eq_one_iff {X : Type*} {G : Digraph X} {i : ℕ} {x y : X} :
    distMatrix G i x y = 1 ↔ G.dist x y = i := by
  rw [distMatrix_apply]; split_ifs with h <;> simp [h]

private lemma sum_smul_apply_eq_of_eq_one {X I : Type*} [Fintype I]
    {B : I → Matrix X X ℂ}
    (h01 : ∀ i : I, AssociationScheme.IsZeroOneMatrix (B i))
    (hsum : ∑ i : I, B i = AssociationScheme.allOnes X ℂ)
    (c : I → ℂ) {k : I} {x y : X} (hk : B k x y = 1) :
    (∑ i : I, c i • B i) x y = c k := by
  rw [Matrix.sum_apply, Finset.sum_eq_single k]
  · rw [Matrix.smul_apply, smul_eq_mul, hk, mul_one]
  · intro i _ hik
    rw [Matrix.smul_apply, smul_eq_mul,
      AssociationScheme.apply_eq_zero_of_ne_of_sum_allOnes h01 hsum hk hik, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ k) hnot

private lemma sum_smul_distMatrixFam_apply_eq {X : Type*} [Finite X] {G : Digraph X}
    (hconn : G.IsStronglyConnected) (c : Fin (G.diam + 1) → ℂ)
    {k : Fin (G.diam + 1)} {x y : X} (hk : G.dist x y = k.1) :
    (∑ i : Fin (G.diam + 1), c i • distMatrixFam G i) x y = c k :=
  @sum_smul_apply_eq_of_eq_one X (Fin (G.diam + 1)) _ (distMatrixFam G)
    (fun i ↦ isZeroOneMatrix_distMatrix G i.1) (sum_distMatrixFam hconn) c k x y
    (by simp [distMatrixFam_apply, distMatrix_apply, hk])

private lemma zeroOne_mul_adjMatrix_transpose_apply {X : Type*} [Fintype X]
    {M : Matrix X X ℂ} (hM : AssociationScheme.IsZeroOneMatrix M)
    (G : Digraph X) (x y : X) :
    (M * (G.adjMatrix ℂ)ᵀ) x y =
      (Nat.card ↥(G.outNeighborSet y ∩ {z : X | M x z = 1}) : ℂ) := by
  classical
  rw [AssociationScheme.mul_apply_eq_card_filter hM (isZeroOneMatrix_adjMatrix G).transpose,
    ← Fintype.card_eq_nat_card]
  refine congr_arg Nat.cast (Fintype.card_of_subtype _ fun z ↦ ?_).symm
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Set.mem_inter_iff, Set.mem_ofPred_eq]
  change M x z = 1 ∧ G.adjMatrix ℂ y z = 1 ↔ G.Adj y z ∧ M x z = 1
  rw [adjMatrix_apply_eq_one_iff, and_comm]

private lemma zeroOne_mul_adjMatrix_apply {X : Type*} [Fintype X]
    {M : Matrix X X ℂ} (hM : AssociationScheme.IsZeroOneMatrix M)
    (G : Digraph X) (x y : X) :
    (M * G.adjMatrix ℂ) x y =
      (Nat.card ↥(G.inNeighborSet y ∩ {z : X | M x z = 1}) : ℂ) := by
  classical
  rw [AssociationScheme.mul_apply_eq_card_filter hM (isZeroOneMatrix_adjMatrix G),
    ← Fintype.card_eq_nat_card]
  refine congr_arg Nat.cast (Fintype.card_of_subtype _ fun z ↦ ?_).symm
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Set.mem_inter_iff, Set.mem_ofPred_eq]
  change M x z = 1 ∧ G.adjMatrix ℂ z y = 1 ↔ G.Adj z y ∧ M x z = 1
  rw [adjMatrix_apply_eq_one_iff, and_comm]

private lemma exists_dist_eq_and_dist_eq_of_dist_eq_add {X : Type*}
    {G : Digraph X} (hconn : G.IsStronglyConnected) :
    ∀ {b a : ℕ} {x y : X}, G.dist x y = a + b →
      ∃ z : X, G.dist x z = a ∧ G.dist z y = b
  | 0, a, x, y, hxy => ⟨y, by simpa using hxy, G.dist_self y⟩
  | b + 1, a, x, y, hxy => by
    obtain ⟨p, -, hp⟩ := hconn.exists_isPath_length_eq_dist x y
    have hplen : p.length = a + b + 1 := hp.trans hxy
    cases p with
    | nil => change (0 : ℕ) = a + b + 1 at hplen; omega
    | @cons w _ q e =>
      have hqlen : TauCeti.ArrowWalk.length q = a + b := by
        change TauCeti.ArrowWalk.length q + 1 = a + b + 1 at hplen; omega
      have hxw_le : G.dist x w ≤ a + b := hqlen ▸ hconn.dist_le_length q
      have hwy_le : G.dist w y ≤ 1 := hconn.dist_le_of_adj e.down
      have htri := hconn.dist_triangle x w y
      obtain ⟨z, hxz, hzw⟩ :=
        exists_dist_eq_and_dist_eq_of_dist_eq_add hconn (show G.dist x w = a + b by omega)
      have hzy_le : G.dist z y ≤ b + 1 := by have htri2 := hconn.dist_triangle z w y; omega
      have htri3 := hconn.dist_triangle x z y
      exact ⟨z, hxz, by omega⟩

private lemma dist_eq_of_forall_adjMatrix_pow_eq {X : Type*} [Fintype X] [DecidableEq X]
    {G : Digraph X} (hconn : G.IsStronglyConnected) {x y u v : X}
    (hpow : ∀ m : ℕ, ((G.adjMatrix ℂ) ^ m) x y = ((G.adjMatrix ℂ) ^ m) u v) :
    G.dist x y = G.dist u v := by
  have hle : ∀ a b c d : X,
      (∀ m : ℕ, ((G.adjMatrix ℂ) ^ m) a b = ((G.adjMatrix ℂ) ^ m) c d) →
      G.dist a b ≤ G.dist c d := by
    intro a b c d habcd
    obtain ⟨p, -, hp⟩ := hconn.exists_isPath_length_eq_dist c d
    have hne : ((G.adjMatrix ℂ) ^ (G.dist c d)) c d ≠ 0 :=
      (G.adjMatrix_pow_apply_ne_zero_iff_exists_arrowWalk ℂ (G.dist c d) c d).mpr ⟨p, hp⟩
    rw [← habcd (G.dist c d)] at hne
    obtain ⟨q, hq⟩ :=
      (G.adjMatrix_pow_apply_ne_zero_iff_exists_arrowWalk ℂ (G.dist c d) a b).mp hne
    exact hq ▸ hconn.dist_le_length q
  exact le_antisymm (hle x y u v hpow) (hle u v x y fun m ↦ (hpow m).symm)

private lemma dist_eq_of_mem_scheme_and_adjMatrix_mem {X I : Type*}
    [Fintype X] [DecidableEq X] [Fintype I] {i₀ : I} {B : I → Matrix X X ℂ}
    (hB : IsAssociationScheme i₀ B) {G : Digraph X}
    (hconn : G.IsStronglyConnected)
    (hmem : G.adjMatrix ℂ ∈ hB.boseMesnerSubmodule)
    {j : I} {x y u v : X} (hxy : B j x y = 1) (huv : B j u v = 1) :
    G.dist x y = G.dist u v := by
  refine dist_eq_of_forall_adjMatrix_pow_eq hconn fun m ↦ ?_
  have hm_mem : (G.adjMatrix ℂ) ^ m ∈ hB.boseMesnerSubmodule :=
    Subalgebra.pow_mem hB.boseMesnerSubalgebra
      ((hB.mem_boseMesnerSubalgebra_iff).mpr (hB.mem_boseMesnerSubmodule_iff.mp hmem)) m
  obtain ⟨c, hc⟩ := hB.mem_boseMesnerSubmodule_iff.mp hm_mem
  rw [hc]
  exact (sum_smul_apply_eq_of_eq_one hB.isZeroOneMatrix hB.sum_eq_allOnes c hxy).trans
    (sum_smul_apply_eq_of_eq_one hB.isZeroOneMatrix hB.sum_eq_allOnes c huv).symm

private lemma sum_fin_eq_sum_range_add_top {X : Type*} {G : Digraph X}
    (c : Fin (G.diam + 1) → ℂ) {k : ℕ} (hk : k + 1 ≤ G.diam)
    (hzero : ∀ h : Fin (G.diam + 1), k + 1 < h.1 → c h = 0) :
    ∑ h : Fin (G.diam + 1), c h • distMatrixFam G h =
      (∑ r ∈ Finset.range (k + 1),
        (if hr : r < G.diam + 1 then c ⟨r, hr⟩ else 0) • distMatrix G r) +
        c ⟨k + 1, Nat.lt_succ_of_le hk⟩ • distMatrix G (k + 1) := by
  let f : ℕ → Matrix X X ℂ := fun r ↦
    if hr : r < G.diam + 1 then c ⟨r, hr⟩ • distMatrix G r else 0
  have hsum_all : ∑ h : Fin (G.diam + 1), c h • distMatrixFam G h =
      ∑ r ∈ Finset.range (G.diam + 1), f r := by
    rw [← Fin.sum_univ_eq_sum_range f]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    dsimp [f]; simp [h.2]
  have hsum_filt : ∑ r ∈ Finset.range (G.diam + 1), f r =
      ∑ r ∈ Finset.range (k + 2), f r := by
    have hsub : (Finset.range (G.diam + 1)).filter (· < k + 2) = Finset.range (k + 2) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [← hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_lt : r < G.diam + 1 := Finset.mem_range.mp hr
    split_ifs with hlt
    · rfl
    · dsimp [f]
      have hkr : k + 1 < (⟨r, hr_lt⟩ : Fin (G.diam + 1)).1 := by dsimp; omega
      rw [dite_eq_left hr_lt, hzero ⟨r, hr_lt⟩ hkr, zero_smul]
  rw [hsum_all, hsum_filt, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp [f]; split_ifs <;> simp
  · dsimp [f]; rw [dite_eq_left (Nat.lt_succ_of_le hk)]

end Helpers

/-! ### Section 4: Distance-Faithful Partitions and Damerell's Theory -/

section DistanceFaithfulBoseMesner
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Explicit Bose--Mesner partition theorem: for a strongly connected digraph `G` whose adjacency
matrix lies in the Bose--Mesner algebra of a commutative `d`-class association scheme `B`, the
vertex partitions `P x i := {y : X | B i x y = 1}` are $x$-distance-faithful and equitable with
uniform intersection parameters and cell sizes `valency B i` independent of `x`. -/
theorem exists_equitable_params_of_mem_boseMesner {d : ℕ}
    {B : Fin (d + 1) → Matrix X X ℂ} (hB : IsCommAssociationScheme 0 B)
    {G : Digraph X} (hconn : G.IsStronglyConnected)
    (hmem : G.adjMatrix ℂ ∈ hB.isAssociationScheme.boseMesnerSubmodule) :
    let P : X → Fin (d + 1) → Set X := fun x i ↦ {y : X | B i x y = 1}
    ∃ dOut dIn : Fin (d + 1) → Fin (d + 1) → ℕ,
      ∀ x : X,
        IsDistanceFaithfulPartition G x (P x) ∧
        IsDigraphEquitablePartition G (P x) dOut dIn ∧
        ∀ i : Fin (d + 1), Nat.card ↥(P x i) = AssociationScheme.valency B i := by
  classical
  let hA := hB.isAssociationScheme
  let P : X → Fin (d + 1) → Set X := fun x i ↦ {y : X | B i x y = 1}
  have hP0 : ∀ x : X, P x 0 = {x} := fun x ↦ by
    ext y; simp only [P, Set.mem_ofPred_eq, Set.mem_singleton_iff, hA.apply_i₀, Matrix.one_apply]
    exact ⟨fun h ↦ by by_contra hne; simp [Ne.symm hne] at h, by rintro rfl; simp⟩
  have hP_ne : ∀ (x : X) (i : Fin (d + 1)), (P x i).Nonempty := fun x i ↦ by
    have hpos : 0 < AssociationScheme.valency B i := hA.valency_pos i
    rw [← hA.card_row_eq_valency i x, Finset.card_pos] at hpos
    obtain ⟨y, hy⟩ := hpos; exact ⟨y, (Finset.mem_filter.mp hy).2⟩
  have hP_cov : ∀ x : X, (⋃ i : Fin (d + 1), P x i) = Set.univ := fun x ↦ by
    ext y; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨i, hi, _⟩ := hA.existsUnique_apply_eq_one x y; exact ⟨i, hi⟩
  have hP_disj : ∀ x : X, Pairwise (Disjoint on P x) := fun x i j hij ↦
    Set.disjoint_left.mpr fun y hyi hyj ↦ by
      obtain ⟨_, _, huniq⟩ := hA.existsUnique_apply_eq_one x y
      exact hij ((huniq i hyi).trans (huniq j hyj).symm)
  have hP_sub : ∀ (x : X) (i : Fin (d + 1)),
      ∃ r : ℕ, P x i ⊆ outSphere G r x := fun x i ↦ by
    obtain ⟨y₀, hy₀⟩ := hP_ne x i
    refine ⟨G.dist x y₀, fun y hy ↦ ?_⟩
    rw [mem_outSphere_iff]; exact dist_eq_of_mem_scheme_and_adjMatrix_mem hA hconn hmem hy hy₀
  have hP_card : ∀ (x : X) (i : Fin (d + 1)),
      Nat.card ↥(P x i) = AssociationScheme.valency B i := fun x i ↦ by
    rw [← hA.card_row_eq_valency i x, ← Fintype.card_eq_nat_card]
    exact Fintype.card_of_subtype _ fun y ↦ by simp [P]
  let A := G.adjMatrix ℂ
  have hAT_mem : Aᵀ ∈ hA.boseMesnerSubmodule := hA.transpose_mem_boseMesnerSubmodule hmem
  have hex_out : ∀ j : Fin (d + 1),
      ∃ c : Fin (d + 1) → ℂ, B j * Aᵀ = ∑ k : Fin (d + 1), c k • B k := fun j ↦
    hA.mem_boseMesnerSubmodule_iff.mp
      (hA.mul_mem_boseMesnerSubmodule (hA.apply_mem_boseMesnerSubmodule j) hAT_mem)
  have hex_in : ∀ j : Fin (d + 1),
      ∃ c : Fin (d + 1) → ℂ, B j * A = ∑ k : Fin (d + 1), c k • B k := fun j ↦
    hA.mem_boseMesnerSubmodule_iff.mp
      (hA.mul_mem_boseMesnerSubmodule (hA.apply_mem_boseMesnerSubmodule j) hmem)
  let cOut : Fin (d + 1) → Fin (d + 1) → ℂ := fun j ↦ (hex_out j).choose
  let cIn : Fin (d + 1) → Fin (d + 1) → ℂ := fun j ↦ (hex_in j).choose
  have hcard_out : ∀ (i j : Fin (d + 1)) (x y : X), y ∈ P x i →
      (Nat.card ↥(G.outNeighborSet y ∩ P x j) : ℂ) = cOut j i := fun i j x y hy ↦ by
    have hmul : (B j * Aᵀ) x y = cOut j i := by
      rw [(hex_out j).choose_spec]
      exact sum_smul_apply_eq_of_eq_one hA.isZeroOneMatrix hA.sum_eq_allOnes (cOut j) hy
    rw [← hmul, zeroOne_mul_adjMatrix_transpose_apply (hA.isZeroOneMatrix j) G x y]
  have hcard_in : ∀ (i j : Fin (d + 1)) (x y : X), y ∈ P x i →
      (Nat.card ↥(G.inNeighborSet y ∩ P x j) : ℂ) = cIn j i := fun i j x y hy ↦ by
    have hmul : (B j * A) x y = cIn j i := by
      rw [(hex_in j).choose_spec]
      exact sum_smul_apply_eq_of_eq_one hA.isZeroOneMatrix hA.sum_eq_allOnes (cIn j) hy
    rw [← hmul, zeroOne_mul_adjMatrix_apply (hA.isZeroOneMatrix j) G x y]
  obtain ⟨x₀⟩ := hA.nonempty_vertex
  let y₀ : Fin (d + 1) → X := fun i ↦ (hP_ne x₀ i).some
  have hy₀ : ∀ i, y₀ i ∈ P x₀ i := fun i ↦ (hP_ne x₀ i).some_mem
  let dOut : Fin (d + 1) → Fin (d + 1) → ℕ :=
    fun i j ↦ Nat.card ↥(G.outNeighborSet (y₀ i) ∩ P x₀ j)
  let dIn : Fin (d + 1) → Fin (d + 1) → ℕ :=
    fun i j ↦ Nat.card ↥(G.inNeighborSet (y₀ i) ∩ P x₀ j)
  refine ⟨dOut, dIn, fun x ↦ ⟨⟨hP0 x, hP_ne x, hP_cov x, hP_disj x, hP_sub x⟩,
    ⟨hP_ne x, hP_cov x, hP_disj x, fun i j y hy ↦ ⟨?_, ?_⟩⟩, hP_card x⟩⟩
  · exact Nat.cast_injective ((hcard_out i j x y hy).trans (hcard_out i j x₀ (y₀ i) (hy₀ i)).symm)
  · exact Nat.cast_injective ((hcard_in i j x y hy).trans (hcard_in i j x₀ (y₀ i) (hy₀ i)).symm)

/-- For any commutative `d`-class association scheme `B` and strongly connected digraph `G` whose
adjacency matrix lies in the Bose--Mesner algebra of `B`, every vertex `x` admits an
$x$-distance-faithful equitable partition with `d + 1` cells whose intersection parameters and cell
sizes (`AssociationScheme.valency B i`) are independent of `x`. -/
theorem exists_distanceFaithful_equitable_of_mem_boseMesner {d : ℕ}
    {B : Fin (d + 1) → Matrix X X ℂ} (hB : IsCommAssociationScheme 0 B)
    {G : Digraph X} (hconn : G.IsStronglyConnected)
    (hmem : G.adjMatrix ℂ ∈ hB.isAssociationScheme.boseMesnerSubmodule) :
    ∃ dOut dIn : Fin (d + 1) → Fin (d + 1) → ℕ,
      ∃ P : X → Fin (d + 1) → Set X,
        ∀ x : X,
          IsDistanceFaithfulPartition G x (P x) ∧
          IsDigraphEquitablePartition G (P x) dOut dIn ∧
          ∀ i : Fin (d + 1), Nat.card ↥(P x i) = AssociationScheme.valency B i := by
  obtain ⟨dOut, dIn, h⟩ := exists_equitable_params_of_mem_boseMesner hB hconn hmem
  exact ⟨dOut, dIn, fun x i ↦ {y : X | B i x y = 1}, h⟩

end DistanceFaithfulBoseMesner

section DamerellTheorem
variable {X : Type*}

/-- Damerell's theorem (matrix association-scheme form): if a finite nonempty strongly connected
digraph `G` is Damerell distance-regular, then its distance-$i$ matrices `distMatrixFam G` form a
commutative `G.diam`-class association scheme with diagonal class `0`. -/
theorem isCommAssociationScheme_of_isDamerellDistanceRegular
    [Fintype X] [DecidableEq X] [Nonempty X] {G : Digraph X}
    (hconn : G.IsStronglyConnected) (hdam : IsDamerellDistanceRegular G) :
    IsCommAssociationScheme 0 (distMatrixFam G) := by
  classical
  obtain ⟨b, hb⟩ := hdam
  let A := G.adjMatrix ℂ
  have hA01 : AssociationScheme.IsZeroOneMatrix A := isZeroOneMatrix_adjMatrix G
  have hmul_AT : ∀ j : Fin (G.diam + 1),
      distMatrixFam G j * Aᵀ =
        ∑ i : Fin (G.diam + 1), (b i j : ℂ) • distMatrixFam G i := by
    intro j; ext x y
    let i : Fin (G.diam + 1) := ⟨G.dist x y, Nat.lt_succ_of_le (hconn.dist_le_diam x y)⟩
    have hcard := hb i j x y rfl
    rw [distMatrixFam_apply,
      zeroOne_mul_adjMatrix_transpose_apply (isZeroOneMatrix_distMatrix G j.1) G x y]
    have hset : {z : X | distMatrix G j.1 x z = 1} = outSphere G j.1 x := by
      ext z; simp [mem_outSphere_iff]
    rw [hset, hcard]
    exact (sum_smul_distMatrixFam_apply_eq hconn (fun k ↦ (b k j : ℂ)) rfl).symm
  have hspan_mul_AT : ∀ M ∈ distSpan G, M * Aᵀ ∈ distSpan G := by
    intro M hM
    obtain ⟨c, rfl⟩ := mem_distSpan_iff.mp hM
    rw [Finset.sum_mul]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [Matrix.smul_mul, hmul_AT j]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (distMatrixFam_mem_distSpan G i))
  have hAT_pow : ∀ m : ℕ, Aᵀ ^ m ∈ distSpan G := fun m ↦ by
    induction m with
    | zero => rw [pow_zero, ← distMatrix_zero hconn]; exact distMatrixFam_mem_distSpan G 0
    | succ m ih => rw [pow_succ]; exact hspan_mul_AT _ ih
  have hdist_rev_eq : ∀ {x y u v : X}, G.dist x y = G.dist u v →
      G.dist y x = G.dist v u := by
    intro x y u v huv
    rw [← G.dist_reverse x y, ← G.dist_reverse u v]
    refine dist_eq_of_forall_adjMatrix_pow_eq hconn.reverse fun m ↦ ?_
    obtain ⟨c, hc⟩ := mem_distSpan_iff.mp (hAT_pow m)
    rw [← G.adjMatrix_transpose ℂ, hc]
    let i : Fin (G.diam + 1) := ⟨G.dist x y, Nat.lt_succ_of_le (hconn.dist_le_diam x y)⟩
    exact (sum_smul_distMatrixFam_apply_eq hconn c (show G.dist x y = i.1 from rfl)).trans
      (sum_smul_distMatrixFam_apply_eq hconn c (show G.dist u v = i.1 from huv.symm)).symm
  have hex_pair : ∀ i : Fin (G.diam + 1), ∃ x y : X, G.dist x y = i.1 := fun i ↦
    exists_dist_eq_of_le_diam hconn (Nat.le_of_lt_succ i.2)
  let σ : Fin (G.diam + 1) → Fin (G.diam + 1) := fun i ↦
    let x := (hex_pair i).choose
    let y := (hex_pair i).choose_spec.choose
    ⟨G.dist y x, Nat.lt_succ_of_le (hconn.dist_le_diam y x)⟩
  have hσ_dist : ∀ (i : Fin (G.diam + 1)) (u v : X),
      G.dist u v = i.1 → G.dist v u = (σ i).1 := fun i u v huv ↦
    hdist_rev_eq (huv.trans (hex_pair i).choose_spec.choose_spec.symm)
  have hσ_inv : Involutive σ := fun i ↦ by
    obtain ⟨u, v, huv⟩ := hex_pair i
    exact Fin.ext ((hσ_dist (σ i) v u (hσ_dist i u v huv)).symm.trans huv)
  have htrans : ∀ i : Fin (G.diam + 1), (distMatrixFam G i)ᵀ = distMatrixFam G (σ i) := by
    intro i; ext x y
    simp only [Matrix.transpose_apply, distMatrixFam_apply, distMatrix_apply]
    have hiff : G.dist y x = i.1 ↔ G.dist x y = (σ i).1 :=
      ⟨hσ_dist i y x, fun hxy ↦ by simpa [hσ_inv i] using hσ_dist (σ i) x y hxy⟩
    by_cases h1 : G.dist y x = i.1 <;> by_cases h2 : G.dist x y = (σ i).1
    · simp [h1, h2]
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · simp [h1, h2]
  have hspan_trans : ∀ M ∈ distSpan G, Mᵀ ∈ distSpan G := by
    intro M hM; obtain ⟨c, rfl⟩ := mem_distSpan_iff.mp hM
    rw [Matrix.transpose_sum]
    exact Submodule.sum_mem _ fun i _ ↦ by
      rw [Matrix.transpose_smul, htrans i]
      exact Submodule.smul_mem _ _ (distMatrixFam_mem_distSpan G (σ i))
  have hA_mul_dist : ∀ k : Fin (G.diam + 1), A * distMatrixFam G k ∈ distSpan G := fun k ↦ by
    have hmem : (distMatrixFam G (σ k) * Aᵀ)ᵀ ∈ distSpan G := by
      refine hspan_trans _ ?_; rw [hmul_AT (σ k)]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (distMatrixFam_mem_distSpan G i)
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, htrans (σ k), hσ_inv k] at hmem
  have hA_mul_span : ∀ M ∈ distSpan G, A * M ∈ distSpan G := fun M hM ↦ by
    obtain ⟨c, rfl⟩ := mem_distSpan_iff.mp hM
    rw [Matrix.mul_sum]
    exact Submodule.sum_mem _ fun k _ ↦ by
      rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ (hA_mul_dist k)
  have hmem_adjAlg : ∀ m : ℕ, ∀ hm : m ≤ G.diam, distMatrix G m ∈ adjAlgebra G := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm; rcases m with _ | k
      · rw [distMatrix_zero hconn]; exact Subalgebra.one_mem _
      · let k' : Fin (G.diam + 1) := ⟨k, by omega⟩
        obtain ⟨c, hc⟩ := mem_distSpan_iff.mp (hA_mul_dist k')
        have hc_zero : ∀ h : Fin (G.diam + 1), k + 1 < h.1 → c h = 0 := by
          intro h hh
          obtain ⟨y, x, hyx⟩ := exists_dist_eq_of_le_diam hconn (Nat.le_of_lt_succ h.2)
          have heval : (A * distMatrixFam G k') y x = c h := by
            rw [hc]; exact sum_smul_distMatrixFam_apply_eq hconn c hyx
          rw [distMatrixFam_apply, AssociationScheme.mul_apply_eq_card_filter hA01
            (isZeroOneMatrix_distMatrix G k'.1)] at heval
          have hempty : (Finset.univ.filter fun z : X ↦
              A y z = 1 ∧ distMatrix G k'.1 z x = 1) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; rintro z - ⟨hyz, hzx⟩
            rw [adjMatrix_apply_eq_one_iff] at hyz
            rw [distMatrix_apply_eq_one_iff] at hzx
            dsimp [k'] at hzx
            have htri := hconn.dist_triangle y z x; have hdyz := hconn.dist_le_of_adj hyz; omega
          rw [hempty, Finset.card_empty, Nat.cast_zero] at heval; exact heval.symm
        let h_top : Fin (G.diam + 1) := ⟨k + 1, Nat.lt_succ_of_le hm⟩
        have hc_ne : c h_top ≠ 0 := by
          obtain ⟨y, x, hyx⟩ := exists_dist_eq_of_le_diam hconn hm
          have heval : (A * distMatrixFam G k') y x = c h_top := by
            rw [hc]; exact sum_smul_distMatrixFam_apply_eq hconn c hyx
          rw [distMatrixFam_apply, AssociationScheme.mul_apply_eq_card_filter hA01
            (isZeroOneMatrix_distMatrix G k'.1)] at heval
          obtain ⟨z, hyz, hzx⟩ :=
            exists_dist_eq_and_dist_eq_of_dist_eq_add hconn (show G.dist y x = 1 + k by omega)
          have hpos : 0 < #(Finset.univ.filter fun w : X ↦
              A y w = 1 ∧ distMatrix G k'.1 w x = 1) :=
            Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z,
              adjMatrix_apply_eq_one_iff.mpr (hconn.dist_eq_one_iff.mp hyz).1,
              by simp [k', distMatrix_apply, hzx]⟩⟩
          rw [← heval]; exact Nat.cast_ne_zero.mpr hpos.ne'
        have hmul_mem : A * distMatrixFam G k' ∈ adjAlgebra G :=
          Subalgebra.mul_mem _ (adjMatrix_mem_adjAlgebra G) (ih k (Nat.lt_succ_self k) (by omega))
        rw [hc, sum_fin_eq_sum_range_add_top c hm hc_zero] at hmul_mem
        have hsum_mem : (∑ r ∈ Finset.range (k + 1),
            (if hr : r < G.diam + 1 then c ⟨r, hr⟩ else 0) • distMatrix G r) ∈
            adjAlgebra G := Subalgebra.sum_mem _ fun r hr ↦ by
          have hr_lt : r < k + 1 := Finset.mem_range.mp hr
          rw [dite_eq_left (show r < G.diam + 1 by omega)]
          exact Subalgebra.smul_mem _ (ih r hr_lt (by omega)) _
        have htop_mem : c h_top • distMatrix G (k + 1) ∈ adjAlgebra G := by
          simpa using Subalgebra.sub_mem _ hmul_mem hsum_mem
        have hinv := Subalgebra.smul_mem _ htop_mem (c h_top)⁻¹
        rwa [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hinv
  have hfam_mem_adj : ∀ i : Fin (G.diam + 1), distMatrixFam G i ∈ adjAlgebra G := fun i ↦
    hmem_adjAlg i.1 (Nat.le_of_lt_succ i.2)
  have hpow_mul_span : ∀ (m : ℕ) (M : Matrix X X ℂ), M ∈ distSpan G → A ^ m * M ∈ distSpan G :=
    fun m M hM ↦ by
      induction m with
      | zero => simpa using hM
      | succ m ih => rw [pow_succ', Matrix.mul_assoc]; exact hA_mul_span _ ih
  have haeval_mul_span : ∀ (p : ℂ[X]) (M : Matrix X X ℂ),
      M ∈ distSpan G → aeval A p * M ∈ distSpan G := fun p M hM ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, Matrix.add_mul]; exact Submodule.add_mem _ hp hq
    | monomial n c =>
      rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
        Matrix.smul_mul]
      exact Submodule.smul_mem _ _ (hpow_mul_span n M hM)
  refine ⟨⟨fun i ↦ isZeroOneMatrix_distMatrix G i.1, fun i ↦ distMatrixFam_ne_zero hconn i,
    distMatrix_zero hconn, sum_distMatrixFam hconn, fun i ↦ ⟨σ i, htrans i⟩, fun i j ↦ ?_⟩,
    fun i j ↦ adjAlgebra_comm G (hfam_mem_adj i) (hfam_mem_adj j)⟩
  obtain ⟨p, hp⟩ := mem_adjAlgebra_iff.mp (hfam_mem_adj i)
  rw [← hp]
  exact mem_distSpan_iff.mp (haeval_mul_span p (distMatrixFam G j) (distMatrixFam_mem_distSpan G j))

/-- Damerell's theorem (relational association-scheme form): for a finite nonempty strongly
connected Damerell distance-regular digraph `G`, `(X, distRelFam G)` is a commutative
`G.diam`-class association scheme with diagonal class `0`. -/
theorem isCommRelAssociationScheme_of_isDamerellDistanceRegular
    [Finite X] [Nonempty X] {G : Digraph X}
    (hconn : G.IsStronglyConnected) (hdam : IsDamerellDistanceRegular G) :
    IsCommRelAssociationScheme 0 (distRelFam G) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  have hmat := isCommAssociationScheme_of_isDamerellDistanceRegular hconn hdam
  rwa [show distMatrixFam G = fun i ↦ AssociationScheme.relAdjMatrix ℂ (distRelFam G i) from
      funext fun i ↦ (relAdjMatrix_distRelFam G i).symm,
    isCommAssociationScheme_relAdjMatrix_iff] at hmat

end DamerellTheorem

section DistanceRegularBasicProperties
variable {X : Type*}

/-- In any strongly connected distance-regular digraph, the reverse distance `G.dist y x` depends
only on `x` and `i = G.dist x y` (constant on each out-sphere `outSphere G i x`). -/
theorem dist_symm_const_of_isDistanceRegularDigraph [Finite X] {G : Digraph X}
    (hconn : G.IsStronglyConnected) (hdr : IsDistanceRegularDigraph G)
    {i : ℕ} {x y z : X} (hy : y ∈ outSphere G i x) (hz : z ∈ outSphere G i x) :
    G.dist y x = G.dist z x := by
  have hmain : ∀ m : ℕ, ∀ (i : ℕ) (x y z : X),
      y ∈ outSphere G i x → z ∈ outSphere G i x → G.dist y x = m → G.dist z x = m := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro i x y z hy hz hym
      rcases m with _ | m'
      · have hyx : y = x := hconn.dist_eq_zero_iff.mp hym
        have hi0 : i = 0 := by rw [mem_outSphere_iff, hyx, G.dist_self] at hy; exact hy.symm
        have hzx : z = x :=
          (hconn.dist_eq_zero_iff.mp (by simpa [mem_outSphere_iff, hi0] using hz)).symm
        rw [hzx, G.dist_self]
      · obtain ⟨dOut, _, hP⟩ := hdr
        obtain ⟨w, hyw, hwx⟩ :=
          exists_dist_eq_and_dist_eq_of_dist_eq_add hconn (show G.dist y x = 1 + m' by omega)
        have hadj_yw : G.Adj y w := (hconn.dist_eq_one_iff.mp hyw).1
        let j : ℕ := G.dist x w
        have hi_le : i ≤ G.diam := by
          rw [mem_outSphere_iff] at hy; exact hy ▸ hconn.dist_le_diam x y
        let i' : Fin (G.diam + 1) := ⟨i, Nat.lt_succ_of_le hi_le⟩
        let j' : Fin (G.diam + 1) := ⟨j, Nat.lt_succ_of_le (hconn.dist_le_diam x w)⟩
        have hcard_y : Nat.card ↥(G.outNeighborSet y ∩ outSphere G j' x) = dOut i' j' :=
          ((hP x).2.2.2 i' j' y (by simpa [i'] using hy)).1
        have hcard_z : Nat.card ↥(G.outNeighborSet z ∩ outSphere G j' x) = dOut i' j' :=
          ((hP x).2.2.2 i' j' z (by simpa [i'] using hz)).1
        have hpos_z : 0 < Nat.card ↥(G.outNeighborSet z ∩ outSphere G j' x) := by
          rw [hcard_z, ← hcard_y]
          have : Finite ↥(G.outNeighborSet y ∩ outSphere G j' x) := Subtype.finite
          exact Finite.card_pos_iff.mpr ⟨⟨w, hadj_yw, rfl⟩⟩
        obtain ⟨⟨w', hadj_zw', hw'_sph⟩⟩ := Finite.card_pos_iff.mp hpos_z
        have hw'_x : G.dist w' x = m' :=
          ih m' (Nat.lt_succ_self m') j x w w' rfl hw'_sph hwx
        have hzx_le : G.dist z x ≤ m' + 1 := by
          have htri := hconn.dist_triangle z w' x; have hzw' := hconn.dist_le_of_adj hadj_zw'; omega
        by_contra hne
        have hlt : G.dist z x < m' + 1 := lt_of_le_of_ne hzx_le hne
        have hyx' : G.dist y x = G.dist z x := ih (G.dist z x) hlt i x z y hz hy rfl
        omega
  exact (hmain (G.dist y x) i x y z hy hz rfl).symm

/-- In a finite nonempty strongly connected distance-regular digraph, there is a permutation `σ`
of `Fin (G.diam + 1)` such that `inSphere G i.1 x = outSphere G (σ i).1 x` for all `x` and `i`,
and consequently the in-sphere partition is equitable with uniform parameters. -/
theorem exists_perm_inSphere_eq_outSphere_of_isDistanceRegularDigraph
    [Finite X] [Nonempty X] {G : Digraph X} (hconn : G.IsStronglyConnected)
    (hdr : IsDistanceRegularDigraph G) :
    ∃ (σ : Equiv.Perm (Fin (G.diam + 1)))
      (dOut' dIn' : Fin (G.diam + 1) → Fin (G.diam + 1) → ℕ),
      (∀ (x : X) (i : Fin (G.diam + 1)), inSphere G i.1 x = outSphere G (σ i).1 x) ∧
      (∀ x : X, IsDigraphEquitablePartition G
        (fun i : Fin (G.diam + 1) ↦ inSphere G i.1 x) dOut' dIn') := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  have hAS := isCommAssociationScheme_of_isDamerellDistanceRegular hconn
    hdr.isDamerellDistanceRegular
  let f := hAS.1.transposeIndex
  let σ : Equiv.Perm (Fin (G.diam + 1)) :=
    ⟨f, f, hAS.1.transposeIndex_involutive, hAS.1.transposeIndex_involutive⟩
  have hset : ∀ (x : X) (i : Fin (G.diam + 1)), inSphere G i.1 x = outSphere G (σ i).1 x := by
    intro x i; ext y
    have he := congr_fun (congr_fun (hAS.1.transpose_eq i) x) y
    simp only [Matrix.transpose_apply, distMatrixFam_apply, distMatrix_apply, mem_inSphere_iff,
      mem_outSphere_iff] at he ⊢
    by_cases h1 : G.dist y x = i.1 <;> by_cases h2 : G.dist x y = (σ i).1
    · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
    · exfalso; simp only [h1, ↓reduceIte] at he
      split_ifs at he with h
      · exact h2 h
      · exact one_ne_zero he
    · exfalso; simp only [h1, ↓reduceIte] at he
      split_ifs at he with h
      · exact one_ne_zero he.symm
      · exact h h2
    · exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩
  obtain ⟨dOut, dIn, hP⟩ := hdr
  refine ⟨σ, fun i j ↦ dOut (σ i) (σ j), fun i j ↦ dIn (σ i) (σ j), hset, fun x ↦ ?_⟩
  rw [show (fun i : Fin (G.diam + 1) ↦ inSphere G i.1 x) =
      fun i : Fin (G.diam + 1) ↦ outSphere G (σ i).1 x from funext (hset x)]
  obtain ⟨hne, hcov, hdisj, hpar⟩ := hP x
  refine ⟨fun i ↦ hne (σ i), ?_, fun i j hij ↦ hdisj (σ.injective.ne hij),
    fun i j y hy ↦ hpar (σ i) (σ j) y hy⟩
  rw [← hcov]; ext y; simp only [Set.mem_iUnion]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩

/-- For any strongly connected distance-regular digraph `G`, the families of out-spheres and
in-spheres around every vertex `x` coincide as sets, and the in-sphere partition around `x` is
equitable with uniform parameters independent of `x`. -/
theorem inSphere_equitable_and_set_eq_of_isDistanceRegularDigraph
    [Finite X] {G : Digraph X} (hconn : G.IsStronglyConnected)
    (hdr : IsDistanceRegularDigraph G) :
    (∀ x : X, Set.range (fun i : Fin (G.diam + 1) ↦ outSphere G i.1 x) =
      Set.range (fun i : Fin (G.diam + 1) ↦ inSphere G i.1 x)) ∧
    ∃ dOut' dIn' : Fin (G.diam + 1) → Fin (G.diam + 1) → ℕ,
      ∀ x : X, IsDigraphEquitablePartition G
        (fun i : Fin (G.diam + 1) ↦ inSphere G i.1 x) dOut' dIn' := by
  rcases isEmpty_or_nonempty X with hE | _
  · exact ⟨fun x ↦ hE.elim x, fun _ _ ↦ 0, fun _ _ ↦ 0, fun x ↦ hE.elim x⟩
  · obtain ⟨σ, dOut', dIn', hset, heq⟩ :=
      exists_perm_inSphere_eq_outSphere_of_isDistanceRegularDigraph hconn hdr
    refine ⟨fun x ↦ ?_, dOut', dIn', heq⟩
    simp_rw [hset x]
    exact (σ.surjective.range_comp (fun i : Fin (G.diam + 1) ↦ outSphere G i.1 x)).symm

/-- **Damerell's girth-transpose and diameter theorem**: in a nontrivial finite loopless strongly
connected Damerell distance-regular digraph `G` of girth `g = G.egirth.toNat`, we have `2 ≤ g`,
`(distMatrix G i)ᵀ = distMatrix G (g - i)` for all `1 ≤ i ≤ g - 1`, and if `3 ≤ g`, then
`G.diam = g` or `G.diam = g - 1`. -/
theorem damerell_transpose_and_diam_eq_girth_or_pred
    [Finite X] [Nontrivial X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    (hdam : IsDamerellDistanceRegular G) :
    2 ≤ G.egirth.toNat ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ G.egirth.toNat - 1 →
        (distMatrix G i)ᵀ = distMatrix G (G.egirth.toNat - i)) ∧
      (3 ≤ G.egirth.toNat →
        G.diam = G.egirth.toNat ∨ G.diam = G.egirth.toNat - 1) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  set g := G.egirth.toNat
  have hg_ne : G.egirth ≠ ⊤ := egirth_ne_top hconn
  have hg_coe : (g : ℕ∞) = G.egirth := ENat.natCast_toNat hg_ne
  have hg2 : 2 ≤ g := two_le_girth hloop hconn
  have hg_pos : 0 < g := by omega
  obtain ⟨v₀, c, hc, hc_len⟩ := Digraph.exists_isCycle_length_eq_egirth_of_ne_top hg_ne
  have hc_len' : c.length = g := Nat.cast_injective (R := ℕ∞) (hc_len.trans hg_coe.symm)
  obtain ⟨C⟩ := (Digraph.exists_isCycle_length_eq_iff_nonempty_indexedCycle
    (by omega : 1 ≤ g)).mp ⟨v₀, c, hc, hc_len'⟩
  have hcyc_le : ∀ (k a : ℕ),
      G.dist (C.vertex ⟨a % g, Nat.mod_lt _ hg_pos⟩)
        (C.vertex ⟨(a + k) % g, Nat.mod_lt _ hg_pos⟩) ≤ k := by
    intro k; induction k with
    | zero => intro a; simp
    | succ k ih =>
      intro a
      let u := C.vertex ⟨a % g, Nat.mod_lt _ hg_pos⟩
      let z := C.vertex ⟨(a + k) % g, Nat.mod_lt _ hg_pos⟩
      let w := C.vertex ⟨(a + (k + 1)) % g, Nat.mod_lt _ hg_pos⟩
      have hadj : G.Adj z w := by
        have hstep := C.adj_step ⟨(a + k) % g, Nat.mod_lt _ hg_pos⟩
        have hidx : (⟨((a + k) % g + 1) % g, Nat.mod_lt _ hg_pos⟩ : Fin g) =
            ⟨(a + (k + 1)) % g, Nat.mod_lt _ hg_pos⟩ := by
          ext; dsimp; rw [Nat.add_mod ((a + k) % g) 1 g, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        rwa [hidx] at hstep
      have htri := hconn.dist_triangle u z w
      have hzw := hconn.dist_le_of_adj hadj
      have huz : G.dist u z ≤ k := ih a
      change G.dist u w ≤ k + 1
      omega
  have hcyc_dist : ∀ i : ℕ, 1 ≤ i → i ≤ g - 1 → ∃ hi_lt : i < g,
      G.dist (C.vertex ⟨0, hg_pos⟩) (C.vertex ⟨i, hi_lt⟩) = i ∧
      G.dist (C.vertex ⟨i, hi_lt⟩) (C.vertex ⟨0, hg_pos⟩) = g - i := by
    intro i hi1 hig; have hi_lt : i < g := by omega
    refine ⟨hi_lt, ?_⟩
    let u := C.vertex ⟨0, hg_pos⟩; let w := C.vertex ⟨i, hi_lt⟩
    have huw_le : G.dist u w ≤ i := by
      simpa [u, w, Nat.mod_eq_of_lt hg_pos, Nat.mod_eq_of_lt hi_lt] using hcyc_le i 0
    have hwu_le : G.dist w u ≤ g - i := by
      have hadd : (i + (g - i)) % g = 0 := by rw [show i + (g - i) = g by omega, Nat.mod_self]
      simpa [u, w, Nat.mod_eq_of_lt hi_lt, hadd] using hcyc_le (g - i) i
    have hne : u ≠ w := fun h ↦ by
      have hfin := congr_arg Fin.val (C.injective h); dsimp at hfin; omega
    obtain ⟨p, -, hp⟩ := hconn.exists_isPath_length_eq_dist u w
    obtain ⟨q, -, hq⟩ := hconn.exists_isPath_length_eq_dist w u
    have hcomp_len : (p.comp q).length = p.length + q.length :=
      @Quiver.Path.length_comp X ⟨G.AdjHom⟩ u w p u q
    have hpos : 0 < (p.comp q).length := by
      rw [hcomp_len, hp, hq]; have h1 := hconn.dist_pos_of_ne hne; omega
    have heg_le := Digraph.egirth_le_length_of_closed_walk (p.comp q) hpos
    rw [← hg_coe, hcomp_len, hp, hq] at heg_le
    have hsum : g ≤ G.dist u w + G.dist w u := Nat.cast_le.mp heg_le
    change G.dist u w = i ∧ G.dist w u = g - i
    exact ⟨by omega, by omega⟩
  have hAS := isCommAssociationScheme_of_isDamerellDistanceRegular hconn hdam
  have hpart1 : ∀ i : ℕ, 1 ≤ i → i ≤ g - 1 → (distMatrix G i)ᵀ = distMatrix G (g - i) := by
    intro i hi1 hig
    obtain ⟨hi_lt, hd1, hd2⟩ := hcyc_dist i hi1 hig
    let i' : Fin (G.diam + 1) := ⟨i, Nat.lt_succ_of_le (hd1 ▸ hconn.dist_le_diam _ _)⟩
    let j' : Fin (G.diam + 1) := ⟨g - i, Nat.lt_succ_of_le (hd2 ▸ hconn.dist_le_diam _ _)⟩
    have htr := hAS.1.transpose_eq i'
    have he := congr_fun (congr_fun htr (C.vertex ⟨i, hi_lt⟩)) (C.vertex ⟨0, hg_pos⟩)
    have hlhs : ((distMatrixFam G i')ᵀ) (C.vertex ⟨i, hi_lt⟩) (C.vertex ⟨0, hg_pos⟩) = 1 := by
      simp [i', distMatrix_apply, hd1]
    rw [hlhs] at he
    have hmem : G.dist (C.vertex ⟨i, hi_lt⟩) (C.vertex ⟨0, hg_pos⟩) =
        (hAS.1.transposeIndex i').1 := by
      simp only [distMatrixFam_apply, distMatrix_apply] at he
      split_ifs at he with h
      · exact h
      · exact absurd he one_ne_zero
    have hidx : hAS.1.transposeIndex i' = j' := Fin.ext (hmem.symm.trans hd2)
    rw [hidx] at htr; exact htr
  refine ⟨hg2, hpart1, fun hg3 ↦ ?_⟩
  obtain ⟨_, -, hd2⟩ := hcyc_dist 1 le_rfl (by omega)
  have hge : g - 1 ≤ G.diam := hd2 ▸ hconn.dist_le_diam _ _
  by_contra hnot
  have hgt : g + 1 ≤ G.diam := by omega
  obtain ⟨w₀, w_end, hdist_end⟩ := exists_dist_eq_of_le_diam hconn hgt
  obtain ⟨w₂, hw02, hw2end⟩ :=
    exists_dist_eq_and_dist_eq_of_dist_eq_add hconn
      (show G.dist w₀ w_end = 2 + (g - 1) by omega)
  have hw20 : G.dist w₂ w₀ = g - 2 := by
    have he := congr_fun (congr_fun (hpart1 2 (by omega) (by omega)) w₂) w₀
    simp only [Matrix.transpose_apply, distMatrix_apply, hw02, ↓reduceIte] at he
    split_ifs at he with h; exacts [h, absurd he one_ne_zero]
  have hwend2 : G.dist w_end w₂ = 1 := by
    have he := congr_fun (congr_fun (hpart1 (g - 1) (by omega) le_rfl) w_end) w₂
    simp only [Matrix.transpose_apply, distMatrix_apply, hw2end, ↓reduceIte] at he
    split_ifs at he with h; exacts [h.trans (by omega), absurd he one_ne_zero]
  have htri_rev := hconn.dist_triangle w_end w₂ w₀
  have hne_end : w_end ≠ w₀ := fun h ↦ by rw [h, G.dist_self] at hdist_end; omega
  have hr_pos : 1 ≤ G.dist w_end w₀ := hconn.dist_pos_of_ne hne_end
  have hr_le : G.dist w_end w₀ ≤ g - 1 := by omega
  let r := G.dist w_end w₀
  have hback : G.dist w₀ w_end = g - r := by
    have he := congr_fun (congr_fun (hpart1 r hr_pos hr_le) w₀) w_end
    simp only [Matrix.transpose_apply, distMatrix_apply, show G.dist w_end w₀ = r from rfl,
      ↓reduceIte] at he
    split_ifs at he with h; exacts [h, absurd he one_ne_zero]
  omega

/-- For every strongly connected distance-regular digraph `G`, the transpose of each distance-$i$
matrix `distMatrixFam G i` is again a distance matrix in `Set.range (distMatrixFam G)`. -/
theorem transpose_distMatrixFam_mem_range_of_isDistanceRegularDigraph
    [Finite X] [Nonempty X] {G : Digraph X}
    (hconn : G.IsStronglyConnected) (hdr : IsDistanceRegularDigraph G)
    (i : Fin (G.diam + 1)) :
    (distMatrixFam G i)ᵀ ∈ Set.range (distMatrixFam G) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  obtain ⟨j, hj⟩ :=
    (isCommAssociationScheme_of_isDamerellDistanceRegular hconn
      hdr.isDamerellDistanceRegular).1.exists_transpose i
  exact ⟨j, hj.symm⟩

end DistanceRegularBasicProperties

/-! ### Section 5: Polynomial Structure, Characterization A, and Characterization B -/

section SectionFive
variable {X : Type*}

private lemma distMatrixFam_mul_adjMatrix_eq_sum_dIn [Fintype X] {G : Digraph X}
    (hconn : G.IsStronglyConnected) (hdr : IsDistanceRegularDigraph G) :
    ∃ dIn : Fin (G.diam + 1) → Fin (G.diam + 1) → ℕ,
      (∀ i : Fin (G.diam + 1),
        distMatrixFam G i * G.adjMatrix ℂ =
          ∑ h : Fin (G.diam + 1), (dIn h i : ℂ) • distMatrixFam G h) ∧
      (∀ i h : Fin (G.diam + 1), i.1 + 1 < h.1 → dIn h i = 0) ∧
      (∀ i h : Fin (G.diam + 1), h.1 = i.1 + 1 → dIn h i ≠ 0) := by
  classical
  obtain ⟨_, dIn, hP⟩ := hdr
  have hmul : ∀ i : Fin (G.diam + 1),
      distMatrixFam G i * G.adjMatrix ℂ =
        ∑ h : Fin (G.diam + 1), (dIn h i : ℂ) • distMatrixFam G h := by
    intro i; ext x y
    let j : Fin (G.diam + 1) := ⟨G.dist x y, Nat.lt_succ_of_le (hconn.dist_le_diam x y)⟩
    have hcard : Nat.card ↥(G.inNeighborSet y ∩ outSphere G i.1 x) = dIn j i :=
      ((hP x).2.2.2 j i y rfl).2
    rw [distMatrixFam_apply,
      zeroOne_mul_adjMatrix_apply (isZeroOneMatrix_distMatrix G i.1) G x y]
    have hset : {z : X | distMatrix G i.1 x z = 1} = outSphere G i.1 x := by
      ext z; simp [mem_outSphere_iff]
    rw [hset, hcard]
    exact (sum_smul_distMatrixFam_apply_eq hconn (fun h ↦ (dIn h i : ℂ)) rfl).symm
  refine ⟨dIn, hmul, fun i h hlt ↦ ?_, fun i h heq ↦ ?_⟩
  · rcases isEmpty_or_nonempty X with hE | _
    · have : G.diam = 0 :=
        Nat.eq_zero_of_le_zero (hconn.diam_le_iff.mpr fun x _ ↦ hE.elim x)
      omega
    · obtain ⟨x, y, hxy⟩ := exists_dist_eq_of_le_diam hconn (Nat.le_of_lt_succ h.2)
      have hcard : Nat.card ↥(G.inNeighborSet y ∩ outSphere G i.1 x) = dIn h i :=
        ((hP x).2.2.2 h i y (mem_outSphere_iff.mpr hxy)).2
      rw [← hcard]
      have _ : IsEmpty ↥(G.inNeighborSet y ∩ outSphere G i.1 x) := ⟨fun ⟨z, hzy, hxz⟩ ↦ by
        have htri := hconn.dist_triangle x z y; have hdzy := hconn.dist_le_of_adj hzy
        rw [mem_outSphere_iff] at hxz; omega⟩
      exact Nat.card_of_isEmpty
  · rcases isEmpty_or_nonempty X with hE | _
    · have : G.diam = 0 :=
        Nat.eq_zero_of_le_zero (hconn.diam_le_iff.mpr fun x _ ↦ hE.elim x)
      omega
    · obtain ⟨x, y, hxy⟩ := exists_dist_eq_of_le_diam hconn (Nat.le_of_lt_succ h.2)
      obtain ⟨z, hxz, hzy⟩ :=
        exists_dist_eq_and_dist_eq_of_dist_eq_add hconn (show G.dist x y = i.1 + 1 by omega)
      have hadj : G.Adj z y := (hconn.dist_eq_one_iff.mp hzy).1
      have hcard : Nat.card ↥(G.inNeighborSet y ∩ outSphere G i.1 x) = dIn h i :=
        ((hP x).2.2.2 h i y (mem_outSphere_iff.mpr hxy)).2
      rw [← hcard]
      exact (Finite.card_pos_iff.mpr ⟨⟨z, hadj, hxz⟩⟩).ne'

/-- In any strongly connected distance-regular digraph, the right-multiplication recurrence
`distMatrixFam G i * G.adjMatrix ℂ = ∑ h, p1 i h • distMatrixFam G h` holds. -/
theorem exists_distMatrixFam_mul_adjMatrix_eq_sum [Fintype X] {G : Digraph X}
    (hconn : G.IsStronglyConnected) (hdr : IsDistanceRegularDigraph G) :
    ∃ p1 : Fin (G.diam + 1) → Fin (G.diam + 1) → ℂ,
      ∀ i : Fin (G.diam + 1),
        distMatrixFam G i * G.adjMatrix ℂ =
          ∑ h : Fin (G.diam + 1), p1 i h • distMatrixFam G h := by
  obtain ⟨dIn, hmul, -, -⟩ := distMatrixFam_mul_adjMatrix_eq_sum_dIn hconn hdr
  exact ⟨fun i h ↦ (dIn h i : ℂ), hmul⟩

/-- Exact-degree distance-$i$ polynomials: for a strongly connected distance-regular digraph `G`,
each distance matrix `distMatrixFam G i` equals `aeval (G.adjMatrix ℂ) p` for a polynomial `p` of
exact degree `i`. -/
theorem exists_poly_degree_eq_distMatrixFam_of_isDistanceRegularDigraph
    [Fintype X] [DecidableEq X] {G : Digraph X}
    (hconn : G.IsStronglyConnected) (hdr : IsDistanceRegularDigraph G)
    (i : Fin (G.diam + 1)) :
    ∃ p : ℂ[X], p.degree = (i.1 : WithBot ℕ) ∧
      distMatrixFam G i = Polynomial.aeval (G.adjMatrix ℂ) p := by
  obtain ⟨dIn, hmul, hzero, hne⟩ := distMatrixFam_mul_adjMatrix_eq_sum_dIn hconn hdr
  have hstrong : ∀ m : ℕ, ∀ hm : m ≤ G.diam,
      ∃ p : ℂ[X], p.degree = (m : WithBot ℕ) ∧
        distMatrix G m = Polynomial.aeval (G.adjMatrix ℂ) p := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm; rcases m with _ | k
      · exact ⟨1, Polynomial.degree_one, by rw [map_one, distMatrix_zero hconn]⟩
      · obtain ⟨pk, hpk_deg, hpk_eq⟩ := ih k (Nat.lt_succ_self k) (by omega)
        let k' : Fin (G.diam + 1) := ⟨k, by omega⟩
        let k1' : Fin (G.diam + 1) := ⟨k + 1, Nat.lt_succ_of_le hm⟩
        have hk_ne_top : ((dIn k1' k' : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hne k' k1' rfl)
        have hpoly_rec : ∀ r : ℕ, ∃ q : ℂ[X],
            (r < k + 1 → q.degree ≤ (r : WithBot ℕ) ∧
              distMatrix G r = Polynomial.aeval (G.adjMatrix ℂ) q) := fun r ↦ by
          by_cases hr : r < k + 1
          · obtain ⟨q, hqdeg, hqeq⟩ := ih r hr (by omega); exact ⟨q, fun _ ↦ ⟨hqdeg.le, hqeq⟩⟩
          · exact ⟨0, fun h ↦ absurd h hr⟩
        let pr : ℕ → ℂ[X] := fun r ↦ (hpoly_rec r).choose
        have hpr : ∀ r ∈ Finset.range (k + 1),
            (pr r).degree ≤ (r : WithBot ℕ) ∧
              distMatrix G r = Polynomial.aeval (G.adjMatrix ℂ) (pr r) :=
          fun r hr ↦ (hpoly_rec r).choose_spec (Finset.mem_range.mp hr)
        let lowPoly : ℂ[X] := ∑ r ∈ Finset.range (k + 1),
          C (if hr : r < G.diam + 1 then (dIn ⟨r, hr⟩ k' : ℂ) else 0) * pr r
        have hlow_deg : lowPoly.degree ≤ (k : WithBot ℕ) := by
          refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun r hr ↦ ?_)
          refine (Polynomial.degree_mul_le _ _).trans ?_
          have hk_le : (r : WithBot ℕ) ≤ (k : WithBot ℕ) :=
            WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
          exact (add_le_add Polynomial.degree_C_le ((hpr r hr).1.trans hk_le)).trans_eq
            (zero_add _)
        have htop_deg : (pk * Polynomial.X).degree = ((k + 1 : ℕ) : WithBot ℕ) := by
          have hpk_ne : pk ≠ 0 := fun h0 ↦
            WithBot.bot_ne_coe ((h0 ▸ hpk_deg).symm.trans Polynomial.degree_zero).symm
          rw [Polynomial.degree_mul, hpk_deg, Polynomial.degree_X]; rfl
        have hlt_deg : lowPoly.degree < (pk * Polynomial.X).degree :=
          htop_deg ▸ hlow_deg.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self k))
        refine ⟨C (dIn k1' k' : ℂ)⁻¹ * (pk * Polynomial.X - lowPoly), ?_, ?_⟩
        · rw [Polynomial.degree_C_mul (inv_ne_zero hk_ne_top),
            Polynomial.degree_sub_eq_left_of_degree_lt hlt_deg, htop_deg]
        · have haeval_low : Polynomial.aeval (G.adjMatrix ℂ) lowPoly =
              ∑ r ∈ Finset.range (k + 1),
                (if hr : r < G.diam + 1 then (dIn ⟨r, hr⟩ k' : ℂ) else 0) • distMatrix G r := by
            simp only [lowPoly, map_sum, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one,
              Matrix.smul_mul, Matrix.one_mul]
            exact Finset.sum_congr rfl fun r hr ↦ by rw [← (hpr r hr).2]
          have hmul_eq : Polynomial.aeval (G.adjMatrix ℂ) (pk * Polynomial.X) =
              distMatrixFam G k' * G.adjMatrix ℂ := by
            rw [map_mul, aeval_X, ← hpk_eq]; rfl
          rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
            map_sub, hmul_eq, haeval_low, hmul k',
            sum_fin_eq_sum_range_add_top (fun h ↦ (dIn h k' : ℂ)) hm (fun h hh ↦ by
              simp [hzero k' h hh]),
            add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hk_ne_top, one_smul]
  exact hstrong i.1 (Nat.le_of_lt_succ i.2)

/-- Polynomial representation, intersection-number support/positivity, and pairwise commutativity of
distance-$i$ matrices of a strongly connected distance-regular digraph. -/
theorem isDistanceRegularDigraph_polynomial_and_comm
    [Fintype X] [DecidableEq X] [Nonempty X] {G : Digraph X}
    (hconn : G.IsStronglyConnected) (hdr : IsDistanceRegularDigraph G) :
    (∀ i : Fin (G.diam + 1), ∃ p : ℂ[X],
      p.degree ≤ (i.1 : WithBot ℕ) ∧
      distMatrixFam G i = Polynomial.aeval (G.adjMatrix ℂ) p) ∧
    (∃ pInt : Fin (G.diam + 1) → Fin (G.diam + 1) → Fin (G.diam + 1) → ℂ,
      (∀ i j : Fin (G.diam + 1),
        distMatrixFam G i * distMatrixFam G j =
          ∑ h : Fin (G.diam + 1), pInt i j h • distMatrixFam G h) ∧
      (∀ i j h : Fin (G.diam + 1), i.1 + j.1 < h.1 → pInt i j h = 0) ∧
      (∀ i j h : Fin (G.diam + 1), h.1 = i.1 + j.1 → pInt i j h ≠ 0) ∧
      (∀ i j h : Fin (G.diam + 1), pInt i j h = pInt j i h)) ∧
    (∀ i j : Fin (G.diam + 1),
      distMatrixFam G i * distMatrixFam G j = distMatrixFam G j * distMatrixFam G i) := by
  have hB := isCommAssociationScheme_of_isDamerellDistanceRegular
    hconn hdr.isDamerellDistanceRegular
  let pInt : Fin (G.diam + 1) → Fin (G.diam + 1) → Fin (G.diam + 1) → ℂ :=
    fun i j h ↦ (AssociationScheme.intersectionNumber (distMatrixFam G) i j h : ℂ)
  refine ⟨fun i ↦ ?_, ⟨pInt, fun i j ↦ hB.1.mul_eq_sum_intersectionNumber i j,
    fun i j h hgt ↦ ?_, fun i j h heq ↦ ?_, fun i j h ↦ ?_⟩, fun i j ↦ hB.mul_comm i j⟩
  · obtain ⟨p, hdeg, heq⟩ :=
      exists_poly_degree_eq_distMatrixFam_of_isDistanceRegularDigraph hconn hdr i
    exact ⟨p, hdeg.le, heq⟩
  · obtain ⟨x, y, hxy⟩ := exists_dist_eq_of_le_diam hconn (Nat.le_of_lt_succ h.2)
    have heval : (distMatrixFam G i * distMatrixFam G j) x y = pInt i j h := by
      rw [hB.1.mul_eq_sum_intersectionNumber i j]
      exact sum_smul_distMatrixFam_apply_eq hconn (pInt i j) hxy
    rw [distMatrixFam_apply, distMatrixFam_apply, AssociationScheme.mul_apply_eq_card_filter
      (isZeroOneMatrix_distMatrix G i.1) (isZeroOneMatrix_distMatrix G j.1)] at heval
    have hempty : (Finset.univ.filter fun z : X ↦
        distMatrix G i.1 x z = 1 ∧ distMatrix G j.1 z y = 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; rintro z - ⟨hxz, hzy⟩
      rw [distMatrix_apply_eq_one_iff] at hxz hzy
      have htri := hconn.dist_triangle x z y; omega
    rw [hempty, Finset.card_empty, Nat.cast_zero] at heval; exact heval.symm
  · obtain ⟨x, y, hxy⟩ := exists_dist_eq_of_le_diam hconn (Nat.le_of_lt_succ h.2)
    have heval : (distMatrixFam G i * distMatrixFam G j) x y = pInt i j h := by
      rw [hB.1.mul_eq_sum_intersectionNumber i j]
      exact sum_smul_distMatrixFam_apply_eq hconn (pInt i j) hxy
    rw [distMatrixFam_apply, distMatrixFam_apply, AssociationScheme.mul_apply_eq_card_filter
      (isZeroOneMatrix_distMatrix G i.1) (isZeroOneMatrix_distMatrix G j.1)] at heval
    obtain ⟨z, hxz, hzy⟩ := exists_dist_eq_and_dist_eq_of_dist_eq_add hconn (hxy.trans heq)
    have hpos : 0 < #(Finset.univ.filter fun w : X ↦
        distMatrix G i.1 x w = 1 ∧ distMatrix G j.1 w y = 1) :=
      Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z,
        by simp [distMatrix_apply, hxz], by simp [distMatrix_apply, hzy]⟩⟩
    rw [← heval]; exact Nat.cast_ne_zero.mpr hpos.ne'
  · exact congr_arg Nat.cast (hB.intersectionNumber_comm i j h)

/-- **Characterization A** (matrix association-scheme form): a finite nonempty loopless strongly
connected digraph `G` is distance-regular if and only if its distance-$i$ matrices `distMatrixFam G`
form a commutative `G.diam`-class association scheme. -/
theorem isDistanceRegularDigraph_iff_isCommAssociationScheme
    [Fintype X] [DecidableEq X] [Nonempty X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected) :
    IsDistanceRegularDigraph G ↔ IsCommAssociationScheme 0 (distMatrixFam G) := by
  refine ⟨fun hdr ↦ isCommAssociationScheme_of_isDamerellDistanceRegular
      hconn hdr.isDamerellDistanceRegular, fun hB ↦ ?_⟩
  have hmem : G.adjMatrix ℂ ∈ hB.isAssociationScheme.boseMesnerSubmodule := by
    rcases subsingleton_or_nontrivial X with _ | _
    · have hA0 : G.adjMatrix ℂ = 0 := by
        ext x y
        rw [Subsingleton.elim y x, Digraph.adjMatrix_apply_of_not_adj (hloop x), Matrix.zero_apply]
      rw [hA0]; exact Submodule.zero_mem _
    · let i₁ : Fin (G.diam + 1) := ⟨1, Nat.lt_succ_of_le (one_le_diam hconn)⟩
      rw [(distMatrix_one hloop hconn).symm]
      exact hB.isAssociationScheme.apply_mem_boseMesnerSubmodule i₁
  obtain ⟨dOut, dIn, hP⟩ := exists_equitable_params_of_mem_boseMesner hB hconn hmem
  refine ⟨dOut, dIn, fun x ↦ ?_⟩
  have hset : (fun i : Fin (G.diam + 1) ↦ {y : X | distMatrixFam G i x y = 1}) =
      fun i : Fin (G.diam + 1) ↦ outSphere G i.1 x := by
    funext i; ext y; simp [mem_outSphere_iff]
  have hPx := (hP x).2.1
  dsimp only at hPx
  rwa [hset] at hPx

/-- **Characterization A** (relational association-scheme form): a finite nonempty loopless strongly
connected digraph `G` is distance-regular if and only if `(X, distRelFam G)` is a commutative
`G.diam`-class association scheme. -/
theorem isDistanceRegularDigraph_iff_isCommRelAssociationScheme
    [Finite X] [Nonempty X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected) :
    IsDistanceRegularDigraph G ↔ IsCommRelAssociationScheme 0 (distRelFam G) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  rw [isDistanceRegularDigraph_iff_isCommAssociationScheme hloop hconn,
    show distMatrixFam G = fun i ↦ AssociationScheme.relAdjMatrix ℂ (distRelFam G i) from
      funext fun i ↦ (relAdjMatrix_distRelFam G i).symm,
    isCommAssociationScheme_relAdjMatrix_iff]

/-- Every strongly connected distance-regular digraph `G` has spectrally maximum diameter, i.e.
the number of distinct complex eigenvalues of `G.adjMatrix ℂ` equals `G.diam + 1`. -/
theorem numDistinctEigenvalues_eq_diam_add_one_of_isDistanceRegularDigraph
    [Fintype X] [DecidableEq X] [Nonempty X] {G : Digraph X}
    (hconn : G.IsStronglyConnected) (hdr : IsDistanceRegularDigraph G) :
    numDistinctEigenvalues (G.adjMatrix ℂ) = G.diam + 1 := by
  have hB := isCommAssociationScheme_of_isDamerellDistanceRegular
    hconn hdr.isDamerellDistanceRegular
  obtain ⟨p1, hp1⟩ := exists_distMatrixFam_mul_adjMatrix_eq_sum hconn hdr
  have hA_in_span : G.adjMatrix ℂ ∈ distSpan G := by
    have h0 := hp1 0; change distMatrix G 0 * G.adjMatrix ℂ = _ at h0
    rw [distMatrix_zero hconn, Matrix.one_mul] at h0
    rw [h0]; exact mem_distSpan_iff.mpr ⟨p1 0, rfl⟩
  have hA_in_bm : G.adjMatrix ℂ ∈ hB.isAssociationScheme.boseMesnerSubalgebra :=
    hB.isAssociationScheme.mem_boseMesnerSubalgebra_iff.mpr (mem_distSpan_iff.mp hA_in_span)
  have hle1 : adjAlgebra G ≤ hB.isAssociationScheme.boseMesnerSubalgebra :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hA_in_bm)
  have hle2 : hB.isAssociationScheme.boseMesnerSubalgebra ≤ adjAlgebra G := by
    intro M hM
    obtain ⟨c, rfl⟩ := hB.isAssociationScheme.mem_boseMesnerSubalgebra_iff.mp hM
    refine Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.smul_mem _ ?_ _
    obtain ⟨p, -, hp⟩ := exists_poly_degree_eq_distMatrixFam_of_isDistanceRegularDigraph hconn hdr i
    exact mem_adjAlgebra_iff.mpr ⟨p, hp.symm⟩
  have heq_alg : adjAlgebra G = hB.isAssociationScheme.boseMesnerSubalgebra := le_antisymm hle1 hle2
  have hconj : (G.adjMatrix ℂ)ᴴ ∈ adjAlgebra G := by
    rw [(isZeroOneMatrix_adjMatrix G).conjTranspose_eq_transpose, heq_alg,
      hB.isAssociationScheme.mem_boseMesnerSubalgebra_iff]
    exact hB.isAssociationScheme.mem_boseMesnerSubmodule_iff.mp
      (hB.isAssociationScheme.transpose_mem_boseMesnerSubmodule hA_in_span)
  have hnorm : IsStarNormal (G.adjMatrix ℂ) :=
    ⟨Commute.symm (adjAlgebra_comm G (adjMatrix_mem_adjAlgebra G) hconj)⟩
  have hfin := @finrank_adjoin_normal X _ _ (G.adjMatrix ℂ) hnorm
  have hsubmod : (adjAlgebra G).toSubmodule = distSpan G := by rw [heq_alg]; rfl
  rw [numDistinctEigenvalues_def, specFinset_def, ← hfin]
  change Module.finrank ℂ (adjAlgebra G).toSubmodule = G.diam + 1
  rw [hsubmod, finrank_distSpan hconn]

/-- Digraph associated to a matrix `M : Matrix X X ℂ` with arcs `{(x, y) | M x y = 1}`. -/
def adjDigraph {X : Type*} (M : Matrix X X ℂ) : Digraph X where
  Adj x y := M x y = 1

/-- Definitional unfolding of `adjDigraph`. -/
lemma adjDigraph_def {X : Type*} (M : Matrix X X ℂ) :
    adjDigraph M = ⟨fun x y ↦ M x y = 1⟩ := rfl
/-- Adjacency characterization of `adjDigraph M`. -/
@[simp, grind =] theorem adjDigraph_adj {X : Type*} (M : Matrix X X ℂ) (x y : X) :
    (adjDigraph M).Adj x y ↔ M x y = 1 := Iff.rfl
/-- The complex adjacency matrix of `adjDigraph M` equals `M` for any $\{0, 1\}$-matrix `M`. -/
theorem adjMatrix_adjDigraph {X : Type*} {M : Matrix X X ℂ}
    (h01 : AssociationScheme.IsZeroOneMatrix M) :
    (adjDigraph M).adjMatrix ℂ = M := by
  ext x y
  classical
  rw [Digraph.adjMatrix_apply]
  by_cases hadj : M x y = 1
  · simp [adjDigraph, hadj]
  · simp [adjDigraph, (h01 x y).resolve_right hadj]

private lemma eq_sum_of_degree_eq {d : ℕ} {p : Fin (d + 1) → ℂ[X]}
    (hdeg : ∀ i : Fin (d + 1), (p i).degree = (i.1 : WithBot ℕ)) :
    ∀ (m : ℕ), m ≤ d → ∀ (r : ℂ[X]), r.degree ≤ (m : WithBot ℕ) →
      ∃ c : ℕ → ℂ, r = ∑ j ∈ Finset.range (m + 1),
        if hj : j < d + 1 then C (c j) * p ⟨j, hj⟩ else 0
  | 0, _, r, hr => by
    let i0 : Fin (d + 1) := ⟨0, Nat.zero_lt_succ d⟩
    set a0 : ℂ := (p i0).coeff 0
    have hp0_ne_poly : p i0 ≠ 0 := fun h0 ↦
      WithBot.bot_ne_coe ((h0 ▸ hdeg i0).symm.trans Polynomial.degree_zero).symm
    have hp0_eq : p i0 = C a0 :=
      Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_of_degree_eq_some (hdeg i0))
    have hp0_ne : a0 ≠ 0 := fun h0 ↦ hp0_ne_poly (by rw [hp0_eq, h0, map_zero])
    have hr_eq : r = C (r.coeff 0) := Polynomial.eq_C_of_degree_le_zero (by simpa using hr)
    refine ⟨fun _ ↦ r.coeff 0 / a0, ?_⟩
    rw [Finset.range_one, Finset.sum_singleton, dite_eq_left (Nat.zero_lt_succ d)]
    change r = C (r.coeff 0 / a0) * p i0
    rw [hp0_eq, ← map_mul, div_mul_cancel₀ _ hp0_ne, ← hr_eq]
  | m + 1, hm, r, hr => by
    have hm1 : m + 1 < d + 1 := Nat.succ_lt_succ hm
    let im1 : Fin (d + 1) := ⟨m + 1, hm1⟩
    have hpm_deg : (p im1).natDegree = m + 1 :=
      Polynomial.natDegree_eq_of_degree_eq_some (hdeg im1)
    have hpm_ne : p im1 ≠ 0 := fun h0 ↦
      WithBot.bot_ne_coe ((h0 ▸ hdeg im1).symm.trans Polynomial.degree_zero).symm
    have hpm_lc : (p im1).coeff (m + 1) ≠ 0 := by
      rw [← hpm_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hpm_ne
    let α : ℂ := r.coeff (m + 1) / (p im1).coeff (m + 1)
    let r' : ℂ[X] := r - C α * p im1
    have hr'_deg : r'.degree ≤ (m : WithBot ℕ) := by
      rw [Polynomial.degree_le_iff_coeff_zero]; intro k hk
      have hk_ge : m + 1 ≤ k := WithBot.coe_lt_coe.mp hk
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le hk_ge with rfl | hk_gt
      · simp [α, div_mul_cancel₀ _ hpm_lc]
      · have hrk :=
          (Polynomial.degree_le_iff_coeff_zero _ _).mp hr k (WithBot.coe_lt_coe.mpr hk_gt)
        have hpk : (p im1).coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hpm_deg]; exact hk_gt)
        rw [hrk, hpk, mul_zero, sub_zero]
    obtain ⟨c₀, hc₀⟩ := eq_sum_of_degree_eq hdeg m (Nat.le_of_succ_le hm) r' hr'_deg
    let c : ℕ → ℂ := fun j ↦ if j = m + 1 then α else c₀ j
    refine ⟨c, ?_⟩
    rw [Finset.sum_range_succ, dite_eq_left hm1]
    have hsum_eq : (∑ j ∈ Finset.range (m + 1),
        if hj : j < d + 1 then C (c j) * p ⟨j, hj⟩ else 0) = r' := by
      rw [hc₀]; exact Finset.sum_congr rfl fun j hj ↦ by simp [c, (Finset.mem_range.mp hj).ne]
    rw [hsum_eq]; simp [c, r', im1]

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

private lemma pPolynomialOrdering_step_coeffs {X : Type*} [Fintype X] [DecidableEq X]
    {d : ℕ} {B : Fin (d + 1) → Matrix X X ℂ} (hB : IsCommAssociationScheme 0 B)
    {p : Fin (d + 1) → ℂ[X]} (hp : ∀ i, (p i).degree = (i.1 : WithBot ℕ) ∧ B i = aeval (B 1) (p i))
    (hd : 1 ≤ d) {i : Fin (d + 1)} (hi : i.1 < d) :
    (∀ h : Fin (d + 1), i.1 + 1 < h.1 →
      AssociationScheme.intersectionNumber B i 1 h = 0) ∧
    AssociationScheme.intersectionNumber B i 1 ⟨i.1 + 1, Nat.succ_lt_succ hi⟩ ≠ 0 := by
  have h1_val : (1 : Fin (d + 1)).1 = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (Nat.succ_lt_succ hd)
  have haeval_eq_zero : ∀ q : ℂ[X],
      q.degree ≤ (d : WithBot ℕ) → Polynomial.aeval (B 1) q = 0 → q = 0 := by
    intro q hqdeg hqae
    obtain ⟨c, rfl⟩ := eq_sum_of_degree_eq (fun m ↦ (hp m).1) d le_rfl q hqdeg
    have hsum0 : (∑ j : Fin (d + 1), c j.1 • B j) = 0 := by
      rw [← hqae, map_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [dite_eq_left j.2, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
        Matrix.one_mul, ← (hp j).2]
    have hc0 := Fintype.linearIndependent_iff.mp hB.1.linearIndependent _ hsum0
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_lt : j < d + 1 := Finset.mem_range.mp hj
    rw [dite_eq_left hj_lt, hc0 ⟨j, hj_lt⟩, map_zero, zero_mul]
  let c : Fin (d + 1) → ℂ := fun h ↦ (AssociationScheme.intersectionNumber B i 1 h : ℂ)
  let q : ℂ[X] := p i * p 1 - ∑ h : Fin (d + 1), C (c h) * p h
  have hqdeg : q.degree ≤ (d : WithBot ℕ) := by
    refine (Polynomial.degree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.degree_mul_le _ _).trans ?_
      rw [(hp i).1, (hp 1).1, h1_val]; exact WithBot.coe_le_coe.mpr hi
    · refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun h _ ↦ ?_)
      exact (Polynomial.degree_mul_le _ _).trans ((add_le_add Polynomial.degree_C_le
        (hp h).1.le).trans (by rw [zero_add]; exact WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ h.2)))
  have hqae : Polynomial.aeval (B 1) q = 0 := by
    simp only [q, map_sub, map_mul, map_sum, aeval_C, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.one_mul]
    simp_rw [← (hp _).2]; exact sub_eq_zero.mpr (hB.1.mul_eq_sum_intersectionNumber i 1)
  have hpoly_eq : p i * p 1 = ∑ h : Fin (d + 1), C (c h) * p h :=
    sub_eq_zero.mp (haeval_eq_zero q hqdeg hqae)
  have hp_ne : ∀ h : Fin (d + 1), p h ≠ 0 := fun h h0 ↦
    WithBot.bot_ne_coe ((h0 ▸ (hp h).1).symm.trans Polynomial.degree_zero).symm
  have hpi_deg : (p i).natDegree = i.1 := Polynomial.natDegree_eq_of_degree_eq_some (hp i).1
  have hp1_deg : (p 1).natDegree = 1 :=
    (Polynomial.natDegree_eq_of_degree_eq_some (hp 1).1).trans h1_val
  have hcoeff_sum : ∀ n : ℕ, (∑ m : Fin (d + 1), C (c m) * p m).coeff n =
      ∑ m : Fin (d + 1), c m * (p m).coeff n := fun n ↦ by
    rw [coeff_finset_sum]; simp only [Polynomial.coeff_C_mul]
  have hzero : ∀ h : Fin (d + 1), i.1 + 1 < h.1 → c h = 0 := by
    intro h hh; by_contra hne
    let S := Finset.univ.filter fun m : Fin (d + 1) ↦ i.1 + 1 < m.1 ∧ c m ≠ 0
    let hmax := S.max' ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ h, hh, hne⟩⟩
    have hhmax_mem := S.max'_mem ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ h, hh, hne⟩⟩
    have hhmax_gt : i.1 + 1 < hmax.1 := (Finset.mem_filter.mp hhmax_mem).2.1
    have hhmax_ne : c hmax ≠ 0 := (Finset.mem_filter.mp hhmax_mem).2.2
    have hcoeff := congr_arg (fun r : ℂ[X] ↦ r.coeff hmax.1) hpoly_eq
    have hlhs0 : (p i * p 1).coeff hmax.1 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega))
    have hrhs : (∑ m : Fin (d + 1), C (c m) * p m).coeff hmax.1 =
        c hmax * (p hmax).coeff hmax.1 := by
      rw [hcoeff_sum, Finset.sum_eq_single hmax]
      · intro m _ hm
        rcases lt_trichotomy m.1 hmax.1 with hlt | heq | hgt
        · have hm_deg := Polynomial.natDegree_eq_of_degree_eq_some (hp m).1
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
        · exact absurd (Fin.ext heq) hm
        · have hm_not : m ∉ S := fun hmS ↦ Nat.not_lt.mpr (Fin.le_def.mp (S.le_max' m hmS)) hgt
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hm_not
          rw [hm_not (lt_trans hhmax_gt hgt), zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ hmax) hnot
    have hlc : (p hmax).coeff hmax.1 ≠ 0 := by
      have hnd := Polynomial.natDegree_eq_of_degree_eq_some (hp hmax).1
      rw [← hnd]; exact Polynomial.leadingCoeff_ne_zero.mpr (hp_ne hmax)
    rw [hlhs0, hrhs] at hcoeff
    exact (mul_ne_zero hhmax_ne hlc) hcoeff.symm
  let h1 : Fin (d + 1) := ⟨i.1 + 1, Nat.succ_lt_succ hi⟩
  have hc_hi1 : c h1 ≠ 0 := by
    have hcoeff := congr_arg (fun r : ℂ[X] ↦ r.coeff (i.1 + 1)) hpoly_eq
    have hnat_mul : (p i * p 1).natDegree = i.1 + 1 := by
      rw [Polynomial.natDegree_mul (hp_ne i) (hp_ne 1), hpi_deg, hp1_deg]
    have hlhs_ne : (p i * p 1).coeff (i.1 + 1) ≠ 0 := by
      rw [← hnat_mul]; exact Polynomial.leadingCoeff_ne_zero.mpr (mul_ne_zero (hp_ne i) (hp_ne 1))
    have hrhs : (∑ m : Fin (d + 1), C (c m) * p m).coeff (i.1 + 1) =
        c h1 * (p h1).coeff (i.1 + 1) := by
      rw [hcoeff_sum, Finset.sum_eq_single h1]
      · intro m _ hm
        rcases lt_trichotomy m.1 (i.1 + 1) with hlt | heq | hgt
        · have hm_deg := Polynomial.natDegree_eq_of_degree_eq_some (hp m).1
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
        · exact absurd (Fin.ext heq) hm
        · rw [hzero m hgt, zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ h1) hnot
    rw [hrhs] at hcoeff
    intro hc0; rw [hc0, zero_mul] at hcoeff; exact hlhs_ne hcoeff
  exact ⟨fun h hh ↦ Nat.cast_eq_zero.mp (hzero h hh),
    fun h0 ↦ hc_hi1 (by dsimp [c]; rw [h0, Nat.cast_zero])⟩

/-- Any digraph `G` whose adjacency matrix equals the first matrix `B 1` of a $P$-polynomial
ordering `IsPPolynomialOrdering B` on a finite nontrivial vertex set is loopless, strongly
connected, has diameter `d`, and has distance-$i$ matrices `distMatrix G i.1 = B i`. -/
theorem pPolynomialOrdering_diam_and_distMatrix
    [Fintype X] [DecidableEq X] [Nontrivial X] {d : ℕ}
    {B : Fin (d + 1) → Matrix X X ℂ} (hP : IsPPolynomialOrdering B)
    {G : Digraph X} (hA : G.adjMatrix ℂ = B 1) :
    G.IsLoopless ∧ G.IsStronglyConnected ∧ G.diam = d ∧
      ∀ i : Fin (d + 1), B i = distMatrix G i.1 := by
  classical
  obtain ⟨hB, p, hp⟩ := hP
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    subst hd_eq
    have hsum := hB.1.sum_eq_allOnes
    rw [Fin.sum_univ_one, hB.1.apply_i₀] at hsum
    obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    have h01 := congr_fun (congr_fun hsum x) y
    simp [Matrix.one_apply_ne hxy] at h01
  have h1_val : (1 : Fin (d + 1)).1 = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (Nat.succ_lt_succ hd_pos)
  have h1_ne : (1 : Fin (d + 1)) ≠ 0 := fun h ↦ by
    have hv := congr_arg Fin.val h; rw [h1_val] at hv; simp at hv
  have hloop : G.IsLoopless := fun x hadj ↦ by
    have h0 : B 0 x x = 1 := by simp [hB.1.apply_i₀]
    have h1 : B 1 x x = 0 := AssociationScheme.apply_eq_zero_of_ne_of_sum_allOnes
      hB.1.isZeroOneMatrix hB.1.sum_eq_allOnes h0 h1_ne
    have hadj1 : (G.adjMatrix ℂ) x x = 1 := Digraph.adjMatrix_apply_of_adj hadj
    rw [hA, h1] at hadj1; exact zero_ne_one hadj1
  have hJ_poly : AssociationScheme.allOnes X ℂ =
      Polynomial.aeval (G.adjMatrix ℂ) (∑ i : Fin (d + 1), p i) := by
    rw [map_sum, hA]; simp_rw [fun i ↦ (hp i).2.symm]; exact hB.1.sum_eq_allOnes.symm
  have hconn : G.IsStronglyConnected :=
    ((hoffman_mcandrew_iff G).mp ⟨∑ i : Fin (d + 1), p i, hJ_poly⟩).1
  have hdist_iff : ∀ m : ℕ, ∀ hm : m ≤ d, ∀ x y : X,
      B ⟨m, Nat.lt_succ_of_le hm⟩ x y = 1 ↔ G.dist x y = m := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm x y; rcases m with _ | k
      · simp only [Fin.mk_zero', hB.1.apply_i₀, Matrix.one_apply, hconn.dist_eq_zero_iff]
        split_ifs with hxy <;> simp [hxy]
      · rcases k with _ | k'
        · have hk1 : (⟨1, Nat.lt_succ_of_le hm⟩ : Fin (d + 1)) = 1 := Fin.ext h1_val.symm
          rw [hk1, ← hA, adjMatrix_apply_eq_one_iff, hconn.dist_eq_one_iff]
          exact ⟨fun h ↦ ⟨h, hloop.ne_of_adj h⟩, And.left⟩
        · have hk_lt : k' + 1 < d := by omega
          let idxK : Fin (d + 1) := ⟨k' + 1, by omega⟩
          let idxK1 : Fin (d + 1) := ⟨k' + 2, Nat.lt_succ_of_le hm⟩
          obtain ⟨hzero, hne⟩ :=
            pPolynomialOrdering_step_coeffs hB hp hd_pos (show idxK.1 < d from hk_lt)
          have hmul := hB.1.mul_eq_sum_intersectionNumber idxK 1
          have hlhs_card : ∀ a b : X, (B idxK * B 1) a b =
              (#(Finset.univ.filter fun z : X ↦ G.dist a z = k' + 1 ∧ G.Adj z b) : ℂ) := by
            intro a b
            rw [← hA, AssociationScheme.mul_apply_eq_card_filter
              (hB.1.isZeroOneMatrix idxK) (isZeroOneMatrix_adjMatrix G)]
            congr 1
            refine Finset.card_bij (fun z _ ↦ z) (fun z hz ↦ ?_) (fun _ _ _ _ h ↦ h)
              (fun z hz ↦ ⟨z, ?_, rfl⟩)
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
              exact ⟨(ih (k' + 1) (by omega) (by omega) a z).mp hz.1,
                adjMatrix_apply_eq_one_iff.mp hz.2⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
              exact ⟨(ih (k' + 1) (by omega) (by omega) a z).mpr hz.1,
                adjMatrix_apply_eq_one_iff.mpr hz.2⟩
          constructor
          · intro h1
            have heval := congr_fun (congr_fun hmul x) y
            rw [hlhs_card, sum_smul_apply_eq_of_eq_one hB.1.isZeroOneMatrix
              hB.1.sum_eq_allOnes _ h1] at heval
            have hpos := Nat.pos_of_ne_zero
              (Nat.cast_ne_zero.mp (by rw [heval]; exact_mod_cast hne))
            obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
            obtain ⟨hxz, hzy⟩ := (Finset.mem_filter.mp hz).2
            have htri := hconn.dist_triangle x z y; have hzy_le := hconn.dist_le_of_adj hzy
            have hle : G.dist x y ≤ k' + 2 := by omega
            by_contra hne_dist
            have hlt_dist : G.dist x y < k' + 2 := lt_of_le_of_ne hle hne_dist
            have hr_eq := (ih (G.dist x y) hlt_dist (by omega) x y).mpr rfl
            have hidx_ne : (⟨G.dist x y, by omega⟩ : Fin (d + 1)) ≠ idxK1 := fun h ↦
              hlt_dist.ne (congr_arg Fin.val h)
            have h0 := AssociationScheme.apply_eq_zero_of_ne_of_sum_allOnes
              hB.1.isZeroOneMatrix hB.1.sum_eq_allOnes h1 hidx_ne
            rw [hr_eq] at h0; exact one_ne_zero h0
          · intro hdist
            have hnot_low : ∀ h : Fin (d + 1), h.1 ≤ k' + 1 → B h x y = 0 := fun h hh ↦
              (hB.1.isZeroOneMatrix h x y).resolve_right fun h1 ↦ by
                have := (ih h.1 (by omega) (by omega) x y).mp h1; omega
            have heval := congr_fun (congr_fun hmul x) y
            rw [hlhs_card, Matrix.sum_apply, Finset.sum_eq_single idxK1] at heval
            · rw [Matrix.smul_apply, smul_eq_mul] at heval
              obtain ⟨z, hxz, hzy⟩ := exists_dist_eq_and_dist_eq_of_dist_eq_add hconn
                (show G.dist x y = (k' + 1) + 1 by omega)
              have hpos : 0 < #(Finset.univ.filter fun w : X ↦
                  G.dist x w = k' + 1 ∧ G.Adj w y) :=
                Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ z, hxz, (hconn.dist_eq_one_iff.mp hzy).1⟩⟩
              have hlhs_ne : (#(Finset.univ.filter fun w : X ↦
                  G.dist x w = k' + 1 ∧ G.Adj w y) : ℂ) ≠ 0 :=
                Nat.cast_ne_zero.mpr hpos.ne'
              rw [heval] at hlhs_ne
              exact (hB.1.isZeroOneMatrix idxK1 x y).resolve_left fun h0 ↦ hlhs_ne (by simp [h0])
            · intro h _ hh
              rw [Matrix.smul_apply, smul_eq_mul]
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hh) with hlt | hgt
              · dsimp [idxK1] at hlt
                rw [hnot_low h (by omega), mul_zero]
              · dsimp [idxK1] at hgt
                have hgt' : idxK.1 + 1 < h.1 := by dsimp [idxK]; omega
                rw [hzero h hgt', Nat.cast_zero, zero_mul]
            · intro hnot; exact absurd (Finset.mem_univ idxK1) hnot
  have hdiam : G.diam = d := by
    refine le_antisymm (hconn.diam_le_iff.mpr fun x y ↦ ?_) ?_
    · obtain ⟨i, hi, _⟩ := hB.1.existsUnique_apply_eq_one x y
      have hxy := (hdist_iff i.1 (Nat.le_of_lt_succ i.2) x y).mp hi; omega
    · obtain ⟨x, y, hxy⟩ := AssociationScheme.exists_apply_eq_one_of_ne_zero
        (hB.1.isZeroOneMatrix ⟨d, Nat.lt_succ_self d⟩) (hB.1.ne_zero ⟨d, Nat.lt_succ_self d⟩)
      exact (hdist_iff d le_rfl x y).mp hxy ▸ hconn.dist_le_diam x y
  refine ⟨hloop, hconn, hdiam, fun i ↦ ?_⟩
  ext x y; rw [distMatrix_apply]
  rcases hB.1.isZeroOneMatrix i x y with h0 | h1
  · rw [h0]
    have hnot : G.dist x y ≠ i.1 := fun heq ↦
      zero_ne_one (h0.symm.trans ((hdist_iff i.1 (Nat.le_of_lt_succ i.2) x y).mpr heq))
    simp [hnot]
  · have hdist := (hdist_iff i.1 (Nat.le_of_lt_succ i.2) x y).mp h1
    simp [h1, hdist]

/-- Specialization of `pPolynomialOrdering_diam_and_distMatrix` to the canonical digraph
`adjDigraph (B 1)`. -/
theorem pPolynomialOrdering_adjDigraph_diam_and_distMatrix
    [Fintype X] [DecidableEq X] [Nontrivial X] {d : ℕ}
    {B : Fin (d + 1) → Matrix X X ℂ} (hP : IsPPolynomialOrdering B) :
    let G := adjDigraph (B 1)
    G.IsLoopless ∧ G.IsStronglyConnected ∧ G.diam = d ∧
      ∀ i : Fin (d + 1), B i = distMatrix G i.1 :=
  pPolynomialOrdering_diam_and_distMatrix hP
    (adjMatrix_adjDigraph (hP.1.isAssociationScheme.isZeroOneMatrix 1))

/-- Any digraph `G` whose adjacency matrix equals `B 1` for a $P$-polynomial ordering `B` on a
finite nontrivial vertex set is a distance-regular digraph. -/
theorem isDistanceRegularDigraph_of_isPPolynomialOrdering
    [Fintype X] [DecidableEq X] [Nontrivial X] {d : ℕ}
    {B : Fin (d + 1) → Matrix X X ℂ} (hP : IsPPolynomialOrdering B)
    {G : Digraph X} (hA : G.adjMatrix ℂ = B 1) :
    IsDistanceRegularDigraph G := by
  obtain ⟨hloop, hconn, hdiam, hdist⟩ := pPolynomialOrdering_diam_and_distMatrix hP hA
  rw [isDistanceRegularDigraph_iff_isCommAssociationScheme hloop hconn]
  let e : Fin (G.diam + 1) ≃ Fin (d + 1) := finCongr (congrArg (· + 1) hdiam)
  have hreidx : B ∘ e = distMatrixFam G := funext fun i ↦ by simp [e, hdist]
  rw [← hreidx]
  exact hP.1.reindex e (by ext; simp [e])

/-- Specialization of `isDistanceRegularDigraph_of_isPPolynomialOrdering` to `adjDigraph (B 1)`. -/
theorem isDistanceRegularDigraph_adjDigraph_of_isPPolynomialOrdering
    [Fintype X] [DecidableEq X] [Nontrivial X] {d : ℕ}
    {B : Fin (d + 1) → Matrix X X ℂ} (hP : IsPPolynomialOrdering B) :
    IsDistanceRegularDigraph (adjDigraph (B 1)) :=
  isDistanceRegularDigraph_of_isPPolynomialOrdering hP
    (adjMatrix_adjDigraph (hP.1.isAssociationScheme.isZeroOneMatrix 1))

/-- **Characterization B**: a finite nonempty strongly connected digraph `G` is distance-regular if
and only if its adjacency algebra `adjAlgebra G` equals the Bose--Mesner algebra of a commutative
`G.diam`-class association scheme. -/
theorem isDistanceRegularDigraph_iff_adjAlgebra_eq_boseMesner
    [Fintype X] [DecidableEq X] [Nonempty X] {G : Digraph X}
    (hconn : G.IsStronglyConnected) :
    IsDistanceRegularDigraph G ↔
      ∃ (B : Fin (G.diam + 1) → Matrix X X ℂ) (hB : IsCommAssociationScheme 0 B),
        adjAlgebra G = hB.isAssociationScheme.boseMesnerSubalgebra := by
  refine ⟨fun hdr ↦ ?_, ?_⟩
  · have hB := isCommAssociationScheme_of_isDamerellDistanceRegular
      hconn hdr.isDamerellDistanceRegular
    refine ⟨distMatrixFam G, hB, le_antisymm ?_ ?_⟩
    · obtain ⟨p1, hp1⟩ := exists_distMatrixFam_mul_adjMatrix_eq_sum hconn hdr
      have hA_in_span : G.adjMatrix ℂ ∈ distSpan G := by
        have h0 := hp1 0; change distMatrix G 0 * G.adjMatrix ℂ = _ at h0
        rw [distMatrix_zero hconn, Matrix.one_mul] at h0
        rw [h0]; exact mem_distSpan_iff.mpr ⟨p1 0, rfl⟩
      exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr
        (hB.isAssociationScheme.mem_boseMesnerSubalgebra_iff.mpr
          (mem_distSpan_iff.mp hA_in_span)))
    · intro M hM
      obtain ⟨c, rfl⟩ := hB.isAssociationScheme.mem_boseMesnerSubalgebra_iff.mp hM
      refine Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.smul_mem _ ?_ _
      obtain ⟨p, -, hp⟩ :=
        exists_poly_degree_eq_distMatrixFam_of_isDistanceRegularDigraph hconn hdr i
      exact mem_adjAlgebra_iff.mpr ⟨p, hp.symm⟩
  · rintro ⟨B, hB, heq⟩
    have hA_mem : G.adjMatrix ℂ ∈ hB.isAssociationScheme.boseMesnerSubmodule :=
      hB.isAssociationScheme.mem_boseMesnerSubmodule_iff.mpr
        (hB.isAssociationScheme.mem_boseMesnerSubalgebra_iff.mp (heq ▸ adjMatrix_mem_adjAlgebra G))
    have hconst : ∀ j : Fin (G.diam + 1),
        ∃ i : Fin (G.diam + 1), ∀ x y : X, B j x y = 1 → G.dist x y = i.1 := by
      intro j
      obtain ⟨x₀, y₀, hxy₀⟩ := AssociationScheme.exists_apply_eq_one_of_ne_zero
        (hB.1.isZeroOneMatrix j) (hB.1.ne_zero j)
      refine ⟨⟨G.dist x₀ y₀, Nat.lt_succ_of_le (hconn.dist_le_diam x₀ y₀)⟩, fun x y hxy ↦ ?_⟩
      exact dist_eq_of_mem_scheme_and_adjMatrix_mem hB.1 hconn hA_mem hxy hxy₀
    let f : Fin (G.diam + 1) → Fin (G.diam + 1) := fun j ↦ (hconst j).choose
    have hf : ∀ (j : Fin (G.diam + 1)) (x y : X), B j x y = 1 → G.dist x y = (f j).1 :=
      fun j ↦ (hconst j).choose_spec
    have hsurj : Surjective f := fun i ↦ by
      obtain ⟨x, y, hxy⟩ := exists_dist_eq_of_le_diam hconn (Nat.le_of_lt_succ i.2)
      obtain ⟨j, hj, _⟩ := hB.1.existsUnique_apply_eq_one x y
      exact ⟨j, Fin.ext ((hf j x y hj).symm.trans hxy)⟩
    let σ : Equiv.Perm (Fin (G.diam + 1)) :=
      Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
    have hσ_app : ∀ j, σ j = f j := fun j ↦ Equiv.ofBijective_apply f _ j
    have hσ0 : σ 0 = 0 := by
      obtain ⟨x₀⟩ := hB.1.nonempty_vertex
      have h0 : B 0 x₀ x₀ = 1 := by simp [hB.1.apply_i₀]
      have h0_eq : (f 0).1 = (0 : Fin (G.diam + 1)).1 := by
        rw [← hf 0 x₀ x₀ h0, G.dist_self]; rfl
      exact Fin.ext (by rw [hσ_app]; exact h0_eq)
    have hreidx : B ∘ σ.symm = distMatrixFam G := by
      funext i; ext x y
      simp only [Function.comp_apply, distMatrixFam_apply, distMatrix_apply]
      rcases hB.1.isZeroOneMatrix (σ.symm i) x y with h0 | h1
      · rw [h0]
        have hnot : G.dist x y ≠ i.1 := fun hdist ↦ by
          obtain ⟨k, hk, _⟩ := hB.1.existsUnique_apply_eq_one x y
          have hfk : σ k = i := Fin.ext (by rw [hσ_app]; exact (hf k x y hk).symm.trans hdist)
          rw [(Equiv.eq_symm_apply σ).mpr hfk, h0] at hk
          exact zero_ne_one hk
        simp [hnot]
      · have hdist : G.dist x y = i.1 := by
          have h := hf (σ.symm i) x y h1
          rwa [← hσ_app, Equiv.apply_symm_apply] at h
        simp [h1, hdist]
    have hDist : IsCommAssociationScheme 0 (distMatrixFam G) := by
      rw [← hreidx]
      exact hB.reindex σ.symm (by rw [Equiv.symm_apply_eq]; exact hσ0.symm)
    have hA_in_dist : G.adjMatrix ℂ ∈ hDist.isAssociationScheme.boseMesnerSubmodule := by
      rw [IsAssociationScheme.boseMesnerSubmodule_def, ← hreidx, σ.symm.surjective.range_comp B]
      exact hA_mem
    obtain ⟨dOut, dIn, hP⟩ := exists_equitable_params_of_mem_boseMesner hDist hconn hA_in_dist
    refine ⟨dOut, dIn, fun x ↦ ?_⟩
    have hset : (fun i : Fin (G.diam + 1) ↦ {y : X | distMatrixFam G i x y = 1}) =
        fun i : Fin (G.diam + 1) ↦ outSphere G i.1 x := by
      funext i; ext y; simp [mem_outSphere_iff]
    have hPx := (hP x).2.1
    dsimp only at hPx
    rwa [hset] at hPx

end SectionFive

/-! ### Non-Vacuity Verification on `figOneDigraph` -/

section FigOneCheck

/-- The $6$-vertex non-symmetric distance-regular digraph `figOneDigraph` generates a
commutative $3$-class association scheme on its distance relations. -/
theorem figOneDigraph_isCommRelAssociationScheme :
    IsCommRelAssociationScheme 0 (distRelFam figOneDigraph) :=
  (isDistanceRegularDigraph_iff_isCommRelAssociationScheme
    figOneDigraph_isLoopless figOneDigraph_isStronglyConnected).mp
    figOneDigraph_isDistanceRegularDigraph

/-- The adjacency matrix of `figOneDigraph` has `4 = figOneDigraph.diam + 1` distinct complex
eigenvalues. -/
theorem figOneDigraph_numDistinctEigenvalues :
    numDistinctEigenvalues (figOneDigraph.adjMatrix ℂ) = 4 := by
  have h := numDistinctEigenvalues_eq_diam_add_one_of_isDistanceRegularDigraph
    figOneDigraph_isStronglyConnected figOneDigraph_isDistanceRegularDigraph
  rwa [figOneDigraph_diam_eq_three] at h

/-- The adjacency algebra of `figOneDigraph` equals the Bose--Mesner algebra of its distance
association scheme. -/
theorem figOneDigraph_adjAlgebra_eq_boseMesner :
    ∃ (B : Fin (figOneDigraph.diam + 1) → Matrix (Fin 6) (Fin 6) ℂ)
      (hB : IsCommAssociationScheme 0 B),
      adjAlgebra figOneDigraph = hB.isAssociationScheme.boseMesnerSubalgebra :=
  (isDistanceRegularDigraph_iff_adjAlgebra_eq_boseMesner
    figOneDigraph_isStronglyConnected).mp figOneDigraph_isDistanceRegularDigraph

end FigOneCheck

end Papers.arxiv_2404_03910
