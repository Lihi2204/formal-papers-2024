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

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Predistance Polynomials at Diameter and the Spectral Excess Lemma

This module formalizes the distance-support vanishing properties of adjacency matrix powers, the
uniqueness of a polynomial of degree at most $D$ representing $A_D$, the downward algebraic
induction proving $A_i = p_i(A)$ for all $0 \le i \le D$ when $A^{\mathsf{T}}, A_D \in \mathcal{A}$
(along with its undirected specialization and distance-regularity implication), and the spectral
excess inequality and equality characterization, all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_03910.adjMatrix_pow_apply_eq_zero_of_lt_dist`,
  `Papers.arxiv_2404_03910.aeval_adjMatrix_apply_eq_zero_of_natDegree_lt_dist`,
  `Papers.arxiv_2404_03910.aeval_adjMatrix_apply_eq_zero_of_degree_lt_dist`,
  `Papers.arxiv_2404_03910.matTraceInner_distMatrix_aeval_eq_zero_of_lt`,
  `Papers.arxiv_2404_03910.matTraceInner_distMatrix_self_eq_avg_outSphere`,
  `Papers.arxiv_2404_03910.matTraceInner_distMatrix_allOnes`: distance-support vanishing and
  trace inner product identities for distance matrices.
- `Papers.arxiv_2404_03910.avg_outSphere_diam_le_predistancePoly_top`,
  `Papers.arxiv_2404_03910.avg_outSphere_diam_eq_predistancePoly_top_iff`,
  `Papers.arxiv_2404_03910.avg_outSphere_diam_le_spectral_excess`,
  `Papers.arxiv_2404_03910.avg_outSphere_diam_eq_spectral_excess_iff`: spectral excess
  inequality and equality characterization for normal regular digraphs with $D = d$.
- `Papers.arxiv_2404_03910.eq_predistancePoly_top_of_distMatrix_diam_eq_aeval`,
  `Papers.arxiv_2404_03910.map_eq_predistancePoly_top_of_distMatrix_diam_eq_aeval`: uniqueness of
  a polynomial of degree at most $D$ realizing $A_D$.
- `Papers.arxiv_2404_03910.isStarNormal_adjMatrix_of_transpose_mem_adjAlgebra`,
  `Papers.arxiv_2404_03910.distMatrix_eq_aeval_predistancePoly_of_adjTranspose_and_diam_mem`,
  `Papers.arxiv_2404_03910.isDistanceRegularDigraph_of_adjTranspose_and_diam_mem`: downward
  induction yielding $A_i = p_i(A)$ for all $0 \le i \le D$ and combinatorial distance-regularity.
- `Papers.arxiv_2404_03910.adjMatrix_transpose_eq_self_of_isSymmetric`,
  `Papers.arxiv_2404_03910.adjMatrix_transpose_mem_adjAlgebra_of_isSymmetric`,
  `Papers.arxiv_2404_03910.isStarNormal_adjMatrix_of_isSymmetric`,
  `Papers.arxiv_2404_03910.distMatrix_eq_aeval_predistancePoly_of_isSymmetric_and_diam_mem`,
  `Papers.arxiv_2404_03910.isDistanceRegularDigraph_of_isSymmetric_and_diam_mem`: undirected
  (symmetric) specializations.

## Source correspondence

`directed-distance-regular-graphs_v41.tex`:
- Section 12:
  - Proposition 12.3: `eq_predistancePoly_top_of_distMatrix_diam_eq_aeval`,
    `map_eq_predistancePoly_top_of_distMatrix_diam_eq_aeval`.
  - Proposition 12.4:
    `distMatrix_eq_aeval_predistancePoly_of_adjTranspose_and_diam_mem`,
    `distMatrix_eq_aeval_predistancePoly_of_mem_adjAlgebra`,
    `distMatrix_mem_adjAlgebra_of_adjTranspose_and_diam_mem`.
  - Undirected Proposition (`\cite[Proposition 2]{Fsp}`, lines 2607–2609):
    `adjMatrix_transpose_eq_self_of_isSymmetric`,
    `adjMatrix_transpose_mem_adjAlgebra_of_isSymmetric`,
    `distMatrix_eq_aeval_predistancePoly_of_isSymmetric_and_diam_mem`,
    `isDistanceRegularDigraph_of_isSymmetric_and_diam_mem`.
- Section 13:
  - Lemma 13.1: `avg_outSphere_diam_le_predistancePoly_top`,
    `avg_outSphere_diam_eq_predistancePoly_top_iff`,
    `avg_outSphere_diam_le_spectral_excess`, `avg_outSphere_diam_eq_spectral_excess_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Polynomial
open scoped Matrix Polynomial

namespace Papers.arxiv_2404_03910

/-! ### Part 1: Support Vanishing and Trace Inner Products for Distance Matrices -/

section SupportVanishing

variable {X : Type*}

/-- In a finite strongly connected digraph, any matrix power `(G.adjMatrix ℂ) ^ m` with
`m < G.dist x y` vanishes at entry `(x, y)`. -/
theorem adjMatrix_pow_apply_eq_zero_of_lt_dist [Fintype X] [DecidableEq X]
    {G : Digraph X} (hconn : G.IsStronglyConnected) {m : ℕ} {x y : X}
    (hm : m < G.dist x y) :
    ((G.adjMatrix ℂ) ^ m) x y = 0 := by
  rw [adjMatrix_pow_apply_eq_walk_card]
  suffices hcard : (G.finsetWalkLength m x y).card = 0 by simp [hcard]
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have hlen : p.length = m := Digraph.mem_finsetWalkLength_iff.mp hp
  exact absurd (hlen ▸ hconn.dist_le_length p) (Nat.not_le_of_lt hm)

/-- In a finite strongly connected digraph, evaluating a complex polynomial `q` of `natDegree`
strictly less than `G.dist x y` at `G.adjMatrix ℂ` vanishes at `(x, y)`. -/
theorem aeval_adjMatrix_apply_eq_zero_of_natDegree_lt_dist [Fintype X] [DecidableEq X]
    {G : Digraph X} (hconn : G.IsStronglyConnected) {q : ℂ[X]} {x y : X}
    (hq : q.natDegree < G.dist x y) :
    Polynomial.aeval (G.adjMatrix ℂ) q x y = 0 := by
  rw [Polynomial.aeval_eq_sum_range, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul,
    adjMatrix_pow_apply_eq_zero_of_lt_dist hconn (lt_of_le_of_lt (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp hm)) hq), mul_zero]

/-- Degree-bounded version of `aeval_adjMatrix_apply_eq_zero_of_natDegree_lt_dist` in `WithBot ℕ`.
-/
theorem aeval_adjMatrix_apply_eq_zero_of_degree_lt_dist [Fintype X] [DecidableEq X]
    {G : Digraph X} (hconn : G.IsStronglyConnected) {q : ℂ[X]} {x y : X}
    (hq : q.degree < (G.dist x y : WithBot ℕ)) :
    Polynomial.aeval (G.adjMatrix ℂ) q x y = 0 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  · exact aeval_adjMatrix_apply_eq_zero_of_natDegree_lt_dist hconn
      ((Polynomial.natDegree_lt_iff_degree_lt hq0).mpr hq)

/-- In a finite strongly connected digraph, `distMatrix G r` is orthogonal under `matTraceInner`
to `Polynomial.aeval (G.adjMatrix ℂ) q` whenever `q.degree < r`. -/
theorem matTraceInner_distMatrix_aeval_eq_zero_of_lt [Fintype X] [DecidableEq X]
    {G : Digraph X} (hconn : G.IsStronglyConnected) {r : ℕ} {q : ℂ[X]}
    (hq : q.degree < (r : WithBot ℕ)) :
    matTraceInner (distMatrix G r) (Polynomial.aeval (G.adjMatrix ℂ) q) = 0 := by
  rw [matTraceInner_def, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hzero : ∀ x y : X,
      distMatrix G r x y * star (Polynomial.aeval (G.adjMatrix ℂ) q x y) = 0 := by
    intro x y
    by_cases hxy : G.dist x y = r
    · have hq_xy : q.degree < (G.dist x y : WithBot ℕ) := hxy ▸ hq
      rw [aeval_adjMatrix_apply_eq_zero_of_degree_lt_dist hconn hq_xy, star_zero, mul_zero]
    · rw [distMatrix_apply_of_dist_ne hxy, zero_mul]
  rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ hzero x y,
    Finset.sum_const_zero, mul_zero]

/-- `matTraceInner (distMatrix G r) (distMatrix G r)` equals the average out-sphere size
`|X|⁻¹ * ∑ x, |Γ_r^→(x)|` in `ℂ`. -/
theorem matTraceInner_distMatrix_self_eq_avg_outSphere [Fintype X]
    (G : Digraph X) (r : ℕ) :
    matTraceInner (distMatrix G r) (distMatrix G r) =
      ((Fintype.card X : ℂ)⁻¹) * ∑ x : X, ((outSphereFinset G r x).card : ℂ) := by
  classical
  rw [matTraceInner_def, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hterm : ∀ y : X, distMatrix G r x y * star (distMatrix G r x y) =
      if y ∈ outSphereFinset G r x then (1 : ℂ) else 0 := fun y ↦ by
    split_ifs with hy
    · rw [distMatrix_apply_of_dist_eq (mem_outSphereFinset_iff.mp hy)]; simp
    · rw [distMatrix_apply_of_dist_ne fun h ↦ hy (mem_outSphereFinset_iff.mpr h)]; simp
  simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Real-part identity for `matTraceInner (distMatrix G r) (distMatrix G r)`. -/
theorem matTraceInner_distMatrix_self_re_eq_avg_outSphere [Fintype X]
    (G : Digraph X) (r : ℕ) :
    (matTraceInner (distMatrix G r) (distMatrix G r)).re =
      ((Fintype.card X : ℝ)⁻¹) * ∑ x : X, ((outSphereFinset G r x).card : ℝ) := by
  have hcast : ((Fintype.card X : ℂ)⁻¹) * ∑ x : X, ((outSphereFinset G r x).card : ℂ) =
      ((((Fintype.card X : ℝ)⁻¹) * ∑ x : X, ((outSphereFinset G r x).card : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [matTraceInner_distMatrix_self_eq_avg_outSphere, hcast, Complex.ofReal_re]

/-- Since `distMatrix G r` is a `{0, 1}`-matrix, `matTraceInner (distMatrix G r) (allOnes X ℂ)`
equals `matTraceInner (distMatrix G r) (distMatrix G r)`. -/
theorem matTraceInner_distMatrix_allOnes [Fintype X] (G : Digraph X) (r : ℕ) :
    matTraceInner (distMatrix G r) (AssociationScheme.allOnes X ℂ) =
      matTraceInner (distMatrix G r) (distMatrix G r) := by
  rw [matTraceInner_def, matTraceInner_def, Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    AssociationScheme.allOnes_apply, star_one, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hxy : G.dist x y = r
  · simp [hxy]
  · simp [hxy]

end SupportVanishing

/-! ### Part 2: Spectral Excess Inequality and Equality Characterization -/

section SpectralExcess

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

private lemma matTraceInner_distMatrix_diam_top
    {G : Digraph X} (hconn : G.IsStronglyConnected) {k d : ℕ} (hreg : G.IsRegularOfDegree k)
    [IsStarNormal (G.adjMatrix ℂ)] (hdiam : G.diam = d) {p : Fin (d + 1) → ℂ[X]}
    (hp : IsPredistancePolySeq (G.adjMatrix ℂ) (k : ℂ) d p) :
    matTraceInner (distMatrix G G.diam)
        (Polynomial.aeval (G.adjMatrix ℂ) (p ⟨d, Nat.lt_succ_self d⟩)) =
      matTraceInner (distMatrix G G.diam) (distMatrix G G.diam) := by
  let id_top : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
  have hsum : AssociationScheme.allOnes X ℂ =
      ∑ j : Fin (d + 1), Polynomial.aeval (G.adjMatrix ℂ) (p j) :=
    (sum_aeval_predistancePolySeq_eq_allOnes hconn hreg hp).symm
  rw [← matTraceInner_distMatrix_allOnes, hsum, matTraceInner_sum_right,
    Finset.sum_eq_single id_top]
  · intro j _ hjd
    have hj_lt : j.1 < d := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2)
      fun heq ↦ hjd (Fin.ext heq)
    have hdeg : (p j).degree < (G.diam : WithBot ℕ) := by
      rw [hp.degree_eq j, hdiam]; exact WithBot.coe_lt_coe.mpr hj_lt
    exact matTraceInner_distMatrix_aeval_eq_zero_of_lt hconn hdeg
  · intro hnot; exact absurd (Finset.mem_univ id_top) hnot

private lemma avg_outSphere_diam_quad_identity {G : Digraph X} (hconn : G.IsStronglyConnected)
    {k d : ℕ} (hreg : G.IsRegularOfDegree k) [IsStarNormal (G.adjMatrix ℂ)]
    (hdiam : G.diam = d) {p : Fin (d + 1) → ℂ[X]}
    (hp : IsPredistancePolySeq (G.adjMatrix ℂ) (k : ℂ) d p) :
    let α : ℝ := ((Fintype.card X : ℝ)⁻¹) * ∑ x : X, ((outSphereFinset G G.diam x).card : ℝ)
    let id_top : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
    let β : ℝ := ((p id_top).eval (k : ℂ)).re
    let P_D : Matrix X X ℂ := Polynomial.aeval (G.adjMatrix ℂ) (p id_top)
    let N : Matrix X X ℂ := distMatrix G G.diam - ((α / β : ℝ) : ℂ) • P_D
    0 < α ∧ 0 < β ∧ (matTraceInner N N).re = α * (1 - α / β) := by
  let α : ℝ := ((Fintype.card X : ℝ)⁻¹) * ∑ x : X, ((outSphereFinset G G.diam x).card : ℝ)
  let id_top : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
  let β : ℝ := ((p id_top).eval (k : ℂ)).re
  let P_D : Matrix X X ℂ := Polynomial.aeval (G.adjMatrix ℂ) (p id_top)
  let N : Matrix X X ℂ := distMatrix G G.diam - ((α / β : ℝ) : ℂ) • P_D
  have hβ_pos : 0 < β := hp.eval_re_pos id_top
  have hα_pos : 0 < α := by
    obtain ⟨x₀, y₀, hxy₀⟩ := exists_dist_eq_of_le_diam hconn le_rfl
    have hy₀ : y₀ ∈ outSphereFinset G G.diam x₀ := mem_outSphereFinset_iff.mpr hxy₀
    have hcard_pos : 0 < ∑ x : X, ((outSphereFinset G G.diam x).card : ℝ) := by
      have hle : (1 : ℝ) ≤ ((outSphereFinset G G.diam x₀).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨y₀, hy₀⟩
      have hsingle : ((outSphereFinset G G.diam x₀).card : ℝ) ≤
          ∑ x : X, ((outSphereFinset G G.diam x).card : ℝ) :=
        Finset.single_le_sum (f := fun x : X ↦ ((outSphereFinset G G.diam x).card : ℝ))
          (fun x _ ↦ Nat.cast_nonneg _) (Finset.mem_univ x₀)
      linarith
    have hX_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
    exact mul_pos (inv_pos.mpr hX_pos) hcard_pos
  have hAA : matTraceInner (distMatrix G G.diam) (distMatrix G G.diam) = (α : ℂ) := by
    rw [matTraceInner_distMatrix_self_eq_avg_outSphere]
    dsimp [α]; push_cast; rfl
  have hAP : matTraceInner (distMatrix G G.diam) P_D = (α : ℂ) :=
    (matTraceInner_distMatrix_diam_top hconn hreg hdiam hp).trans hAA
  have hPA : matTraceInner P_D (distMatrix G G.diam) = (α : ℂ) := by
    rw [← star_matTraceInner, hAP, Complex.star_def, Complex.conj_ofReal]
  have hPP : matTraceInner P_D P_D = (β : ℂ) := by
    change polyTraceInner (G.adjMatrix ℂ) (p id_top) (p id_top) = (β : ℂ)
    rw [hp.norm_eq_eval id_top, hp.eval_eq_ofReal_re id_top]
  set c : ℝ := α / β
  have hNN : matTraceInner N N = ((α - 2 * c * α + c ^ 2 * β : ℝ) : ℂ) := by
    rw [show N = distMatrix G G.diam - (c : ℂ) • P_D from rfl,
      matTraceInner_sub_left, matTraceInner_sub_right, matTraceInner_sub_right,
      matTraceInner_smul_left, matTraceInner_smul_right, matTraceInner_smul_left,
      matTraceInner_smul_right, hAA, hAP, hPA, hPP, Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  have hre_eq : (matTraceInner N N).re = α * (1 - α / β) := by
    rw [hNN, Complex.ofReal_re]
    dsimp [c]
    field_simp [hβ_pos.ne']
    ring
  exact ⟨hα_pos, hβ_pos, hre_eq⟩

/-- **Spectral excess inequality**: for a strongly connected `k`-regular digraph `G` on a
nonempty finite set `X` with normal adjacency matrix, `d + 1` distinct eigenvalues, spectrally
maximum diameter `G.diam = d`, and predistance polynomial sequence `p`, the average number of
vertices at distance `G.diam` is at most `(p ⟨d, _⟩).eval k`. -/
theorem avg_outSphere_diam_le_predistancePoly_top {G : Digraph X}
    (hconn : G.IsStronglyConnected) {k d : ℕ} (hreg : G.IsRegularOfDegree k)
    [IsStarNormal (G.adjMatrix ℂ)] (hdiam : G.diam = d) {p : Fin (d + 1) → ℂ[X]}
    (hp : IsPredistancePolySeq (G.adjMatrix ℂ) (k : ℂ) d p) :
    ((Fintype.card X : ℝ)⁻¹) * ∑ x : X, ((outSphereFinset G G.diam x).card : ℝ) ≤
      ((p ⟨d, Nat.lt_succ_self d⟩).eval (k : ℂ)).re := by
  obtain ⟨hα_pos, hβ_pos, hre_eq⟩ := avg_outSphere_diam_quad_identity hconn hreg hdiam hp
  set α := ((Fintype.card X : ℝ)⁻¹) * ∑ x : X, ((outSphereFinset G G.diam x).card : ℝ)
  set id_top : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
  set β := ((p id_top).eval (k : ℂ)).re
  set N := distMatrix G G.diam - ((α / β : ℝ) : ℂ) •
    Polynomial.aeval (G.adjMatrix ℂ) (p id_top)
  have hnonneg : 0 ≤ α * (1 - α / β) := hre_eq ▸ matTraceInner_self_re_nonneg N
  have hsub_nonneg : 0 ≤ 1 - α / β := nonneg_of_mul_nonneg_right hnonneg hα_pos
  have hdiv_le : α / β ≤ 1 := by linarith
  exact (div_le_one hβ_pos).mp hdiv_le

/-- **Spectral excess equality characterization**: equality holds in the spectral excess
inequality if and only if `distMatrix G G.diam = Polynomial.aeval (G.adjMatrix ℂ) (p ⟨d, _⟩)`. -/
theorem avg_outSphere_diam_eq_predistancePoly_top_iff {G : Digraph X}
    (hconn : G.IsStronglyConnected) {k d : ℕ} (hreg : G.IsRegularOfDegree k)
    [IsStarNormal (G.adjMatrix ℂ)] (hdiam : G.diam = d) {p : Fin (d + 1) → ℂ[X]}
    (hp : IsPredistancePolySeq (G.adjMatrix ℂ) (k : ℂ) d p) :
    (((Fintype.card X : ℝ)⁻¹) * ∑ x : X, ((outSphereFinset G G.diam x).card : ℝ) =
        ((p ⟨d, Nat.lt_succ_self d⟩).eval (k : ℂ)).re) ↔
      distMatrix G G.diam = Polynomial.aeval (G.adjMatrix ℂ) (p ⟨d, Nat.lt_succ_self d⟩) := by
  obtain ⟨hα_pos, hβ_pos, hre_eq⟩ := avg_outSphere_diam_quad_identity hconn hreg hdiam hp
  set α := ((Fintype.card X : ℝ)⁻¹) * ∑ x : X, ((outSphereFinset G G.diam x).card : ℝ)
  set id_top : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
  set β := ((p id_top).eval (k : ℂ)).re
  set P_D := Polynomial.aeval (G.adjMatrix ℂ) (p id_top)
  set N := distMatrix G G.diam - ((α / β : ℝ) : ℂ) • P_D
  constructor
  · intro hαβ
    have hdiv1 : α / β = 1 := (div_eq_one_iff_eq hβ_pos.ne').mpr hαβ
    have hre0 : (matTraceInner N N).re = 0 := by rw [hre_eq, hdiv1, sub_self, mul_zero]
    have hNN0 : matTraceInner N N = 0 := by
      rw [matTraceInner_self_eq_ofReal_re N, hre0, Complex.ofReal_zero]
    have hN0 : N = 0 := (matTraceInner_self_eq_zero_iff N).mp hNN0
    have hN_eq : N = distMatrix G G.diam - P_D := by simp [N, hdiv1]
    exact sub_eq_zero.mp (hN_eq ▸ hN0)
  · intro hAD_eq
    have htr_eq : matTraceInner (distMatrix G G.diam) (distMatrix G G.diam) =
        matTraceInner P_D P_D := by rw [hAD_eq]
    rw [matTraceInner_distMatrix_self_eq_avg_outSphere] at htr_eq
    have hPP : matTraceInner P_D P_D = (β : ℂ) := by
      change polyTraceInner (G.adjMatrix ℂ) (p id_top) (p id_top) = (β : ℂ)
      rw [hp.norm_eq_eval id_top, hp.eval_eq_ofReal_re id_top]
    have hcast : ((Fintype.card X : ℂ)⁻¹) * ∑ x : X, ((outSphereFinset G G.diam x).card : ℂ) =
        (α : ℂ) := by dsimp [α]; push_cast; rfl
    rw [hcast, hPP] at htr_eq
    exact Complex.ofReal_injective htr_eq

/-- Explicit Lagrange-spectrum form of the spectral excess inequality. -/
theorem avg_outSphere_diam_le_spectral_excess {G : Digraph X}
    (hconn : G.IsStronglyConnected) {k d : ℕ} (hreg : G.IsRegularOfDegree k)
    [IsStarNormal (G.adjMatrix ℂ)] (hdiam : G.diam = d)
    (hd : (G.adjMatrix ℂ).charpoly.roots.toFinset.card = d + 1) :
    ((Fintype.card X : ℝ)⁻¹) * ∑ x : X, ((outSphereFinset G G.diam x).card : ℝ) ≤
      ((Fintype.card X : ℝ) / ‖specProd (G.adjMatrix ℂ) (k : ℂ)‖ ^ 2) *
        (∑ μ ∈ (G.adjMatrix ℂ).charpoly.roots.toFinset,
          1 / (((G.adjMatrix ℂ).charpoly.rootMultiplicity μ : ℝ) *
            ‖specProd (G.adjMatrix ℂ) μ‖ ^ 2))⁻¹ := by
  obtain ⟨p, hp, _⟩ := existsUnique_predistancePolySeq_digraph hreg hd
  have hones : G.adjMatrix ℂ *ᵥ (fun _ ↦ (1 : ℂ)) = (k : ℂ) • (fun _ ↦ (1 : ℂ)) := by
    change G.adjMatrix ℂ *ᵥ Function.const X (1 : ℂ) = (k : ℂ) • Function.const X (1 : ℂ)
    rw [hreg.adjMatrix_mulVec_const (1 : ℂ), mul_one]; ext x; simp
  have htop := predistancePoly_top_eval_re_eq (G.adjMatrix ℂ) hones hp
  rw [rootMultiplicity_deg_adjMatrix_eq_one hconn hreg, Nat.cast_one, one_pow, mul_one] at htop
  exact (avg_outSphere_diam_le_predistancePoly_top hconn hreg hdiam hp).trans_eq htop

/-- Explicit Lagrange-spectrum characterization of equality in the spectral excess theorem. -/
theorem avg_outSphere_diam_eq_spectral_excess_iff {G : Digraph X}
    (hconn : G.IsStronglyConnected) {k d : ℕ} (hreg : G.IsRegularOfDegree k)
    [IsStarNormal (G.adjMatrix ℂ)] (hdiam : G.diam = d) {p : Fin (d + 1) → ℂ[X]}
    (hp : IsPredistancePolySeq (G.adjMatrix ℂ) (k : ℂ) d p) :
    (((Fintype.card X : ℝ)⁻¹) * ∑ x : X, ((outSphereFinset G G.diam x).card : ℝ) =
        ((Fintype.card X : ℝ) / ‖specProd (G.adjMatrix ℂ) (k : ℂ)‖ ^ 2) *
          (∑ μ ∈ (G.adjMatrix ℂ).charpoly.roots.toFinset,
            1 / (((G.adjMatrix ℂ).charpoly.rootMultiplicity μ : ℝ) *
              ‖specProd (G.adjMatrix ℂ) μ‖ ^ 2))⁻¹) ↔
      distMatrix G G.diam = Polynomial.aeval (G.adjMatrix ℂ) (p ⟨d, Nat.lt_succ_self d⟩) := by
  have hones : G.adjMatrix ℂ *ᵥ (fun _ ↦ (1 : ℂ)) = (k : ℂ) • (fun _ ↦ (1 : ℂ)) := by
    change G.adjMatrix ℂ *ᵥ Function.const X (1 : ℂ) = (k : ℂ) • Function.const X (1 : ℂ)
    rw [hreg.adjMatrix_mulVec_const (1 : ℂ), mul_one]; ext x; simp
  have htop := predistancePoly_top_eval_re_eq (G.adjMatrix ℂ) hones hp
  rw [rootMultiplicity_deg_adjMatrix_eq_one hconn hreg, Nat.cast_one, one_pow, mul_one] at htop
  rw [← htop]
  exact avg_outSphere_diam_eq_predistancePoly_top_iff hconn hreg hdiam hp

end SpectralExcess

/-! ### Part 3: Uniqueness of Polynomials Realizing `A_D` -/

section TopPolyUniqueness

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

omit [Nonempty X] in
private lemma coeff_eq_matTraceInner_div_of_eq_sum_aeval
    {A : Matrix X X ℂ} {μ₀ : ℂ} {d : ℕ} {p : Fin (d + 1) → ℂ[X]}
    (hp : IsPredistancePolySeq A μ₀ d p) {M : Matrix X X ℂ} {c : Fin (d + 1) → ℂ}
    (hM : M = ∑ j : Fin (d + 1), c j • Polynomial.aeval A (p j)) (j : Fin (d + 1)) :
    c j * (p j).eval μ₀ = matTraceInner M (Polynomial.aeval A (p j)) := by
  rw [hM, matTraceInner_sum_left, Finset.sum_eq_single j]
  · rw [matTraceInner_smul_left, ← polyTraceInner_def, hp.norm_eq_eval j]
  · intro i _ hij
    rw [matTraceInner_smul_left, ← polyTraceInner_def, hp.ortho hij, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ j) hnot

omit [Nonempty X] in
private lemma exists_sum_smul_aeval_predistancePoly_of_mem_adjAlgebra
    {G : Digraph X} [IsStarNormal (G.adjMatrix ℂ)] {μ₀ : ℂ} {d : ℕ} {p : Fin (d + 1) → ℂ[X]}
    (hp : IsPredistancePolySeq (G.adjMatrix ℂ) μ₀ d p) {M : Matrix X X ℂ}
    (hM : M ∈ adjAlgebra G) :
    ∃ c : Fin (d + 1) → ℂ, M = ∑ j : Fin (d + 1), c j • Polynomial.aeval (G.adjMatrix ℂ) (p j) := by
  let A := G.adjMatrix ℂ
  obtain ⟨q₀, hq₀⟩ := mem_adjAlgebra_iff.mp hM
  let S := A.charpoly.roots.toFinset
  let q : ℂ[X] := Lagrange.interpolate S id (fun μ ↦ q₀.eval μ)
  have hq_deg : q.degree ≤ (d : WithBot ℕ) := by
    have hlt : q.degree < #S := Lagrange.degree_interpolate_lt _ injective_id.injOn
    change q.degree < ((A.charpoly.roots.toFinset.card : ℕ) : WithBot ℕ) at hlt
    rw [hp.card_roots_eq] at hlt
    rcases eq_or_ne q 0 with h0 | h0
    · simp [h0]
    · rw [Polynomial.degree_eq_natDegree h0] at hlt ⊢
      exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt))
  have hq_aeval : Polynomial.aeval A q = M := by
    rw [← hq₀, aeval_eq_sum_eigenProj A q, aeval_eq_sum_eigenProj A q₀]
    exact Finset.sum_congr rfl fun μ hμ ↦ by
      have hev := Lagrange.eval_interpolate_at_node (fun ν ↦ q₀.eval ν) injective_id.injOn hμ
      dsimp [q] at hev ⊢; rw [hev]
  obtain ⟨c₀, hq_sum⟩ := hp.eq_sum_le_of_degree_le d le_rfl q hq_deg
  refine ⟨fun j ↦ c₀ j.1, ?_⟩
  rw [← hq_aeval, hq_sum, map_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dite_eq_left j.2, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
    Matrix.one_mul]

/-- If a complex polynomial `q` of degree at most `d = G.diam` satisfies
`distMatrix G G.diam = Polynomial.aeval (G.adjMatrix ℂ) q`, then `q` is necessarily the top
predistance polynomial `p ⟨d, _⟩`. -/
theorem eq_predistancePoly_top_of_distMatrix_diam_eq_aeval {G : Digraph X}
    (hconn : G.IsStronglyConnected) {k d : ℕ} (hreg : G.IsRegularOfDegree k)
    [IsStarNormal (G.adjMatrix ℂ)] (hdiam : G.diam = d) {p : Fin (d + 1) → ℂ[X]}
    (hp : IsPredistancePolySeq (G.adjMatrix ℂ) (k : ℂ) d p) {q : ℂ[X]}
    (hq_deg : q.degree ≤ (d : WithBot ℕ))
    (hq_eq : distMatrix G G.diam = Polynomial.aeval (G.adjMatrix ℂ) q) :
    q = p ⟨d, Nat.lt_succ_self d⟩ := by
  let A := G.adjMatrix ℂ
  let id_top : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
  obtain ⟨c₀, hq_sum⟩ := hp.eq_sum_le_of_degree_le d le_rfl q hq_deg
  have hq_fin : q = ∑ j : Fin (d + 1), C (c₀ j.1) * p j := by
    rw [hq_sum, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [dite_eq_left j.2]
  have hAD_sum : distMatrix G G.diam = ∑ j : Fin (d + 1), c₀ j.1 • Polynomial.aeval A (p j) := by
    rw [hq_eq, hq_fin, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
  have hc_zero : ∀ j : Fin (d + 1), j ≠ id_top → c₀ j.1 = 0 := by
    intro j hj
    have hj_lt : j.1 < d := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2)
      fun heq ↦ hj (Fin.ext heq)
    have hdeg : (p j).degree < (G.diam : WithBot ℕ) := by
      rw [hp.degree_eq j, hdiam]; exact WithBot.coe_lt_coe.mpr hj_lt
    have h0 : matTraceInner (distMatrix G G.diam) (Polynomial.aeval A (p j)) = 0 :=
      matTraceInner_distMatrix_aeval_eq_zero_of_lt hconn hdeg
    have heq := coeff_eq_matTraceInner_div_of_eq_sum_aeval hp hAD_sum j
    rw [h0] at heq
    exact (mul_eq_zero.mp heq).resolve_right (hp.eval_ne_zero j)
  have hq_mul : q = C (c₀ d) * p id_top := by
    rw [hq_fin, Finset.sum_eq_single id_top]
    · intro j _ hjd; rw [hc_zero j hjd, map_zero, zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ id_top) hnot
  have hAD_mul : distMatrix G G.diam = c₀ d • Polynomial.aeval A (p id_top) := by
    rw [hq_eq, hq_mul, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul]
  have hc_ne : c₀ d ≠ 0 := by
    intro hc0
    have h0 : distMatrix G G.diam = 0 := by rw [hAD_mul, hc0, zero_smul]
    exact distMatrixFam_ne_zero hconn ⟨G.diam, Nat.lt_succ_self G.diam⟩ h0
  have hlhs : matTraceInner (distMatrix G G.diam) (distMatrix G G.diam) =
      (c₀ d * star (c₀ d)) * (p id_top).eval (k : ℂ) := by
    conv_lhs => rw [hAD_mul]
    rw [matTraceInner_smul_left, matTraceInner_smul_right, ← polyTraceInner_def,
      hp.norm_eq_eval id_top]
    ring
  have hrhs : matTraceInner (distMatrix G G.diam) (distMatrix G G.diam) =
      c₀ d * (p id_top).eval (k : ℂ) := by
    rw [← matTraceInner_distMatrix_allOnes, hAD_mul, matTraceInner_smul_left,
      (sum_aeval_predistancePolySeq_eq_allOnes hconn hreg hp).symm, matTraceInner_sum_right,
      Finset.sum_eq_single id_top]
    · rw [← polyTraceInner_def, hp.norm_eq_eval id_top]
    · intro j _ hjd; rw [← polyTraceInner_def, hp.ortho hjd.symm]
    · intro hnot; exact absurd (Finset.mem_univ id_top) hnot
  have hcc : c₀ d * star (c₀ d) = c₀ d :=
    mul_right_cancel₀ (hp.eval_ne_zero id_top) (hlhs.symm.trans hrhs)
  have hstar : star (c₀ d) = 1 := mul_left_cancel₀ hc_ne (by rw [hcc, mul_one])
  have hc_one : c₀ d = 1 := by simpa using congr_arg star hstar
  rw [hq_mul, hc_one, map_one, one_mul]

/-- Real-polynomial corollary of `eq_predistancePoly_top_of_distMatrix_diam_eq_aeval`. -/
theorem map_eq_predistancePoly_top_of_distMatrix_diam_eq_aeval {G : Digraph X}
    (hconn : G.IsStronglyConnected) {k d : ℕ} (hreg : G.IsRegularOfDegree k)
    [IsStarNormal (G.adjMatrix ℂ)] (hdiam : G.diam = d) {p : Fin (d + 1) → ℂ[X]}
    (hp : IsPredistancePolySeq (G.adjMatrix ℂ) (k : ℂ) d p) {q : ℝ[X]}
    (hq_deg : q.degree ≤ (d : WithBot ℕ))
    (hq_eq : distMatrix G G.diam =
      Polynomial.aeval (G.adjMatrix ℂ) (q.map (algebraMap ℝ ℂ))) :
    q.map (algebraMap ℝ ℂ) = p ⟨d, Nat.lt_succ_self d⟩ := by
  have hmap_deg : (q.map (algebraMap ℝ ℂ)).degree ≤ (d : WithBot ℕ) := by
    rwa [Polynomial.degree_map_eq_of_injective (RingHom.injective (algebraMap ℝ ℂ))]
  exact eq_predistancePoly_top_of_distMatrix_diam_eq_aeval hconn hreg hdiam hp hmap_deg hq_eq

end TopPolyUniqueness

/-! ### Part 4: Downward Induction `A_i = p_i(A)` and Distance-Regularity -/

section DownwardInduction

variable {X : Type*}

/-- If `(G.adjMatrix ℂ)ᵀ ∈ adjAlgebra G`, then `G.adjMatrix ℂ` is normal. -/
theorem isStarNormal_adjMatrix_of_transpose_mem_adjAlgebra [Fintype X] [DecidableEq X]
    {G : Digraph X} (htr : (G.adjMatrix ℂ)ᵀ ∈ adjAlgebra G) :
    IsStarNormal (G.adjMatrix ℂ) := by
  obtain ⟨p, hp⟩ := mem_adjAlgebra_iff.mp htr
  refine (isStarNormal_iff_conjTranspose_eq_aeval (G.adjMatrix ℂ)).mpr ⟨p, ?_⟩
  rw [G.adjMatrix_conjTranspose, ← G.adjMatrix_transpose ℂ, hp]

private lemma matTraceInner_mul_adjTranspose_aeval [Fintype X] [DecidableEq X]
    (G : Digraph X) (M : Matrix X X ℂ) (q : ℂ[X]) :
    matTraceInner (M * (G.adjMatrix ℂ)ᵀ) (Polynomial.aeval (G.adjMatrix ℂ) q) =
      matTraceInner M (Polynomial.aeval (G.adjMatrix ℂ) (q * Polynomial.X)) := by
  let A := G.adjMatrix ℂ
  have hHT : Aᴴ = Aᵀ := (G.adjMatrix_conjTranspose).trans (G.adjMatrix_transpose ℂ).symm
  rw [matTraceInner_def, matTraceInner_def, map_mul, aeval_X, Matrix.conjTranspose_mul, hHT,
    Matrix.mul_assoc]

private lemma mul_adjTranspose_distMatrix_succ_apply_eq_zero_of_dist_lt [Fintype X]
    {G : Digraph X} (hconn : G.IsStronglyConnected) {r : ℕ} {x y : X} (hxy : G.dist x y < r) :
    (distMatrix G (r + 1) * (G.adjMatrix ℂ)ᵀ) x y = 0 := by
  classical
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  by_cases hxz : G.dist x z = r + 1
  · by_cases hyz : G.Adj y z
    · exfalso
      have htri := (hconn.dist_triangle x y z).trans
        (Nat.add_le_add_left (hconn.dist_le_of_adj hyz) (G.dist x y))
      omega
    · rw [Matrix.transpose_apply, G.adjMatrix_apply_of_not_adj hyz, mul_zero]
  · rw [distMatrix_apply_of_dist_ne hxz, zero_mul]

private lemma polyTraceInner_predistance_succ_mul_X_ne_zero [Fintype X] [DecidableEq X]
    {A : Matrix X X ℂ} {μ₀ : ℂ} {d : ℕ} {p : Fin (d + 1) → ℂ[X]}
    (hp : IsPredistancePolySeq A μ₀ d p) {r : ℕ} (hr : r + 1 ≤ d) :
    polyTraceInner A (p ⟨r + 1, Nat.lt_succ_of_le hr⟩)
      (p ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩ * Polynomial.X) ≠ 0 := by
  let ir : Fin (d + 1) := ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩
  let is : Fin (d + 1) := ⟨r + 1, Nat.lt_succ_of_le hr⟩
  have hir_ne : p ir ≠ 0 := hp.ne_zero ir
  have his_ne : p is ≠ 0 := hp.ne_zero is
  have hir_deg : (p ir).natDegree = r := hp.natDegree_eq ir
  have his_deg : (p is).natDegree = r + 1 := hp.natDegree_eq is
  set ar : ℂ := (p ir).coeff r
  set bs : ℂ := (p is).coeff (r + 1)
  have har_ne : ar ≠ 0 := by
    have hlc : (p ir).leadingCoeff = ar := by simp [ar, hir_deg, Polynomial.leadingCoeff]
    rw [← hlc]; exact Polynomial.leadingCoeff_ne_zero.mpr hir_ne
  have hbs_ne : bs ≠ 0 := by
    have hlc : (p is).leadingCoeff = bs := by simp [bs, his_deg, Polynomial.leadingCoeff]
    rw [← hlc]; exact Polynomial.leadingCoeff_ne_zero.mpr his_ne
  let rem : ℂ[X] := p ir * Polynomial.X - C (ar / bs) * p is
  have hrem_deg : rem.degree < ((r + 1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro k hk
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    rcases eq_or_lt_of_le hk with rfl | hgt
    · have h1 : (p ir * Polynomial.X).coeff (r + 1) = ar := Polynomial.coeff_mul_X (p ir) r
      rw [h1]
      change ar - (ar / bs) * bs = 0
      rw [div_mul_cancel₀ _ hbs_ne, sub_self]
    · have hdeg1 : (p ir * Polynomial.X).natDegree = r + 1 := by
        rw [Polynomial.natDegree_mul_X hir_ne, hir_deg]
      have h1 : (p ir * Polynomial.X).coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg1]; exact hgt)
      have h2 : (p is).coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [his_deg]; exact hgt)
      rw [h1, h2, mul_zero, sub_zero]
  have hortho : polyTraceInner A (p is) rem = 0 := hp.ortho_of_degree_lt is hrem_deg
  have hsplit : p ir * Polynomial.X = C (ar / bs) * p is + rem := by simp [rem]
  rw [hsplit, polyTraceInner_add_right, hortho, add_zero, polyTraceInner_C_mul_right,
    hp.norm_eq_eval is]
  exact mul_ne_zero (star_ne_zero.mpr (div_ne_zero har_ne hbs_ne)) (hp.eval_ne_zero is)

private lemma distMatrix_step_downward [Fintype X] [DecidableEq X] [Nonempty X]
    {G : Digraph X} (hconn : G.IsStronglyConnected) {k d : ℕ}
    (hreg : G.IsRegularOfDegree k) (hdiam : G.diam = d)
    (htr : (G.adjMatrix ℂ)ᵀ ∈ adjAlgebra G) [IsStarNormal (G.adjMatrix ℂ)]
    {p : Fin (d + 1) → ℂ[X]} (hp : IsPredistancePolySeq (G.adjMatrix ℂ) (k : ℂ) d p)
    {r : ℕ} (hr : r + 1 ≤ d)
    (h_above : ∀ m : Fin (d + 1), r < m.1 →
      distMatrix G m.1 = Polynomial.aeval (G.adjMatrix ℂ) (p m)) :
    distMatrix G r = Polynomial.aeval (G.adjMatrix ℂ)
      (p ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩) := by
  let A := G.adjMatrix ℂ
  let ir : Fin (d + 1) := ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩
  let is : Fin (d + 1) := ⟨r + 1, Nat.lt_succ_of_le hr⟩
  have his_eq : distMatrix G (r + 1) = Polynomial.aeval A (p is) :=
    h_above is (Nat.lt_succ_self r)
  have hM_mem : distMatrix G (r + 1) * Aᵀ ∈ adjAlgebra G := by
    refine Subalgebra.mul_mem _ ?_ htr
    rw [his_eq, mem_adjAlgebra_iff]
    exact ⟨p is, rfl⟩
  obtain ⟨c, hM_sum⟩ := exists_sum_smul_aeval_predistancePoly_of_mem_adjAlgebra hp hM_mem
  have hc_zero : ∀ j : Fin (d + 1), j.1 < r → c j = 0 := by
    intro j hj
    have heq := coeff_eq_matTraceInner_div_of_eq_sum_aeval hp hM_sum j
    rw [matTraceInner_mul_adjTranspose_aeval, his_eq, ← polyTraceInner_def] at heq
    have hdeg_lt : (p j * Polynomial.X).degree < ((r + 1 : ℕ) : WithBot ℕ) := by
      have hmul : (p j * Polynomial.X).degree ≤ (p j).degree + Polynomial.X.degree :=
        Polynomial.degree_mul_le _ _
      rw [hp.degree_eq j, Polynomial.degree_X] at hmul
      calc (p j * Polynomial.X).degree ≤ (j.1 : WithBot ℕ) + (1 : ℕ) := hmul
        _ = ((j.1 + 1 : ℕ) : WithBot ℕ) := by norm_cast
        _ < ((r + 1 : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr (Nat.succ_lt_succ hj)
    rw [hp.ortho_of_degree_lt is hdeg_lt] at heq
    exact (mul_eq_zero.mp heq).resolve_right (hp.eval_ne_zero j)
  have hcr_ne : c ir ≠ 0 := by
    intro hcr0
    have heq := coeff_eq_matTraceInner_div_of_eq_sum_aeval hp hM_sum ir
    rw [hcr0, zero_mul, matTraceInner_mul_adjTranspose_aeval, his_eq, ← polyTraceInner_def] at heq
    exact polyTraceInner_predistance_succ_mul_X_ne_zero hp hr heq.symm
  have hlt_zero : ∀ x y : X, G.dist x y < r → Polynomial.aeval A (p ir) x y = 0 := by
    intro x y hxy
    have hM0 : (distMatrix G (r + 1) * Aᵀ) x y = 0 :=
      mul_adjTranspose_distMatrix_succ_apply_eq_zero_of_dist_lt hconn hxy
    have heval := congr_fun (congr_fun hM_sum x) y
    rw [hM0, Matrix.sum_apply, Finset.sum_eq_single ir] at heval
    · rw [Matrix.smul_apply, smul_eq_mul] at heval
      exact (mul_eq_zero.mp heval.symm).resolve_left hcr_ne
    · intro j _ hjr
      rw [Matrix.smul_apply, smul_eq_mul]
      rcases lt_trichotomy j.1 r with hj_lt | hj_eq | hj_gt
      · rw [hc_zero j hj_lt, zero_mul]
      · exact absurd (Fin.ext hj_eq) hjr
      · rw [← h_above j hj_gt, distMatrix_apply_of_dist_ne (lt_trans hxy hj_gt).ne, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ ir) hnot
  have hgt_zero : ∀ x y : X, r < G.dist x y → Polynomial.aeval A (p ir) x y = 0 := by
    intro x y hxy
    exact aeval_adjMatrix_apply_eq_zero_of_natDegree_lt_dist hconn
      (by rw [hp.natDegree_eq ir]; exact hxy)
  have heq_one : ∀ x y : X, G.dist x y = r → Polynomial.aeval A (p ir) x y = 1 := by
    intro x y hxy
    have hsum_A : ∑ j : Fin (d + 1), Polynomial.aeval A (p j) =
        ∑ j : Fin (d + 1), distMatrix G j.1 := by
      rw [sum_aeval_predistancePolySeq_eq_allOnes hconn hreg hp, ← sum_distMatrixFam hconn]
      subst d
      exact Finset.sum_congr rfl fun j _ ↦ by simp [distMatrixFam_apply]
    have heval := congr_fun (congr_fun hsum_A x) y
    simp only [Matrix.sum_apply] at heval
    have hlhs : ∑ j : Fin (d + 1), Polynomial.aeval A (p j) x y =
        Polynomial.aeval A (p ir) x y := by
      refine Finset.sum_eq_single ir (fun j _ hjr ↦ ?_)
        (fun hnot ↦ absurd (Finset.mem_univ ir) hnot)
      rcases lt_trichotomy j.1 r with hj_lt | hj_eq | hj_gt
      · exact aeval_adjMatrix_apply_eq_zero_of_natDegree_lt_dist hconn
          (by rw [hp.natDegree_eq j, hxy]; exact hj_lt)
      · exact absurd (Fin.ext hj_eq) hjr
      · rw [← h_above j hj_gt, distMatrix_apply_of_dist_ne (hxy ▸ hj_gt.ne)]
    have hrhs : ∑ j : Fin (d + 1), distMatrix G j.1 x y = 1 := by
      rw [Finset.sum_eq_single ir]
      · exact distMatrix_apply_of_dist_eq hxy
      · intro j _ hjr
        exact distMatrix_apply_of_dist_ne (hxy ▸ fun heq ↦ hjr (Fin.ext heq.symm))
      · intro hnot; exact absurd (Finset.mem_univ ir) hnot
    exact hlhs.symm.trans (heval.trans hrhs)
  ext x y
  rcases lt_trichotomy (G.dist x y) r with hlt | heq | hgt
  · rw [distMatrix_apply_of_dist_ne hlt.ne, hlt_zero x y hlt]
  · rw [distMatrix_apply_of_dist_eq heq, heq_one x y heq]
  · rw [distMatrix_apply_of_dist_ne hgt.ne', hgt_zero x y hgt]

/-- **Downward induction for distance matrices**: in a strongly connected `k`-regular digraph
with normal adjacency matrix having `d + 1` distinct eigenvalues and spectrally maximum diameter
`G.diam = d`, if `(G.adjMatrix ℂ)ᵀ ∈ adjAlgebra G` and `distMatrix G G.diam ∈ adjAlgebra G`, then
`distMatrix G i.1 = Polynomial.aeval (G.adjMatrix ℂ) (p i)` for all `i : Fin (d + 1)`. -/
theorem distMatrix_eq_aeval_predistancePoly_of_adjTranspose_and_diam_mem
    [Fintype X] [DecidableEq X] [Nonempty X] {G : Digraph X}
    (hconn : G.IsStronglyConnected) {k d : ℕ} (hreg : G.IsRegularOfDegree k)
    (hdiam : G.diam = d) (htr : (G.adjMatrix ℂ)ᵀ ∈ adjAlgebra G)
    (hAD : distMatrix G G.diam ∈ adjAlgebra G) [IsStarNormal (G.adjMatrix ℂ)]
    {p : Fin (d + 1) → ℂ[X]} (hp : IsPredistancePolySeq (G.adjMatrix ℂ) (k : ℂ) d p) :
    ∀ i : Fin (d + 1), distMatrix G i.1 = Polynomial.aeval (G.adjMatrix ℂ) (p i) := by
  let A := G.adjMatrix ℂ
  have htop : distMatrix G d = Polynomial.aeval A (p ⟨d, Nat.lt_succ_self d⟩) := by
    obtain ⟨q₀, hq₀⟩ := mem_adjAlgebra_iff.mp hAD
    let S := A.charpoly.roots.toFinset
    let q : ℂ[X] := Lagrange.interpolate S id (fun μ ↦ q₀.eval μ)
    have hq_deg : q.degree ≤ (d : WithBot ℕ) := by
      have hlt : q.degree < #S := Lagrange.degree_interpolate_lt _ injective_id.injOn
      change q.degree < ((A.charpoly.roots.toFinset.card : ℕ) : WithBot ℕ) at hlt
      rw [hp.card_roots_eq] at hlt
      rcases eq_or_ne q 0 with h0 | h0
      · simp [h0]
      · rw [Polynomial.degree_eq_natDegree h0] at hlt ⊢
        exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt))
    have hq_aeval : Polynomial.aeval A q = distMatrix G G.diam := by
      rw [← hq₀, aeval_eq_sum_eigenProj A q, aeval_eq_sum_eigenProj A q₀]
      exact Finset.sum_congr rfl fun μ hμ ↦ by
        have hev := Lagrange.eval_interpolate_at_node (fun ν ↦ q₀.eval ν) injective_id.injOn hμ
        dsimp [q] at hev ⊢; rw [hev]
    have hq_top := eq_predistancePoly_top_of_distMatrix_diam_eq_aeval hconn hreg hdiam hp hq_deg
      hq_aeval.symm
    have h_diam_eq : distMatrix G d = distMatrix G G.diam := by rw [hdiam]
    rw [h_diam_eq, ← hq_aeval, hq_top]
  have hdown : ∀ t : ℕ, ∀ m : Fin (d + 1), d - m.1 ≤ t →
      distMatrix G m.1 = Polynomial.aeval A (p m) := by
    intro t
    induction t with
    | zero =>
      intro m hm
      have hmd : m.1 = d := by have := m.2; omega
      have hm_eq : m = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hmd
      rw [hm_eq]; exact htop
    | succ t ih =>
      intro m hm
      rcases Nat.le_or_eq_of_le_succ hm with hle | heq
      · exact ih m hle
      · have hm_lt : m.1 + 1 ≤ d := by omega
        have habove : ∀ j : Fin (d + 1), m.1 < j.1 →
            distMatrix G j.1 = Polynomial.aeval A (p j) := fun j hj ↦
          ih j (by have := j.2; omega)
        have hstep := distMatrix_step_downward hconn hreg hdiam htr hp hm_lt habove
        simpa [Fin.eta] using hstep
  intro i
  exact hdown d i (Nat.sub_le d i.1)

/-- Variant of `distMatrix_eq_aeval_predistancePoly_of_adjTranspose_and_diam_mem` deriving
normality of `G.adjMatrix ℂ` directly from `(G.adjMatrix ℂ)ᵀ ∈ adjAlgebra G`. -/
theorem distMatrix_eq_aeval_predistancePoly_of_mem_adjAlgebra
    [Fintype X] [DecidableEq X] [Nonempty X] {G : Digraph X}
    (hconn : G.IsStronglyConnected) {k d : ℕ} (hreg : G.IsRegularOfDegree k)
    (hdiam : G.diam = d) (htr : (G.adjMatrix ℂ)ᵀ ∈ adjAlgebra G)
    (hAD : distMatrix G G.diam ∈ adjAlgebra G) {p : Fin (d + 1) → ℂ[X]}
    (hp : IsPredistancePolySeq (G.adjMatrix ℂ) (k : ℂ) d p) :
    ∀ i : Fin (d + 1), distMatrix G i.1 = Polynomial.aeval (G.adjMatrix ℂ) (p i) :=
  let _ : IsStarNormal (G.adjMatrix ℂ) := isStarNormal_adjMatrix_of_transpose_mem_adjAlgebra htr
  distMatrix_eq_aeval_predistancePoly_of_adjTranspose_and_diam_mem
    hconn hreg hdiam htr hAD hp

/-- Every distance matrix `distMatrix G i.1` (`0 ≤ i ≤ d`) belongs to `adjAlgebra G` whenever
`(G.adjMatrix ℂ)ᵀ, distMatrix G G.diam ∈ adjAlgebra G` and `G.diam = d` equals the eigenvalue-count
parameter. -/
theorem distMatrix_mem_adjAlgebra_of_adjTranspose_and_diam_mem
    [Fintype X] [DecidableEq X] [Nonempty X] {G : Digraph X}
    (hconn : G.IsStronglyConnected) {k d : ℕ} (hreg : G.IsRegularOfDegree k)
    (hdiam : G.diam = d) (hcard : (G.adjMatrix ℂ).charpoly.roots.toFinset.card = d + 1)
    (htr : (G.adjMatrix ℂ)ᵀ ∈ adjAlgebra G) (hAD : distMatrix G G.diam ∈ adjAlgebra G) :
    ∀ i : Fin (d + 1), distMatrix G i.1 ∈ adjAlgebra G := by
  let _ : IsStarNormal (G.adjMatrix ℂ) := isStarNormal_adjMatrix_of_transpose_mem_adjAlgebra htr
  obtain ⟨p, hp, _⟩ := existsUnique_predistancePolySeq_digraph hreg hcard
  intro i
  rw [distMatrix_eq_aeval_predistancePoly_of_adjTranspose_and_diam_mem
    hconn hreg hdiam htr hAD hp i, mem_adjAlgebra_iff]
  exact ⟨p i, rfl⟩

/-- If `G` is a strongly connected `k`-regular digraph with `d + 1` distinct eigenvalues,
spectrally maximum diameter `G.diam = d`, and `(G.adjMatrix ℂ)ᵀ, distMatrix G G.diam` belong to
`adjAlgebra G`, then `G` is distance-regular. -/
theorem isDistanceRegularDigraph_of_adjTranspose_and_diam_mem
    [Fintype X] [DecidableEq X] [Nonempty X] {G : Digraph X}
    (hconn : G.IsStronglyConnected) {k d : ℕ} (hreg : G.IsRegularOfDegree k)
    (hdiam : G.diam = d) (hcard : (G.adjMatrix ℂ).charpoly.roots.toFinset.card = d + 1)
    (htr : (G.adjMatrix ℂ)ᵀ ∈ adjAlgebra G) (hAD : distMatrix G G.diam ∈ adjAlgebra G) :
    IsDistanceRegularDigraph G := by
  classical
  let _ : IsStarNormal (G.adjMatrix ℂ) := isStarNormal_adjMatrix_of_transpose_mem_adjAlgebra htr
  obtain ⟨p, hp, _⟩ := existsUnique_predistancePolySeq_digraph hreg hcard
  have hdist_eq := distMatrix_eq_aeval_predistancePoly_of_adjTranspose_and_diam_mem
    hconn hreg hdiam htr hAD hp
  let A := G.adjMatrix ℂ
  have hmem_dist : ∀ j : Fin (G.diam + 1), distMatrix G j.1 ∈ adjAlgebra G := fun j ↦ by
    rw [hdist_eq ⟨j.1, hdiam ▸ j.2⟩, mem_adjAlgebra_iff]
    exact ⟨p ⟨j.1, hdiam ▸ j.2⟩, rfl⟩
  have hconst_out : ∀ i j : Fin (G.diam + 1), ∃ c : ℕ,
      ∀ x : X, ∀ y ∈ outSphere G i.1 x,
        Nat.card ↥(G.outNeighborSet y ∩ outSphere G j.1 x) = c := by
    intro i j
    have hM_mem : distMatrix G j.1 * Aᵀ ∈ adjAlgebra G :=
      Subalgebra.mul_mem _ (hmem_dist j) htr
    obtain ⟨α, hM_sum⟩ := exists_sum_smul_aeval_predistancePoly_of_mem_adjAlgebra hp hM_mem
    have hM_dist : distMatrix G j.1 * Aᵀ =
        ∑ h : Fin (d + 1), α h • distMatrix G h.1 := by
      rw [hM_sum]
      exact Finset.sum_congr rfl fun h _ ↦ by rw [hdist_eq h]
    have hval : ∀ x y : X, G.dist x y = i.1 →
        (Nat.card ↥(G.outNeighborSet y ∩ outSphere G j.1 x) : ℂ) = α ⟨i.1, hdiam ▸ i.2⟩ := by
      intro x y hxy
      have hcard_eq : (Nat.card ↥(G.outNeighborSet y ∩ outSphere G j.1 x) : ℂ) =
          (distMatrix G j.1 * Aᵀ) x y := by
        have hcoe : (Nat.card ↥(G.outNeighborSet y ∩ outSphere G j.1 x) : ℂ) =
            ((Finset.univ.filter fun z : X ↦ G.dist x z = j.1 ∧ G.Adj y z).card : ℂ) := by
          congr 1
          rw [← Fintype.card_eq_nat_card]
          exact Fintype.card_of_subtype _ fun z ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
              Digraph.mem_outNeighborSet_iff, mem_outSphere_iff, and_comm]
        rw [hcoe, Matrix.mul_apply, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        by_cases hxz : G.dist x z = j.1 <;> by_cases hyz : G.Adj y z <;>
          simp [A, distMatrix_apply, Matrix.transpose_apply, Digraph.adjMatrix_apply, hxz, hyz]
      have hrhs : (∑ h : Fin (d + 1), α h • distMatrix G h.1) x y = α ⟨i.1, hdiam ▸ i.2⟩ := by
        rw [Matrix.sum_apply, Finset.sum_eq_single ⟨i.1, hdiam ▸ i.2⟩]
        · simp [distMatrix_apply, hxy]
        · intro h _ hne
          have hne' : G.dist x y ≠ h.1 := fun heq ↦ hne (Fin.ext (hxy.symm.trans heq).symm)
          rw [Matrix.smul_apply, smul_eq_mul, distMatrix_apply_of_dist_ne hne', mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [hcard_eq, hM_dist, hrhs]
    obtain ⟨x₀, y₀, hxy₀⟩ := exists_dist_eq_of_le_diam hconn (Nat.le_of_lt_succ i.2)
    refine ⟨Nat.card ↥(G.outNeighborSet y₀ ∩ outSphere G j.1 x₀), fun x y hy ↦ ?_⟩
    exact Nat.cast_injective (R := ℂ) ((hval x y hy).trans (hval x₀ y₀ hxy₀).symm)
  have hconst_in : ∀ i j : Fin (G.diam + 1), ∃ c : ℕ,
      ∀ x : X, ∀ y ∈ outSphere G i.1 x,
        Nat.card ↥(G.inNeighborSet y ∩ outSphere G j.1 x) = c := by
    intro i j
    have hM_mem : distMatrix G j.1 * A ∈ adjAlgebra G :=
      Subalgebra.mul_mem _ (hmem_dist j) (adjMatrix_mem_adjAlgebra G)
    obtain ⟨α, hM_sum⟩ := exists_sum_smul_aeval_predistancePoly_of_mem_adjAlgebra hp hM_mem
    have hM_dist : distMatrix G j.1 * A =
        ∑ h : Fin (d + 1), α h • distMatrix G h.1 := by
      rw [hM_sum]
      exact Finset.sum_congr rfl fun h _ ↦ by rw [hdist_eq h]
    have hval : ∀ x y : X, G.dist x y = i.1 →
        (Nat.card ↥(G.inNeighborSet y ∩ outSphere G j.1 x) : ℂ) = α ⟨i.1, hdiam ▸ i.2⟩ := by
      intro x y hxy
      have hcard_eq : (Nat.card ↥(G.inNeighborSet y ∩ outSphere G j.1 x) : ℂ) =
          (distMatrix G j.1 * A) x y := by
        have hcoe : (Nat.card ↥(G.inNeighborSet y ∩ outSphere G j.1 x) : ℂ) =
            ((Finset.univ.filter fun z : X ↦ G.dist x z = j.1 ∧ G.Adj z y).card : ℂ) := by
          congr 1
          rw [← Fintype.card_eq_nat_card]
          exact Fintype.card_of_subtype _ fun z ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
              Digraph.mem_inNeighborSet_iff, mem_outSphere_iff, and_comm]
        rw [hcoe, Matrix.mul_apply, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        by_cases hxz : G.dist x z = j.1 <;> by_cases hzy : G.Adj z y <;>
          simp [A, distMatrix_apply, Digraph.adjMatrix_apply, hxz, hzy]
      have hrhs : (∑ h : Fin (d + 1), α h • distMatrix G h.1) x y = α ⟨i.1, hdiam ▸ i.2⟩ := by
        rw [Matrix.sum_apply, Finset.sum_eq_single ⟨i.1, hdiam ▸ i.2⟩]
        · simp [distMatrix_apply, hxy]
        · intro h _ hne
          have hne' : G.dist x y ≠ h.1 := fun heq ↦ hne (Fin.ext (hxy.symm.trans heq).symm)
          rw [Matrix.smul_apply, smul_eq_mul, distMatrix_apply_of_dist_ne hne', mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [hcard_eq, hM_dist, hrhs]
    obtain ⟨x₀, y₀, hxy₀⟩ := exists_dist_eq_of_le_diam hconn (Nat.le_of_lt_succ i.2)
    refine ⟨Nat.card ↥(G.inNeighborSet y₀ ∩ outSphere G j.1 x₀), fun x y hy ↦ ?_⟩
    exact Nat.cast_injective (R := ℂ) ((hval x y hy).trans (hval x₀ y₀ hxy₀).symm)
  choose dOut hdOut using hconst_out
  choose dIn hdIn using hconst_in
  rw [isDistanceRegularDigraph_iff_uniform_params hconn]
  exact ⟨dOut, dIn, fun i j x y hy ↦ ⟨hdOut i j x y hy, hdIn i j x y hy⟩⟩

end DownwardInduction

/-! ### Part 5: Undirected (Symmetric) Specializations -/

section UndirectedSpecialization

variable {X : Type*}

/-- For a symmetric digraph `G`, `(G.adjMatrix ℂ)ᵀ = G.adjMatrix ℂ`. -/
theorem adjMatrix_transpose_eq_self_of_isSymmetric {G : Digraph X} (hsym : G.IsSymmetric) :
    (G.adjMatrix ℂ)ᵀ = G.adjMatrix ℂ := by
  rw [G.adjMatrix_transpose ℂ, Digraph.isSymmetric_iff_reverse_eq.mp hsym]

/-- For a symmetric digraph `G`, `(G.adjMatrix ℂ)ᵀ` automatically belongs to `adjAlgebra G`. -/
theorem adjMatrix_transpose_mem_adjAlgebra_of_isSymmetric [Fintype X] [DecidableEq X]
    {G : Digraph X} (hsym : G.IsSymmetric) :
    (G.adjMatrix ℂ)ᵀ ∈ adjAlgebra G := by
  rw [adjMatrix_transpose_eq_self_of_isSymmetric hsym]
  exact adjMatrix_mem_adjAlgebra G

/-- The complex adjacency matrix of a symmetric digraph is normal. -/
theorem isStarNormal_adjMatrix_of_isSymmetric [Fintype X]
    {G : Digraph X} (hsym : G.IsSymmetric) :
    IsStarNormal (G.adjMatrix ℂ) := by
  classical
  exact isStarNormal_adjMatrix_of_transpose_mem_adjAlgebra
    (adjMatrix_transpose_mem_adjAlgebra_of_isSymmetric hsym)

/-- Undirected specialization of the downward-induction theorem: for a symmetric strongly
connected `k`-regular digraph `G` with `G.diam = d` and `distMatrix G G.diam ∈ adjAlgebra G`,
every distance matrix satisfies `distMatrix G i.1 = Polynomial.aeval (G.adjMatrix ℂ) (p i)`. -/
theorem distMatrix_eq_aeval_predistancePoly_of_isSymmetric_and_diam_mem
    [Fintype X] [DecidableEq X] [Nonempty X] {G : Digraph X}
    (hsym : G.IsSymmetric) (hconn : G.IsStronglyConnected) {k d : ℕ}
    (hreg : G.IsRegularOfDegree k) (hdiam : G.diam = d)
    (hAD : distMatrix G G.diam ∈ adjAlgebra G) {p : Fin (d + 1) → ℂ[X]}
    (hp : IsPredistancePolySeq (G.adjMatrix ℂ) (k : ℂ) d p) :
    ∀ i : Fin (d + 1), distMatrix G i.1 = Polynomial.aeval (G.adjMatrix ℂ) (p i) :=
  distMatrix_eq_aeval_predistancePoly_of_mem_adjAlgebra hconn hreg hdiam
    (adjMatrix_transpose_mem_adjAlgebra_of_isSymmetric hsym) hAD hp

/-- Undirected specialization: a symmetric strongly connected `k`-regular digraph with `d + 1`
distinct eigenvalues, `G.diam = d`, and `distMatrix G G.diam ∈ adjAlgebra G` is distance-regular.
-/
theorem isDistanceRegularDigraph_of_isSymmetric_and_diam_mem
    [Fintype X] [DecidableEq X] [Nonempty X] {G : Digraph X}
    (hsym : G.IsSymmetric) (hconn : G.IsStronglyConnected) {k d : ℕ}
    (hreg : G.IsRegularOfDegree k) (hdiam : G.diam = d)
    (hcard : (G.adjMatrix ℂ).charpoly.roots.toFinset.card = d + 1)
    (hAD : distMatrix G G.diam ∈ adjAlgebra G) :
    IsDistanceRegularDigraph G :=
  isDistanceRegularDigraph_of_adjTranspose_and_diam_mem hconn hreg hdiam hcard
    (adjMatrix_transpose_mem_adjAlgebra_of_isSymmetric hsym) hAD

end UndirectedSpecialization

end Papers.arxiv_2404_03910
