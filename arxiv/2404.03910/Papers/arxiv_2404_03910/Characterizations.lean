module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giusy Monzillo, Safet Penjić, "On
   combinatorial structure and algebraic characterizations of distance-regular digraphs",
   arXiv:2404.03910, https://arxiv.org/abs/2404.03910. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2404_03910.WeakDistanceRegular
public import Papers.arxiv_2404_03910.DistanceRegular

import Papers.arxiv_2404_03910.PredistanceExcess

/-!
# Algebraic and Combinatorial Characterizations of Distance-Regular Digraphs

This module formalizes the algebraic, polynomial, walk-counting, in-sphere, Damerell, and two-way
association-scheme characterizations of distance-regular digraphs from Sections 6–11 of Giusy
Monzillo and Safet Penjić, *On combinatorial structure and algebraic characterizations of
distance-regular digraphs* (`arXiv:2404.03910v1`), proved under standard Lean axioms:

1. **Right-multiplication, adjacency-algebra basis, and product characterizations** (Section 6,
   Characterizations C, C', and C''): stability of $\mathrm{span}_{\mathbb{C}}\{A_0, \dots, A_D\}$
   under right multiplication by $A$, basis realization of the adjacency algebra $\mathcal{A}$, and
   equivalence of distance-matrix product closure, full transpose closure, and out- and in-sphere
   intersection constancy.
2. **Distance-$i$ polynomial characterization** (Section 7, Characterization D): equivalence with
   the existence of complex or real polynomials $p_i$ of degree at most $i$ satisfying
   $A_i = p_i(A)$ alongside $A^{\mathsf{T}} \in \{A_0, \dots, A_D\}$.
3. **Walk-counting characterization** (Section 8, Characterization E): equivalence with weak
   distance-regularity (walk counts of length $\ell \le D$, or of all lengths $\ell \in \mathbb{N}$,
   depending only on directed distance) alongside $A^{\mathsf{T}} \in \{A_0, \dots, A_D\}$.
4. **Left-multiplication recurrences and in-sphere equitable partitions** (Section 9 and the
   left-multiplication remark of Section 6, Characterizations F and F'): intersection-cardinality,
   vanishing/nonvanishing, polynomial generation, commutativity, multiplicative closure, and
   spectral-diameter consequences of $A A_i \in \mathrm{span}_{\mathbb{C}}\{A_0, \dots, A_D\}$, and
   characterization via uniform equitability of the in-sphere partition
   $\{\Gamma_0^{\leftarrow}(x), \dots, \Gamma_D^{\leftarrow}(x)\}$.
5. **Damerell distance-regularity** (Section 10, Characterizations G and G'): unconditional
   equivalence between distance-regularity and Damerell's out-neighbor intersection condition on
   finite nonempty simple strongly connected digraphs.
6. **Wang–Suzuki two-way distance association schemes** (Section 11, Characterization H):
   characterization of distance-regular digraphs as those finite nonempty simple strongly connected
   digraphs whose two-way distance relations $\{R_{\tilde{\imath}}\}_{\tilde{\imath} \in \Delta}$
   form a commutative $D$-class association scheme (i.e., $|\Delta| = D + 1$).

## Main declarations

- **Characterizations C, C', and C''**:
  `isDistanceRegularDigraph_iff_transpose_and_mul_adjMatrix`,
  `isDistanceRegularDigraph_iff_transpose_and_rightMul_mapsTo`,
  `isDistanceRegularDigraph_iff_transpose_and_rightMul_endomorphism`,
  `isDistanceRegularDigraph_iff_transpose_and_adjAlgebra_eq_distSpan`,
  `isDistanceRegularDigraph_iff_transpose_and_basis_adjAlgebra`,
  `isDistanceRegularDigraph_iff_transpose_and_mul_distMatrixFam`,
  `isDistanceRegularDigraph_iff_all_transpose_and_mul_distMatrixFam`,
  `isDistanceRegularDigraph_iff_transpose_and_sphere_inter_card`,
  `characterization_c_double_prime_tfae`.
- **Characterization D**:
  `isDistanceRegularDigraph_iff_transpose_and_distPoly`,
  `isDistanceRegularDigraph_iff_transpose_and_real_distPoly`.
- **Characterization E**:
  `isDistanceRegularDigraph_iff_transpose_and_weaklyDistanceRegularCFG`,
  `isDistanceRegularDigraph_iff_transpose_and_walk_count_all_lengths`.
- **Left-multiplication theory and Characterizations F and F'**:
  `adjMatrix_mul_coeff_eq_card`, `adjMatrix_mul_coeff_eq_zero_of_gt`,
  `adjMatrix_mul_coeff_ne_zero_of_eq_succ`, `exists_real_poly_distMatrixFam_of_adjMatrix_mul`,
  `exists_poly_distMatrixFam_of_adjMatrix_mul`, `distMatrixFam_comm_of_adjMatrix_mul`,
  `distSpan_mul_mem_and_numDistinctEigenvalues_and_transpose_of_adjMatrix_mul`,
  `distSpan_mul_mem_and_numDistinctEigenvalues_and_transpose_of_adjMatrix_mul_eq_sum`,
  `isDistanceRegularDigraph_iff_inSphere_equitable`,
  `isDistanceRegularDigraph_iff_transpose_and_adjMatrix_mul`,
  `isDistanceRegularDigraph_iff_transpose_and_leftMul_mapsTo`,
  `isDistanceRegularDigraph_iff_transpose_and_leftMul_endomorphism`.
- **Characterizations G, G', and H**:
  `isDistanceRegularDigraph_iff_outSphere_inter_outSphere_one`,
  `isDistanceRegularDigraph_iff_isDamerellDistanceRegular`,
  `isDistanceRegularDigraph_iff_twoWay_commRelAssociationScheme`,
  `IsDistanceRegularDigraph.isWeaklyDistanceRegularWS`.

## Source correspondence

`directed-distance-regular-graphs_v41.tex`:
- Section 6:
  - Theorem 6.1 (`\label{eD}`, Characterization C, ll. 1972–1979):
    `isDistanceRegularDigraph_iff_transpose_and_rightMul_mapsTo`,
    `isDistanceRegularDigraph_iff_transpose_and_rightMul_endomorphism`,
    `isDistanceRegularDigraph_iff_transpose_and_mul_adjMatrix`.
  - Remark 6.2 (ll. 2004–2007):
    `isDistanceRegularDigraph_iff_transpose_and_leftMul_mapsTo`,
    `isDistanceRegularDigraph_iff_transpose_and_leftMul_endomorphism`.
  - Theorem 6.3 (`\label{eQ}`, Characterization C', ll. 2019–2022):
    `isDistanceRegularDigraph_iff_transpose_and_basis_adjAlgebra`,
    `isDistanceRegularDigraph_iff_transpose_and_adjAlgebra_eq_distSpan`.
  - Theorem 6.4 (`\label{eP}`, Characterization C'', ll. 2038–2046):
    `isDistanceRegularDigraph_iff_transpose_and_mul_distMatrixFam`,
    `isDistanceRegularDigraph_iff_all_transpose_and_mul_distMatrixFam`,
    `isDistanceRegularDigraph_iff_transpose_and_sphere_inter_card`,
    `characterization_c_double_prime_tfae`.
- Section 7:
  - Theorem 7.1 (`\label{fB}`, Characterization D, ll. 2078–2081):
    `isDistanceRegularDigraph_iff_transpose_and_distPoly`,
    `isDistanceRegularDigraph_iff_transpose_and_real_distPoly`.
- Section 8:
  - Theorem 8.1 (`\label{fE}`, Characterization E, ll. 2118, 2130–2133):
    `isDistanceRegularDigraph_iff_transpose_and_weaklyDistanceRegularCFG`,
    `isDistanceRegularDigraph_iff_transpose_and_walk_count_all_lengths`.
- Section 9:
  - Proposition 9.1 (`\label{nb}`, ll. 2203–2217): `adjMatrix_mul_coeff_eq_card`,
    `adjMatrix_mul_coeff_eq_zero_of_gt`, `adjMatrix_mul_coeff_ne_zero_of_eq_succ`,
    `exists_real_poly_distMatrixFam_of_adjMatrix_mul`,
    `exists_poly_distMatrixFam_of_adjMatrix_mul`, `distMatrixFam_comm_of_adjMatrix_mul`.
  - Proposition 9.2 (`\label{nd}`, ll. 2240–2253):
    `distSpan_mul_mem_and_numDistinctEigenvalues_and_transpose_of_adjMatrix_mul`,
    `distSpan_mul_mem_and_numDistinctEigenvalues_and_transpose_of_adjMatrix_mul_eq_sum`.
  - Theorem 9.3 (`\label{ne}`, Characterization F, ll. 2265–2268):
    `isDistanceRegularDigraph_iff_inSphere_equitable`.
  - Theorem 9.4 (`\label{nf}`, Characterization F', ll. 2296–2299):
    `isDistanceRegularDigraph_iff_transpose_and_adjMatrix_mul`.
- Section 10:
  - Theorem 10.1 (`\label{iB}`, Characterization G, ll. 2343–2350):
    `isDistanceRegularDigraph_iff_outSphere_inter_outSphere_one`.
  - Theorem 10.2 (`\label{iC}`, Characterization G', ll. 2440–2443):
    `isDistanceRegularDigraph_iff_isDamerellDistanceRegular`.
- Section 11:
  - Theorem 11.1 (`\label{kB}`, Characterization H, ll. 2471–2474):
    `isDistanceRegularDigraph_iff_twoWay_commRelAssociationScheme`,
    `IsDistanceRegularDigraph.isWeaklyDistanceRegularWS`.
-/

@[expose] public section

open Finset Function Polynomial Set
open scoped Matrix Polynomial

namespace Papers.arxiv_2404_03910

/-! ### Private Helpers -/

section Helpers

variable {X : Type*}

private lemma sum_smul_distMatrixFam_apply_char {G : Digraph X}
    (c : Fin (G.diam + 1) → ℂ)
    (k : Fin (G.diam + 1)) {x y : X} (hxy : G.dist x y = k.1) :
    (∑ h : Fin (G.diam + 1), c h • distMatrixFam G h) x y = c k := by
  rw [Matrix.sum_apply, Finset.sum_eq_single k]
  · rw [Matrix.smul_apply, distMatrixFam_apply, distMatrix_apply_of_dist_eq hxy, smul_eq_mul,
      mul_one]
  · intro h _ hhk
    have hne : G.dist x y ≠ h.1 := fun heq ↦ hhk (Fin.ext (heq.symm.trans hxy))
    rw [Matrix.smul_apply, distMatrixFam_apply, distMatrix_apply_of_dist_ne hne, smul_eq_mul,
      mul_zero]
  · exact fun habs ↦ False.elim (habs (Finset.mem_univ k))

private lemma adjMatrix_transpose_mem_range_of_isDistanceRegularDigraph
    [Finite X] [Nontrivial X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    (hdr : IsDistanceRegularDigraph G) :
    (G.adjMatrix ℂ)ᵀ ∈ Set.range (distMatrixFam G) := by
  let i₁ : Fin (G.diam + 1) := ⟨1, Nat.lt_succ_of_le (one_le_diam hconn)⟩
  have hA : G.adjMatrix ℂ = distMatrixFam G i₁ := by
    rw [distMatrixFam_apply, distMatrix_one hloop hconn]
  rw [hA]
  exact transpose_distMatrixFam_mem_range_of_isDistanceRegularDigraph hconn hdr i₁

private lemma diam_reverse_eq (G : Digraph X) : G.reverse.diam = G.diam := by
  rw [Digraph.diam_def, Digraph.ediam_reverse, ← Digraph.diam_def]

private lemma isLoopless_reverse {G : Digraph X} (hloop : G.IsLoopless) :
    G.reverse.IsLoopless :=
  fun u hadj ↦ hloop u hadj

private lemma transpose_aeval_transpose [Fintype X] [DecidableEq X]
    (M : Matrix X X ℂ) (q : ℂ[X]) :
    (Polynomial.aeval Mᵀ q)ᵀ = Polynomial.aeval M q := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.transpose_smul, ← Matrix.transpose_pow, Matrix.transpose_transpose]

private lemma exists_mid_of_dist_eq_one_add {G : Digraph X} (hconn : G.IsStronglyConnected) :
    ∀ {m : ℕ} {y x : X}, G.dist y x = 1 + m →
      ∃ z : X, G.dist y z = 1 ∧ G.dist z x = m
  | 0, y, x, hyx => ⟨x, by simpa using hyx, G.dist_self x⟩
  | m + 1, y, x, hyx => by
    obtain ⟨p, -, hp⟩ := hconn.exists_isPath_length_eq_dist y x
    have hplen : p.length = 1 + m + 1 := hp.trans hyx
    cases p with
    | nil => change (0 : ℕ) = 1 + m + 1 at hplen; omega
    | @cons w _ q e =>
      have hqlen : TauCeti.ArrowWalk.length q = 1 + m := by
        change TauCeti.ArrowWalk.length q + 1 = 1 + m + 1 at hplen; omega
      have hyw_le : G.dist y w ≤ 1 + m := hqlen ▸ hconn.dist_le_length q
      have hwx_le : G.dist w x ≤ 1 := hconn.dist_le_of_adj e.down
      have htri := hconn.dist_triangle y w x
      obtain ⟨z, hyz, hzw⟩ :=
        exists_mid_of_dist_eq_one_add hconn (by omega : G.dist y w = 1 + m)
      have hzx_le : G.dist z x ≤ m + 1 := by have htri2 := hconn.dist_triangle z w x; omega
      have htri3 := hconn.dist_triangle y z x
      exact ⟨z, hyz, by omega⟩

private lemma isDistanceRegularDigraph_of_subsingleton [Finite X] [Subsingleton X]
    {G : Digraph X} (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected) :
    IsDistanceRegularDigraph G := by
  rw [isDistanceRegularDigraph_iff_uniform_params hconn]
  refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun i j x y _ ↦ ?_⟩
  have hout : G.outNeighborSet y ∩ outSphere G j.1 x = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Digraph.mem_outNeighborSet_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hadj _
    exact hloop y (Subsingleton.elim z y ▸ hadj)
  have hin : G.inNeighborSet y ∩ outSphere G j.1 x = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Digraph.mem_inNeighborSet_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hadj _
    exact hloop y (Subsingleton.elim z y ▸ hadj)
  simp [hout, hin]

private lemma mul_closed_of_basis_mul_mem [Fintype X] {G : Digraph X}
    (hmul : ∀ i j : Fin (G.diam + 1),
      distMatrixFam G i * distMatrixFam G j ∈ distSpan G)
    {M N : Matrix X X ℂ} (hM : M ∈ distSpan G) (hN : N ∈ distSpan G) :
    M * N ∈ distSpan G := by
  obtain ⟨c, rfl⟩ := mem_distSpan_iff.mp hM
  obtain ⟨d, rfl⟩ := mem_distSpan_iff.mp hN
  rw [Finset.sum_mul]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.mul_smul]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hmul i j))

end Helpers

/-! ### Section 6: Characterizations C, C', and C'' -/

section SectionSix

variable {X : Type*}

/-- **Characterization C** (scalar recurrence form): a loopless strongly connected digraph `G` on a
nontrivial finite vertex set is distance-regular if and only if `(G.adjMatrix ℂ)ᵀ` is one of its
distance-$i$ matrices and each `distMatrixFam G i * G.adjMatrix ℂ` is a `ℂ`-linear combination of
`distMatrixFam G`. -/
theorem isDistanceRegularDigraph_iff_transpose_and_mul_adjMatrix
    [Fintype X] [Nontrivial X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected) :
    IsDistanceRegularDigraph G ↔
      (G.adjMatrix ℂ)ᵀ ∈ Set.range (distMatrixFam G) ∧
      ∃ p1 : Fin (G.diam + 1) → Fin (G.diam + 1) → ℂ,
        ∀ i : Fin (G.diam + 1),
          distMatrixFam G i * G.adjMatrix ℂ =
            ∑ h : Fin (G.diam + 1), p1 i h • distMatrixFam G h := by
  refine ⟨fun hdr ↦ ⟨adjMatrix_transpose_mem_range_of_isDistanceRegularDigraph hloop hconn hdr,
      exists_distMatrixFam_mul_adjMatrix_eq_sum hconn hdr⟩, ?_⟩
  rintro ⟨htr, p1, hp1⟩
  classical
  have hmul : ∀ i : Fin (G.diam + 1), distMatrixFam G i * G.adjMatrix ℂ ∈ distSpan G :=
    fun i ↦ mem_distSpan_iff.mpr ⟨p1 i, hp1 i⟩
  obtain ⟨pInt, hpInt, -, -⟩ := intersection_numbers_of_mul_adjMatrix_mem hloop hconn hmul
  have htr_all : ∀ i : Fin (G.diam + 1), ∃ i', (distMatrixFam G i)ᵀ = distMatrixFam G i' :=
    fun i ↦
      let ⟨i', hi'⟩ := transpose_distMatrixFam_mem_range_of_transpose_mem_and_mul
        hloop hconn htr hmul i
      ⟨i', hi'.symm⟩
  have hcomm : IsCommAssociationScheme 0 (distMatrixFam G) :=
    ⟨⟨fun i ↦ isZeroOneMatrix_distMatrix G i.1,
      distMatrixFam_ne_zero hconn,
      distMatrix_zero hconn,
      sum_distMatrixFam hconn,
      htr_all,
      fun i j ↦ ⟨pInt i j, hpInt i j⟩⟩,
      distMatrixFam_comm_of_mul_adjMatrix hloop hconn hp1⟩
  exact (isDistanceRegularDigraph_iff_isCommAssociationScheme hloop hconn).mpr hcomm

/-- **Characterization C** (invariant subspace form): a loopless strongly connected digraph `G` on a
nontrivial finite vertex set is distance-regular if and only if `(G.adjMatrix ℂ)ᵀ` is a
distance-$i$ matrix and `distSpan G` is invariant under right multiplication by `G.adjMatrix ℂ`. -/
theorem isDistanceRegularDigraph_iff_transpose_and_rightMul_mapsTo
    [Fintype X] [Nontrivial X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected) :
    IsDistanceRegularDigraph G ↔
      (G.adjMatrix ℂ)ᵀ ∈ Set.range (distMatrixFam G) ∧
      ∀ M ∈ distSpan G, M * G.adjMatrix ℂ ∈ distSpan G := by
  rw [isDistanceRegularDigraph_iff_transpose_and_mul_adjMatrix hloop hconn]
  refine and_congr_right fun _ ↦ ⟨fun ⟨p1, hp1⟩ M hM ↦ ?_, fun hmaps ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := mem_distSpan_iff.mp hM
    rw [Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [Matrix.smul_mul, hp1 i]
    exact Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun h _ ↦ Submodule.smul_mem _ _ (distMatrixFam_mem_distSpan G h))
  · choose p1 hp1 using fun i : Fin (G.diam + 1) ↦
      mem_distSpan_iff.mp (hmaps _ (distMatrixFam_mem_distSpan G i))
    exact ⟨p1, hp1⟩

/-- **Characterization C** (linear endomorphism form): a loopless strongly connected digraph `G` on
a nontrivial finite vertex set is distance-regular if and only if `(G.adjMatrix ℂ)ᵀ` is a
distance-$i$ matrix and right multiplication by `G.adjMatrix ℂ` defines a `ℂ`-linear endomorphism of
`distSpan G`. -/
theorem isDistanceRegularDigraph_iff_transpose_and_rightMul_endomorphism
    [Fintype X] [Nontrivial X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected) :
    IsDistanceRegularDigraph G ↔
      (G.adjMatrix ℂ)ᵀ ∈ Set.range (distMatrixFam G) ∧
      ∃ T : Module.End ℂ (distSpan G),
        ∀ M : distSpan G, (T M : Matrix X X ℂ) = (M : Matrix X X ℂ) * G.adjMatrix ℂ := by
  rw [isDistanceRegularDigraph_iff_transpose_and_rightMul_mapsTo hloop hconn]
  refine and_congr_right fun _ ↦ ⟨fun hmaps ↦ ?_, fun ⟨T, hT⟩ M hM ↦ ?_⟩
  · refine ⟨{
      toFun := fun M ↦ ⟨(M : Matrix X X ℂ) * G.adjMatrix ℂ, hmaps M.1 M.2⟩
      map_add' := fun M N ↦ Subtype.ext (Matrix.add_mul M.1 N.1 (G.adjMatrix ℂ))
      map_smul' := fun c M ↦ Subtype.ext (Matrix.smul_mul c M.1 (G.adjMatrix ℂ)) },
      fun _ ↦ rfl⟩
  · rw [← hT ⟨M, hM⟩]
    exact (T ⟨M, hM⟩).2

/-- **Characterization C'** (submodule equality form): a loopless strongly connected digraph `G` on
a nontrivial finite vertex set is distance-regular if and only if `(G.adjMatrix ℂ)ᵀ` is a
distance-$i$ matrix and `(adjAlgebra G).toSubmodule = distSpan G`. -/
theorem isDistanceRegularDigraph_iff_transpose_and_adjAlgebra_eq_distSpan
    [Fintype X] [DecidableEq X] [Nontrivial X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected) :
    IsDistanceRegularDigraph G ↔
      (G.adjMatrix ℂ)ᵀ ∈ Set.range (distMatrixFam G) ∧
      (adjAlgebra G).toSubmodule = distSpan G := by
  rw [isDistanceRegularDigraph_iff_transpose_and_rightMul_mapsTo hloop hconn]
  refine and_congr_right fun _ ↦ ⟨fun hmaps ↦ ?_, fun heq M hM ↦ ?_⟩
  · exact adjAlgebra_eq_distSpan_of_mul_adjMatrix_mem hloop hconn
      fun i ↦ hmaps _ (distMatrixFam_mem_distSpan G i)
  · rw [← heq] at hM ⊢
    exact (adjAlgebra G).mul_mem hM (adjMatrix_mem_adjAlgebra G)

/-- **Characterization C'** (basis form): a loopless strongly connected digraph `G` on a nontrivial
finite vertex set is distance-regular if and only if `(G.adjMatrix ℂ)ᵀ` is a distance-$i$ matrix and
`(distMatrixFam G)` forms a `ℂ`-basis of the adjacency algebra `adjAlgebra G`. -/
theorem isDistanceRegularDigraph_iff_transpose_and_basis_adjAlgebra
    [Fintype X] [DecidableEq X] [Nontrivial X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected) :
    IsDistanceRegularDigraph G ↔
      (G.adjMatrix ℂ)ᵀ ∈ Set.range (distMatrixFam G) ∧
      ∃ b : Module.Basis (Fin (G.diam + 1)) ℂ (adjAlgebra G),
        ∀ i : Fin (G.diam + 1), (b i : Matrix X X ℂ) = distMatrixFam G i := by
  rw [isDistanceRegularDigraph_iff_transpose_and_adjAlgebra_eq_distSpan hloop hconn]
  exact and_congr_right fun _ ↦ basisAdjAlgebraDistMatrixFam hconn

/-- **Characterization C''** (distance-matrix product form): a loopless strongly connected digraph
`G` on a nontrivial finite vertex set is distance-regular if and only if `(G.adjMatrix ℂ)ᵀ` is a
distance-$i$ matrix and every product `distMatrixFam G i * distMatrixFam G j` lies in the span of
`distMatrixFam G`. -/
theorem isDistanceRegularDigraph_iff_transpose_and_mul_distMatrixFam
    [Fintype X] [Nontrivial X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected) :
    IsDistanceRegularDigraph G ↔
      (G.adjMatrix ℂ)ᵀ ∈ Set.range (distMatrixFam G) ∧
      ∃ pInt : Fin (G.diam + 1) → Fin (G.diam + 1) → Fin (G.diam + 1) → ℂ,
        ∀ i j : Fin (G.diam + 1),
          distMatrixFam G i * distMatrixFam G j =
            ∑ h : Fin (G.diam + 1), pInt i j h • distMatrixFam G h := by
  rw [isDistanceRegularDigraph_iff_transpose_and_mul_adjMatrix hloop hconn]
  refine and_congr_right fun _ ↦ ⟨fun ⟨p1, hp1⟩ ↦ ?_, fun ⟨pInt, hpInt⟩ ↦ ?_⟩
  · obtain ⟨pInt, hpInt, -, -⟩ := intersection_numbers_of_mul_adjMatrix_mem hloop hconn
      fun i ↦ mem_distSpan_iff.mpr ⟨p1 i, hp1 i⟩
    exact ⟨pInt, hpInt⟩
  · let i₁ : Fin (G.diam + 1) := ⟨1, Nat.lt_succ_of_le (one_le_diam hconn)⟩
    refine ⟨fun i h ↦ pInt i i₁ h, fun i ↦ ?_⟩
    rw [← distMatrix_one hloop hconn]
    exact hpInt i i₁

/-- **Characterization C''** (full transpose-closure form): a loopless strongly connected digraph
`G` on a nonempty finite vertex set is distance-regular if and only if the transpose of every
distance-$i$ matrix belongs to `Set.range (distMatrixFam G)` and every product
`distMatrixFam G i * distMatrixFam G j` is a `ℂ`-linear combination of `distMatrixFam G`. -/
theorem isDistanceRegularDigraph_iff_all_transpose_and_mul_distMatrixFam
    [Fintype X] [Nonempty X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected) :
    IsDistanceRegularDigraph G ↔
      (∀ i : Fin (G.diam + 1), (distMatrixFam G i)ᵀ ∈ Set.range (distMatrixFam G)) ∧
      ∃ pInt : Fin (G.diam + 1) → Fin (G.diam + 1) → Fin (G.diam + 1) → ℂ,
        ∀ i j : Fin (G.diam + 1),
          distMatrixFam G i * distMatrixFam G j =
            ∑ h : Fin (G.diam + 1), pInt i j h • distMatrixFam G h := by
  refine ⟨fun hdr ↦ ⟨transpose_distMatrixFam_mem_range_of_isDistanceRegularDigraph hconn hdr, ?_⟩,
    fun ⟨htr_all, pInt, hpInt⟩ ↦ ?_⟩
  · classical
    have hB := isCommAssociationScheme_of_isDamerellDistanceRegular hconn
      hdr.isDamerellDistanceRegular
    exact ⟨fun i j h ↦ (AssociationScheme.intersectionNumber (distMatrixFam G) i j h : ℂ),
      hB.1.mul_eq_sum_intersectionNumber⟩
  · rcases subsingleton_or_nontrivial X with _ | _
    · exact isDistanceRegularDigraph_of_subsingleton hloop hconn
    · let i₁ : Fin (G.diam + 1) := ⟨1, Nat.lt_succ_of_le (one_le_diam hconn)⟩
      have htr : (G.adjMatrix ℂ)ᵀ ∈ Set.range (distMatrixFam G) := by
        rw [← distMatrix_one hloop hconn]
        exact htr_all i₁
      exact (isDistanceRegularDigraph_iff_transpose_and_mul_distMatrixFam hloop hconn).mpr
        ⟨htr, pInt, hpInt⟩

/-- **Characterization C''** (sphere-intersection cardinality form): a loopless strongly connected
digraph `G` on a nontrivial finite vertex set is distance-regular if and only if `(G.adjMatrix ℂ)ᵀ`
is a distance-$i$ matrix and $|\Gamma_i^{\rightarrow}(x) \cap \Gamma_j^{\leftarrow}(y)|$ depends
only on $i, j$ and $h = \partial(x, y)$. -/
theorem isDistanceRegularDigraph_iff_transpose_and_sphere_inter_card
    [Finite X] [Nontrivial X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected) :
    IsDistanceRegularDigraph G ↔
      (G.adjMatrix ℂ)ᵀ ∈ Set.range (distMatrixFam G) ∧
      ∃ pInt : Fin (G.diam + 1) → Fin (G.diam + 1) → Fin (G.diam + 1) → ℂ,
        ∀ (i j h : Fin (G.diam + 1)) (x y : X), y ∈ outSphere G h.1 x →
          (Nat.card ↥(outSphere G i.1 x ∩ inSphere G j.1 y) : ℂ) = pInt i j h := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  rw [isDistanceRegularDigraph_iff_transpose_and_mul_distMatrixFam hloop hconn]
  refine and_congr_right fun _ ↦ exists_congr fun pInt ↦ ⟨fun hpInt i j h x y hy ↦ ?_,
    fun hpInt i j ↦ Matrix.ext fun x y ↦ ?_⟩
  · have hmul := congr_fun (congr_fun (hpInt i j) x) y
    rw [distMatrixFam_apply, distMatrixFam_apply, mul_distMatrix_apply_eq_card,
      sum_smul_distMatrixFam_apply_char (pInt i j) h (mem_outSphere_iff.mp hy)] at hmul
    exact hmul
  · let h₀ : Fin (G.diam + 1) := ⟨G.dist x y, Nat.lt_succ_of_le (hconn.dist_le_diam x y)⟩
    rw [distMatrixFam_apply, distMatrixFam_apply, mul_distMatrix_apply_eq_card,
      hpInt i j h₀ x y (mem_outSphere_iff.mpr rfl),
      sum_smul_distMatrixFam_apply_char (pInt i j) h₀ rfl]

/-- Four-way equivalence (`List.TFAE`) for **Characterization C''** on a loopless strongly connected
digraph over a nontrivial finite vertex set. -/
theorem characterization_c_double_prime_tfae
    [Fintype X] [Nontrivial X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected) :
    [ IsDistanceRegularDigraph G,
      (G.adjMatrix ℂ)ᵀ ∈ Set.range (distMatrixFam G) ∧
        ∃ pInt : Fin (G.diam + 1) → Fin (G.diam + 1) → Fin (G.diam + 1) → ℂ,
          ∀ i j : Fin (G.diam + 1),
            distMatrixFam G i * distMatrixFam G j =
              ∑ h : Fin (G.diam + 1), pInt i j h • distMatrixFam G h,
      (∀ i : Fin (G.diam + 1), (distMatrixFam G i)ᵀ ∈ Set.range (distMatrixFam G)) ∧
        ∃ pInt : Fin (G.diam + 1) → Fin (G.diam + 1) → Fin (G.diam + 1) → ℂ,
          ∀ i j : Fin (G.diam + 1),
            distMatrixFam G i * distMatrixFam G j =
              ∑ h : Fin (G.diam + 1), pInt i j h • distMatrixFam G h,
      (G.adjMatrix ℂ)ᵀ ∈ Set.range (distMatrixFam G) ∧
        ∃ pInt : Fin (G.diam + 1) → Fin (G.diam + 1) → Fin (G.diam + 1) → ℂ,
          ∀ (i j h : Fin (G.diam + 1)) (x y : X), y ∈ outSphere G h.1 x →
            (Nat.card ↥(outSphere G i.1 x ∩ inSphere G j.1 y) : ℂ) = pInt i j h ].TFAE := by
  refine List.tfae_of_forall (b := IsDistanceRegularDigraph G) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro P (rfl | rfl | rfl | rfl)
  · exact Iff.rfl
  · exact (isDistanceRegularDigraph_iff_transpose_and_mul_distMatrixFam hloop hconn).symm
  · exact (isDistanceRegularDigraph_iff_all_transpose_and_mul_distMatrixFam hloop hconn).symm
  · exact (isDistanceRegularDigraph_iff_transpose_and_sphere_inter_card hloop hconn).symm

end SectionSix

/-! ### Section 7: Characterization D (Distance-$i$ Polynomials) -/

section SectionSeven

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Characterization D** (complex distance-$i$ polynomials): a loopless strongly connected digraph
`G` on a nontrivial finite vertex set is distance-regular if and only if `(G.adjMatrix ℂ)ᵀ` is a
distance-$i$ matrix and there exist polynomials `p i ∈ ℂ[X]` of degree at most `i` satisfying
`distMatrixFam G i = Polynomial.aeval (G.adjMatrix ℂ) (p i)` for all `0 ≤ i ≤ D`. -/
theorem isDistanceRegularDigraph_iff_transpose_and_distPoly
    [Nontrivial X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected) :
    IsDistanceRegularDigraph G ↔
      (G.adjMatrix ℂ)ᵀ ∈ Set.range (distMatrixFam G) ∧
      ∃ p : Fin (G.diam + 1) → ℂ[X],
        ∀ i : Fin (G.diam + 1),
          (p i).degree ≤ (i.1 : WithBot ℕ) ∧
          distMatrixFam G i = Polynomial.aeval (G.adjMatrix ℂ) (p i) := by
  refine ⟨fun hdr ↦ ⟨adjMatrix_transpose_mem_range_of_isDistanceRegularDigraph hloop hconn hdr, ?_⟩,
    fun ⟨htr, p, hp⟩ ↦ ?_⟩
  · choose p hp using (isDistanceRegularDigraph_polynomial_and_comm hconn hdr).1
    exact ⟨p, hp⟩
  · have hdeg_eq : ∀ i : Fin (G.diam + 1), (p i).degree = (i.1 : WithBot ℕ) := fun i ↦ by
      refine le_antisymm (hp i).1 ?_
      by_contra hnot
      have hlt : (p i).degree < (i.1 : WithBot ℕ) := lt_of_not_ge hnot
      obtain ⟨x, y, hxy⟩ := exists_dist_eq_of_le_diam hconn (Nat.le_of_lt_succ i.2)
      have h0 : Polynomial.aeval (G.adjMatrix ℂ) (p i) x y = 0 :=
        aeval_adjMatrix_apply_eq_zero_of_degree_lt_dist hconn (hxy.symm ▸ hlt)
      have h1 : Polynomial.aeval (G.adjMatrix ℂ) (p i) x y = 1 := by
        rw [← (hp i).2, distMatrixFam_apply, distMatrix_apply_of_dist_eq hxy]
      exact one_ne_zero (h1.symm.trans h0)
    have h23 :
        (∃ q : Fin (G.diam + 1) → ℂ[X], ∀ i : Fin (G.diam + 1),
          (q i).degree = (i.1 : WithBot ℕ) ∧
          distMatrixFam G i = Polynomial.aeval (G.adjMatrix ℂ) (q i)) ↔
        (adjAlgebra G).toSubmodule = distSpan G :=
      (weaklyDistanceRegularCFG_tfae hloop hconn).out 2 3
    have heq : (adjAlgebra G).toSubmodule = distSpan G :=
      h23.mp ⟨p, fun i ↦ ⟨hdeg_eq i, (hp i).2⟩⟩
    exact (isDistanceRegularDigraph_iff_transpose_and_adjAlgebra_eq_distSpan hloop hconn).mpr
      ⟨htr, heq⟩

/-- **Characterization D** (real distance-$i$ polynomials): real-coefficient variant of
`isDistanceRegularDigraph_iff_transpose_and_distPoly`. -/
theorem isDistanceRegularDigraph_iff_transpose_and_real_distPoly
    [Nontrivial X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected) :
    IsDistanceRegularDigraph G ↔
      (G.adjMatrix ℂ)ᵀ ∈ Set.range (distMatrixFam G) ∧
      ∃ p : Fin (G.diam + 1) → ℝ[X],
        ∀ i : Fin (G.diam + 1),
          (p i).degree ≤ (i.1 : WithBot ℕ) ∧
          distMatrixFam G i =
            Polynomial.aeval (G.adjMatrix ℂ) ((p i).map (algebraMap ℝ ℂ)) := by
  refine ⟨fun hdr ↦ ?_, fun ⟨htr, p, hp⟩ ↦ ?_⟩
  · obtain ⟨htr, heq⟩ :=
      (isDistanceRegularDigraph_iff_transpose_and_adjAlgebra_eq_distSpan hloop hconn).mp hdr
    have hw : IsWeaklyDistanceRegularCFG G :=
      (isWeaklyDistanceRegularCFG_iff_adjAlgebra_eq_distSpan hloop hconn).mpr heq
    obtain ⟨p, hp⟩ := (isWeaklyDistanceRegularCFG_iff_exists_real_poly hloop hconn).mp hw
    exact ⟨htr, p, fun i ↦ ⟨(hp i).1.le, (hp i).2⟩⟩
  · refine (isDistanceRegularDigraph_iff_transpose_and_distPoly hloop hconn).mpr
      ⟨htr, fun i ↦ (p i).map (algebraMap ℝ ℂ), fun i ↦ ⟨?_, (hp i).2⟩⟩
    rw [Polynomial.degree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
    exact (hp i).1

end SectionSeven

/-! ### Section 8: Characterization E (Walk Counts) -/

section SectionEight

variable {X : Type*} [Fintype X]

/-- **Characterization E** (bounded walk-length form): a loopless strongly connected digraph `G` on
a nontrivial finite vertex set is distance-regular if and only if `(G.adjMatrix ℂ)ᵀ` is a
distance-$i$ matrix and `G` is weakly distance-regular in the sense of Comellas, Fiol, Gimbert, and
Mitjana (`IsWeaklyDistanceRegularCFG G`). -/
theorem isDistanceRegularDigraph_iff_transpose_and_weaklyDistanceRegularCFG
    [Nontrivial X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected) :
    IsDistanceRegularDigraph G ↔
      (G.adjMatrix ℂ)ᵀ ∈ Set.range (distMatrixFam G) ∧ IsWeaklyDistanceRegularCFG G := by
  classical
  rw [isDistanceRegularDigraph_iff_transpose_and_adjAlgebra_eq_distSpan hloop hconn]
  exact and_congr_right fun _ ↦
    (isWeaklyDistanceRegularCFG_iff_adjAlgebra_eq_distSpan hloop hconn).symm

/-- **Characterization E** (unbounded walk-length form): a loopless strongly connected digraph `G`
on a nontrivial finite vertex set is distance-regular if and only if `(G.adjMatrix ℂ)ᵀ` is a
distance-$i$ matrix and for every walk length `ℓ : ℕ`, the number of directed walks of length `ℓ`
from `x` to `y` depends only on `ℓ` and `G.dist x y`. -/
theorem isDistanceRegularDigraph_iff_transpose_and_walk_count_all_lengths
    [Nontrivial X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected) :
    IsDistanceRegularDigraph G ↔
      (G.adjMatrix ℂ)ᵀ ∈ Set.range (distMatrixFam G) ∧
      ∃ w : ℕ → Fin (G.diam + 1) → ℕ,
        ∀ (ℓ : ℕ) (h : Fin (G.diam + 1)) (x y : X),
          G.dist x y = h.1 → #(G.finsetWalkLength ℓ x y) = w ℓ h := by
  classical
  refine ⟨fun hdr ↦ ?_, fun ⟨htr, w, hw⟩ ↦ ?_⟩
  · obtain ⟨htr, heq⟩ :=
      (isDistanceRegularDigraph_iff_transpose_and_adjAlgebra_eq_distSpan hloop hconn).mp hdr
    have hpow_mem : ∀ ℓ : ℕ, (G.adjMatrix ℂ) ^ ℓ ∈ distSpan G := fun ℓ ↦ by
      rw [← heq]
      exact Subalgebra.pow_mem _ (adjMatrix_mem_adjAlgebra G) ℓ
    choose c hc using fun ℓ : ℕ ↦ mem_distSpan_iff.mp (hpow_mem ℓ)
    choose x₀ y₀ hxy₀ using fun h : Fin (G.diam + 1) ↦
      exists_dist_eq_of_le_diam hconn (Nat.le_of_lt_succ h.2)
    refine ⟨htr, fun ℓ h ↦ #(G.finsetWalkLength ℓ (x₀ h) (y₀ h)),
      fun ℓ h x y hxy ↦ Nat.cast_injective (R := ℂ) ?_⟩
    rw [← adjMatrix_pow_apply_eq_walk_card, ← adjMatrix_pow_apply_eq_walk_card, hc ℓ,
      sum_smul_distMatrixFam_apply_char (c ℓ) h hxy,
      sum_smul_distMatrixFam_apply_char (c ℓ) h (hxy₀ h)]
  · exact (isDistanceRegularDigraph_iff_transpose_and_weaklyDistanceRegularCFG hloop hconn).mpr
      ⟨htr, isWeaklyDistanceRegularCFG_iff.mpr ⟨fun ℓ h ↦ w ℓ.1 h, fun ℓ ↦ hw ℓ.1⟩⟩

end SectionEight

/-! ### Section 9 & Left-Multiplication Remark: In-Sphere Partitions and Characterizations F, F' -/

section SectionNine

variable {X : Type*}

/-- When `G.adjMatrix ℂ * distMatrixFam G i = ∑ h, r1 i h • distMatrixFam G h`, each coefficient
`r1 i j` equals the cardinality of `inSphere G i.1 x ∩ outSphere G 1 y` whenever
`y ∈ inSphere G j.1 x`. -/
theorem adjMatrix_mul_coeff_eq_card [Fintype X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    {r1 : Fin (G.diam + 1) → Fin (G.diam + 1) → ℂ}
    (hr1 : ∀ i : Fin (G.diam + 1),
      G.adjMatrix ℂ * distMatrixFam G i = ∑ h : Fin (G.diam + 1), r1 i h • distMatrixFam G h)
    {i j : Fin (G.diam + 1)} {x y : X} (hy : y ∈ inSphere G j.1 x) :
    r1 i j = (Nat.card ↥(inSphere G i.1 x ∩ outSphere G 1 y) : ℂ) := by
  have hmul := congr_fun (congr_fun (hr1 i) y) x
  rw [sum_smul_distMatrixFam_apply_char (r1 i) j (mem_inSphere_iff.mp hy)] at hmul
  rw [← hmul, distMatrixFam_apply, ← distMatrix_one hloop hconn, mul_distMatrix_apply_eq_card,
    Set.inter_comm]

/-- When `G.adjMatrix ℂ * distMatrixFam G i = ∑ h, r1 i h • distMatrixFam G h` on a nonempty finite
loopless strongly connected digraph, `r1 i j = 0` whenever `i.1 + 1 < j.1`. -/
theorem adjMatrix_mul_coeff_eq_zero_of_gt [Fintype X] [Nonempty X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    {r1 : Fin (G.diam + 1) → Fin (G.diam + 1) → ℂ}
    (hr1 : ∀ i : Fin (G.diam + 1),
      G.adjMatrix ℂ * distMatrixFam G i = ∑ h : Fin (G.diam + 1), r1 i h • distMatrixFam G h)
    {i j : Fin (G.diam + 1)} (hij : i.1 + 1 < j.1) :
    r1 i j = 0 := by
  obtain ⟨y, x, hyx⟩ := exists_dist_eq_of_le_diam hconn (Nat.le_of_lt_succ j.2)
  rw [adjMatrix_mul_coeff_eq_card hloop hconn hr1 (mem_inSphere_iff.mpr hyx)]
  have hempty : inSphere G i.1 x ∩ outSphere G 1 y = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, mem_inSphere_iff, mem_outSphere_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hzx hyz
    have htri := hconn.dist_triangle y z x
    omega
  simp [hempty]

/-- When `G.adjMatrix ℂ * distMatrixFam G i = ∑ h, r1 i h • distMatrixFam G h` on a nonempty finite
loopless strongly connected digraph, `r1 i j ≠ 0` whenever `j.1 = i.1 + 1`. -/
theorem adjMatrix_mul_coeff_ne_zero_of_eq_succ [Fintype X] [Nonempty X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    {r1 : Fin (G.diam + 1) → Fin (G.diam + 1) → ℂ}
    (hr1 : ∀ i : Fin (G.diam + 1),
      G.adjMatrix ℂ * distMatrixFam G i = ∑ h : Fin (G.diam + 1), r1 i h • distMatrixFam G h)
    {i j : Fin (G.diam + 1)} (hij : j.1 = i.1 + 1) :
    r1 i j ≠ 0 := by
  obtain ⟨y, x, hyx⟩ := exists_dist_eq_of_le_diam hconn (Nat.le_of_lt_succ j.2)
  rw [adjMatrix_mul_coeff_eq_card hloop hconn hr1 (mem_inSphere_iff.mpr hyx)]
  obtain ⟨z, hyz, hzx⟩ :=
    exists_mid_of_dist_eq_one_add hconn (by omega : G.dist y x = 1 + i.1)
  have hpos : 0 < Nat.card ↥(inSphere G i.1 x ∩ outSphere G 1 y) :=
    @Nat.card_pos _ ⟨⟨z, mem_inSphere_iff.mpr hzx, mem_outSphere_iff.mpr hyz⟩⟩ _
  exact Nat.cast_ne_zero.mpr hpos.ne'

/-- If every left product `G.adjMatrix ℂ * distMatrixFam G i` is a `ℂ`-linear combination of
`distMatrixFam G`, then each `distMatrixFam G i` equals `p(G.adjMatrix ℂ)` for a real polynomial
`p ∈ ℝ[X]` of exact degree `i`. -/
theorem exists_real_poly_distMatrixFam_of_adjMatrix_mul
    [Fintype X] [DecidableEq X] [Nonempty X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    {r1 : Fin (G.diam + 1) → Fin (G.diam + 1) → ℂ}
    (hr1 : ∀ i : Fin (G.diam + 1),
      G.adjMatrix ℂ * distMatrixFam G i = ∑ h : Fin (G.diam + 1), r1 i h • distMatrixFam G h) :
    ∀ i : Fin (G.diam + 1), ∃ p : ℝ[X],
      p.degree ≤ (i.1 : WithBot ℕ) ∧ p.degree = (i.1 : WithBot ℕ) ∧
      distMatrixFam G i = Polynomial.aeval (G.adjMatrix ℂ) (p.map (algebraMap ℝ ℂ)) := by
  let e : Fin (G.reverse.diam + 1) ≃ Fin (G.diam + 1) :=
    finCongr (congrArg (· + 1) (diam_reverse_eq G))
  have hp1_rev : ∀ i : Fin (G.reverse.diam + 1),
      distMatrixFam G.reverse i * G.reverse.adjMatrix ℂ =
        ∑ h : Fin (G.reverse.diam + 1), r1 (e i) (e h) • distMatrixFam G.reverse h := fun i ↦ by
    have htr := congrArg Matrix.transpose (hr1 (e i))
    rw [Matrix.transpose_mul, G.adjMatrix_transpose ℂ, distMatrixFam_apply, transpose_distMatrix,
      Matrix.transpose_sum] at htr
    have hval : (e i).1 = i.1 := rfl
    rw [hval, ← distMatrixFam_apply] at htr
    refine htr.trans ?_
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Matrix.transpose_smul, distMatrixFam_apply, transpose_distMatrix]
    rfl
  intro i
  obtain ⟨p, -, hdeg, hae⟩ := exists_real_poly_distMatrixFam_of_mul_adjMatrix
    (isLoopless_reverse hloop) hconn.reverse hp1_rev (e.symm i)
  have hsymm_val : (e.symm i).1 = i.1 := rfl
  rw [hsymm_val] at hdeg
  refine ⟨p, hdeg.le, hdeg, ?_⟩
  have htr_ae := congrArg Matrix.transpose hae
  rw [distMatrixFam_apply, hsymm_val, ← transpose_distMatrix, Matrix.transpose_transpose,
    ← G.adjMatrix_transpose ℂ, transpose_aeval_transpose] at htr_ae
  exact htr_ae

/-- Complex-polynomial variant of `exists_real_poly_distMatrixFam_of_adjMatrix_mul`: under
`G.adjMatrix ℂ * distMatrixFam G i = ∑ h, r1 i h • distMatrixFam G h`, each `distMatrixFam G i`
equals `Polynomial.aeval (G.adjMatrix ℂ) p` for a polynomial `p ∈ ℂ[X]` of exact degree `i`. -/
theorem exists_poly_distMatrixFam_of_adjMatrix_mul
    [Fintype X] [DecidableEq X] [Nonempty X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    {r1 : Fin (G.diam + 1) → Fin (G.diam + 1) → ℂ}
    (hr1 : ∀ i : Fin (G.diam + 1),
      G.adjMatrix ℂ * distMatrixFam G i = ∑ h : Fin (G.diam + 1), r1 i h • distMatrixFam G h) :
    ∀ i : Fin (G.diam + 1), ∃ p : ℂ[X],
      p.degree ≤ (i.1 : WithBot ℕ) ∧ p.degree = (i.1 : WithBot ℕ) ∧
      distMatrixFam G i = Polynomial.aeval (G.adjMatrix ℂ) p := fun i ↦ by
  obtain ⟨p, hle, heq, hae⟩ := exists_real_poly_distMatrixFam_of_adjMatrix_mul hloop hconn hr1 i
  refine ⟨p.map (algebraMap ℝ ℂ), ?_, ?_, hae⟩
  · rwa [Polynomial.degree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
  · rwa [Polynomial.degree_map_eq_of_injective (algebraMap ℝ ℂ).injective]

private lemma mul_adjMatrix_mem_of_adjMatrix_mul_mem [Fintype X] [Nonempty X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    (hmul : ∀ i : Fin (G.diam + 1), G.adjMatrix ℂ * distMatrixFam G i ∈ distSpan G)
    (i : Fin (G.diam + 1)) :
    distMatrixFam G i * G.adjMatrix ℂ ∈ distSpan G := by
  classical
  choose r1 hr1 using fun j ↦ mem_distSpan_iff.mp (hmul j)
  obtain ⟨p, -, -, hp⟩ := exists_poly_distMatrixFam_of_adjMatrix_mul hloop hconn hr1 i
  have hcomm : distMatrixFam G i * G.adjMatrix ℂ = G.adjMatrix ℂ * distMatrixFam G i :=
    adjAlgebra_comm G (mem_adjAlgebra_iff.mpr ⟨p, hp.symm⟩) (adjMatrix_mem_adjAlgebra G)
  rw [hcomm]
  exact hmul i

/-- If every left product `G.adjMatrix ℂ * distMatrixFam G i` is a `ℂ`-linear combination of
`distMatrixFam G`, then the distance-$i$ matrices pairwise commute. -/
theorem distMatrixFam_comm_of_adjMatrix_mul
    [Fintype X] [Nonempty X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    {r1 : Fin (G.diam + 1) → Fin (G.diam + 1) → ℂ}
    (hr1 : ∀ i : Fin (G.diam + 1),
      G.adjMatrix ℂ * distMatrixFam G i = ∑ h : Fin (G.diam + 1), r1 i h • distMatrixFam G h)
    (i j : Fin (G.diam + 1)) :
    distMatrixFam G i * distMatrixFam G j = distMatrixFam G j * distMatrixFam G i := by
  classical
  obtain ⟨pi, -, -, hpi⟩ := exists_poly_distMatrixFam_of_adjMatrix_mul hloop hconn hr1 i
  obtain ⟨pj, -, -, hpj⟩ := exists_poly_distMatrixFam_of_adjMatrix_mul hloop hconn hr1 j
  exact adjAlgebra_comm G (mem_adjAlgebra_iff.mpr ⟨pi, hpi.symm⟩)
    (mem_adjAlgebra_iff.mpr ⟨pj, hpj.symm⟩)

/-- If `(G.adjMatrix ℂ)ᵀ ∈ Set.range (distMatrixFam G)` and `G.adjMatrix ℂ * distMatrixFam G i ∈
distSpan G` for every `0 ≤ i ≤ D`, then `distSpan G` is closed under matrix multiplication,
`G.adjMatrix ℂ` has `D + 1` distinct eigenvalues, and `{A_0, …, A_D}` is closed under transpose. -/
theorem distSpan_mul_mem_and_numDistinctEigenvalues_and_transpose_of_adjMatrix_mul
    [Fintype X] [DecidableEq X] [Nonempty X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    (htr : (G.adjMatrix ℂ)ᵀ ∈ Set.range (distMatrixFam G))
    (hmul : ∀ i : Fin (G.diam + 1), G.adjMatrix ℂ * distMatrixFam G i ∈ distSpan G) :
    (∀ M ∈ distSpan G, ∀ N ∈ distSpan G, M * N ∈ distSpan G) ∧
      numDistinctEigenvalues (G.adjMatrix ℂ) = G.diam + 1 ∧
      ∀ i : Fin (G.diam + 1), (distMatrixFam G i)ᵀ ∈ Set.range (distMatrixFam G) := by
  have hmul_right : ∀ i : Fin (G.diam + 1), distMatrixFam G i * G.adjMatrix ℂ ∈ distSpan G :=
    mul_adjMatrix_mem_of_adjMatrix_mul_mem hloop hconn hmul
  obtain ⟨pInt, hpInt, -, -⟩ := intersection_numbers_of_mul_adjMatrix_mem hloop hconn hmul_right
  have hbasis_mul : ∀ i j : Fin (G.diam + 1),
      distMatrixFam G i * distMatrixFam G j ∈ distSpan G :=
    fun i j ↦ mem_distSpan_iff.mpr ⟨pInt i j, hpInt i j⟩
  exact ⟨fun M hM N hN ↦ mul_closed_of_basis_mul_mem hbasis_mul hM hN,
    numDistinctEigenvalues_eq_diam_add_one_and_transpose_mem hloop hconn htr hmul_right⟩

/-- Explicit scalar-sum wrapper for
`distSpan_mul_mem_and_numDistinctEigenvalues_and_transpose_of_adjMatrix_mul`. -/
theorem distSpan_mul_mem_and_numDistinctEigenvalues_and_transpose_of_adjMatrix_mul_eq_sum
    [Fintype X] [DecidableEq X] [Nonempty X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    (htr : (G.adjMatrix ℂ)ᵀ ∈ Set.range (distMatrixFam G))
    {r1 : Fin (G.diam + 1) → Fin (G.diam + 1) → ℂ}
    (hr1 : ∀ i : Fin (G.diam + 1),
      G.adjMatrix ℂ * distMatrixFam G i = ∑ h : Fin (G.diam + 1), r1 i h • distMatrixFam G h) :
    (∀ M ∈ distSpan G, ∀ N ∈ distSpan G, M * N ∈ distSpan G) ∧
      numDistinctEigenvalues (G.adjMatrix ℂ) = G.diam + 1 ∧
      ∀ i : Fin (G.diam + 1), (distMatrixFam G i)ᵀ ∈ Set.range (distMatrixFam G) :=
  distSpan_mul_mem_and_numDistinctEigenvalues_and_transpose_of_adjMatrix_mul hloop hconn htr
    fun i ↦ mem_distSpan_iff.mpr ⟨r1 i, hr1 i⟩

private lemma isDigraphEquitablePartition_reindex {G : Digraph X} {s t : ℕ}
    {P : Fin (s + 1) → Set X} {dOut dIn : Fin (s + 1) → Fin (s + 1) → ℕ}
    (e : Fin (t + 1) ≃ Fin (s + 1))
    (hP : IsDigraphEquitablePartition G P dOut dIn) :
    IsDigraphEquitablePartition G (fun i ↦ P (e i))
      (fun i j ↦ dOut (e i) (e j)) (fun i j ↦ dIn (e i) (e j)) := by
  rw [isDigraphEquitablePartition_iff] at hP ⊢
  obtain ⟨hne, hcov, hdisj, hpar⟩ := hP
  refine ⟨fun i ↦ hne (e i), ?_, fun i j hij ↦ hdisj (e.injective.ne hij),
    fun i j y hy ↦ hpar (e i) (e j) y hy⟩
  rw [← hcov]
  ext z
  simp only [Set.mem_iUnion]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨e.symm j, by simpa using hj⟩⟩

/-- **Characterization F**: a finite strongly connected digraph `G` is distance-regular if and only
if there exist uniform parameters `dOut` and `dIn` independent of `x` such that for every vertex
`x ∈ X`, the in-sphere partition `(inSphere G 0 x, …, inSphere G D x)` is equitable. -/
theorem isDistanceRegularDigraph_iff_inSphere_equitable
    [Finite X] {G : Digraph X} (hconn : G.IsStronglyConnected) :
    IsDistanceRegularDigraph G ↔
      ∃ dOut dIn : Fin (G.diam + 1) → Fin (G.diam + 1) → ℕ,
        ∀ x : X, IsDigraphEquitablePartition G
          (fun i : Fin (G.diam + 1) ↦ inSphere G i.1 x) dOut dIn := by
  refine ⟨fun hdr ↦ (inSphere_equitable_and_set_eq_of_isDistanceRegularDigraph hconn hdr).2,
    fun ⟨dOut, dIn, hIn⟩ ↦ ?_⟩
  let e : Fin (G.reverse.diam + 1) ≃ Fin (G.diam + 1) :=
    finCongr (congrArg (· + 1) (diam_reverse_eq G))
  have hdr_rev : IsDistanceRegularDigraph G.reverse := by
    rw [isDistanceRegularDigraph_iff]
    refine ⟨fun i j ↦ dIn (e i) (e j), fun i j ↦ dOut (e i) (e j), fun x ↦ ?_⟩
    have h1 := isDigraphEquitablePartition_reindex e (hIn x).reverse
    have hfun : (fun i : Fin (G.reverse.diam + 1) ↦ inSphere G (e i).1 x) =
        fun i : Fin (G.reverse.diam + 1) ↦ outSphere G.reverse i.1 x :=
      funext fun i ↦ inSphere_eq_outSphere_reverse G i.1 x
    rwa [hfun] at h1
  obtain ⟨dOut', dIn', hIn_rev⟩ :=
    (inSphere_equitable_and_set_eq_of_isDistanceRegularDigraph hconn.reverse hdr_rev).2
  rw [isDistanceRegularDigraph_iff]
  refine ⟨fun i j ↦ dIn' (e.symm i) (e.symm j), fun i j ↦ dOut' (e.symm i) (e.symm j), fun x ↦ ?_⟩
  have h2 := isDigraphEquitablePartition_reindex e.symm (hIn_rev x).reverse
  have hfun2 : (fun i : Fin (G.diam + 1) ↦ inSphere G.reverse (e.symm i).1 x) =
      fun i : Fin (G.diam + 1) ↦ outSphere G i.1 x :=
    funext fun i ↦ inSphere_reverse G i.1 x
  rw [Digraph.reverse_reverse, hfun2] at h2
  exact h2

/-- **Characterization F'**: a loopless strongly connected digraph `G` on a nontrivial finite vertex
set is distance-regular if and only if `(G.adjMatrix ℂ)ᵀ` is a distance-$i$ matrix and every left
product `G.adjMatrix ℂ * distMatrixFam G i` is a `ℂ`-linear combination of `distMatrixFam G`. -/
theorem isDistanceRegularDigraph_iff_transpose_and_adjMatrix_mul
    [Fintype X] [Nontrivial X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected) :
    IsDistanceRegularDigraph G ↔
      (G.adjMatrix ℂ)ᵀ ∈ Set.range (distMatrixFam G) ∧
      ∃ r1 : Fin (G.diam + 1) → Fin (G.diam + 1) → ℂ,
        ∀ i : Fin (G.diam + 1),
          G.adjMatrix ℂ * distMatrixFam G i =
            ∑ h : Fin (G.diam + 1), r1 i h • distMatrixFam G h := by
  rw [isDistanceRegularDigraph_iff_transpose_and_rightMul_mapsTo hloop hconn]
  refine and_congr_right fun _ ↦ ⟨fun hmaps ↦ ?_, fun ⟨r1, hr1⟩ M hM ↦ ?_⟩
  · classical
    have heq := adjAlgebra_eq_distSpan_of_mul_adjMatrix_mem hloop hconn
      fun i ↦ hmaps _ (distMatrixFam_mem_distSpan G i)
    have hmul_left : ∀ i : Fin (G.diam + 1), G.adjMatrix ℂ * distMatrixFam G i ∈ distSpan G :=
      fun i ↦ by
        rw [← heq]
        exact (adjAlgebra G).mul_mem (adjMatrix_mem_adjAlgebra G)
          (by rw [← Subalgebra.mem_toSubmodule, heq]; exact distMatrixFam_mem_distSpan G i)
    choose r1 hr1 using fun i ↦ mem_distSpan_iff.mp (hmul_left i)
    exact ⟨r1, hr1⟩
  · obtain ⟨c, rfl⟩ := mem_distSpan_iff.mp hM
    rw [Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [Matrix.smul_mul]
    exact Submodule.smul_mem _ _
      (mul_adjMatrix_mem_of_adjMatrix_mul_mem hloop hconn
        (fun j ↦ mem_distSpan_iff.mpr ⟨r1 j, hr1 j⟩) i)

/-- Left-multiplication subspace counterpart of **Characterization C**: a loopless strongly
connected digraph `G` on a nontrivial finite vertex set is distance-regular if and only if
`(G.adjMatrix ℂ)ᵀ` is a distance-$i$ matrix and `distSpan G` is invariant under left multiplication
by `G.adjMatrix ℂ`. -/
theorem isDistanceRegularDigraph_iff_transpose_and_leftMul_mapsTo
    [Fintype X] [Nontrivial X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected) :
    IsDistanceRegularDigraph G ↔
      (G.adjMatrix ℂ)ᵀ ∈ Set.range (distMatrixFam G) ∧
      ∀ M ∈ distSpan G, G.adjMatrix ℂ * M ∈ distSpan G := by
  rw [isDistanceRegularDigraph_iff_transpose_and_adjMatrix_mul hloop hconn]
  refine and_congr_right fun _ ↦ ⟨fun ⟨r1, hr1⟩ M hM ↦ ?_, fun hmaps ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := mem_distSpan_iff.mp hM
    rw [Matrix.mul_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [Matrix.mul_smul, hr1 i]
    exact Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun h _ ↦ Submodule.smul_mem _ _ (distMatrixFam_mem_distSpan G h))
  · choose r1 hr1 using fun i : Fin (G.diam + 1) ↦
      mem_distSpan_iff.mp (hmaps _ (distMatrixFam_mem_distSpan G i))
    exact ⟨r1, hr1⟩

/-- Left-multiplication endomorphism counterpart of **Characterization C**: a loopless strongly
connected digraph `G` on a nontrivial finite vertex set is distance-regular if and only if
`(G.adjMatrix ℂ)ᵀ` is a distance-$i$ matrix and left multiplication by `G.adjMatrix ℂ` defines a
`ℂ`-linear endomorphism of `distSpan G`. -/
theorem isDistanceRegularDigraph_iff_transpose_and_leftMul_endomorphism
    [Fintype X] [Nontrivial X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected) :
    IsDistanceRegularDigraph G ↔
      (G.adjMatrix ℂ)ᵀ ∈ Set.range (distMatrixFam G) ∧
      ∃ T : Module.End ℂ (distSpan G),
        ∀ M : distSpan G, (T M : Matrix X X ℂ) = G.adjMatrix ℂ * (M : Matrix X X ℂ) := by
  rw [isDistanceRegularDigraph_iff_transpose_and_leftMul_mapsTo hloop hconn]
  refine and_congr_right fun _ ↦ ⟨fun hmaps ↦ ?_, fun ⟨T, hT⟩ M hM ↦ ?_⟩
  · refine ⟨{
      toFun := fun M ↦ ⟨G.adjMatrix ℂ * (M : Matrix X X ℂ), hmaps M.1 M.2⟩
      map_add' := fun M N ↦ Subtype.ext (Matrix.mul_add (G.adjMatrix ℂ) M.1 N.1)
      map_smul' := fun c M ↦ Subtype.ext (Matrix.mul_smul (G.adjMatrix ℂ) c M.1) },
      fun _ ↦ rfl⟩
  · rw [← hT ⟨M, hM⟩]
    exact (T ⟨M, hM⟩).2

end SectionNine

/-! ### Section 10: Characterizations G and G' (Damerell Distance-Regularity) -/

section SectionTen

variable {X : Type*} [Finite X] [Nonempty X]

/-- **Characterization G'**: a loopless strongly connected digraph `G` on a nonempty finite vertex
set is distance-regular if and only if it is distance-regular in the sense of Damerell
(`IsDamerellDistanceRegular G`). -/
theorem isDistanceRegularDigraph_iff_isDamerellDistanceRegular
    {G : Digraph X} (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected) :
    IsDistanceRegularDigraph G ↔ IsDamerellDistanceRegular G :=
  ⟨IsDistanceRegularDigraph.isDamerellDistanceRegular, fun hdam ↦
    (isDistanceRegularDigraph_iff_isCommRelAssociationScheme hloop hconn).mpr
      (isCommRelAssociationScheme_of_isDamerellDistanceRegular hconn hdam)⟩

/-- **Characterization G**: a loopless strongly connected digraph `G` on a nonempty finite vertex
set is distance-regular if and only if $|\Gamma_i^{\rightarrow}(x) \cap \Gamma_1^{\rightarrow}(y)|$
depends only on $i$ and $h = \partial(x, y)$ for all $x \in X$ and
$y \in \Gamma_h^{\rightarrow}(x)$. -/
theorem isDistanceRegularDigraph_iff_outSphere_inter_outSphere_one
    {G : Digraph X} (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected) :
    IsDistanceRegularDigraph G ↔
      ∃ s : Fin (G.diam + 1) → Fin (G.diam + 1) → ℕ,
        ∀ (i h : Fin (G.diam + 1)) (x y : X), y ∈ outSphere G h.1 x →
          Nat.card ↥(outSphere G i.1 x ∩ outSphere G 1 y) = s i h := by
  rw [isDistanceRegularDigraph_iff_isDamerellDistanceRegular hloop hconn,
    isDamerellDistanceRegular_iff]
  refine ⟨fun ⟨b, hb⟩ ↦ ⟨fun i h ↦ b h i, fun i h x y hy ↦ ?_⟩,
    fun ⟨s, hs⟩ ↦ ⟨fun h i ↦ s i h, fun h i x y hy ↦ ?_⟩⟩
  · rw [outSphere_one hloop hconn y, Set.inter_comm]
    exact hb h i x y hy
  · rw [← outSphere_one hloop hconn y, Set.inter_comm]
    exact hs i h x y hy

end SectionTen

/-! ### Section 11: Characterization H (Wang–Suzuki Two-Way Distance Schemes) -/

section SectionEleven

variable {X : Type*} [Finite X] [Nonempty X]

private lemma twoWay_commRelAssociationScheme_and_card_of_isDistanceRegularDigraph
    {G : Digraph X} (hconn : G.IsStronglyConnected) (hdr : IsDistanceRegularDigraph G) :
    IsCommRelAssociationScheme (twoWayDistZero G) (twoWayRel G) ∧
      Nat.card (twoWayDistSet G) = G.diam + 1 := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  have hB := isCommAssociationScheme_of_isDamerellDistanceRegular hconn
    hdr.isDamerellDistanceRegular
  let hA := hB.isAssociationScheme
  let σ : Fin (G.diam + 1) → Fin (G.diam + 1) := hA.transposeIndex
  have hrev_dist : ∀ (i : Fin (G.diam + 1)) (x y : X),
      G.dist x y = i.1 → G.dist y x = (σ i).1 := fun i x y hxy ↦ by
    have htr := congr_fun (congr_fun (hA.transpose_eq i) y) x
    rw [Matrix.transpose_apply, distMatrixFam_apply, distMatrix_apply_of_dist_eq hxy] at htr
    rw [distMatrixFam_apply, distMatrix_apply] at htr
    split_ifs at htr with h
    · exact h
    · exact absurd htr one_ne_zero
  have hmem_pair : ∀ i : Fin (G.diam + 1), (i.1, (σ i).1) ∈ twoWayDistSet G := fun i ↦ by
    obtain ⟨x, y, hxy⟩ := exists_dist_eq_of_le_diam hconn (Nat.le_of_lt_succ i.2)
    exact mem_twoWayDistSet_iff.mpr ⟨x, y, hxy, hrev_dist i x y hxy⟩
  let φ : Fin (G.diam + 1) → twoWayDistSet G := fun i ↦ ⟨(i.1, (σ i).1), hmem_pair i⟩
  have hφ_inj : Function.Injective φ := fun i j hij ↦
    Fin.ext (congrArg (fun q : twoWayDistSet G ↦ q.1.1) hij)
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨⟨a, b⟩, hab⟩
    obtain ⟨x, y, hxy, hyx⟩ := mem_twoWayDistSet_iff.mp hab
    have hxy' : G.dist x y = a := hxy
    let i : Fin (G.diam + 1) := ⟨a, Nat.lt_succ_of_le (hxy' ▸ hconn.dist_le_diam x y)⟩
    refine ⟨i, Subtype.ext (Prod.ext rfl ?_)⟩
    exact (hrev_dist i x y hxy').symm.trans hyx
  let e : Fin (G.diam + 1) ≃ twoWayDistSet G := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  have he_apply : ∀ i : Fin (G.diam + 1), (e i : ℕ × ℕ) = (i.1, (σ i).1) := fun _ ↦ rfl
  have he0 : e 0 = twoWayDistZero G := by
    apply Subtype.ext
    rw [he_apply, coe_twoWayDistZero]
    have hσ0 : σ 0 = 0 := hA.transposeIndex_i₀
    rw [hσ0]
    rfl
  have hrel_eq : ∀ i : Fin (G.diam + 1), twoWayRel G (e i) = distRelFam G i := fun i ↦ by
    ext ⟨x, y⟩
    rw [mem_twoWayRel_iff, he_apply, mem_distRelFam_iff, Prod.mk.injEq]
    exact ⟨And.left, fun hxy ↦ ⟨hxy, hrev_dist i x y hxy⟩⟩
  let _ : Fintype (twoWayDistSet G) := Fintype.ofEquiv (Fin (G.diam + 1)) e
  have hreidx : IsCommAssociationScheme (twoWayDistZero G) (distMatrixFam G ∘ e.symm) :=
    hB.reindex e.symm (by rw [Equiv.symm_apply_eq]; exact he0.symm)
  have hmat_eq : (distMatrixFam G ∘ e.symm) =
      fun ii : twoWayDistSet G ↦ AssociationScheme.relAdjMatrix ℂ (twoWayRel G ii) := by
    funext ii
    change distMatrixFam G (e.symm ii) = _
    rw [← relAdjMatrix_distRelFam G (e.symm ii), ← hrel_eq (e.symm ii), e.apply_symm_apply]
  rw [hmat_eq, isCommAssociationScheme_relAdjMatrix_iff] at hreidx
  have hcard : Nat.card (twoWayDistSet G) = G.diam + 1 := by
    rw [Nat.card_congr e.symm, Nat.card_fin]
  exact ⟨hreidx, hcard⟩

/-- **Characterization H**: a loopless strongly connected digraph `G` on a nonempty finite vertex
set is distance-regular if and only if its two-way distance relations
`(twoWayRel G)` form a commutative `G.diam`-class association scheme (`Nat.card (twoWayDistSet G) =
G.diam + 1`). -/
theorem isDistanceRegularDigraph_iff_twoWay_commRelAssociationScheme
    {G : Digraph X} (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected) :
    IsDistanceRegularDigraph G ↔
      IsCommRelAssociationScheme (twoWayDistZero G) (twoWayRel G) ∧
        Nat.card (twoWayDistSet G) = G.diam + 1 := by
  refine ⟨twoWay_commRelAssociationScheme_and_card_of_isDistanceRegularDigraph hconn,
    fun ⟨hscheme, hcard⟩ ↦ ?_⟩
  classical
  let _ : Fintype X := Fintype.ofFinite X
  have _ : Finite (twoWayDistSet G) := by
    rw [twoWayDistSet_def]
    exact Set.finite_range _
  let _ : Fintype (twoWayDistSet G) := Fintype.ofFinite (twoWayDistSet G)
  have hfst_le : ∀ ii : twoWayDistSet G, ii.1.1 ≤ G.diam := fun ii ↦ by
    obtain ⟨x, y, hxy, -⟩ := mem_twoWayDistSet_iff.mp ii.2
    exact hxy ▸ hconn.dist_le_diam x y
  let π₁ : twoWayDistSet G → Fin (G.diam + 1) :=
    fun ii ↦ ⟨ii.1.1, Nat.lt_succ_of_le (hfst_le ii)⟩
  have hsurj : Function.Surjective π₁ := fun i ↦ by
    obtain ⟨x, y, hxy⟩ := exists_dist_eq_of_le_diam hconn (Nat.le_of_lt_succ i.2)
    refine ⟨⟨(G.dist x y, G.dist y x), mem_twoWayDistSet_iff.mpr ⟨x, y, rfl, rfl⟩⟩, ?_⟩
    exact Fin.ext hxy
  have hbij : Function.Bijective π₁ :=
    (Fintype.bijective_iff_surjective_and_card π₁).mpr ⟨hsurj, by
      rw [Fintype.card_eq_nat_card, hcard, Fintype.card_fin]⟩
  let e : twoWayDistSet G ≃ Fin (G.diam + 1) := Equiv.ofBijective π₁ hbij
  have he_val : ∀ ii : twoWayDistSet G, (e ii).1 = ii.1.1 := fun _ ↦ rfl
  have he0 : e (twoWayDistZero G) = 0 := Fin.ext (by rw [he_val, coe_twoWayDistZero]; rfl)
  have hrel_eq : ∀ ii : twoWayDistSet G, twoWayRel G ii = distRelFam G (e ii) := fun ii ↦ by
    ext ⟨x, y⟩
    rw [mem_twoWayRel_iff, mem_distRelFam_iff, he_val]
    refine ⟨fun h ↦ congrArg Prod.fst h, fun hxy ↦ ?_⟩
    let jj : twoWayDistSet G :=
      ⟨(G.dist x y, G.dist y x), mem_twoWayDistSet_iff.mpr ⟨x, y, rfl, rfl⟩⟩
    have hπ : π₁ jj = π₁ ii := Fin.ext hxy
    exact congrArg Subtype.val (hbij.1 hπ)
  have hmat : IsCommAssociationScheme (twoWayDistZero G)
      (fun ii : twoWayDistSet G ↦ AssociationScheme.relAdjMatrix ℂ (twoWayRel G ii)) :=
    isCommAssociationScheme_relAdjMatrix_iff.mpr hscheme
  have hreidx : IsCommAssociationScheme 0
      ((fun ii : twoWayDistSet G ↦ AssociationScheme.relAdjMatrix ℂ (twoWayRel G ii)) ∘ e.symm) :=
    hmat.reindex e.symm (by rw [Equiv.symm_apply_eq]; exact he0.symm)
  have hfam_eq : ((fun ii : twoWayDistSet G ↦
      AssociationScheme.relAdjMatrix ℂ (twoWayRel G ii)) ∘ e.symm) = distMatrixFam G := by
    funext i
    change AssociationScheme.relAdjMatrix ℂ (twoWayRel G (e.symm i)) = distMatrixFam G i
    rw [hrel_eq (e.symm i), e.apply_symm_apply, relAdjMatrix_distRelFam]
  rw [hfam_eq] at hreidx
  exact (isDistanceRegularDigraph_iff_isCommAssociationScheme hloop hconn).mpr hreidx

/-- Every finite nonempty strongly connected distance-regular digraph is weakly distance-regular in
the sense of Wang and Suzuki (`IsWeaklyDistanceRegularWS G`). -/
theorem IsDistanceRegularDigraph.isWeaklyDistanceRegularWS
    {G : Digraph X} (hconn : G.IsStronglyConnected) (hdr : IsDistanceRegularDigraph G) :
    IsWeaklyDistanceRegularWS G :=
  isWeaklyDistanceRegularWS_iff.mpr
    (twoWay_commRelAssociationScheme_and_card_of_isDistanceRegularDigraph hconn hdr).1.1

end SectionEleven

/-! ### Non-Vacuity Verification on `figOneDigraph` -/

section FigOneCheck

/-- The $6$-vertex non-symmetric distance-regular digraph `figOneDigraph` is weakly distance-regular
in the sense of Comellas, Fiol, Gimbert, and Mitjana. -/
theorem figOneDigraph_isWeaklyDistanceRegularCFG :
    IsWeaklyDistanceRegularCFG figOneDigraph :=
  ((isDistanceRegularDigraph_iff_transpose_and_weaklyDistanceRegularCFG
    figOneDigraph_isLoopless figOneDigraph_isStronglyConnected).mp
    figOneDigraph_isDistanceRegularDigraph).2

/-- The in-sphere partitions of `figOneDigraph` are equitable with uniform parameters. -/
theorem figOneDigraph_inSphere_equitable :
    ∃ dOut dIn : Fin (figOneDigraph.diam + 1) → Fin (figOneDigraph.diam + 1) → ℕ,
      ∀ x : Fin 6, IsDigraphEquitablePartition figOneDigraph
        (fun i : Fin (figOneDigraph.diam + 1) ↦ inSphere figOneDigraph i.1 x) dOut dIn :=
  (isDistanceRegularDigraph_iff_inSphere_equitable figOneDigraph_isStronglyConnected).mp
    figOneDigraph_isDistanceRegularDigraph

/-- The $6$-vertex non-symmetric distance-regular digraph `figOneDigraph` is distance-regular in
the sense of Damerell. -/
theorem figOneDigraph_isDamerellDistanceRegular :
    IsDamerellDistanceRegular figOneDigraph :=
  (isDistanceRegularDigraph_iff_isDamerellDistanceRegular
    figOneDigraph_isLoopless figOneDigraph_isStronglyConnected).mp
    figOneDigraph_isDistanceRegularDigraph

/-- The two-way distance relations of `figOneDigraph` form a commutative $3$-class association
scheme (`|\Delta| = 4`), so `figOneDigraph` is also weakly distance-regular in the sense of Wang and
Suzuki. -/
theorem figOneDigraph_twoWay_commRelAssociationScheme :
    IsCommRelAssociationScheme (twoWayDistZero figOneDigraph) (twoWayRel figOneDigraph) ∧
      Nat.card (twoWayDistSet figOneDigraph) = 4 ∧
      IsWeaklyDistanceRegularWS figOneDigraph := by
  obtain ⟨hcomm, hcard⟩ :=
    (isDistanceRegularDigraph_iff_twoWay_commRelAssociationScheme
      figOneDigraph_isLoopless figOneDigraph_isStronglyConnected).mp
      figOneDigraph_isDistanceRegularDigraph
  rw [figOneDigraph_diam_eq_three] at hcard
  exact ⟨hcomm, hcard,
    figOneDigraph_isDistanceRegularDigraph.isWeaklyDistanceRegularWS
      figOneDigraph_isStronglyConnected⟩

end FigOneCheck

end Papers.arxiv_2404_03910
