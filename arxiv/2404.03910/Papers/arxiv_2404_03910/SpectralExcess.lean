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

public import Papers.arxiv_2404_03910.Characterizations
public import Papers.arxiv_2404_03910.PredistanceExcess

/-!
# Spectral Excess Theorem and Main Equivalences for Distance-Regular Digraphs

This module establishes the polynomial distance-$D$ characterizations of undirected and directed
distance-regular graphs, the spectral excess theorem for distance-regular digraphs, the complete
eight-way equivalence theorem unifying combinatorial, association-scheme, Bose--Mesner,
recurrence, two-way distance, polynomial, and spectral-excess characterizations of distance-regular
digraphs, and a joint non-vacuity verification on the concrete $6$-vertex non-symmetric
distance-regular digraph `figOneDigraph`, all proved under standard Lean axioms.

## Main declarations

- `isDistanceRegularDigraph_iff_regular_diam_and_transpose_distDiam_mem_adjAlgebra`,
  `isDistanceRegularDigraph_iff_regular_diam_and_transpose_distDiam_poly`:
  characterization of distance-regular digraphs by regularity, spectrally maximum diameter
  $D = d$, and membership of $A^{\mathsf{T}}$ and $A_D$ in the adjacency algebra $\mathcal{A}$.
- `undirected_isDistanceRegularDigraph_iff_diam_and_distDiam_poly`:
  undirected (symmetric) specialization characterizing regular distance-regular graphs by $D = d$
  and $A_D \in \mathbb{C}[A]$.
- `spectral_excess_rhs_eq`, `spectral_excess_sum_pos`,
  `avg_outSphere_diam_le_spectral_excess_specFinset`,
  `isDistanceRegularDigraph_iff_spectral_excess`: normalized spectral excess bound and spectral
  excess characterization of distance-regular digraphs.
- `main_distanceRegularDigraph_tfae`: complete eight-way `List.TFAE` equivalence for finite
  nontrivial loopless strongly connected digraphs.
- `figOneDigraph_card_outSphereFinset_diam`, `figOneDigraph_spectral_excess_eq_one`,
  `figOneDigraph_satisfies_all_main_conditions`: joint intended-domain verification on the
  $6$-vertex non-symmetric distance-regular digraph `figOneDigraph`.

## Source correspondence

`directed-distance-regular-graphs_v41.tex`:
- Section 1, Theorem 1.2 (`\label{Ab}`, lines 378--400):
  `main_distanceRegularDigraph_tfae`, `figOneDigraph_satisfies_all_main_conditions`.
- Section 12, Undirected Proposition (`\cite[Proposition 2]{Fsp}`, lines 2607--2609):
  `undirected_isDistanceRegularDigraph_iff_diam_and_distDiam_poly`.
- Section 12, Theorem 12.6 (`\label{om}`, Characterization I, lines 2617--2629):
  `isDistanceRegularDigraph_iff_regular_diam_and_transpose_distDiam_mem_adjAlgebra`,
  `isDistanceRegularDigraph_iff_regular_diam_and_transpose_distDiam_poly`.
- Section 13, Theorem 13.4 (`\label{qg}`, Characterization J, lines 2814--2831):
  `spectral_excess_rhs_eq`, `avg_outSphere_diam_le_spectral_excess_specFinset`,
  `isDistanceRegularDigraph_iff_spectral_excess`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Polynomial
open scoped Matrix Polynomial

namespace Papers.arxiv_2404_03910

/-! ### Part 1: Polynomial Characterization at Diameter and Undirected Specialization -/

section PolynomialAtDiameter

variable {X : Type*}

private lemma adjMatrix_transpose_mem_adjAlgebra_of_isDistanceRegularDigraph
    [Fintype X] [DecidableEq X] [Nonempty X] {G : Digraph X}
    (hconn : G.IsStronglyConnected) (hdr : IsDistanceRegularDigraph G) :
    (G.adjMatrix ℂ)ᵀ ∈ adjAlgebra G := by
  obtain ⟨B, hB, heq⟩ := (isDistanceRegularDigraph_iff_adjAlgebra_eq_boseMesner hconn).mp hdr
  have hA_mem : G.adjMatrix ℂ ∈ hB.isAssociationScheme.boseMesnerSubmodule :=
    hB.isAssociationScheme.mem_boseMesnerSubmodule_iff.mpr
      (hB.isAssociationScheme.mem_boseMesnerSubalgebra_iff.mp
        (heq ▸ adjMatrix_mem_adjAlgebra G))
  have hAT_mem : (G.adjMatrix ℂ)ᵀ ∈ hB.isAssociationScheme.boseMesnerSubmodule :=
    hB.isAssociationScheme.transpose_mem_boseMesnerSubmodule hA_mem
  rw [heq, hB.isAssociationScheme.mem_boseMesnerSubalgebra_iff]
  exact hB.isAssociationScheme.mem_boseMesnerSubmodule_iff.mp hAT_mem

/-- Adjacency-algebra membership form of the diameter-polynomial characterization: a finite
nonempty strongly connected digraph `G` is distance-regular if and only if `G` is regular, has
`G.diam + 1` distinct complex eigenvalues, and both `(G.adjMatrix ℂ)ᵀ` and `distMatrix G G.diam`
belong to `adjAlgebra G`. -/
theorem isDistanceRegularDigraph_iff_regular_diam_and_transpose_distDiam_mem_adjAlgebra
    [Fintype X] [DecidableEq X] [Nonempty X] {G : Digraph X}
    (hconn : G.IsStronglyConnected) :
    IsDistanceRegularDigraph G ↔
      (∃ k : ℕ, G.IsRegularOfDegree k) ∧
        numDistinctEigenvalues (G.adjMatrix ℂ) = G.diam + 1 ∧
        (G.adjMatrix ℂ)ᵀ ∈ adjAlgebra G ∧
        distMatrix G G.diam ∈ adjAlgebra G := by
  refine ⟨fun hdr ↦ ?_, ?_⟩
  · obtain ⟨q, -, hq⟩ := exists_poly_degree_eq_distMatrixFam_of_isDistanceRegularDigraph
      hconn hdr ⟨G.diam, Nat.lt_succ_self G.diam⟩
    exact ⟨hdr.exists_isRegularOfDegree,
      numDistinctEigenvalues_eq_diam_add_one_of_isDistanceRegularDigraph hconn hdr,
      adjMatrix_transpose_mem_adjAlgebra_of_isDistanceRegularDigraph hconn hdr,
      mem_adjAlgebra_iff.mpr ⟨q, hq.symm⟩⟩
  · rintro ⟨⟨k, hreg⟩, hnum, htr, hAD⟩
    rw [numDistinctEigenvalues_def, specFinset_def] at hnum
    exact isDistanceRegularDigraph_of_adjTranspose_and_diam_mem hconn hreg rfl hnum htr hAD

/-- Polynomial characterization at diameter: a finite nonempty strongly connected digraph `G` is
distance-regular if and only if `G` is regular, has spectrally maximum diameter
(`numDistinctEigenvalues (G.adjMatrix ℂ) = G.diam + 1`), and both `(G.adjMatrix ℂ)ᵀ` and
`distMatrix G G.diam` are complex polynomials in `G.adjMatrix ℂ`. -/
theorem isDistanceRegularDigraph_iff_regular_diam_and_transpose_distDiam_poly
    [Fintype X] [DecidableEq X] [Nonempty X] {G : Digraph X}
    (hconn : G.IsStronglyConnected) :
    IsDistanceRegularDigraph G ↔
      (∃ k : ℕ, G.IsRegularOfDegree k) ∧
        numDistinctEigenvalues (G.adjMatrix ℂ) = G.diam + 1 ∧
        (∃ p : ℂ[X], (G.adjMatrix ℂ)ᵀ = Polynomial.aeval (G.adjMatrix ℂ) p) ∧
        (∃ q : ℂ[X], distMatrix G G.diam = Polynomial.aeval (G.adjMatrix ℂ) q) := by
  rw [isDistanceRegularDigraph_iff_regular_diam_and_transpose_distDiam_mem_adjAlgebra hconn]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · rw [mem_adjAlgebra_iff]
    exact exists_congr fun _ ↦ eq_comm
  · rw [mem_adjAlgebra_iff]
    exact exists_congr fun _ ↦ eq_comm

/-- Undirected (symmetric) specialization: a finite nonempty strongly connected symmetric
`k`-regular graph `G` is distance-regular if and only if `numDistinctEigenvalues (G.adjMatrix ℂ) =
G.diam + 1` and `distMatrix G G.diam` is a polynomial in `G.adjMatrix ℂ`. -/
theorem undirected_isDistanceRegularDigraph_iff_diam_and_distDiam_poly
    [Fintype X] [DecidableEq X] [Nonempty X] {G : Digraph X}
    (hconn : G.IsStronglyConnected) (hsym : G.IsSymmetric) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    IsDistanceRegularDigraph G ↔
      numDistinctEigenvalues (G.adjMatrix ℂ) = G.diam + 1 ∧
        ∃ q : ℂ[X], distMatrix G G.diam = Polynomial.aeval (G.adjMatrix ℂ) q := by
  refine ⟨fun hdr ↦ ?_, fun ⟨hnum, q, hq⟩ ↦ ?_⟩
  · obtain ⟨-, hnum, -, hAD⟩ :=
      (isDistanceRegularDigraph_iff_regular_diam_and_transpose_distDiam_poly hconn).mp hdr
    exact ⟨hnum, hAD⟩
  · exact (isDistanceRegularDigraph_iff_regular_diam_and_transpose_distDiam_mem_adjAlgebra
      hconn).mpr ⟨⟨k, hreg⟩, hnum, adjMatrix_transpose_mem_adjAlgebra_of_isSymmetric hsym,
        mem_adjAlgebra_iff.mpr ⟨q, hq.symm⟩⟩

end PolynomialAtDiameter

/-! ### Part 2: The Spectral Excess Theorem for Distance-Regular Digraphs -/

section SpectralExcessCharacterization

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- On a nonempty finite index set `X`, the spectral sum
`∑ μ ∈ specFinset A, ‖specProd A μ₀‖ ^ 2 / (algMult A μ * ‖specProd A μ‖ ^ 2)` is strictly
positive for every `μ₀ ∈ ℂ`. -/
theorem spectral_excess_sum_pos [Nonempty X] (A : Matrix X X ℂ) (μ₀ : ℂ) :
    0 < ∑ μ ∈ specFinset A,
      ‖specProd A μ₀‖ ^ 2 / ((algMult A μ : ℝ) * ‖specProd A μ‖ ^ 2) := by
  refine Finset.sum_pos (fun μ hμ ↦ ?_) (specFinset_nonempty A)
  have hnum : 0 < ‖specProd A μ₀‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (specProd_ne_zero A μ₀))
  have hmult : (0 : ℝ) < algMult A μ := Nat.cast_pos.mpr (algMult_pos_iff.mpr hμ)
  have hpi : 0 < ‖specProd A μ‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (specProd_ne_zero A μ))
  exact div_pos hnum (mul_pos hmult hpi)

/-- Algebraic equivalence between the factored Lagrange spectral quotient
`(|X| / ‖π_{μ₀}‖²) * (∑_μ 1 / (m(μ) ‖π_μ‖²))⁻¹` and the normalized spectral excess expression
`|X| * (∑_μ ‖π_{μ₀}‖² / (m(μ) ‖π_μ‖²))⁻¹`. -/
theorem spectral_excess_rhs_eq (A : Matrix X X ℂ) (μ₀ : ℂ) :
    ((Fintype.card X : ℝ) / ‖specProd A μ₀‖ ^ 2) *
        (∑ μ ∈ A.charpoly.roots.toFinset,
          1 / ((A.charpoly.rootMultiplicity μ : ℝ) * ‖specProd A μ‖ ^ 2))⁻¹ =
      (Fintype.card X : ℝ) *
        (∑ μ ∈ specFinset A,
          ‖specProd A μ₀‖ ^ 2 / ((algMult A μ : ℝ) * ‖specProd A μ‖ ^ 2))⁻¹ := by
  rw [specFinset_def]
  have hsum :
      (∑ μ ∈ A.charpoly.roots.toFinset,
        ‖specProd A μ₀‖ ^ 2 / ((algMult A μ : ℝ) * ‖specProd A μ‖ ^ 2)) =
      ‖specProd A μ₀‖ ^ 2 *
        ∑ μ ∈ A.charpoly.roots.toFinset,
          1 / ((A.charpoly.rootMultiplicity μ : ℝ) * ‖specProd A μ‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [algMult_def, mul_one_div]
  rw [hsum, mul_inv, div_eq_mul_inv, mul_assoc]

/-- Normalized `specFinset` form of the spectral excess inequality for a strongly connected
`k`-regular digraph with normal adjacency matrix and `numDistinctEigenvalues A = G.diam + 1`. -/
theorem avg_outSphere_diam_le_spectral_excess_specFinset [Nonempty X] {G : Digraph X}
    (hconn : G.IsStronglyConnected) {k : ℕ} (hreg : G.IsRegularOfDegree k)
    [IsStarNormal (G.adjMatrix ℂ)]
    (hnum : numDistinctEigenvalues (G.adjMatrix ℂ) = G.diam + 1) :
    ((Fintype.card X : ℝ)⁻¹) * ∑ x : X, ((outSphereFinset G G.diam x).card : ℝ) ≤
      (Fintype.card X : ℝ) *
        (∑ μ ∈ specFinset (G.adjMatrix ℂ),
          ‖specProd (G.adjMatrix ℂ) (k : ℂ)‖ ^ 2 /
            ((algMult (G.adjMatrix ℂ) μ : ℝ) *
              ‖specProd (G.adjMatrix ℂ) μ‖ ^ 2))⁻¹ := by
  have hcard : (G.adjMatrix ℂ).charpoly.roots.toFinset.card = G.diam + 1 := by
    rwa [← specFinset_def, ← numDistinctEigenvalues_def]
  exact (avg_outSphere_diam_le_spectral_excess hconn hreg rfl hcard).trans_eq
    (spectral_excess_rhs_eq (G.adjMatrix ℂ) (k : ℂ))

/-- **Spectral excess theorem for distance-regular digraphs**: a finite nonempty strongly connected
digraph `G` is distance-regular if and only if `G` is `k`-regular for some `k`, has spectrally
maximum diameter `numDistinctEigenvalues (G.adjMatrix ℂ) = G.diam + 1`, `(G.adjMatrix ℂ)ᵀ` is a
polynomial in `G.adjMatrix ℂ`, and the average size of the distance-`G.diam` out-spheres equals
`|X| * (∑_{μ ∈ spec(G)} ‖π_k‖² / (m(μ) ‖π_μ‖²))⁻¹`. -/
theorem isDistanceRegularDigraph_iff_spectral_excess [Nonempty X] {G : Digraph X}
    (hconn : G.IsStronglyConnected) :
    IsDistanceRegularDigraph G ↔
      ∃ k : ℕ, G.IsRegularOfDegree k ∧
        numDistinctEigenvalues (G.adjMatrix ℂ) = G.diam + 1 ∧
        (∃ p : ℂ[X], (G.adjMatrix ℂ)ᵀ = Polynomial.aeval (G.adjMatrix ℂ) p) ∧
        ((Fintype.card X : ℝ)⁻¹) * ∑ x : X, ((outSphereFinset G G.diam x).card : ℝ) =
          (Fintype.card X : ℝ) *
            (∑ μ ∈ specFinset (G.adjMatrix ℂ),
              ‖specProd (G.adjMatrix ℂ) (k : ℂ)‖ ^ 2 /
                ((algMult (G.adjMatrix ℂ) μ : ℝ) *
                  ‖specProd (G.adjMatrix ℂ) μ‖ ^ 2))⁻¹ := by
  refine ⟨fun hdr ↦ ?_, ?_⟩
  · obtain ⟨⟨k, hreg⟩, hnum, htr_poly, -⟩ :=
      (isDistanceRegularDigraph_iff_regular_diam_and_transpose_distDiam_poly hconn).mp hdr
    refine ⟨k, hreg, hnum, htr_poly, ?_⟩
    have htr_mem : (G.adjMatrix ℂ)ᵀ ∈ adjAlgebra G :=
      let ⟨p, hp⟩ := htr_poly
      mem_adjAlgebra_iff.mpr ⟨p, hp.symm⟩
    let _ : IsStarNormal (G.adjMatrix ℂ) :=
      isStarNormal_adjMatrix_of_transpose_mem_adjAlgebra htr_mem
    have hcard : (G.adjMatrix ℂ).charpoly.roots.toFinset.card = G.diam + 1 := by
      rwa [← specFinset_def, ← numDistinctEigenvalues_def]
    obtain ⟨pSeq, hpSeq, -⟩ := existsUnique_predistancePolySeq_digraph hreg hcard
    obtain ⟨q, hq_deg, hq_eq⟩ := exists_poly_degree_eq_distMatrixFam_of_isDistanceRegularDigraph
      hconn hdr ⟨G.diam, Nat.lt_succ_self G.diam⟩
    have hq_top : q = pSeq ⟨G.diam, Nat.lt_succ_self G.diam⟩ :=
      eq_predistancePoly_top_of_distMatrix_diam_eq_aeval hconn hreg rfl hpSeq hq_deg.le hq_eq
    have hAD_top : distMatrix G G.diam =
        Polynomial.aeval (G.adjMatrix ℂ) (pSeq ⟨G.diam, Nat.lt_succ_self G.diam⟩) :=
      hq_top ▸ hq_eq
    exact ((avg_outSphere_diam_eq_spectral_excess_iff hconn hreg rfl hpSeq).mpr hAD_top).trans
      (spectral_excess_rhs_eq (G.adjMatrix ℂ) (k : ℂ))
  · rintro ⟨k, hreg, hnum, ⟨p, hp⟩, hexcess⟩
    have htr_mem : (G.adjMatrix ℂ)ᵀ ∈ adjAlgebra G := mem_adjAlgebra_iff.mpr ⟨p, hp.symm⟩
    let _ : IsStarNormal (G.adjMatrix ℂ) :=
      isStarNormal_adjMatrix_of_transpose_mem_adjAlgebra htr_mem
    have hcard : (G.adjMatrix ℂ).charpoly.roots.toFinset.card = G.diam + 1 := by
      rwa [← specFinset_def, ← numDistinctEigenvalues_def]
    obtain ⟨pSeq, hpSeq, -⟩ := existsUnique_predistancePolySeq_digraph hreg hcard
    rw [← spectral_excess_rhs_eq (G.adjMatrix ℂ) (k : ℂ)] at hexcess
    have hAD_top : distMatrix G G.diam =
        Polynomial.aeval (G.adjMatrix ℂ) (pSeq ⟨G.diam, Nat.lt_succ_self G.diam⟩) :=
      (avg_outSphere_diam_eq_spectral_excess_iff hconn hreg rfl hpSeq).mp hexcess
    exact (isDistanceRegularDigraph_iff_regular_diam_and_transpose_distDiam_poly hconn).mpr
      ⟨⟨k, hreg⟩, hnum, ⟨p, hp⟩, ⟨pSeq ⟨G.diam, Nat.lt_succ_self G.diam⟩, hAD_top⟩⟩

end SpectralExcessCharacterization

/-! ### Part 3: Complete Eight-Way Equivalence for Distance-Regular Digraphs -/

section MainEquivalence

variable {X : Type*}

private lemma list_tfae_of_iff_head {P : Prop} {l : List Prop}
    (h : ∀ Q ∈ l, P ↔ Q) : (P :: l).TFAE := by
  intro a ha b hb
  have ha' : P ↔ a := by
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact Iff.rfl
    · exact h a hmem
  have hb' : P ↔ b := by
    rcases List.mem_cons.mp hb with rfl | hmem
    · exact Iff.rfl
    · exact h b hmem
  exact ha'.symm.trans hb'

/-- **Eight-way characterization theorem for distance-regular digraphs**: for any finite nontrivial
loopless strongly connected digraph `G` with vertex set `X`, diameter `G.diam`, adjacency algebra
`adjAlgebra G`, and distance-$i$ matrices `distMatrixFam G`, the eight combinatorial,
association-scheme, Bose--Mesner, right-multiplication recurrence, two-way distance scheme,
polynomial-at-diameter, and spectral-excess conditions are mutually equivalent. -/
theorem main_distanceRegularDigraph_tfae
    [Fintype X] [DecidableEq X] [Nontrivial X] {G : Digraph X}
    (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected) :
    [ IsDistanceRegularDigraph G,
      ∃ dOut dIn : Fin (G.diam + 1) → Fin (G.diam + 1) → ℕ,
        ∀ x : X, IsDigraphEquitablePartition G
          (fun i : Fin (G.diam + 1) ↦ inSphere G i.1 x) dOut dIn,
      IsCommRelAssociationScheme 0 (distRelFam G),
      ∃ B : Fin (G.diam + 1) → Matrix X X ℂ,
        ∃ hB : IsCommAssociationScheme 0 B,
          adjAlgebra G = hB.isAssociationScheme.boseMesnerSubalgebra,
      (G.adjMatrix ℂ)ᵀ ∈ Set.range (distMatrixFam G) ∧
        ∃ p1 : Fin (G.diam + 1) → Fin (G.diam + 1) → ℂ,
          ∀ i : Fin (G.diam + 1),
            distMatrixFam G i * G.adjMatrix ℂ =
              ∑ h : Fin (G.diam + 1), p1 i h • distMatrixFam G h,
      IsCommRelAssociationScheme (twoWayDistZero G) (twoWayRel G) ∧
        Nat.card (twoWayDistSet G) = G.diam + 1,
      (∃ k : ℕ, G.IsRegularOfDegree k) ∧
        numDistinctEigenvalues (G.adjMatrix ℂ) = G.diam + 1 ∧
        (∃ p : ℂ[X], (G.adjMatrix ℂ)ᵀ = Polynomial.aeval (G.adjMatrix ℂ) p) ∧
        (∃ q : ℂ[X], distMatrix G G.diam = Polynomial.aeval (G.adjMatrix ℂ) q),
      ∃ k : ℕ, G.IsRegularOfDegree k ∧
        numDistinctEigenvalues (G.adjMatrix ℂ) = G.diam + 1 ∧
        (∃ p : ℂ[X], (G.adjMatrix ℂ)ᵀ = Polynomial.aeval (G.adjMatrix ℂ) p) ∧
        ((Fintype.card X : ℝ)⁻¹) * ∑ x : X, ((outSphereFinset G G.diam x).card : ℝ) =
          (Fintype.card X : ℝ) *
            (∑ μ ∈ specFinset (G.adjMatrix ℂ),
              ‖specProd (G.adjMatrix ℂ) (k : ℂ)‖ ^ 2 /
                ((algMult (G.adjMatrix ℂ) μ : ℝ) *
                  ‖specProd (G.adjMatrix ℂ) μ‖ ^ 2))⁻¹ ].TFAE := by
  refine list_tfae_of_iff_head ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro Q (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact isDistanceRegularDigraph_iff_inSphere_equitable hconn
  · exact isDistanceRegularDigraph_iff_isCommRelAssociationScheme hloop hconn
  · exact isDistanceRegularDigraph_iff_adjAlgebra_eq_boseMesner hconn
  · exact isDistanceRegularDigraph_iff_transpose_and_mul_adjMatrix hloop hconn
  · exact isDistanceRegularDigraph_iff_twoWay_commRelAssociationScheme hloop hconn
  · exact isDistanceRegularDigraph_iff_regular_diam_and_transpose_distDiam_poly hconn
  · exact isDistanceRegularDigraph_iff_spectral_excess hconn

end MainEquivalence

/-! ### Part 4: Joint Intended-Domain Non-Vacuity Verification on `figOneDigraph` -/

section FigOneMainVerification

/-- Around every vertex `x : Fin 6` in the $6$-vertex non-symmetric distance-regular digraph
`figOneDigraph` (of diameter $3$), the distance-$3$ out-sphere `outSphereFinset figOneDigraph
figOneDigraph.diam x` has cardinality $1$. -/
theorem figOneDigraph_card_outSphereFinset_diam (x : Fin 6) :
    #(outSphereFinset figOneDigraph figOneDigraph.diam x) = 1 := by
  have hAS := (isDistanceRegularDigraph_iff_isCommAssociationScheme
    figOneDigraph_isLoopless figOneDigraph_isStronglyConnected).mp
    figOneDigraph_isDistanceRegularDigraph
  let i_top : Fin (figOneDigraph.diam + 1) :=
    ⟨figOneDigraph.diam, Nat.lt_succ_self figOneDigraph.diam⟩
  have hfilt : ∀ u : Fin 6, outSphereFinset figOneDigraph figOneDigraph.diam u =
      Finset.univ.filter (fun y : Fin 6 ↦ distMatrixFam figOneDigraph i_top u y = 1) := by
    intro u
    ext y
    rw [mem_outSphereFinset_iff, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, distMatrixFam_apply, distMatrix_apply, i_top]
    by_cases h : figOneDigraph.dist u y = figOneDigraph.diam <;> simp [h]
  have hcard_eq : #(outSphereFinset figOneDigraph figOneDigraph.diam x) =
      #(outSphereFinset figOneDigraph figOneDigraph.diam 0) := by
    rw [hfilt x, hfilt 0, hAS.1.card_row_eq_valency i_top x, hAS.1.card_row_eq_valency i_top 0]
  have h0 : outSphereFinset figOneDigraph 3 0 = {5} := by
    ext z
    rw [← Finset.mem_coe, coe_outSphereFinset, figOneDigraph_outSphere_three,
      Set.mem_singleton_iff, Finset.mem_singleton]
  rw [hcard_eq, figOneDigraph_diam_eq_three, h0, Finset.card_singleton]

/-- Explicit evaluation of both sides of the spectral excess equation at valency $k = 2$ on
`figOneDigraph : Digraph (Fin 6)`: both the average antipodal out-sphere size and the normalized
spectral excess expression equal $1$. -/
theorem figOneDigraph_spectral_excess_eq_one :
    ((Fintype.card (Fin 6) : ℝ)⁻¹) *
        ∑ x : Fin 6, ((outSphereFinset figOneDigraph figOneDigraph.diam x).card : ℝ) = 1 ∧
      (Fintype.card (Fin 6) : ℝ) *
        (∑ μ ∈ specFinset (figOneDigraph.adjMatrix ℂ),
          ‖specProd (figOneDigraph.adjMatrix ℂ) (2 : ℂ)‖ ^ 2 /
            ((algMult (figOneDigraph.adjMatrix ℂ) μ : ℝ) *
              ‖specProd (figOneDigraph.adjMatrix ℂ) μ‖ ^ 2))⁻¹ = 1 := by
  have hlhs : ((Fintype.card (Fin 6) : ℝ)⁻¹) *
      ∑ x : Fin 6, ((outSphereFinset figOneDigraph figOneDigraph.diam x).card : ℝ) = 1 := by
    simp_rw [figOneDigraph_card_outSphereFinset_diam, Nat.cast_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    norm_num
  refine ⟨hlhs, ?_⟩
  obtain ⟨k, hreg, -, -, hexcess⟩ :=
    (isDistanceRegularDigraph_iff_spectral_excess figOneDigraph_isStronglyConnected).mp
      figOneDigraph_isDistanceRegularDigraph
  have hk : k = 2 := (hreg 0).1.symm.trans (figOneDigraph_isRegularOfDegree_two 0).1
  subst hk
  exact hexcess.symm.trans hlhs

/-- Joint intended-domain verification on `figOneDigraph : Digraph (Fin 6)`: `figOneDigraph` is a
nontrivial, loopless, strongly connected, genuinely non-symmetric ($A^{\mathsf{T}} \ne A$)
$2$-regular digraph of diameter $3$ that simultaneously satisfies all eight equivalent
characterizations in `main_distanceRegularDigraph_tfae`. -/
theorem figOneDigraph_satisfies_all_main_conditions :
    let G := figOneDigraph
    Nontrivial (Fin 6) ∧
      G.IsLoopless ∧
      G.IsStronglyConnected ∧
      (G.adjMatrix ℂ)ᵀ ≠ G.adjMatrix ℂ ∧
      G.diam = 3 ∧
      G.IsRegularOfDegree 2 ∧
      IsDistanceRegularDigraph G ∧
      (∃ dOut dIn : Fin (G.diam + 1) → Fin (G.diam + 1) → ℕ,
        ∀ x : Fin 6, IsDigraphEquitablePartition G
          (fun i : Fin (G.diam + 1) ↦ inSphere G i.1 x) dOut dIn) ∧
      IsCommRelAssociationScheme 0 (distRelFam G) ∧
      (∃ B : Fin (G.diam + 1) → Matrix (Fin 6) (Fin 6) ℂ,
        ∃ hB : IsCommAssociationScheme 0 B,
          adjAlgebra G = hB.isAssociationScheme.boseMesnerSubalgebra) ∧
      ((G.adjMatrix ℂ)ᵀ ∈ Set.range (distMatrixFam G) ∧
        ∃ p1 : Fin (G.diam + 1) → Fin (G.diam + 1) → ℂ,
          ∀ i : Fin (G.diam + 1),
            distMatrixFam G i * G.adjMatrix ℂ =
              ∑ h : Fin (G.diam + 1), p1 i h • distMatrixFam G h) ∧
      (IsCommRelAssociationScheme (twoWayDistZero G) (twoWayRel G) ∧
        Nat.card (twoWayDistSet G) = G.diam + 1) ∧
      ((∃ k : ℕ, G.IsRegularOfDegree k) ∧
        numDistinctEigenvalues (G.adjMatrix ℂ) = G.diam + 1 ∧
        (∃ p : ℂ[X], (G.adjMatrix ℂ)ᵀ = Polynomial.aeval (G.adjMatrix ℂ) p) ∧
        (∃ q : ℂ[X], distMatrix G G.diam = Polynomial.aeval (G.adjMatrix ℂ) q)) ∧
      (∃ k : ℕ, G.IsRegularOfDegree k ∧
        numDistinctEigenvalues (G.adjMatrix ℂ) = G.diam + 1 ∧
        (∃ p : ℂ[X], (G.adjMatrix ℂ)ᵀ = Polynomial.aeval (G.adjMatrix ℂ) p) ∧
        ((Fintype.card (Fin 6) : ℝ)⁻¹) * ∑ x : Fin 6, ((outSphereFinset G G.diam x).card : ℝ) =
          (Fintype.card (Fin 6) : ℝ) *
            (∑ μ ∈ specFinset (G.adjMatrix ℂ),
              ‖specProd (G.adjMatrix ℂ) (k : ℂ)‖ ^ 2 /
                ((algMult (G.adjMatrix ℂ) μ : ℝ) *
                  ‖specProd (G.adjMatrix ℂ) μ‖ ^ 2))⁻¹) := by
  have htfae := main_distanceRegularDigraph_tfae
    figOneDigraph_isLoopless figOneDigraph_isStronglyConnected
  have hdr := figOneDigraph_isDistanceRegularDigraph
  exact ⟨inferInstance, figOneDigraph_isLoopless, figOneDigraph_isStronglyConnected,
    figOneDigraph_not_symm, figOneDigraph_diam_eq_three, figOneDigraph_isRegularOfDegree_two,
    hdr, (htfae.out 1 2).mp hdr, (htfae.out 1 3).mp hdr, (htfae.out 1 4).mp hdr,
    (htfae.out 1 5).mp hdr, (htfae.out 1 6).mp hdr, (htfae.out 1 7).mp hdr,
    (htfae.out 1 8).mp hdr⟩

end FigOneMainVerification

end Papers.arxiv_2404_03910
