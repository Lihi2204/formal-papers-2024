module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Gregory Gutin, Hui Lei,
   Anders Yeo, Yacong Zhou, "Number of Subgraphs and Their Converses in Tournaments and New
   Digraph Polynomials", arXiv:2407.17051, https://arxiv.org/abs/2407.17051v1, DOI:
   https://doi.org/10.1002/jgt.23257. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17051.Polynomial

import PaperLib.Combinatorics.Digraph.TournamentInversion
import Papers.arxiv_2407_17051.TreeAndCycle

/-!
# Degree Sequences, Regular-Graph Criterion, and Maximum Degree ≥ 3 (Section 1 & Section 3, Part 2)

This module completes the formalization of Section 1 and Section 3 of
Ai–Gutin–Lei–Yeo–Zhou (`arXiv:2407.17051v1`, DOI `10.1002/jgt.23257`), building on
`Papers.arxiv_2407_17051.Polynomial`, `Papers.arxiv_2407_17051.TreeAndCycle`, and
`PaperLib.Combinatorics.Digraph.TournamentInversion`:

1. **Degree sequences**: `degSeq`, `outDegSeq`, and `inDegSeq` as vertex-multiplicity-preserving
   multisets, with converse reversal laws, isomorphism invariance, count characterizations, and
   equivalence of `degSeq D = degSeq D.reverse` with `outDegSeq D = inDegSeq D` on orientations of
   regular graphs.
2. **El Sahili–Ghazo Hanna theorem (`\ref{thm:SH}`)**: arbitrary finite-tournament subdigraph
   count invariance for orientations of graphs with maximum degree at most `2`
   (`isOrientationOf_subdigraphCount_eq_of_maxDegree_le_two`), complementing
   `Digraph.IsOrientationOf.isConverseInvariant_of_maxDegree_le_two` from
   `PaperLib.Combinatorics.Digraph.SubdigraphCount`.
3. **Regular-graph theorem**: for any orientation `D` of a `d`-regular graph, converse invariance
   forces `outDegSeq D = inDegSeq D` and `degSeq D = degSeq D.reverse`, proved via evaluating
   `degSeqPoly D` at `(y - 1) / (y + 1)` over `ℝ`; contrapositively, `degSeq D ≠ degSeq D.reverse`
   yields a separating finite tournament.
4. **Connected graphs with maximum degree at least `3` (`\ref{Thm:1}`)**: every connected finite
   simple graph `G` with `3 ≤ G.maxDegree` admits an orientation `D` that is not converse
   invariant (both in the acyclic tree case via a leaf-rooted out-branching and
   `isConverseInvariant_sum_two_pow_source_eq_sink`, and in the cyclic case via a shortest
   induced cycle of length `g < |V|` and `strongTournamentFin g` joined to a transitive
   tournament).
5. **Joint non-vacuity witnesses**: explicit witnesses on `⊤ : SimpleGraph (Fin 4)` for the
   regular-graph theorem and on both `SimpleGraph.starGraph (none : Option (Fin 3))` (acyclic)
   and `⊤ : SimpleGraph (Fin 4)` (cyclic) for Theorem `\ref{Thm:1}`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2407_17051`:

- `degSeq`, `degSeq_def`, `outDegSeq`, `outDegSeq_def`, `inDegSeq`, `inDegSeq_def`, `card_degSeq`,
  `card_outDegSeq`, `card_inDegSeq`, `outDegSeq_eq_map_fst_degSeq`,
  `inDegSeq_eq_map_snd_degSeq`, `degSeq_count_eq`, `outDegSeq_count_eq`, `inDegSeq_count_eq`,
  `degSeq_eq_iff_forall_count_eq`, `degSeq_reverse`, `outDegSeq_reverse`, `inDegSeq_reverse`,
  `iso_degSeq_eq`, `iso_outDegSeq_eq`, `iso_inDegSeq_eq`,
  `degSeq_reverse_eq_iff_outDegSeq_eq_inDegSeq`
- `isOrientationOf_subdigraphCount_eq_of_maxDegree_le_two`
- `isConverseInvariant_outDegSeq_eq_inDegSeq_of_regular`,
  `isConverseInvariant_degSeq_reverse_eq_of_regular`,
  `isOrientationOf_not_isConverseInvariant_of_regular_degSeq_ne`,
  `isOrientationOf_exists_tournament_subdigraphCount_ne_of_regular_degSeq_ne`
- `exists_orientation_not_isConverseInvariant_of_connected_three_le_maxDegree`,
  `exists_orientation_subdigraphCount_ne_of_connected_three_le_maxDegree`
- `exists_isOrientationOf_regular_degSeq_ne_witness`,
  `exists_orientation_not_isConverseInvariant_starGraph_witness`,
  `exists_orientation_not_isConverseInvariant_complete_four_witness`

## Source correspondence

- `main.tex` (`arXiv:2407.17051v1`, DOI `10.1002/jgt.23257`):
  - Section 1, Theorem `\ref{thm:SH}`:
    `Digraph.IsOrientationOf.isConverseInvariant_of_maxDegree_le_two` (in `SubdigraphCount`),
    `isOrientationOf_subdigraphCount_eq_of_maxDegree_le_two`.
  - Section 1, `Deg(D)`, `Deg^+(D)`, `Deg^-(D)`: `degSeq`, `outDegSeq`, `inDegSeq`.
  - Section 3, Regular-Graph Theorem:
    `isConverseInvariant_outDegSeq_eq_inDegSeq_of_regular`,
    `isConverseInvariant_degSeq_reverse_eq_of_regular`,
    `isOrientationOf_not_isConverseInvariant_of_regular_degSeq_ne`,
    `isOrientationOf_exists_tournament_subdigraphCount_ne_of_regular_degSeq_ne`.
  - Section 1 & Section 3, Theorem `\ref{Thm:1}`:
    `exists_orientation_not_isConverseInvariant_of_connected_three_le_maxDegree`,
    `exists_orientation_subdigraphCount_ne_of_connected_three_le_maxDegree`.

## Formalization Notes

- Note on the Section 3 Regular-Graph Theorem: the source states `0 < d`, which is redundant
  whenever `∀ v : V, G.degree v = d` (for `d = 0`, `D = ⊥` and `degSeq D = degSeq D.reverse` holds
  trivially). We generalize cleanly to arbitrary `d : ℕ`.
-/

@[expose] public section

namespace Papers.arxiv_2407_17051

open Finset Function Digraph

/-! ### Section 1: Degree Sequences `degSeq`, `outDegSeq`, `inDegSeq` -/

section DegreeSequences

variable {V W : Type*}

/-- The degree sequence `Deg(D)` of a finite digraph `D`, as the multiset of pairs
`(D.outDegree v, D.inDegree v)` over all vertices `v : V`. -/
noncomputable def degSeq [Fintype V] (D : Digraph V) : Multiset (ℕ × ℕ) :=
  Finset.univ.val.map fun v ↦ (D.outDegree v, D.inDegree v)

/-- Definitional unfolding of `degSeq`. -/
lemma degSeq_def [Fintype V] (D : Digraph V) :
    degSeq D = Finset.univ.val.map fun v ↦ (D.outDegree v, D.inDegree v) := rfl

/-- The out-degree sequence `Deg^+(D)` of a finite digraph `D`, as the multiset of
`D.outDegree v` over all vertices `v : V`. -/
noncomputable def outDegSeq [Fintype V] (D : Digraph V) : Multiset ℕ :=
  Finset.univ.val.map D.outDegree

/-- Definitional unfolding of `outDegSeq`. -/
lemma outDegSeq_def [Fintype V] (D : Digraph V) :
    outDegSeq D = Finset.univ.val.map D.outDegree := rfl

/-- The in-degree sequence `Deg^-(D)` of a finite digraph `D`, as the multiset of
`D.inDegree v` over all vertices `v : V`. -/
noncomputable def inDegSeq [Fintype V] (D : Digraph V) : Multiset ℕ :=
  Finset.univ.val.map D.inDegree

/-- Definitional unfolding of `inDegSeq`. -/
lemma inDegSeq_def [Fintype V] (D : Digraph V) :
    inDegSeq D = Finset.univ.val.map D.inDegree := rfl

@[simp] theorem card_degSeq [Fintype V] (D : Digraph V) :
    (degSeq D).card = Fintype.card V := by
  rw [degSeq_def, Multiset.card_map, Finset.card_val, Finset.card_univ]

@[simp] theorem card_outDegSeq [Fintype V] (D : Digraph V) :
    (outDegSeq D).card = Fintype.card V := by
  rw [outDegSeq_def, Multiset.card_map, Finset.card_val, Finset.card_univ]

@[simp] theorem card_inDegSeq [Fintype V] (D : Digraph V) :
    (inDegSeq D).card = Fintype.card V := by
  rw [inDegSeq_def, Multiset.card_map, Finset.card_val, Finset.card_univ]

/-- Projecting `degSeq D` onto the first coordinate recovers `outDegSeq D`. -/
theorem outDegSeq_eq_map_fst_degSeq [Fintype V] (D : Digraph V) :
    outDegSeq D = (degSeq D).map Prod.fst := by
  rw [outDegSeq_def, degSeq_def, Multiset.map_map]; rfl

/-- Projecting `degSeq D` onto the second coordinate recovers `inDegSeq D`. -/
theorem inDegSeq_eq_map_snd_degSeq [Fintype V] (D : Digraph V) :
    inDegSeq D = (degSeq D).map Prod.snd := by
  rw [inDegSeq_def, degSeq_def, Multiset.map_map]; rfl

/-- Multiplicity of `(a, b)` in `degSeq D` equals the number of vertices with out-degree `a` and
in-degree `b`. -/
theorem degSeq_count_eq [Fintype V] (D : Digraph V) (p : ℕ × ℕ) :
    (degSeq D).count p = #{v : V | (D.outDegree v, D.inDegree v) = p} := by
  rw [degSeq_def, Multiset.count_map, ← Finset.filter_val, Finset.card_val]
  congr 1; ext v; simp [eq_comm]

/-- Multiplicity of `i` in `outDegSeq D` equals the number of vertices with out-degree `i`. -/
theorem outDegSeq_count_eq [Fintype V] (D : Digraph V) (i : ℕ) :
    (outDegSeq D).count i = #{v : V | D.outDegree v = i} := by
  rw [outDegSeq_def, Multiset.count_map, ← Finset.filter_val, Finset.card_val]
  congr 1; ext v; simp [eq_comm]

/-- Multiplicity of `i` in `inDegSeq D` equals the number of vertices with in-degree `i`. -/
theorem inDegSeq_count_eq [Fintype V] (D : Digraph V) (i : ℕ) :
    (inDegSeq D).count i = #{v : V | D.inDegree v = i} := by
  rw [inDegSeq_def, Multiset.count_map, ← Finset.filter_val, Finset.card_val]
  congr 1; ext v; simp [eq_comm]

/-- Two degree sequences are equal if and only if every degree pair has the same multiplicity. -/
theorem degSeq_eq_iff_forall_count_eq [Fintype V] [Fintype W]
    (D : Digraph V) (E : Digraph W) :
    degSeq D = degSeq E ↔ ∀ p : ℕ × ℕ, (degSeq D).count p = (degSeq E).count p :=
  Multiset.ext

/-- Reversing all arcs swaps the coordinates of `degSeq D`. -/
@[simp] theorem degSeq_reverse [Fintype V] (D : Digraph V) :
    degSeq D.reverse = (degSeq D).map Prod.swap := by
  rw [degSeq_def, degSeq_def, Multiset.map_map]
  exact Multiset.map_congr rfl fun v _ ↦ by simp [outDegree_reverse, inDegree_reverse]

/-- Reversing all arcs sends `outDegSeq` to `inDegSeq`. -/
@[simp] theorem outDegSeq_reverse [Fintype V] (D : Digraph V) :
    outDegSeq D.reverse = inDegSeq D := by
  rw [outDegSeq_def, inDegSeq_def]
  exact Multiset.map_congr rfl fun v _ ↦ outDegree_reverse D v

/-- Reversing all arcs sends `inDegSeq` to `outDegSeq`. -/
@[simp] theorem inDegSeq_reverse [Fintype V] (D : Digraph V) :
    inDegSeq D.reverse = outDegSeq D := by
  rw [inDegSeq_def, outDegSeq_def]
  exact Multiset.map_congr rfl fun v _ ↦ inDegree_reverse D v

/-- Digraph isomorphisms preserve `degSeq`. -/
theorem iso_degSeq_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : degSeq E = degSeq D := by
  rw [degSeq_eq_iff_forall_count_eq]
  intro p
  rw [degSeq_count_eq, degSeq_count_eq]
  refine (Finset.card_equiv φ.toEquiv fun v ↦ ?_).symm
  simp [φ.outDegree_eq v, φ.inDegree_eq v]

/-- Digraph isomorphisms preserve `outDegSeq`. -/
theorem iso_outDegSeq_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : outDegSeq E = outDegSeq D := by
  rw [outDegSeq_eq_map_fst_degSeq, outDegSeq_eq_map_fst_degSeq, iso_degSeq_eq φ]

/-- Digraph isomorphisms preserve `inDegSeq`. -/
theorem iso_inDegSeq_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : inDegSeq E = inDegSeq D := by
  rw [inDegSeq_eq_map_snd_degSeq, inDegSeq_eq_map_snd_degSeq, iso_degSeq_eq φ]

/-- On an orientation `D` of a `d`-regular finite graph `G`, `degSeq D = degSeq D.reverse` if and
only if `outDegSeq D = inDegSeq D`. -/
theorem degSeq_reverse_eq_iff_outDegSeq_eq_inDegSeq [Fintype V] (D : Digraph V)
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hD : D.IsOrientationOf G)
    (hreg : ∀ v : V, G.degree v = d) :
    degSeq D = degSeq D.reverse ↔ outDegSeq D = inDegSeq D := by
  constructor
  · intro h
    have hmap := congrArg (Multiset.map Prod.fst) h
    rwa [← outDegSeq_eq_map_fst_degSeq, ← outDegSeq_eq_map_fst_degSeq, outDegSeq_reverse] at hmap
  · intro hout
    rw [degSeq_eq_iff_forall_count_eq]
    intro p
    rcases p with ⟨a, b⟩
    have hsum : ∀ v : V, D.outDegree v + D.inDegree v = d := fun v ↦
      (hD.outDegree_add_inDegree v).trans (hreg v)
    by_cases hab : a + b = d
    · have hleft : (degSeq D).count (a, b) = (outDegSeq D).count a := by
        rw [degSeq_count_eq, outDegSeq_count_eq]
        congr 1; ext v
        have hv := hsum v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
        exact ⟨fun ⟨h1, _⟩ ↦ h1, fun h1 ↦ ⟨h1, by omega⟩⟩
      have hright : (degSeq D.reverse).count (a, b) = (inDegSeq D).count a := by
        rw [degSeq_count_eq, inDegSeq_count_eq]
        congr 1; ext v
        have hv := hsum v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
          outDegree_reverse, inDegree_reverse]
        exact ⟨fun ⟨h1, _⟩ ↦ h1, fun h1 ↦ ⟨h1, by omega⟩⟩
      rw [hleft, hright, hout]
    · have h0L : (degSeq D).count (a, b) = 0 := by
        rw [degSeq_count_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _ hp
        have hv := hsum v
        rw [Prod.mk.injEq] at hp
        omega
      have h0R : (degSeq D.reverse).count (a, b) = 0 := by
        rw [degSeq_count_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _ hp
        have hv := hsum v
        rw [outDegree_reverse, inDegree_reverse, Prod.mk.injEq] at hp
        omega
      rw [h0L, h0R]

end DegreeSequences

/-! ### Section 2: The El Sahili–Ghazo Hanna Theorem -/

section MaxDegreeLeTwo

/-- **El Sahili–Ghazo Hanna theorem**: every orientation `D` of a finite simple graph `G` with
`G.maxDegree ≤ 2` satisfies `D.subdigraphCount T = D.reverse.subdigraphCount T` for every
finite tournament `T`. -/
theorem isOrientationOf_subdigraphCount_eq_of_maxDegree_le_two {V W : Type*} [Fintype V]
    [Finite W] {G : SimpleGraph V} [DecidableRel G.Adj] {D : Digraph V}
    (hD : D.IsOrientationOf G) (hΔ : G.maxDegree ≤ 2) {T : Digraph W} (hT : T.IsTournament) :
    D.subdigraphCount T = D.reverse.subdigraphCount T :=
  (hD.isConverseInvariant_of_maxDegree_le_two hΔ).subdigraphCount_eq hT

end MaxDegreeLeTwo

/-! ### Section 3: Converse Invariance on Regular Graphs -/

section RegularGraphTheorem

variable {V : Type*}

/-- If `D` is a converse-invariant orientation of a `d`-regular finite simple graph `G`, then
`outDegSeq D = inDegSeq D`. -/
theorem isConverseInvariant_outDegSeq_eq_inDegSeq_of_regular [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : Digraph V} {d : ℕ} (hci : D.IsConverseInvariant)
    (hD : D.IsOrientationOf G) (hreg : ∀ v : V, G.degree v = d) :
    outDegSeq D = inDegSeq D := by
  let P₁ : Polynomial ℤ := ∑ u : V, Polynomial.X ^ D.outDegree u
  let P₂ : Polynomial ℤ := ∑ u : V, Polynomial.X ^ D.inDegree u
  have hpoly_real : P₁.map (Int.castRingHom ℝ) = P₂.map (Int.castRingHom ℝ) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
    refine (Set.Ioi_infinite (0 : ℝ)).mono fun y hy ↦ ?_
    have hy0 : (0 : ℝ) < y := hy
    have hy1_pos : (0 : ℝ) < y + 1 := by linarith
    have hy1_ne : y + 1 ≠ 0 := ne_of_gt hy1_pos
    let x : ℝ := (y - 1) / (y + 1)
    let c : ℝ := 2 / (y + 1)
    have hc_ne : c ≠ 0 := div_ne_zero (by norm_num) hy1_ne
    have h1add : 1 + x = c * y := by
      dsimp only [x, c]
      field_simp
      ring
    have h1sub : 1 - x = c := by
      dsimp only [x, c]
      field_simp
      ring
    have heval := congrArg (Polynomial.aeval x) (isConverseInvariant_degSeqPoly_reverse_eq hci)
    rw [degSeqPoly_aeval, degSeqPoly_aeval] at heval
    have hLHS :
        (∑ u : V, (1 + x) ^ D.outDegree u * (1 - x) ^ D.inDegree u) =
          c ^ d * ∑ u : V, y ^ D.outDegree u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hdeg : D.outDegree u + D.inDegree u = d :=
        (hD.outDegree_add_inDegree u).trans (hreg u)
      rw [h1add, h1sub, mul_pow, mul_assoc, mul_comm (y ^ D.outDegree u), ← mul_assoc,
        ← pow_add, hdeg]
    have hRHS :
        (∑ u : V, (1 + x) ^ D.reverse.outDegree u * (1 - x) ^ D.reverse.inDegree u) =
          c ^ d * ∑ u : V, y ^ D.inDegree u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hdeg : D.inDegree u + D.outDegree u = d := by
        rw [add_comm]; exact (hD.outDegree_add_inDegree u).trans (hreg u)
      rw [outDegree_reverse, inDegree_reverse, h1add, h1sub, mul_pow, mul_assoc,
        mul_comm (y ^ D.inDegree u), ← mul_assoc, ← pow_add, hdeg]
    rw [hLHS, hRHS] at heval
    have hsum_eq := mul_left_cancel₀ (pow_ne_zero d hc_ne) heval
    change (P₁.map (Int.castRingHom ℝ)).eval y = (P₂.map (Int.castRingHom ℝ)).eval y
    rw [Polynomial.eval_map, Polynomial.eval_map,
      show Int.castRingHom ℝ = algebraMap ℤ ℝ from rfl, ← Polynomial.aeval_def,
      ← Polynomial.aeval_def]
    simpa [P₁, P₂, map_sum] using hsum_eq
  have hpoly : P₁ = P₂ :=
    Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective hpoly_real
  refine Multiset.ext.mpr fun i ↦ ?_
  rw [outDegSeq_count_eq, inDegSeq_count_eq]
  have hcoeff := congrArg (fun P : Polynomial ℤ ↦ P.coeff i) hpoly
  have hcoeff_out : P₁.coeff i = (#{u : V | D.outDegree u = i} : ℤ) := by
    dsimp only [P₁]
    rw [Polynomial.finsetSum_coeff]
    have hterm : ∀ u : V, (Polynomial.X ^ D.outDegree u : Polynomial ℤ).coeff i =
        if D.outDegree u = i then 1 else 0 := fun u ↦ by
      rw [Polynomial.coeff_X_pow]
      by_cases h : D.outDegree u = i
      · simp [h]
      · simp [h, Ne.symm h]
    simp_rw [hterm, Finset.sum_boole]
  have hcoeff_in : P₂.coeff i = (#{u : V | D.inDegree u = i} : ℤ) := by
    dsimp only [P₂]
    rw [Polynomial.finsetSum_coeff]
    have hterm : ∀ u : V, (Polynomial.X ^ D.inDegree u : Polynomial ℤ).coeff i =
        if D.inDegree u = i then 1 else 0 := fun u ↦ by
      rw [Polynomial.coeff_X_pow]
      by_cases h : D.inDegree u = i
      · simp [h]
      · simp [h, Ne.symm h]
    simp_rw [hterm, Finset.sum_boole]
  rw [hcoeff_out, hcoeff_in] at hcoeff
  exact_mod_cast hcoeff

/-- **Regular-graph degree-sequence symmetry**: if `D` is a converse-invariant orientation of a
`d`-regular finite simple graph `G`, then `degSeq D = degSeq D.reverse`. -/
theorem isConverseInvariant_degSeq_reverse_eq_of_regular [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : Digraph V} {d : ℕ} (hci : D.IsConverseInvariant)
    (hD : D.IsOrientationOf G) (hreg : ∀ v : V, G.degree v = d) :
    degSeq D = degSeq D.reverse :=
  (degSeq_reverse_eq_iff_outDegSeq_eq_inDegSeq D hD hreg).mpr
    (isConverseInvariant_outDegSeq_eq_inDegSeq_of_regular hci hD hreg)

/-- Contrapositive form: if `D` is an orientation of a `d`-regular finite simple graph `G` with
`degSeq D ≠ degSeq D.reverse`, then `D` is not converse invariant. -/
theorem isOrientationOf_not_isConverseInvariant_of_regular_degSeq_ne [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Digraph V} {d : ℕ}
    (hD : D.IsOrientationOf G) (hreg : ∀ v : V, G.degree v = d)
    (hdeg : degSeq D ≠ degSeq D.reverse) :
    ¬ D.IsConverseInvariant :=
  fun hci ↦ hdeg (isConverseInvariant_degSeq_reverse_eq_of_regular hci hD hreg)

/-- Tournament-separation form of the regular-graph theorem: if `D` is an orientation of a
`d`-regular finite simple graph `G` with `degSeq D ≠ degSeq D.reverse`, then there exists a
finite tournament `T` on `Fin n` with `D.subdigraphCount T ≠ D.reverse.subdigraphCount T`. -/
theorem isOrientationOf_exists_tournament_subdigraphCount_ne_of_regular_degSeq_ne [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Digraph V} {d : ℕ}
    (hD : D.IsOrientationOf G) (hreg : ∀ v : V, G.degree v = d)
    (hdeg : degSeq D ≠ degSeq D.reverse) :
    ∃ (n : ℕ) (T : Digraph (Fin n)),
      T.IsTournament ∧ D.subdigraphCount T ≠ D.reverse.subdigraphCount T := by
  have hnot := isOrientationOf_not_isConverseInvariant_of_regular_degSeq_ne hD hreg hdeg
  rw [isConverseInvariant_iff] at hnot
  push Not at hnot
  exact hnot inferInstance hD.isOriented

end RegularGraphTheorem

/-! ### Section 4: Non-Converse-Invariant Orientations for Connected Graphs with `Δ ≥ 3` -/

section ConnectedMaxDegreeAtLeastThree

private lemma exists_orientation_not_isConverseInvariant_of_isTree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) (hΔ : 3 ≤ G.maxDegree) :
    ∃ D : Digraph V, D.IsOrientationOf G ∧ ¬ D.IsConverseInvariant := by
  classical
  have hleaves : 3 ≤ G.leaves.card := isTree_three_le_card_leaves_of_three_le_maxDegree hT hΔ
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega) hleaves)
  have hdegu : G.degree u = 1 := SimpleGraph.mem_leaves_iff.mp hu
  obtain ⟨D, hD, hOB⟩ := isTree_exists_isOutBranching_of_root hT u
  refine ⟨D, hD, fun hci ↦ ?_⟩
  have hsum := isConverseInvariant_sum_two_pow_source_eq_sink hci
  rw [show {v : V | D.IsSource v} = ↑(Finset.univ.filter D.IsSource) by ext; simp,
    show {v : V | D.IsSink v} = ↑(Finset.univ.filter D.IsSink) by ext; simp,
    finsum_mem_coe_finset, finsum_mem_coe_finset] at hsum
  have hsrc_set : Finset.univ.filter D.IsSource = {u} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact hOB.isSource_iff
  have hLHS : ∑ v ∈ Finset.univ.filter D.IsSource, 2 ^ D.outDegree v = 2 := by
    rw [hsrc_set, Finset.sum_singleton, hOB.outDegree_root_eq hD, hdegu]
    norm_num
  let S : Finset V := G.leaves \ {u}
  have hS_sub : S ⊆ Finset.univ.filter D.IsSink := by
    intro v hv
    have hv_leaf : v ∈ G.leaves := (Finset.mem_sdiff.mp hv).1
    have hv_ne : v ≠ u := by
      simpa [Finset.mem_singleton] using (Finset.mem_sdiff.mp hv).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
    exact (hOB.isSink_iff_degree_eq_one hD hv_ne).mpr (SimpleGraph.mem_leaves_iff.mp hv_leaf)
  have hS_card : 2 ≤ S.card := by
    have hle : G.leaves.card ≤ S.card + 1 := by
      have hsub : G.leaves ⊆ insert u S := fun v hv ↦ by
        by_cases hvu : v = u
        · exact hvu ▸ Finset.mem_insert_self u S
        · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hv, by simp [hvu]⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le u S)
    omega
  have hS_sum : ∑ v ∈ S, 2 ^ D.inDegree v = 2 * S.card := by
    have hterm : ∀ v ∈ S, 2 ^ D.inDegree v = 2 := fun v hv ↦ by
      have hv_ne : v ≠ u := by
        simpa [Finset.mem_singleton] using (Finset.mem_sdiff.mp hv).2
      rw [hOB.inDegree_eq_one hv_ne]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have hRHS : 4 ≤ ∑ v ∈ Finset.univ.filter D.IsSink, 2 ^ D.inDegree v := by
    calc
      4 ≤ 2 * S.card := by omega
      _ = ∑ v ∈ S, 2 ^ D.inDegree v := hS_sum.symm
      _ ≤ ∑ v ∈ Finset.univ.filter D.IsSink, 2 ^ D.inDegree v :=
        Finset.sum_le_sum_of_subset hS_sub
  omega

private lemma exists_adj_mem_notMem_of_connected {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {S : Set V} (hne : S.Nonempty) (hnu : S ≠ Set.univ) :
    ∃ u ∈ S, ∃ v ∉ S, G.Adj u v := by
  obtain ⟨s, hs⟩ := hne
  obtain ⟨t, ht⟩ := Set.nonempty_compl.mpr hnu
  obtain ⟨p⟩ := hconn s t
  induction p with
  | nil => exact (ht hs).elim
  | @cons u w _ hadj _ ih =>
    by_cases hw : w ∈ S
    · exact ih hw ht
    · exact ⟨u, hs, w, hw, hadj⟩

private def cycleOrient {V : Type*} [Fintype V] (G : SimpleGraph V) (g : ℕ)
    (e : Fin (Fintype.card V) ≃ V) : Digraph (Fin (Fintype.card V)) where
  Adj i j := G.Adj (e i) (e j) ∧
    ((i.val = g - 1 ∧ j.val = 0) ∨ (i < j ∧ ¬ (i.val = 0 ∧ j.val = g - 1)))

private lemma cycleOrient_adj {V : Type*} [Fintype V] (G : SimpleGraph V) (g : ℕ)
    (e : Fin (Fintype.card V) ≃ V) (i j : Fin (Fintype.card V)) :
    (cycleOrient G g e).Adj i j ↔
      G.Adj (e i) (e j) ∧
        ((i.val = g - 1 ∧ j.val = 0) ∨ (i < j ∧ ¬ (i.val = 0 ∧ j.val = g - 1))) :=
  .rfl

private lemma isOrientationOf_cycleOrient_mapEquiv {V : Type*} [Fintype V]
    {G : SimpleGraph V} {g : ℕ} (hg : 3 ≤ g) (e : Fin (Fintype.card V) ≃ V) :
    ((cycleOrient G g e).mapEquiv e).IsOrientationOf G := by
  let dir : Fin (Fintype.card V) → Fin (Fintype.card V) → Prop := fun i j ↦
    (i.val = g - 1 ∧ j.val = 0) ∨ (i < j ∧ ¬ (i.val = 0 ∧ j.val = g - 1))
  have hdir_asym : ∀ i j : Fin (Fintype.card V), dir i j → ¬ dir j i := by
    intro i j hij hji
    rcases hij with ⟨hi, hj⟩ | ⟨hij_lt, hnot⟩ <;> rcases hji with ⟨hj', hi'⟩ | ⟨hji_lt, hnot'⟩
    · omega
    · exact hnot' ⟨hj, hi⟩
    · exact hnot ⟨hi', hj'⟩
    · exact lt_asymm hij_lt hji_lt
  have hdir_tot : ∀ i j : Fin (Fintype.card V), i ≠ j → dir i j ∨ dir j i := by
    intro i j hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · by_cases hw : i.val = 0 ∧ j.val = g - 1
      · exact .inr (.inl ⟨hw.2, hw.1⟩)
      · exact .inl (.inr ⟨hij, hw⟩)
    · by_cases hw : j.val = 0 ∧ i.val = g - 1
      · exact .inl (.inl ⟨hw.2, hw.1⟩)
      · exact .inr (.inr ⟨hji, hw⟩)
  rw [isOrientationOf_iff]
  refine ⟨fun u v huv hvu ↦ ?_, ?_⟩
  · rw [mapEquiv_adj, cycleOrient_adj] at huv hvu
    exact hdir_asym _ _ huv.2 hvu.2
  · ext u v
    simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, mapEquiv_adj, cycleOrient_adj]
    constructor
    · rintro ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩
      · simpa using h
      · simpa using h.symm
    · intro huv
      refine ⟨huv.ne, ?_⟩
      have hne : e.symm u ≠ e.symm v := e.symm.injective.ne huv.ne
      have huv' : G.Adj (e (e.symm u)) (e (e.symm v)) := by simpa using huv
      rcases hdir_tot (e.symm u) (e.symm v) hne with h1 | h2
      · exact .inl ⟨huv', h1⟩
      · exact .inr ⟨huv'.symm, h2⟩

private lemma cycleOrient_containsCopy_dijoin {V : Type*} [Fintype V] {G : SimpleGraph V}
    {g : ℕ} (hg : 3 ≤ g) (hlt : g < Fintype.card V) (e : Fin (Fintype.card V) ≃ V)
    (hadj_cyc : ∀ i j : Fin g,
      G.Adj (e (Fin.castLE hlt.le i)) (e (Fin.castLE hlt.le j)) ↔
        (j.val = i.val + 1 ∨ i.val = j.val + 1 ∨
          (i.val = 0 ∧ j.val = g - 1) ∨ (j.val = 0 ∧ i.val = g - 1))) :
    (cycleOrient G g e).ContainsCopy
      ((strongTournamentFin g).dijoin (ofLinearOrder (inferInstance :
        LinearOrder (Fin (Fintype.card V - g))))) := by
  let fFun : Fin (Fintype.card V) → Fin g ⊕ Fin (Fintype.card V - g) := fun k ↦
    if hk : k.val < g then .inl ⟨k.val, hk⟩ else .inr ⟨k.val - g, by omega⟩
  have hf_inj : Injective fFun := by
    intro a b hab
    by_cases ha : a.val < g <;> by_cases hb : b.val < g
    · simp only [fFun, ha, hb, ↓reduceDIte, Sum.inl.injEq, Fin.ext_iff] at hab
      exact Fin.ext hab
    · simp [fFun, ha, hb] at hab
    · simp [fFun, ha, hb] at hab
    · simp only [fFun, ha, hb, ↓reduceDIte, Sum.inr.injEq, Fin.ext_iff] at hab
      exact Fin.ext (by omega)
  refine ⟨⟨⟨fFun, fun {a b} hab ↦ ?_⟩, hf_inj⟩⟩
  rw [cycleOrient_adj] at hab
  obtain ⟨hadjG, hdir⟩ := hab
  by_cases ha : a.val < g <;> by_cases hb : b.val < g
  · simp only [fFun, ha, hb, ↓reduceDIte]
    rw [dijoin_adj_inl_inl, strongTournamentFin_adj]
    let ia : Fin g := ⟨a.val, ha⟩
    let ib : Fin g := ⟨b.val, hb⟩
    have hadj_ab : G.Adj (e (Fin.castLE hlt.le ia)) (e (Fin.castLE hlt.le ib)) := by
      simpa [ia, ib] using hadjG
    rcases (hadj_cyc ia ib).mp hadj_ab with h1 | h2 | ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact .inl h1.symm
    · rcases hdir with ⟨ha_g, hb_0⟩ | ⟨hab_lt, _⟩
      · dsimp only [ia, ib] at h2; omega
      · have hab_val : a.val < b.val := Fin.lt_def.mp hab_lt
        dsimp only [ia, ib] at h2; omega
    · rcases hdir with ⟨ha_g, hb_0⟩ | ⟨_, hnot⟩
      · dsimp only [ia, ib] at h3 h4; omega
      · exfalso; exact hnot ⟨h3, h4⟩
    · exact .inr (by dsimp only [ia, ib] at h3 h4 ⊢; omega)
  · simp only [fFun, ha, hb, ↓reduceDIte, dijoin_adj_inl_inr]
  · exfalso
    rcases hdir with ⟨ha_g, _⟩ | ⟨hab_lt, _⟩
    · omega
    · exact absurd (lt_trans (Fin.lt_def.mp hab_lt) hb) ha
  · simp only [fFun, ha, hb, ↓reduceDIte, dijoin_adj_inr_inr, ofLinearOrder_adj, Fin.lt_def]
    rcases hdir with ⟨ha_g, _⟩ | ⟨hab_lt, _⟩
    · omega
    · have hab_val : a.val < b.val := Fin.lt_def.mp hab_lt
      omega

private lemma cycleOrient_reverse_not_containsCopy_dijoin {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) {g : ℕ} (hg : 3 ≤ g) (hlt : g < Fintype.card V)
    (e : Fin (Fintype.card V) ≃ V)
    (hadj_cyc : ∀ i j : Fin g,
      G.Adj (e (Fin.castLE hlt.le i)) (e (Fin.castLE hlt.le j)) ↔
        (j.val = i.val + 1 ∨ i.val = j.val + 1 ∨
          (i.val = 0 ∧ j.val = g - 1) ∨ (j.val = 0 ∧ i.val = g - 1))) :
    ¬ (cycleOrient G g e).reverse.ContainsCopy
      ((strongTournamentFin g).dijoin (ofLinearOrder (inferInstance :
        LinearOrder (Fin (Fintype.card V - g))))) := by
  classical
  rintro ⟨φ⟩
  let step : Fin g → Fin g := fun i ↦
    if h0 : i.val = 0 then ⟨g - 1, by omega⟩ else ⟨i.val - 1, by omega⟩
  have hadj_step : ∀ i : Fin g,
      (cycleOrient G g e).reverse.Adj (Fin.castLE hlt.le i) (Fin.castLE hlt.le (step i)) := by
    intro i
    rw [reverse_adj, cycleOrient_adj]
    by_cases h0 : i.val = 0
    · have hstep : step i = ⟨g - 1, by omega⟩ := by simp [step, h0]
      rw [hstep]
      refine ⟨(hadj_cyc ⟨g - 1, by omega⟩ i).mpr (.inr (.inr (.inr ⟨h0, rfl⟩))), .inl ⟨rfl, h0⟩⟩
    · have hstep : step i = ⟨i.val - 1, by omega⟩ := by simp [step, h0]
      rw [hstep]
      have hi_eq : i.val = (⟨i.val - 1, by omega⟩ : Fin g).val + 1 := by dsimp; omega
      refine ⟨(hadj_cyc ⟨i.val - 1, by omega⟩ i).mpr (.inl hi_eq), .inr ⟨?_, ?_⟩⟩
      · exact Fin.lt_def.mpr (by dsimp; omega)
      · rintro ⟨hi1, hi_g⟩; dsimp at hi1 hi_g; omega
  have hcycle_inl : ∀ i : Fin g, ∃ u : Fin g, φ (Fin.castLE hlt.le i) = .inl u := by
    by_contra hno
    push Not at hno
    let s : Finset (Fin (Fintype.card V - g)) :=
      Finset.univ.filter fun w ↦ ∃ i : Fin g, φ (Fin.castLE hlt.le i) = .inr w
    have hs_ne : s.Nonempty := by
      obtain ⟨i₀, hi₀⟩ := hno
      cases hφ : φ (Fin.castLE hlt.le i₀) with
      | inl u => exact (hi₀ u hφ).elim
      | inr w => exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, ⟨i₀, hφ⟩⟩⟩
    let wMax : Fin (Fintype.card V - g) := s.max' hs_ne
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp (s.max'_mem hs_ne)).2
    have hT_adj := φ.map_adj (hadj_step i)
    rw [hi] at hT_adj
    cases hnext : φ (Fin.castLE hlt.le (step i)) with
    | inl u =>
      rw [hnext, dijoin_adj_inr_inl] at hT_adj
      exact hT_adj
    | inr w' =>
      rw [hnext, dijoin_adj_inr_inr, ofLinearOrder_adj] at hT_adj
      have hw'_mem : w' ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ w', ⟨step i, hnext⟩⟩
      exact lt_irrefl wMax (lt_of_lt_of_le hT_adj (s.le_max' w' hw'_mem))
  let ψ : Fin g → Fin g := fun i ↦ (hcycle_inl i).choose
  have hψ_eq : ∀ i : Fin g, φ (Fin.castLE hlt.le i) = .inl (ψ i) :=
    fun i ↦ (hcycle_inl i).choose_spec
  have hψ_inj : Injective ψ := fun i₁ i₂ h ↦ by
    have hφ_eq : φ (Fin.castLE hlt.le i₁) = φ (Fin.castLE hlt.le i₂) := by
      rw [hψ_eq i₁, hψ_eq i₂, h]
    exact Fin.ext (Fin.val_castLE hlt.le i₁ ▸ Fin.val_castLE hlt.le i₂ ▸
      congrArg Fin.val (φ.injective hφ_eq))
  have hψ_surj : Surjective ψ := Finite.injective_iff_surjective.mp hψ_inj
  have hout_inr : ∀ k : Fin (Fintype.card V), g ≤ k.val →
      ∃ w : Fin (Fintype.card V - g), φ k = .inr w := by
    intro k hk
    cases hφ : φ k with
    | inr w => exact ⟨w, rfl⟩
    | inl u =>
      exfalso
      obtain ⟨i, rfl⟩ := hψ_surj u
      have hkeq : k = Fin.castLE hlt.le i := φ.injective (hφ.trans (hψ_eq i).symm)
      have hlt_k : k.val < g := hkeq ▸ i.isLt
      omega
  let S : Set V := {v : V | (e.symm v).val < g}
  have hS_ne : S.Nonempty := ⟨e ⟨0, by omega⟩, by simp [S]; omega⟩
  have hS_nu : S ≠ Set.univ := fun h ↦ by
    have hmem : e ⟨g, hlt⟩ ∈ S := h ▸ Set.mem_univ _
    simp [S] at hmem
  obtain ⟨a, ha, b, hb, hab⟩ := exists_adj_mem_notMem_of_connected hconn hS_ne hS_nu
  let ka : Fin (Fintype.card V) := e.symm a
  let kb : Fin (Fintype.card V) := e.symm b
  have hka : ka.val < g := ha
  have hkb : g ≤ kb.val := Nat.le_of_not_lt hb
  have hD₀_ab : (cycleOrient G g e).Adj ka kb := by
    rw [cycleOrient_adj]
    refine ⟨by simpa [ka, kb] using hab, .inr ⟨Fin.lt_def.mpr (by omega), ?_⟩⟩
    rintro ⟨_, hkb_g⟩
    omega
  have hT_ba := φ.map_adj ((reverse_adj (cycleOrient G g e) kb ka).mpr hD₀_ab)
  obtain ⟨w, hw⟩ := hout_inr kb hkb
  obtain ⟨u, hu⟩ := hcycle_inl ⟨ka.val, hka⟩
  have hka_cast : Fin.castLE hlt.le ⟨ka.val, hka⟩ = ka := Fin.ext rfl
  rw [hw, ← hka_cast, hu, dijoin_adj_inr_inl] at hT_ba
  exact hT_ba

private lemma exists_orientation_not_isConverseInvariant_of_not_isAcyclic {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hcyc : ¬ G.IsAcyclic)
    (hΔ : 3 ≤ G.maxDegree) :
    ∃ D : Digraph V, D.IsOrientationOf G ∧ ¬ D.IsConverseInvariant := by
  obtain ⟨g, hg, hlt, e, hadj_cyc⟩ := exists_shortest_isCycle_equiv hcyc hΔ
  let D₀ := cycleOrient G g e
  let D : Digraph V := D₀.mapEquiv e
  let T := (strongTournamentFin g).dijoin
    (ofLinearOrder (inferInstance : LinearOrder (Fin (Fintype.card V - g))))
  have hT : T.IsTournament :=
    (isTournament_strongTournamentFin g).dijoin (isTournament_ofLinearOrder _)
  have hpos : 0 < D.subdigraphCount T := by
    rw [subdigraphCount_pos_iff_containsCopy, ← (D₀.isoMapEquiv e).containsCopy_iff_left]
    exact cycleOrient_containsCopy_dijoin hg hlt e hadj_cyc
  have hzero : D.reverse.subdigraphCount T = 0 := by
    by_contra hnz
    have hpos_rev : 0 < D.reverse.subdigraphCount T := Nat.pos_of_ne_zero hnz
    rw [subdigraphCount_pos_iff_containsCopy,
      ← (D₀.isoMapEquiv e).reverse.containsCopy_iff_left] at hpos_rev
    exact cycleOrient_reverse_not_containsCopy_dijoin hconn hg hlt e hadj_cyc hpos_rev
  refine ⟨D, isOrientationOf_cycleOrient_mapEquiv hg e, fun hci ↦ ?_⟩
  have heq := hci.subdigraphCount_eq hT
  omega

/-- Every connected finite simple graph `G` with `3 ≤ G.maxDegree` admits an orientation `D`
that is not converse invariant. -/
theorem exists_orientation_not_isConverseInvariant_of_connected_three_le_maxDegree
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : 3 ≤ G.maxDegree) :
    ∃ D : Digraph V, D.IsOrientationOf G ∧ ¬ D.IsConverseInvariant := by
  by_cases hacyc : G.IsAcyclic
  · exact exists_orientation_not_isConverseInvariant_of_isTree ⟨hconn, hacyc⟩ hΔ
  · exact exists_orientation_not_isConverseInvariant_of_not_isAcyclic hconn hacyc hΔ

/-- Tournament-separation form for connected graphs of maximum degree at least `3`: every
connected finite simple graph `G` with `3 ≤ G.maxDegree` admits an orientation `D` and a finite
tournament `T` on `Fin n` with `D.subdigraphCount T ≠ D.reverse.subdigraphCount T`. -/
theorem exists_orientation_subdigraphCount_ne_of_connected_three_le_maxDegree
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : 3 ≤ G.maxDegree) :
    ∃ D : Digraph V, D.IsOrientationOf G ∧
      ∃ (n : ℕ) (T : Digraph (Fin n)),
        T.IsTournament ∧ D.subdigraphCount T ≠ D.reverse.subdigraphCount T := by
  obtain ⟨D, hD, hnot⟩ :=
    exists_orientation_not_isConverseInvariant_of_connected_three_le_maxDegree hconn hΔ
  rw [isConverseInvariant_iff] at hnot
  push Not at hnot
  exact ⟨D, hD, hnot inferInstance hD.isOriented⟩

end ConnectedMaxDegreeAtLeastThree

/-! ### Section 5: Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Joint non-vacuity witness for the regular-graph theorem on `G = (⊤ : SimpleGraph (Fin 4))`:
`0 < 3`, `G` is `3`-regular, and `D` (the `Fin 4` transport of
`cycTournamentFinThree.dijoin (⊥ : Digraph Unit)`) is an orientation of `G` with
`degSeq D ≠ degSeq D.reverse`, `¬ D.IsConverseInvariant`, and
`D.subdigraphCount D ≠ D.reverse.subdigraphCount D`. -/
theorem exists_isOrientationOf_regular_degSeq_ne_witness :
    let G : SimpleGraph (Fin 4) := ⊤
    ∃ D : Digraph (Fin 4), 0 < 3 ∧ (∀ v : Fin 4, G.degree v = 3) ∧
      D.IsOrientationOf G ∧ D.IsTournament ∧ degSeq D ≠ degSeq D.reverse ∧
      ¬ D.IsConverseInvariant ∧ D.subdigraphCount D ≠ D.reverse.subdigraphCount D := by
  intro G
  let D₀ : Digraph (Fin 3 ⊕ Unit) := cycTournamentFinThree.dijoin (⊥ : Digraph Unit)
  have hbotT : (⊥ : Digraph Unit).IsTournament := by
    rw [isTournament_iff_isLoopless_and_forall_ne]
    exact ⟨isLoopless_bot, fun a b hne ↦ absurd (Subsingleton.elim a b) hne⟩
  have hD₀T : D₀.IsTournament := isTournament_cycTournamentFinThree.dijoin hbotT
  have hout_inr : D₀.outDegree (.inr ()) = 0 :=
    outDegree_eq_zero_iff.mpr fun x ↦ by
      rcases x with i | ⟨⟩
      · exact (dijoin_adj_inr_inl _ _ () i).mp
      · exact fun h ↦ (dijoin_adj_inr_inr _ _ () ()).mp h
  have hin_inr : D₀.inDegree (.inr ()) = 3 := by
    have hsum := hD₀T.outDegree_add_inDegree (.inr ())
    rw [hout_inr, zero_add, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at hsum
    exact hsum
  have hin_inl_pos : ∀ i : Fin 3, 0 < D₀.inDegree (.inl i) := fun i ↦ by
    refine inDegree_pos_iff.mpr ?_
    fin_cases i
    · exact ⟨.inl 2, by simp [D₀]⟩
    · exact ⟨.inl 0, by simp [D₀]⟩
    · exact ⟨.inl 1, by simp [D₀]⟩
  have hout_le : ∀ x : Fin 3 ⊕ Unit, D₀.outDegree x ≤ 2 := by
    rintro (i | ⟨⟩)
    · have hsum := hD₀T.outDegree_add_inDegree (.inl i)
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at hsum
      have hpos := hin_inl_pos i
      omega
    · rw [hout_inr]; decide
  have hdeg₀_ne : degSeq D₀ ≠ degSeq D₀.reverse := by
    intro heq
    have hc := congrArg (fun M : Multiset (ℕ × ℕ) ↦ M.count (0, 3)) heq
    rw [degSeq_count_eq, degSeq_count_eq] at hc
    have hmem : (.inr () : Fin 3 ⊕ Unit) ∈ Finset.univ.filter
        (fun x ↦ (D₀.outDegree x, D₀.inDegree x) = (0, 3)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext hout_inr hin_inr⟩
    have hpos : 0 < #{x : Fin 3 ⊕ Unit | (D₀.outDegree x, D₀.inDegree x) = (0, 3)} :=
      Finset.card_pos.mpr ⟨.inr (), hmem⟩
    have h0 : #{x : Fin 3 ⊕ Unit | (D₀.reverse.outDegree x, D₀.reverse.inDegree x) = (0, 3)} =
        0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hx
      rw [outDegree_reverse, inDegree_reverse, Prod.mk.injEq] at hx
      have hxle := hout_le x
      omega
    omega
  have hsub₀_ne : D₀.subdigraphCount D₀ ≠ D₀.reverse.subdigraphCount D₀ := by
    have hpos : 0 < D₀.subdigraphCount D₀ :=
      (subdigraphCount_pos_iff_containsCopy D₀ D₀).mpr (ContainsCopy.refl D₀)
    have hzero : D₀.reverse.subdigraphCount D₀ = 0 := by
      by_contra hnz
      obtain ⟨f⟩ := (subdigraphCount_pos_iff_containsCopy D₀.reverse D₀).mp
        (Nat.pos_of_ne_zero hnz)
      have hle := f.outDegree_le (.inr ())
      rw [outDegree_reverse, hin_inr] at hle
      have hxle := hout_le (f (.inr ()))
      omega
    omega
  let e : Fin 3 ⊕ Unit ≃ Fin 4 :=
    { toFun := Sum.elim Fin.castSucc (fun _ ↦ 3)
      invFun := fun i ↦ if h : i.val < 3 then .inl ⟨i.val, h⟩ else .inr ()
      left_inv := by
        rintro (i | ⟨⟩)
        · simp [i.isLt]
        · simp
      right_inv := fun i ↦ by
        by_cases h : i.val < 3
        · simp [h]
        · have hi : i = 3 := Fin.ext (by have := i.isLt; omega)
          subst hi; simp }
  let D : Digraph (Fin 4) := D₀.mapEquiv e
  let φ : D₀.Iso D := D₀.isoMapEquiv e
  have hDT : D.IsTournament := φ.isTournament_iff.mp hD₀T
  have hD : D.IsOrientationOf G := hDT.isOrientationOf_top
  have hreg : ∀ v : Fin 4, G.degree v = 3 := fun v ↦ by simp [G]
  have hdeg_ne : degSeq D ≠ degSeq D.reverse := by
    rw [iso_degSeq_eq φ, iso_degSeq_eq φ.reverse]
    exact hdeg₀_ne
  have hsub_ne : D.subdigraphCount D ≠ D.reverse.subdigraphCount D := by
    have h1 : D₀.subdigraphCount D₀ = D.subdigraphCount D :=
      (φ.subdigraphCount_eq_right D₀).trans (φ.subdigraphCount_eq_left D)
    have h2 : D₀.reverse.subdigraphCount D₀ = D.reverse.subdigraphCount D :=
      (φ.subdigraphCount_eq_right D₀.reverse).trans (φ.reverse.subdigraphCount_eq_left D)
    rw [← h1, ← h2]
    exact hsub₀_ne
  exact ⟨D, by decide, hreg, hD, hDT, hdeg_ne,
    isOrientationOf_not_isConverseInvariant_of_regular_degSeq_ne hD hreg hdeg_ne, hsub_ne⟩

/-- Joint non-vacuity witness on `SimpleGraph.starGraph (none : Option (Fin 3))` for the
acyclic branch of non-converse-invariant orientations when `3 ≤ G.maxDegree`. -/
theorem exists_orientation_not_isConverseInvariant_starGraph_witness :
    let G : SimpleGraph (Option (Fin 3)) := SimpleGraph.starGraph none
    G.Connected ∧ G.IsAcyclic ∧ 3 ≤ G.maxDegree ∧
      (∃ D : Digraph (Option (Fin 3)), D.IsOrientationOf G ∧ ¬ D.IsConverseInvariant) ∧
      ∃ D : Digraph (Option (Fin 3)), D.IsOrientationOf G ∧
        ∃ (n : ℕ) (T : Digraph (Fin n)),
          T.IsTournament ∧ D.subdigraphCount T ≠ D.reverse.subdigraphCount T := by
  intro G
  have hT : G.IsTree := SimpleGraph.isTree_starGraph none
  have hdeg : G.degree none = 3 := by
    rw [SimpleGraph.degree_starGraph_center, Fintype.card_option, Fintype.card_fin]
  have hΔ : 3 ≤ G.maxDegree := (le_of_eq hdeg.symm).trans (G.degree_le_maxDegree none)
  exact ⟨hT.connected, hT.isAcyclic, hΔ,
    exists_orientation_not_isConverseInvariant_of_connected_three_le_maxDegree hT.connected hΔ,
    exists_orientation_subdigraphCount_ne_of_connected_three_le_maxDegree hT.connected hΔ⟩

/-- Joint non-vacuity witness on `⊤ : SimpleGraph (Fin 4)` for the cyclic branch of
non-converse-invariant orientations when `3 ≤ G.maxDegree`. -/
theorem exists_orientation_not_isConverseInvariant_complete_four_witness :
    let G : SimpleGraph (Fin 4) := ⊤
    G.Connected ∧ ¬ G.IsAcyclic ∧ 3 ≤ G.maxDegree ∧
      (∃ D : Digraph (Fin 4), D.IsOrientationOf G ∧ ¬ D.IsConverseInvariant) ∧
      ∃ D : Digraph (Fin 4), D.IsOrientationOf G ∧
        ∃ (n : ℕ) (T : Digraph (Fin n)),
          T.IsTournament ∧ D.subdigraphCount T ≠ D.reverse.subdigraphCount T := by
  intro G
  have hconn : G.Connected := SimpleGraph.connected_top
  obtain ⟨hcyc, hΔ⟩ := exists_shortest_isCycle_equiv_complete_four
  exact ⟨hconn, hcyc, hΔ,
    exists_orientation_not_isConverseInvariant_of_connected_three_le_maxDegree hconn hΔ,
    exists_orientation_subdigraphCount_ne_of_connected_three_le_maxDegree hconn hΔ⟩

end NonVacuityWitnesses

end Papers.arxiv_2407_17051
