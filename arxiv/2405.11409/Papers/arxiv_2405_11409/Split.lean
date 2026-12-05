module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Chahua, Juan Gutierrez, "On Tuza's
   Conjecture in Dense Graphs", arXiv:2405.11409v1, https://arxiv.org/abs/2405.11409v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11409.Defs
public import Papers.arxiv_2405_11409.PackingExtension
public import Papers.arxiv_2405_11409.CompletePacking
public import Papers.arxiv_2405_11409.MaxCutBound

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tuza's Conjecture for Dense Split Graphs

Formalization of Section 2 (`split2.tex`) from Luis Chahua and Juan Gutiérrez, *On Tuza's
Conjecture in Dense Graphs* (`arXiv:2405.11409`), proved under standard Lean axioms on
`SimpleGraph`:

- **Proposition 6** (`\label{prop:prop3}`): lower bound
  `(#K - 1) * min #S #K ≤ 2 * #P` (`((#K : ℝ) - 1) / 2 * min (#S : ℝ) (#K : ℝ) ≤ (#P : ℝ)`)
  for an edge-disjoint triangle packing `P` of cross-triangles in a complete split graph `(K, S)`,
  together with the `K₃` counterexample (`not_prop6_exact_k3`) showing that exact equality fails
  when `(#K - 1) / 2 * min #S #K = 1 / 2 ∉ ℕ`.
- **Corollary 8** (`\label{cor:nu(G)geqTGnu(K_n)n3}`): Győri's averaging lower bound
  `G.triangleCount * (⊤ : SimpleGraph V).maxEdgeDisjointTriangles ≤ (Fintype.card V).choose 3 *
  G.maxEdgeDisjointTriangles`.
- **Corollary 9** (`\label{cor:corollary2}`): split-graph cross-triangle packing bound
  `#(splitCrossTriangles G K S) ≤ max #S #K * G.maxEdgeDisjointTriangles`.
- **Theorem 5** (`\label{teorema:dense-split}`): every finite split graph `G` with minimum degree
  `δ(G) ≥ 3 * n / 5` satisfies Tuza's bound `τ(G) ≤ 2 * ν(G)` (`satisfiesTuzaBound_dense_split`
  and `satisfiesTuzaBound_dense_split_of_isSplit`), proved unconditionally under standard Lean
  axioms across `n ≤ 4`, `5 ≤ n ≤ 8` (via Proposition 7, Corollary 8, and Proposition 10), and
  `n ≥ 9`.

## Main declarations

- `Papers.arxiv_2405_11409.exists_packing_complete_split`,
  `Papers.arxiv_2405_11409.exists_packing_complete_split_real`,
  `Papers.arxiv_2405_11409.not_prop6_exact_k3`
- `Papers.arxiv_2405_11409.choose_three_mul_maxEdgeDisjointTriangles_ge`,
  `Papers.arxiv_2405_11409.div_choose_three_le_maxEdgeDisjointTriangles`
- `Papers.arxiv_2405_11409.splitCrossTriangles`,
  `Papers.arxiv_2405_11409.card_splitCrossTriangles_eq`,
  `Papers.arxiv_2405_11409.card_edgeFinset_of_isSplitGraphPartition`,
  `Papers.arxiv_2405_11409.triangleCount_of_isSplitGraphPartition`,
  `Papers.arxiv_2405_11409.max_card_mul_maxEdgeDisjointTriangles_ge_splitCrossTriangles`,
  `Papers.arxiv_2405_11409.div_max_card_le_maxEdgeDisjointTriangles_of_isSplitGraphPartition`
- `Papers.arxiv_2405_11409.satisfiesTuzaBound_dense_split`,
  `Papers.arxiv_2405_11409.satisfiesTuzaBound_dense_split_of_isSplit`

## Source correspondence

- `\label{prop:prop3}` (`split2.tex`, lines 9–26): `exists_packing_complete_split`,
  `exists_packing_complete_split_real`, `not_prop6_exact_k3`.
- `\label{cor:nu(G)geqTGnu(K_n)n3}` (`split2.tex`, lines 48–53):
  `choose_three_mul_maxEdgeDisjointTriangles_ge`, `div_choose_three_le_maxEdgeDisjointTriangles`.
- `\label{cor:corollary2}` (`split2.tex`, lines 55–64): `splitCrossTriangles`,
  `max_card_mul_maxEdgeDisjointTriangles_ge_splitCrossTriangles`,
  `div_max_card_le_maxEdgeDisjointTriangles_of_isSplitGraphPartition`.
- `\label{teorema:dense-split}` (`split2.tex`, lines 3–5, 77–153):
  `satisfiesTuzaBound_dense_split`, `satisfiesTuzaBound_dense_split_of_isSplit`.
-/

public section

open Finset

namespace Papers.arxiv_2405_11409

private lemma two_mul_choose_two_nat (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel']
  rcases Nat.even_mul_pred_self m with ⟨q, hq⟩
  exact ⟨q, by omega⟩

private lemma six_mul_choose_three_nat (m : ℕ) : 6 * m.choose 3 = m * (m - 1) * (m - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose m 3
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one] at h
  norm_num [Nat.factorial] at h
  linarith

/-! ### Complete split graph packing lower bound (Proposition 6) and exact-size counterexample -/

section PropositionSix

private lemma card_edgeFinset_induce_clique {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {K : Finset V} (hK : G.IsClique (K : Set V)) :
    #(G.induce (K : Set V)).edgeFinset = (#K).choose 2 := by
  classical
  have htop : G.induce (K : Set V) = (⊤ : SimpleGraph (K : Set V)) := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [SimpleGraph.induce_adj, SimpleGraph.top_adj, ne_eq, Subtype.mk.injEq]
    exact ⟨fun hadj ↦ hadj.ne, fun hne ↦ hK hu hv hne⟩
  have hsum : ∑ v : (K : Set V), (G.induce (K : Set V)).degree v =
      2 * #(G.induce (K : Set V)).edgeFinset := by
    convert (G.induce (K : Set V)).sum_degrees_eq_twice_card_edges
  have hcardK : Fintype.card (K : Set V) = #K := by convert Fintype.card_coe K
  have hdeg : ∀ v : (K : Set V), (G.induce (K : Set V)).degree v = #K - 1 := fun v ↦ by
    rw [SimpleGraph.degree, show (G.induce (K : Set V)).neighborFinset v = Finset.univ.erase v by
      ext w; simp [htop, eq_comm], Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, hcardK]
  simp only [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  rw [hcardK] at hsum
  have h2c := two_mul_choose_two_nat #K
  omega

/-- **Proposition 6 (`\label{prop:prop3}`, `split2.tex:9-26`), integer form**: in any complete
split graph `(K, S)`, there exists an edge-disjoint triangle packing `P` whose triangles all have
`2` vertices in `K` and `1` vertex in `S`, with `(#K - 1) * min #S #K ≤ 2 * #P`. -/
theorem exists_packing_complete_split {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {K S : Finset V}
    (hKS : IsCompleteSplitGraphPartition G K S) :
    ∃ P : Finset (Finset V), G.IsEdgeDisjointTriangleFamily P ∧
      (∀ t ∈ P, #(t ∩ K) = 2 ∧ #(t ∩ S) = 1) ∧
      (#K - 1) * min #S #K ≤ 2 * #P := by
  classical
  obtain ⟨hsplit, hcross⟩ := isCompleteSplitGraphPartition_iff.mp hKS
  obtain ⟨hdisj, hunion, hK, _⟩ := isSplitGraphPartition_iff.mp hsplit
  let G' := G.induce (K : Set V)
  obtain ⟨P, hP, hparts, hmul⟩ :=
    exists_packing_of_complete_bipartite_join_mul G hdisj hunion hcross
  refine ⟨P, hP, hparts, ?_⟩
  have hE : #G'.edgeFinset = (#K).choose 2 := by convert card_edgeFinset_induce_clique G hK
  have h2E : 2 * #G'.edgeFinset = #K * (#K - 1) := by rw [hE, two_mul_choose_two_nat]
  rcases Nat.lt_or_ge #K 2 with hk2 | hk2
  · have hsub : #K - 1 = 0 := by omega
    simp [hsub]
  · have hcardK : Fintype.card (K : Set V) = #K := by convert Fintype.card_coe K
    have hmax_le : G'.maxDegree ≤ #K - 1 := by
      refine G'.maxDegree_le_of_forall_degree_le (#K - 1) fun v ↦ ?_
      have hlt := G'.degree_lt_card_verts v
      omega
    have hchi_le : chromaticIndex G' ≤ #K :=
      (chromaticIndex_le_maxDegree_add_one G').trans (by omega)
    have hchi_pos : 0 < chromaticIndex G' := by
      by_contra! h0
      have hbot : G' = ⊥ := (chromaticIndex_eq_zero_iff G').mp (Nat.eq_zero_of_le_zero h0)
      have he0 : #G'.edgeFinset = 0 := by simp [hbot]
      rw [he0, mul_zero] at h2E
      obtain ⟨m, hm⟩ : ∃ m, #K = m + 2 := ⟨#K - 2, by omega⟩
      rw [hm] at h2E
      have h0' : (m + 2) * (m + 1) = 0 := by
        simpa [show m + 2 - 1 = m + 1 by omega] using h2E.symm
      rcases Nat.mul_eq_zero.mp h0' with h | h <;> omega
    rcases le_total (chromaticIndex G') #S with hle | hge
    · rw [Nat.min_eq_left hle, mul_comm #P _] at hmul
      have hEP : #G'.edgeFinset ≤ #P := Nat.le_of_mul_le_mul_left hmul hchi_pos
      calc (#K - 1) * min #S #K ≤ (#K - 1) * #K := Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
        _ = 2 * #G'.edgeFinset := by rw [h2E, mul_comm]
        _ ≤ 2 * #P := Nat.mul_le_mul_left 2 hEP
    · have hmin_S : min #S #K = #S := Nat.min_eq_left (hge.trans hchi_le)
      rw [Nat.min_eq_right hge] at hmul
      have hK_pos : 0 < #K := by omega
      have hmul_K : #K * ((#K - 1) * #S) ≤ #K * (2 * #P) := by
        calc #K * ((#K - 1) * #S) = #S * (#K * (#K - 1)) := by ring
          _ = 2 * (#S * #G'.edgeFinset) := by rw [← h2E]; ring
          _ ≤ 2 * (#P * chromaticIndex G') := Nat.mul_le_mul_left 2 hmul
          _ ≤ 2 * (#P * #K) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left #P hchi_le)
          _ = #K * (2 * #P) := by ring
      rw [hmin_S]
      exact Nat.le_of_mul_le_mul_left hmul_K hK_pos

/-- **Proposition 6 (`\label{prop:prop3}`, `split2.tex:9-26`), real form**: in any complete
split graph `(K, S)`, there exists an edge-disjoint triangle packing `P` whose triangles all have
`2` vertices in `K` and `1` vertex in `S`, with
`((#K : ℝ) - 1) / 2 * min (#S : ℝ) (#K : ℝ) ≤ (#P : ℝ)`. -/
theorem exists_packing_complete_split_real {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {K S : Finset V}
    (hKS : IsCompleteSplitGraphPartition G K S) :
    ∃ P : Finset (Finset V), G.IsEdgeDisjointTriangleFamily P ∧
      (∀ t ∈ P, #(t ∩ K) = 2 ∧ #(t ∩ S) = 1) ∧
      ((#K : ℝ) - 1) / 2 * min (#S : ℝ) (#K : ℝ) ≤ (#P : ℝ) := by
  obtain ⟨P, hP, hparts, hmul⟩ := exists_packing_complete_split G hKS
  refine ⟨P, hP, hparts, ?_⟩
  rcases Nat.eq_zero_or_pos #K with hk0 | hk_pos
  · simp [hk0]
  · have hnat : ((#K - 1 : ℕ) : ℝ) * ((min #S #K : ℕ) : ℝ) ≤ 2 * (#P : ℝ) := by
      exact_mod_cast hmul
    rw [Nat.cast_sub hk_pos, Nat.cast_one, Nat.cast_min] at hnat
    linarith

/-- Counterexample to exact equality in Proposition 6 (`split2.tex`, lines 9–11):
`K₃ = (⊤ : SimpleGraph (Fin 3))` with `K = {0, 1}` and `S = {2}` is a complete split graph, yet no
triangle packing `P` has exact cardinality
`((#{0, 1} : ℝ) - 1) / 2 * min (#{2} : ℝ) (#{0, 1} : ℝ) = 1 / 2 ∉ ℕ`. -/
theorem not_prop6_exact_k3 :
    IsCompleteSplitGraphPartition (⊤ : SimpleGraph (Fin 3)) {0, 1} {2} ∧
      ∀ P : Finset (Finset (Fin 3)),
        (#P : ℝ) ≠ ((#({0, 1} : Finset (Fin 3)) : ℝ) - 1) / 2 *
          min (#({2} : Finset (Fin 3)) : ℝ) (#({0, 1} : Finset (Fin 3)) : ℝ) := by
  rw [isCompleteSplitGraphPartition_iff, isSplitGraphPartition_iff]
  refine ⟨⟨⟨by decide, by decide, fun _ _ _ _ hne ↦ hne,
    fun x hx y hy hxy _ ↦ by
      simp only [Finset.mem_coe, Finset.mem_singleton] at hx hy
      exact hxy (hx.trans hy.symm)⟩,
    fun u hu v hv ↦ by
      simp only [SimpleGraph.top_adj, ne_eq]
      intro heq
      subst heq
      exact Finset.disjoint_left.mp (by decide : Disjoint ({0, 1} : Finset (Fin 3)) {2}) hu hv⟩,
    fun P heq ↦ ?_⟩
  have hk : (#({0, 1} : Finset (Fin 3)) : ℝ) = 2 := by norm_num
  have hs : (#({2} : Finset (Fin 3)) : ℝ) = 1 := by norm_num
  rw [hk, hs] at heq
  norm_num at heq
  have h2 : (2 : ℝ) * (#P : ℝ) = 1 := by linarith
  have hnat : 2 * #P = 1 := by exact_mod_cast h2
  omega

end PropositionSix

/-! ### Permutation coincidence count helper -/

section PermCoincidence

private lemma card_perm_map_eq {U : Type*} [Fintype U] [DecidableEq U] (A B : Finset U)
    (hcard : #A = #B) :
    #(Finset.univ.filter fun π : Equiv.Perm U ↦ A.map π.toEmbedding = B) =
      (#A).factorial * (Fintype.card U - #A).factorial := by
  classical
  let T := {π : Equiv.Perm U // A.map π.toEmbedding = B}
  have hT_card : #(Finset.univ.filter fun π : Equiv.Perm U ↦ A.map π.toEmbedding = B) =
      Fintype.card T := by
    rw [Fintype.card_subtype]
  let eAB : T ≃ (↥A ≃ ↥B) × (↥(Aᶜ : Finset U) ≃ ↥(Bᶜ : Finset U)) :=
    { toFun := fun ⟨π, hπ⟩ ↦
        ( { toFun := fun a ↦ ⟨π a.1, hπ ▸ Finset.mem_map_of_mem π.toEmbedding a.2⟩
            invFun := fun b ↦ ⟨π.symm b.1, by
              have hb : b.1 ∈ A.map π.toEmbedding := hπ.symm ▸ b.2
              rcases Finset.mem_map.mp hb with ⟨a, ha, haeq⟩
              exact (π.symm_apply_eq.mpr haeq.symm) ▸ ha⟩
            left_inv := fun a ↦ Subtype.ext (π.symm_apply_apply a.1)
            right_inv := fun b ↦ Subtype.ext (π.apply_symm_apply b.1) },
          { toFun := fun a ↦ ⟨π a.1, Finset.mem_compl.mpr fun hb ↦ by
              have hmap : π a.1 ∈ A.map π.toEmbedding := hπ.symm ▸ hb
              rcases Finset.mem_map.mp hmap with ⟨a', ha', haeq⟩
              exact Finset.mem_compl.mp a.2 (π.injective haeq ▸ ha')⟩
            invFun := fun b ↦ ⟨π.symm b.1, Finset.mem_compl.mpr fun ha ↦ by
              let x : U := b.1
              have hxb : x ∈ A.map π.toEmbedding :=
                Finset.mem_map.mpr ⟨π.symm x, ha, π.apply_symm_apply x⟩
              exact Finset.mem_compl.mp b.2 (hπ ▸ hxb)⟩
            left_inv := fun a ↦ Subtype.ext (π.symm_apply_apply a.1)
            right_inv := fun b ↦ Subtype.ext (π.apply_symm_apply b.1) } )
      invFun := fun ⟨e₁, e₂⟩ ↦
        ⟨ { toFun := fun u ↦ if hu : u ∈ A then (e₁ ⟨u, hu⟩).1
              else (e₂ ⟨u, Finset.mem_compl.mpr hu⟩).1
            invFun := fun v ↦ if hv : v ∈ B then (e₁.symm ⟨v, hv⟩).1
              else (e₂.symm ⟨v, Finset.mem_compl.mpr hv⟩).1
            left_inv := fun u ↦ by
              by_cases hu : u ∈ A
              · have hB : (e₁ ⟨u, hu⟩).1 ∈ B := (e₁ ⟨u, hu⟩).2
                simp [hu, hB]
              · have hB : (e₂ ⟨u, Finset.mem_compl.mpr hu⟩).1 ∉ B :=
                  Finset.mem_compl.mp (e₂ ⟨u, Finset.mem_compl.mpr hu⟩).2
                simp [hu, hB]
            right_inv := fun v ↦ by
              by_cases hv : v ∈ B
              · have hA : (e₁.symm ⟨v, hv⟩).1 ∈ A := (e₁.symm ⟨v, hv⟩).2
                simp [hv, hA]
              · have hA : (e₂.symm ⟨v, Finset.mem_compl.mpr hv⟩).1 ∉ A :=
                  Finset.mem_compl.mp (e₂.symm ⟨v, Finset.mem_compl.mpr hv⟩).2
                simp [hv, hA] },
          by
            ext v
            simp only [Finset.mem_map]
            constructor
            · rintro ⟨a, ha, rfl⟩
              dsimp only [Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
              simp only [ha, ↓reduceDIte]
              exact (e₁ ⟨a, ha⟩).2
            · intro hv
              refine ⟨(e₁.symm ⟨v, hv⟩).1, (e₁.symm ⟨v, hv⟩).2, ?_⟩
              dsimp only [Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
              simp [(e₁.symm ⟨v, hv⟩).2] ⟩
      left_inv := fun ⟨π, hπ⟩ ↦ Subtype.ext <| Equiv.ext fun u ↦ by
        by_cases hu : u ∈ A <;> simp
      right_inv := fun ⟨e₁, e₂⟩ ↦ Prod.ext
        (Equiv.ext fun ⟨a, ha⟩ ↦ Subtype.ext (by simp))
        (Equiv.ext fun ⟨a, ha⟩ ↦ Subtype.ext (by simp [Finset.mem_compl.mp ha])) }
  have hcard1 : Fintype.card (↥A ≃ ↥B) = (#A).factorial := by
    let f₀ : ↥A ≃ ↥B :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe]; exact hcard)
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl ↥A) f₀.symm), Fintype.card_perm,
      Fintype.card_coe]
  have hc_eq : #(Aᶜ : Finset U) = #(Bᶜ : Finset U) := by
    rw [Finset.card_compl, Finset.card_compl, hcard]
  have hcard2 : Fintype.card (↥(Aᶜ : Finset U) ≃ ↥(Bᶜ : Finset U)) =
      (Fintype.card U - #A).factorial := by
    let g₀ : ↥(Aᶜ : Finset U) ≃ ↥(Bᶜ : Finset U) :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe]; exact hc_eq)
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) g₀.symm), Fintype.card_perm,
      Fintype.card_coe, Finset.card_compl]
  rw [hT_card, Fintype.card_congr eAB, Fintype.card_prod, hcard1, hcard2]

end PermCoincidence

/-! ### Corollary 8: general triangle-count / `ν(K_n)` lower bound -/

section CorollaryEight

/-- **Corollary 8 (`\label{cor:nu(G)geqTGnu(K_n)n3}`, `split2.tex:48-53`), integer form**:
for any finite simple graph `G` on `n = Fintype.card V` vertices,
`G.triangleCount * (⊤ : SimpleGraph V).maxEdgeDisjointTriangles ≤ n.choose 3 *
G.maxEdgeDisjointTriangles`. -/
theorem choose_three_mul_maxEdgeDisjointTriangles_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.triangleCount * (⊤ : SimpleGraph V).maxEdgeDisjointTriangles ≤
      (Fintype.card V).choose 3 * G.maxEdgeDisjointTriangles := by
  by_cases hV : Fintype.card V < 3
  · have hcf : G.CliqueFree 3 := fun s hs ↦ by
      have hcard := hs.card_eq
      have hle := s.card_le_univ
      omega
    rw [G.triangleCount_eq_zero_iff.mpr hcf, zero_mul]
    exact Nat.zero_le _
  · have h3 : 3 ≤ Fintype.card V := Nat.le_of_not_lt hV
    obtain ⟨P', hP', hcardP'⟩ :=
      (⊤ : SimpleGraph V).exists_isEdgeDisjointTriangleFamily_card_eq_maxEdgeDisjointTriangles
    have hperm := perm_sum_le_mul_maxEdgeDisjointTriangles G (⊤ : SimpleGraph V)
      (Subset.rfl : G.cliqueFinset 3 ⊆ G.cliqueFinset 3) hP' (Finset.univ : Finset (Equiv.Perm V))
    have hconst : ∀ t ∈ G.cliqueFinset 3, ∀ t' ∈ P',
        #(Finset.univ.filter fun π : Equiv.Perm V ↦ t = t'.map π.toEmbedding) =
          Nat.factorial 3 * (Fintype.card V - 3).factorial := by
      intro t ht t' ht'
      have ht_card : #t = 3 := (SimpleGraph.mem_cliqueFinset_iff.mp ht).card_eq
      have ht'_card : #t' = 3 := (hP'.isNClique ht').card_eq
      simp_rw [eq_comm (a := t)]
      rw [card_perm_map_eq t' t (ht'_card.trans ht_card.symm), ht'_card]
    have hsum_eq : (∑ t ∈ G.cliqueFinset 3, ∑ t' ∈ P',
        #(Finset.univ.filter fun π : Equiv.Perm V ↦ t = t'.map π.toEmbedding)) =
        G.triangleCount * (⊤ : SimpleGraph V).maxEdgeDisjointTriangles *
          (Nat.factorial 3 * (Fintype.card V - 3).factorial) := by
      calc (∑ t ∈ G.cliqueFinset 3, ∑ t' ∈ P',
              #(Finset.univ.filter fun π : Equiv.Perm V ↦ t = t'.map π.toEmbedding))
          = ∑ t ∈ G.cliqueFinset 3, ∑ _t' ∈ P',
              (Nat.factorial 3 * (Fintype.card V - 3).factorial) := by
            refine Finset.sum_congr rfl fun t ht ↦ Finset.sum_congr rfl fun t' ht' ↦
              hconst t ht t' ht'
        _ = G.triangleCount * (⊤ : SimpleGraph V).maxEdgeDisjointTriangles *
              (Nat.factorial 3 * (Fintype.card V - 3).factorial) := by
            rw [SimpleGraph.triangleCount_def, ← hcardP']
            simp [Finset.sum_const, smul_eq_mul, mul_assoc]
    have hfac : #(Finset.univ : Finset (Equiv.Perm V)) =
        (Fintype.card V).choose 3 * (Nat.factorial 3 * (Fintype.card V - 3).factorial) := by
      rw [Finset.card_univ, Fintype.card_perm, ← Nat.choose_mul_factorial_mul_factorial h3,
        mul_assoc]
    rw [hsum_eq, hfac] at hperm
    rw [mul_right_comm ((Fintype.card V).choose 3)] at hperm
    have hpos : 0 < Nat.factorial 3 * (Fintype.card V - 3).factorial :=
      Nat.mul_pos (Nat.factorial_pos 3) (Nat.factorial_pos _)
    exact Nat.le_of_mul_le_mul_right hperm hpos

/-- **Corollary 8 (`\label{cor:nu(G)geqTGnu(K_n)n3}`, `split2.tex:48-53`), real form**:
for any finite simple graph `G` on `n ≥ 3` vertices,
`(G.triangleCount : ℝ) * ((⊤ : SimpleGraph V).maxEdgeDisjointTriangles : ℝ) /
((Fintype.card V).choose 3 : ℝ) ≤ (G.maxEdgeDisjointTriangles : ℝ)`. -/
theorem div_choose_three_le_maxEdgeDisjointTriangles {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 3 ≤ Fintype.card V) :
    (G.triangleCount : ℝ) * ((⊤ : SimpleGraph V).maxEdgeDisjointTriangles : ℝ) /
      ((Fintype.card V).choose 3 : ℝ) ≤ (G.maxEdgeDisjointTriangles : ℝ) := by
  have hpos : (0 : ℝ) < ((Fintype.card V).choose 3 : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hV)
  rw [div_le_iff₀ hpos, mul_comm (G.maxEdgeDisjointTriangles : ℝ) _]
  exact_mod_cast choose_three_mul_maxEdgeDisjointTriangles_ge G

end CorollaryEight

/-! ### Corollary 9: split-graph cross-triangle counting and packing bound -/

section CorollaryNine

/-- The finset of triangles in `G` intersecting both `K` and `S`. -/
def splitCrossTriangles {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (K S : Finset V) : Finset (Finset V) :=
  (G.cliqueFinset 3).filter fun t ↦ (t ∩ K).Nonempty ∧ (t ∩ S).Nonempty

/-- Definitional expansion of `splitCrossTriangles`. -/
theorem splitCrossTriangles_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (K S : Finset V) :
    splitCrossTriangles G K S =
      (G.cliqueFinset 3).filter fun t ↦ (t ∩ K).Nonempty ∧ (t ∩ S).Nonempty := by
  unfold splitCrossTriangles; rfl

/-- Membership characterization for `splitCrossTriangles`. -/
@[simp, grind =]
theorem mem_splitCrossTriangles_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {K S t : Finset V} :
    t ∈ splitCrossTriangles G K S ↔
      G.IsNClique 3 t ∧ (t ∩ K).Nonempty ∧ (t ∩ S).Nonempty := by
  rw [splitCrossTriangles_def, Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff]

private lemma card_inter_eq_of_mem_splitCrossTriangles {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {K S : Finset V}
    (hKS : IsSplitGraphPartition G K S) {t : Finset V} (ht : t ∈ splitCrossTriangles G K S) :
    #(t ∩ K) = 2 ∧ #(t ∩ S) = 1 := by
  obtain ⟨htc, _, htS⟩ := mem_splitCrossTriangles_iff.mp ht
  obtain ⟨hdisj, hunion, _, hS⟩ := isSplitGraphPartition_iff.mp hKS
  have hS_le : #(t ∩ S) ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by_contra fun hne ↦
    hS (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2 hne
      (htc.isClique (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1 hne)
  have hS_pos : 1 ≤ #(t ∩ S) := Finset.card_pos.mpr htS
  have hsum : #(t ∩ K) + #(t ∩ S) = 3 := by
    rw [← Finset.card_union_of_disjoint
      (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, hunion, Finset.inter_univ, htc.card_eq]
  omega

private lemma neighborFinset_subset_left_of_mem_right {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {K S : Finset V}
    (hKS : IsSplitGraphPartition G K S) {u : V} (hu : u ∈ S) :
    G.neighborFinset u ⊆ K := fun v hv ↦ by
  obtain ⟨_, hunion, _, hS⟩ := isSplitGraphPartition_iff.mp hKS
  have hadj := (G.mem_neighborFinset u v).mp hv
  exact (Finset.mem_union.mp (hunion ▸ Finset.mem_univ v)).resolve_right fun hvS ↦
    hS hu hvS hadj.ne hadj

/-- Counting cross-triangles in a split graph `(K, S)`:
`#(splitCrossTriangles G K S) = ∑ u ∈ S, (G.degree u).choose 2`. -/
theorem card_splitCrossTriangles_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {K S : Finset V}
    (hKS : IsSplitGraphPartition G K S) :
    #(splitCrossTriangles G K S) = ∑ u ∈ S, (G.degree u).choose 2 := by
  obtain ⟨hdisj, hunion, hK, _⟩ := isSplitGraphPartition_iff.mp hKS
  let A : Finset (Σ u : V, Finset V) := S.sigma fun u ↦ (G.neighborFinset u).powersetCard 2
  have hbij : #A = #(splitCrossTriangles G K S) := by
    refine Finset.card_bij (fun p _ ↦ insert p.1 p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      (fun t ht ↦ ?_)
    · obtain ⟨huS, hp⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hp_sub, hp_card⟩ := Finset.mem_powersetCard.mp hp
      have hpK : p.2 ⊆ K := hp_sub.trans (neighborFinset_subset_left_of_mem_right hKS huS)
      have hu_nmem : p.1 ∉ p.2 := fun hu ↦ Finset.disjoint_left.mp hdisj (hpK hu) huS
      have h3 : G.IsNClique 3 (insert p.1 p.2) := by
        refine ⟨fun x hx y hy hxy ↦ ?_, by rw [Finset.card_insert_of_notMem hu_nmem, hp_card]⟩
        rcases Finset.mem_insert.mp hx with rfl | hx' <;>
          rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact absurd rfl hxy
        · exact (G.mem_neighborFinset _ _).mp (hp_sub hy')
        · exact ((G.mem_neighborFinset _ _).mp (hp_sub hx')).symm
        · exact hK (hpK hx') (hpK hy') hxy
      have hinterS : insert p.1 p.2 ∩ S = {p.1} := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hz, hzS⟩ ↦ hz.resolve_right fun hz2 ↦
          Finset.disjoint_left.mp hdisj (hpK hz2) hzS, fun h ↦ ⟨Or.inl h, h ▸ huS⟩⟩
      have hinterK : insert p.1 p.2 ∩ K = p.2 := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨hz, hzK⟩ ↦ hz.resolve_left fun h ↦
          Finset.disjoint_left.mp hdisj hzK (h ▸ huS), fun hz ↦ ⟨Or.inr hz, hpK hz⟩⟩
      refine mem_splitCrossTriangles_iff.mpr ⟨h3, ?_, ⟨p.1, hinterS ▸ Finset.mem_singleton_self _⟩⟩
      rw [hinterK]
      exact Finset.card_pos.mp (by omega)
    · obtain ⟨hu₁, hp₁'⟩ := Finset.mem_sigma.mp hp₁
      obtain ⟨hu₂, hp₂'⟩ := Finset.mem_sigma.mp hp₂
      have hpK₁ := (Finset.mem_powersetCard.mp hp₁').1.trans
        (neighborFinset_subset_left_of_mem_right hKS hu₁)
      have hpK₂ := (Finset.mem_powersetCard.mp hp₂').1.trans
        (neighborFinset_subset_left_of_mem_right hKS hu₂)
      have hinterS : ∀ {u : V} {p : Finset V}, u ∈ S → p ⊆ K → insert u p ∩ S = {u} := by
        intro u p hu hpK
        ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hz, hzS⟩ ↦ hz.resolve_right fun hzp ↦
          Finset.disjoint_left.mp hdisj (hpK hzp) hzS, fun h ↦ ⟨Or.inl h, h ▸ hu⟩⟩
      have hinterK : ∀ {u : V} {p : Finset V}, u ∈ S → p ⊆ K → insert u p ∩ K = p := by
        intro u p hu hpK
        ext z; simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨hz, hzK⟩ ↦ hz.resolve_left fun h ↦
          Finset.disjoint_left.mp hdisj hzK (h ▸ hu), fun hz ↦ ⟨Or.inr hz, hpK hz⟩⟩
      have hu_eq : p₁.1 = p₂.1 := Finset.singleton_injective
        (by rw [← hinterS hu₁ hpK₁, heq, hinterS hu₂ hpK₂])
      have hp_eq : p₁.2 = p₂.2 := by rw [← hinterK hu₁ hpK₁, heq, hinterK hu₂ hpK₂]
      rcases p₁ with ⟨u₁, q₁⟩; rcases p₂ with ⟨u₂, q₂⟩
      simp only at hu_eq hp_eq; subst hu_eq hp_eq; rfl
    · obtain ⟨htc, _, _⟩ := mem_splitCrossTriangles_iff.mp ht
      obtain ⟨hcK, hcS⟩ := card_inter_eq_of_mem_splitCrossTriangles hKS ht
      obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcS
      have huS : u ∈ S := (Finset.mem_inter.mp (hu_eq ▸ Finset.mem_singleton_self u)).2
      have hut : u ∈ t := (Finset.mem_inter.mp (hu_eq ▸ Finset.mem_singleton_self u)).1
      have hsub : t ∩ K ⊆ G.neighborFinset u := fun w hw ↦ by
        rw [SimpleGraph.mem_neighborFinset]
        have hwt := (Finset.mem_inter.mp hw).1
        have hwK := (Finset.mem_inter.mp hw).2
        have huw : u ≠ w := fun h ↦ Finset.disjoint_left.mp hdisj (h ▸ hwK) huS
        exact htc.isClique hut hwt huw
      refine ⟨⟨u, t ∩ K⟩, Finset.mem_sigma.mpr ⟨huS, Finset.mem_powersetCard.mpr ⟨hsub, hcK⟩⟩, ?_⟩
      dsimp only
      ext z
      simp only [Finset.mem_insert, Finset.mem_inter]
      refine ⟨?_, fun hzt ↦ ?_⟩
      · rintro (rfl | ⟨hz, _⟩) <;> assumption
      · rcases Finset.mem_union.mp (hunion ▸ Finset.mem_univ z) with hzK | hzS
        · exact Or.inr ⟨hzt, hzK⟩
        · exact Or.inl (Finset.mem_singleton.mp (hu_eq ▸ Finset.mem_inter.mpr ⟨hzt, hzS⟩))
  rw [← hbij, Finset.card_sigma]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.card_powersetCard, G.card_neighborFinset_eq_degree]

/-- Number of edges in a split graph `(K, S)`:
`#G.edgeFinset = (#K).choose 2 + ∑ u ∈ S, G.degree u`. -/
theorem card_edgeFinset_of_isSplitGraphPartition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {K S : Finset V}
    (hKS : IsSplitGraphPartition G K S) :
    #G.edgeFinset = (#K).choose 2 + ∑ u ∈ S, G.degree u := by
  obtain ⟨hdisj, hunion, hK, hS⟩ := isSplitGraphPartition_iff.mp hKS
  have hbip : SimpleGraph.IsBipartition K S := ⟨hdisj, hunion⟩
  have htot := G.cutEdgeCount_add_induce_eq_card_edgeFinset hbip
  have hK_edges : #(G.induce (K : Set V)).edgeFinset = (#K).choose 2 := by
    convert card_edgeFinset_induce_clique G hK
  have hS_bot : G.induce (S : Set V) = ⊥ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [SimpleGraph.induce_adj, SimpleGraph.bot_adj, iff_false]
    exact fun hadj ↦ hS hu hv hadj.ne hadj
  have hS_edges : #(G.induce (S : Set V)).edgeFinset = 0 := by simp [hS_bot]
  have hcut : G.cutEdgeCount K S = ∑ u ∈ S, G.degree u := by
    rw [G.cutEdgeCount_eq_sum_degreeIn_right]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have h0 : G.degreeIn S u = 0 := by
      rw [G.degreeIn_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      obtain ⟨hwS, hadj⟩ := G.mem_neighborFinsetIn.mp hw
      exact hS hu hwS hadj.ne hadj
    have hsum := hbip.degreeIn_add_degreeIn (G := G) u
    omega
  omega

/-- Number of triangles in a split graph `(K, S)`:
`G.triangleCount = (#K).choose 3 + ∑ u ∈ S, (G.degree u).choose 2`. -/
theorem triangleCount_of_isSplitGraphPartition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {K S : Finset V}
    (hKS : IsSplitGraphPartition G K S) :
    G.triangleCount = (#K).choose 3 + ∑ u ∈ S, (G.degree u).choose 2 := by
  obtain ⟨hdisj, hunion, hK, hS⟩ := isSplitGraphPartition_iff.mp hKS
  let T_K := (G.cliqueFinset 3).filter fun t ↦ (t ∩ S) = ∅
  have hdisj_T : Disjoint T_K (splitCrossTriangles G K S) := Finset.disjoint_left.mpr fun t h1 h2 ↦
    Finset.Nonempty.ne_empty (mem_splitCrossTriangles_iff.mp h2).2.2 (Finset.mem_filter.mp h1).2
  have hunion_T : T_K ∪ splitCrossTriangles G K S = G.cliqueFinset 3 := by
    ext t
    simp only [T_K, splitCrossTriangles_def, Finset.mem_union, Finset.mem_filter,
      SimpleGraph.mem_cliqueFinset_iff]
    constructor
    · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
    · intro ht
      by_cases hS0 : t ∩ S = ∅
      · exact Or.inl ⟨ht, hS0⟩
      · have hneS : (t ∩ S).Nonempty := Finset.nonempty_iff_ne_empty.mpr hS0
        have hS1 : #(t ∩ S) ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by_contra fun hxy ↦
          hS (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2 hxy
            (ht.isClique (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1 hxy)
        have hsum : #(t ∩ K) + #(t ∩ S) = 3 := by
          rw [← Finset.card_union_of_disjoint
            (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right),
            ← Finset.inter_union_distrib_left, hunion, Finset.inter_univ, ht.card_eq]
        exact Or.inr ⟨ht, Finset.card_pos.mp (by omega), hneS⟩
  have hTK_eq : T_K = K.powersetCard 3 := by
    ext t
    simp only [T_K, Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff, Finset.mem_powersetCard]
    constructor
    · rintro ⟨ht, hS0⟩
      refine ⟨fun x hx ↦ (Finset.mem_union.mp (hunion ▸ Finset.mem_univ x)).resolve_right
        fun hxS ↦ Finset.notMem_empty x (hS0 ▸ Finset.mem_inter.mpr ⟨hx, hxS⟩), ht.card_eq⟩
    · rintro ⟨htK, ht3⟩
      refine ⟨⟨fun x hx y hy hxy ↦ hK (htK hx) (htK hy) hxy, ht3⟩,
        Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
          Finset.disjoint_left.mp hdisj (htK (Finset.mem_inter.mp hx).1)
            (Finset.mem_inter.mp hx).2⟩
  rw [SimpleGraph.triangleCount_def, ← hunion_T,
    Finset.card_union_of_disjoint hdisj_T, hTK_eq, Finset.card_powersetCard,
    card_splitCrossTriangles_eq G hKS]

private def completeSplitGraph {V : Type*} (S : Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ¬ (u ∈ S ∧ v ∈ S)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun ⟨hv, hu⟩ ↦ h.2 ⟨hu, hv⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma completeSplitGraph_isCompleteSplit {V : Type*} [Fintype V] [DecidableEq V]
    {K S : Finset V} (hdisj : Disjoint K S) (hunion : K ∪ S = Finset.univ) :
    IsCompleteSplitGraphPartition (completeSplitGraph S) K S := by
  rw [isCompleteSplitGraphPartition_iff, isSplitGraphPartition_iff]
  refine ⟨⟨hdisj, hunion, fun u hu v _ huv ↦ ?_, fun u hu v hv _ hadj ↦ ?_⟩, fun u hu v hv ↦ ?_⟩
  · exact ⟨huv, fun ⟨huS, _⟩ ↦ Finset.disjoint_left.mp hdisj hu huS⟩
  · exact hadj.2 ⟨hu, hv⟩
  · exact ⟨fun h ↦ Finset.disjoint_left.mp hdisj hu (h ▸ hv),
      fun ⟨huS, _⟩ ↦ Finset.disjoint_left.mp hdisj hu huS⟩

private def combinePerm {V : Type*} [Fintype V] [DecidableEq V] {K S : Finset V}
    (hdisj : Disjoint K S) (hunion : K ∪ S = Finset.univ)
    (σ : Equiv.Perm K × Equiv.Perm S) : Equiv.Perm V where
  toFun v := if hv : v ∈ K then (σ.1 ⟨v, hv⟩).1
    else (σ.2 ⟨v, (Finset.mem_union.mp (hunion ▸ Finset.mem_univ v)).resolve_left hv⟩).1
  invFun v := if hv : v ∈ K then (σ.1.symm ⟨v, hv⟩).1
    else (σ.2.symm ⟨v, (Finset.mem_union.mp (hunion ▸ Finset.mem_univ v)).resolve_left hv⟩).1
  left_inv v := by
    by_cases hv : v ∈ K
    · simp [hv, (σ.1 ⟨v, hv⟩).2]
    · have hvS : (σ.2 ⟨v, (Finset.mem_union.mp (hunion ▸ Finset.mem_univ v)).resolve_left hv⟩).1 ∉
          K := fun h ↦ Finset.disjoint_left.mp hdisj h (σ.2 _).2
      simp [hv, hvS]
  right_inv v := by
    by_cases hv : v ∈ K
    · simp [hv, (σ.1.symm ⟨v, hv⟩).2]
    · have hvS : (σ.2.symm ⟨v, (Finset.mem_union.mp
          (hunion ▸ Finset.mem_univ v)).resolve_left hv⟩).1 ∉ K :=
        fun h ↦ Finset.disjoint_left.mp hdisj h (σ.2.symm _).2
      simp [hv, hvS]

private lemma combinePerm_injective {V : Type*} [Fintype V] [DecidableEq V] {K S : Finset V}
    (hdisj : Disjoint K S) (hunion : K ∪ S = Finset.univ) :
    Function.Injective (combinePerm hdisj hunion) := by
  rintro ⟨πK₁, πS₁⟩ ⟨πK₂, πS₂⟩ heq
  apply Prod.ext <;> ext v
  · have hv := DFunLike.congr_fun heq v.1
    simpa [combinePerm, v.2] using hv
  · have hv := DFunLike.congr_fun heq v.1
    have hvn : v.1 ∉ K := Finset.disjoint_right.mp hdisj v.2
    simpa [combinePerm, hvn] using hv

private lemma perm_map_eq_iff_subtype {V : Type*} [Fintype V] [DecidableEq V] {K S : Finset V}
    (hdisj : Disjoint K S) (hunion : K ∪ S = Finset.univ)
    (σ : Equiv.Perm K × Equiv.Perm S) (t' t : Finset V) :
    t'.map (combinePerm hdisj hunion σ).toEmbedding = t ↔
      (t'.subtype (· ∈ K)).map σ.1.toEmbedding = t.subtype (· ∈ K) ∧
      (t'.subtype (· ∈ S)).map σ.2.toEmbedding = t.subtype (· ∈ S) := by
  let π := combinePerm hdisj hunion σ
  have hmemK : ∀ v (hv : v ∈ K), π v = (σ.1 ⟨v, hv⟩).1 :=
    fun v hv ↦ by simp [π, combinePerm, hv]
  have hmemS : ∀ v (hv : v ∈ S), π v = (σ.2 ⟨v, hv⟩).1 := fun v hv ↦ by
    have hvn : v ∉ K := Finset.disjoint_right.mp hdisj hv
    simp [π, combinePerm, hvn]
  constructor
  · intro heq
    refine ⟨?_, ?_⟩
    · ext ⟨x, hx⟩
      simp only [Finset.mem_map, Finset.mem_subtype, Equiv.coe_toEmbedding, Subtype.exists]
      constructor
      · rintro ⟨a, haK, ha, haeq⟩
        have hax : π a = x := by rw [hmemK a haK]; exact congrArg Subtype.val haeq
        exact hax ▸ heq ▸ Finset.mem_map_of_mem _ ha
      · intro hx'
        have hxmap : x ∈ t'.map π.toEmbedding := heq.symm ▸ hx'
        rcases Finset.mem_map.mp hxmap with ⟨a, ha, hax⟩
        dsimp only [Equiv.coe_toEmbedding] at hax
        by_cases haK : a ∈ K
        · exact ⟨a, haK, ha, Subtype.ext (by rw [← hmemK a haK, hax])⟩
        · have haS : a ∈ S := (Finset.mem_union.mp (hunion ▸ Finset.mem_univ a)).resolve_left haK
          have hxS : x ∈ S := by rw [← hax, hmemS a haS]; exact (σ.2 _).2
          exact (Finset.disjoint_left.mp hdisj hx hxS).elim
    · ext ⟨x, hx⟩
      simp only [Finset.mem_map, Finset.mem_subtype, Equiv.coe_toEmbedding, Subtype.exists]
      constructor
      · rintro ⟨a, haS, ha, haeq⟩
        have hax : π a = x := by rw [hmemS a haS]; exact congrArg Subtype.val haeq
        exact hax ▸ heq ▸ Finset.mem_map_of_mem _ ha
      · intro hx'
        have hxmap : x ∈ t'.map π.toEmbedding := heq.symm ▸ hx'
        rcases Finset.mem_map.mp hxmap with ⟨a, ha, hax⟩
        dsimp only [Equiv.coe_toEmbedding] at hax
        by_cases haK : a ∈ K
        · have hxK : x ∈ K := by rw [← hax, hmemK a haK]; exact (σ.1 _).2
          exact (Finset.disjoint_left.mp hdisj hxK hx).elim
        · have haS : a ∈ S := (Finset.mem_union.mp (hunion ▸ Finset.mem_univ a)).resolve_left haK
          exact ⟨a, haS, ha, Subtype.ext (by rw [← hmemS a haS, hax])⟩
  · rintro ⟨hK_eq, hS_eq⟩
    ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨a, ha, rfl⟩
      by_cases haK : a ∈ K
      · have h1 : σ.1 ⟨a, haK⟩ ∈ (t'.subtype (· ∈ K)).map σ.1.toEmbedding :=
          Finset.mem_map_of_mem _ (Finset.mem_subtype.mpr ha)
        rw [hK_eq, Finset.mem_subtype] at h1
        simpa [π, combinePerm, haK] using h1
      · have haS : a ∈ S := (Finset.mem_union.mp (hunion ▸ Finset.mem_univ a)).resolve_left haK
        have h1 : σ.2 ⟨a, haS⟩ ∈ (t'.subtype (· ∈ S)).map σ.2.toEmbedding :=
          Finset.mem_map_of_mem _ (Finset.mem_subtype.mpr ha)
        rw [hS_eq, Finset.mem_subtype] at h1
        simpa [π, combinePerm, haK] using h1
    · intro hx
      rcases Finset.mem_union.mp (hunion ▸ Finset.mem_univ x) with hxK | hxS
      · have h1 : (⟨x, hxK⟩ : K) ∈ (t'.subtype (· ∈ K)).map σ.1.toEmbedding := by
          rw [hK_eq, Finset.mem_subtype]; exact hx
        rcases Finset.mem_map.mp h1 with ⟨⟨a, haK⟩, ha, haeq⟩
        exact ⟨a, Finset.mem_subtype.mp ha,
          by rw [hmemK a haK]; exact congrArg Subtype.val haeq⟩
      · have h1 : (⟨x, hxS⟩ : S) ∈ (t'.subtype (· ∈ S)).map σ.2.toEmbedding := by
          rw [hS_eq, Finset.mem_subtype]; exact hx
        rcases Finset.mem_map.mp h1 with ⟨⟨a, haS⟩, ha, haeq⟩
        exact ⟨a, Finset.mem_subtype.mp ha,
          by rw [hmemS a haS]; exact congrArg Subtype.val haeq⟩

/-- **Corollary 9 (`\label{cor:corollary2}`, `split2.tex:55-64`), integer form**:
for any split graph `G = (K, S)`,
`#(splitCrossTriangles G K S) ≤ max #S #K * G.maxEdgeDisjointTriangles`. -/
theorem max_card_mul_maxEdgeDisjointTriangles_ge_splitCrossTriangles
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {K S : Finset V} (hKS : IsSplitGraphPartition G K S) :
    #(splitCrossTriangles G K S) ≤ max #S #K * G.maxEdgeDisjointTriangles := by
  by_cases hT0 : splitCrossTriangles G K S = ∅
  · rw [hT0, Finset.card_empty]
    exact Nat.zero_le _
  · obtain ⟨t₀, ht₀⟩ := Finset.nonempty_iff_ne_empty.mpr hT0
    obtain ⟨hcK₀, hcS₀⟩ := card_inter_eq_of_mem_splitCrossTriangles hKS ht₀
    have hK2 : 2 ≤ #K := by
      have := Finset.card_le_card (Finset.inter_subset_right : t₀ ∩ K ⊆ K)
      omega
    have hS1 : 1 ≤ #S := by
      have := Finset.card_le_card (Finset.inter_subset_right : t₀ ∩ S ⊆ S)
      omega
    obtain ⟨hdisj, hunion, _, _⟩ := isSplitGraphPartition_iff.mp hKS
    let G' := completeSplitGraph S
    have hKS' : IsCompleteSplitGraphPartition G' K S :=
      completeSplitGraph_isCompleteSplit hdisj hunion
    obtain ⟨P', hP', hparts', hboundP'⟩ := exists_packing_complete_split G' hKS'
    let emb : (Equiv.Perm K × Equiv.Perm S) ↪ Equiv.Perm V :=
      ⟨combinePerm hdisj hunion, combinePerm_injective hdisj hunion⟩
    let perms : Finset (Equiv.Perm V) := Finset.univ.image emb
    have hperm := perm_sum_le_mul_maxEdgeDisjointTriangles G G'
      (T := splitCrossTriangles G K S)
      (fun t ht ↦ SimpleGraph.mem_cliqueFinset_iff.mpr (mem_splitCrossTriangles_iff.mp ht).1)
      hP' perms
    have hcard_perms : #perms = (#K).factorial * (#S).factorial := by
      rw [Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_prod,
        Fintype.card_perm, Fintype.card_perm, Fintype.card_coe, Fintype.card_coe]
    have hcard_sub_eq : ∀ (U t : Finset V), #(t.subtype (· ∈ U)) = #(t ∩ U) := fun U t ↦ by
      rw [← Finset.card_image_of_injective (t.subtype (· ∈ U)) Subtype.val_injective]
      congr 1; ext x; simp
    have hconst : ∀ t ∈ splitCrossTriangles G K S, ∀ t' ∈ P',
        #(perms.filter fun π ↦ t = t'.map π.toEmbedding) =
          2 * (#K - 2).factorial * (#S - 1).factorial := by
      intro t ht t' ht'
      obtain ⟨htK, htS⟩ := card_inter_eq_of_mem_splitCrossTriangles hKS ht
      obtain ⟨ht'K, ht'S⟩ := hparts' t' ht'
      have hfil : (perms.filter fun π ↦ t = t'.map π.toEmbedding) =
          (Finset.univ.filter fun σ : Equiv.Perm K × Equiv.Perm S ↦
            t = t'.map (emb σ).toEmbedding).image emb := by
        ext π
        simp only [perms, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨σ, hσ⟩, h⟩ ↦ ⟨σ, hσ ▸ h, hσ⟩, fun ⟨σ, h, hσ⟩ ↦ ⟨⟨σ, hσ⟩, hσ ▸ h⟩⟩
      rw [hfil, Finset.card_image_of_injective _ emb.injective]
      have hprod_eq : (Finset.univ.filter fun σ : Equiv.Perm K × Equiv.Perm S ↦
          t = t'.map (emb σ).toEmbedding) =
          (Finset.univ.filter fun πK : Equiv.Perm K ↦
            (t'.subtype (· ∈ K)).map πK.toEmbedding = t.subtype (· ∈ K)) ×ˢ
          (Finset.univ.filter fun πS : Equiv.Perm S ↦
            (t'.subtype (· ∈ S)).map πS.toEmbedding = t.subtype (· ∈ S)) := by
        ext ⟨πK, πS⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, emb,
          Function.Embedding.coeFn_mk]
        rw [eq_comm, perm_map_eq_iff_subtype hdisj hunion (πK, πS) t' t]
      rw [hprod_eq, Finset.card_product,
        card_perm_map_eq _ _ (by rw [hcard_sub_eq, hcard_sub_eq, ht'K, htK]),
        card_perm_map_eq _ _ (by rw [hcard_sub_eq, hcard_sub_eq, ht'S, htS]),
        hcard_sub_eq, hcard_sub_eq, ht'K, ht'S, Fintype.card_coe, Fintype.card_coe]
      norm_num [Nat.factorial]
    have hsum_eq : (∑ t ∈ splitCrossTriangles G K S, ∑ t' ∈ P',
        #(perms.filter fun π ↦ t = t'.map π.toEmbedding)) =
        #(splitCrossTriangles G K S) * #P' *
          (2 * (#K - 2).factorial * (#S - 1).factorial) := by
      calc (∑ t ∈ splitCrossTriangles G K S, ∑ t' ∈ P',
              #(perms.filter fun π ↦ t = t'.map π.toEmbedding))
          = ∑ t ∈ splitCrossTriangles G K S, ∑ _t' ∈ P',
              (2 * (#K - 2).factorial * (#S - 1).factorial) := by
            refine Finset.sum_congr rfl fun t ht ↦ Finset.sum_congr rfl fun t' ht' ↦
              hconst t ht t' ht'
        _ = #(splitCrossTriangles G K S) * #P' *
              (2 * (#K - 2).factorial * (#S - 1).factorial) := by
            simp [Finset.sum_const, smul_eq_mul, mul_assoc]
    have hfacK : (#K).factorial = #K * (#K - 1) * (#K - 2).factorial := by
      obtain ⟨m, hm⟩ : ∃ m, #K = m + 2 := ⟨#K - 2, by omega⟩
      rw [hm, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
        Nat.factorial_succ, Nat.factorial_succ]
      ring
    have hfacS : (#S).factorial = #S * (#S - 1).factorial := by
      obtain ⟨m, hm⟩ : ∃ m, #S = m + 1 := ⟨#S - 1, by omega⟩
      rw [hm, show m + 1 - 1 = m by omega, Nat.factorial_succ]
    have hmin_max : min #S #K * max #S #K = #S * #K := by
      rcases le_total #S #K with h | h
      · rw [Nat.min_eq_left h, Nat.max_eq_right h]
      · rw [Nat.min_eq_right h, Nat.max_eq_left h, mul_comm]
    let M : ℕ := (#K - 1) * min #S #K * (#K - 2).factorial * (#S - 1).factorial
    have hM_pos : 0 < M := by
      refine Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) ?_) (Nat.factorial_pos _))
        (Nat.factorial_pos _)
      exact lt_min hS1 (by omega)
    have hmul_M : #(splitCrossTriangles G K S) * M ≤
        (max #S #K * G.maxEdgeDisjointTriangles) * M := by
      calc #(splitCrossTriangles G K S) * M
          = #(splitCrossTriangles G K S) * ((#K - 1) * min #S #K) *
              ((#K - 2).factorial * (#S - 1).factorial) := by dsimp [M]; ring
        _ ≤ #(splitCrossTriangles G K S) * (2 * #P') *
              ((#K - 2).factorial * (#S - 1).factorial) := by
            gcongr
        _ = #(splitCrossTriangles G K S) * #P' *
              (2 * (#K - 2).factorial * (#S - 1).factorial) := by ring
        _ ≤ #perms * G.maxEdgeDisjointTriangles := hsum_eq ▸ hperm
        _ = (#K * (#K - 1) * (#K - 2).factorial * (#S * (#S - 1).factorial)) *
              G.maxEdgeDisjointTriangles := by rw [hcard_perms, hfacK, hfacS]
        _ = ((#S * #K) * (#K - 1) * (#K - 2).factorial * (#S - 1).factorial) *
              G.maxEdgeDisjointTriangles := by ring
        _ = ((min #S #K * max #S #K) * (#K - 1) * (#K - 2).factorial * (#S - 1).factorial) *
              G.maxEdgeDisjointTriangles := by rw [hmin_max]
        _ = (max #S #K * G.maxEdgeDisjointTriangles) * M := by dsimp [M]; ring
    exact Nat.le_of_mul_le_mul_right hmul_M hM_pos

/-- **Corollary 9 (`\label{cor:corollary2}`, `split2.tex:55-64`), real form**:
for any nonempty finite split graph `G = (K, S)`,
`(#(splitCrossTriangles G K S) : ℝ) / max (#S : ℝ) (#K : ℝ) ≤ (G.maxEdgeDisjointTriangles : ℝ)`. -/
theorem div_max_card_le_maxEdgeDisjointTriangles_of_isSplitGraphPartition
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {K S : Finset V} (hKS : IsSplitGraphPartition G K S) :
    (#(splitCrossTriangles G K S) : ℝ) / max (#S : ℝ) (#K : ℝ) ≤
      (G.maxEdgeDisjointTriangles : ℝ) := by
  have hcard_sum : #K + #S = Fintype.card V := hKS.card_add_card_eq
  have hpos_nat : 0 < max #S #K := by
    have : 0 < Fintype.card V := Fintype.card_pos
    rcases le_total #S #K with h | h <;>
      [rw [Nat.max_eq_right h]; rw [Nat.max_eq_left h]] <;> omega
  have hpos : (0 : ℝ) < max (#S : ℝ) (#K : ℝ) := by
    rw [← Nat.cast_max]; exact Nat.cast_pos.mpr hpos_nat
  rw [div_le_iff₀ hpos, mul_comm (G.maxEdgeDisjointTriangles : ℝ) _, ← Nat.cast_max]
  exact_mod_cast max_card_mul_maxEdgeDisjointTriangles_ge_splitCrossTriangles G hKS

end CorollaryNine

/-! ### Theorem 5: Tuza's Conjecture for dense split graphs -/

section TheoremFive

private lemma minDegree_le_card_clique_of_isSplitGraphPartition {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {K S : Finset V}
    (hKS : IsSplitGraphPartition G K S) :
    G.minDegree ≤ #K := by
  by_cases hS : S.Nonempty
  · obtain ⟨u, huS⟩ := hS
    calc G.minDegree ≤ G.degree u := G.minDegree_le_degree u
      _ = #(G.neighborFinset u) := (G.card_neighborFinset_eq_degree u).symm
      _ ≤ #K := Finset.card_le_card (neighborFinset_subset_left_of_mem_right hKS huS)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hK_card : #K = Fintype.card V := by
      have := hKS.card_add_card_eq
      rw [hS, Finset.card_empty, add_zero] at this
      exact this
    rw [hK_card]
    rcases isEmpty_or_nonempty V with hemp | hne
    · rw [G.minDegree_of_subsingleton]
      exact Nat.zero_le _
    · let v : V := Classical.arbitrary V
      exact (G.minDegree_le_degree v).trans (G.degree_lt_card_verts v).le

private lemma minTriangleHitting_le_choose_two_of_isSplitGraphPartition {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {K S : Finset V}
    (hKS : IsSplitGraphPartition G K S) :
    G.minTriangleHitting ≤ (#K).choose 2 := by
  obtain ⟨hdisj, hunion, hK, hS⟩ := isSplitGraphPartition_iff.mp hKS
  have hS_bot : G.induce (S : Set V) = ⊥ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [SimpleGraph.induce_adj, SimpleGraph.bot_adj, iff_false]
    exact fun hadj ↦ hS hu hv hadj.ne hadj
  calc G.minTriangleHitting ≤ G.bipartiteDist := minTriangleHitting_le_bipartiteDist G
    _ ≤ #(G.induce (K : Set V)).edgeFinset + #(G.induce (S : Set V)).edgeFinset :=
        G.bipartiteDist_le_card_edgeFinset_induce_add ⟨hdisj, hunion⟩
    _ = (#K).choose 2 := by
        rw [show #(G.induce (K : Set V)).edgeFinset = (#K).choose 2 by
          convert card_edgeFinset_induce_clique G hK]
        simp [hS_bot]

private lemma five_to_eight_arith {n k d ν τ nuKn : ℕ}
    (h5 : 5 ≤ n) (h8 : n ≤ 8) (hd : d = (3 * n + 4) / 5)
    (hk_lo : d ≤ k) (hk_hi : k ≤ n)
    (hτ : 4 * τ + n ≤ k * (k - 1) + 2 * (n - k) * k + 1)
    (hν : (k * (k - 1) * (k - 2) + 3 * (n - k) * (d * (d - 1))) * nuKn ≤
      n * (n - 1) * (n - 2) * ν)
    (hKn : 6 * nuKn = n * (n - 1) - 2 * federSubiDefect n) :
    τ ≤ 2 * ν := by
  subst hd
  interval_cases n <;>
    (simp only [federSubiDefect_def] at hKn
     norm_num at hk_lo hτ hν hKn
     interval_cases k <;> norm_num at hτ hν <;> omega)

private lemma dense_split_five_to_eight {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {K S : Finset V}
    (hKS : IsSplitGraphPartition G K S)
    (hdeg : 3 * Fintype.card V ≤ 5 * G.minDegree)
    (hlo : 5 ≤ Fintype.card V) (hhi : Fintype.card V ≤ 8) :
    G.SatisfiesTuzaBound := by
  rw [SimpleGraph.satisfiesTuzaBound_iff]
  have hconn : G.Connected :=
    connected_of_isSplitGraphPartition_of_minDegree_pos G hKS (by omega)
  have hprop10 := four_mul_minTriangleHitting_add_card_le_of_connected G hconn
  rw [card_edgeFinset_of_isSplitGraphPartition G hKS] at hprop10
  have hsum_deg : ∑ u ∈ S, G.degree u ≤ #S * #K := by
    calc ∑ u ∈ S, G.degree u ≤ ∑ _u ∈ S, #K := Finset.sum_le_sum fun u hu ↦ by
            rw [← G.card_neighborFinset_eq_degree]
            exact Finset.card_le_card (neighborFinset_subset_left_of_mem_right hKS hu)
      _ = #S * #K := by simp
  have hsum_choose : #S * (G.minDegree).choose 2 ≤ ∑ u ∈ S, (G.degree u).choose 2 := by
    calc #S * (G.minDegree).choose 2 = ∑ _u ∈ S, (G.minDegree).choose 2 := by simp
      _ ≤ ∑ u ∈ S, (G.degree u).choose 2 := Finset.sum_le_sum fun u _ ↦
          Nat.choose_le_choose 2 (G.minDegree_le_degree u)
  have hcor8 := choose_three_mul_maxEdgeDisjointTriangles_ge G
  rw [triangleCount_of_isSplitGraphPartition G hKS] at hcor8
  have hcard_sum : #K + #S = Fintype.card V := hKS.card_add_card_eq
  have hdk : G.minDegree ≤ #K := minDegree_le_card_clique_of_isSplitGraphPartition G hKS
  have hKn : 6 * (⊤ : SimpleGraph V).maxEdgeDisjointTriangles =
      Fintype.card V * (Fintype.card V - 1) - 2 * federSubiDefect (Fintype.card V) := by
    have h3 := three_mul_maxEdgeDisjointTriangles_top_eq_of_fintype (V := V) (by omega)
    have h2c := two_mul_choose_two_nat (Fintype.card V)
    have hdef := federSubiDefect_le_choose_two (Fintype.card V)
    omega
  have hS_eq : #S = Fintype.card V - #K := by omega
  have hτ : 4 * G.minTriangleHitting + Fintype.card V ≤
      #K * (#K - 1) + 2 * (Fintype.card V - #K) * #K + 1 := by
    have h2c := two_mul_choose_two_nat #K
    rw [hS_eq] at hsum_deg
    have h2sum : 2 * ∑ u ∈ S, G.degree u ≤ 2 * (Fintype.card V - #K) * #K := by
      calc 2 * ∑ u ∈ S, G.degree u ≤ 2 * ((Fintype.card V - #K) * #K) :=
            Nat.mul_le_mul_left 2 hsum_deg
        _ = 2 * (Fintype.card V - #K) * #K := by ring
    rw [Nat.mul_add] at hprop10
    omega
  set d : ℕ := (3 * Fintype.card V + 4) / 5
  have hd_le : d ≤ G.minDegree := by omega
  have hchoose_mono : d.choose 2 ≤ (G.minDegree).choose 2 := Nat.choose_le_choose 2 hd_le
  have hν : (#K * (#K - 1) * (#K - 2) + 3 * (Fintype.card V - #K) * (d * (d - 1))) *
      (⊤ : SimpleGraph V).maxEdgeDisjointTriangles ≤
      Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 2) *
        G.maxEdgeDisjointTriangles := by
    have h1 : (#K).choose 3 + #S * d.choose 2 ≤ (#K).choose 3 + ∑ u ∈ S, (G.degree u).choose 2 :=
      Nat.add_le_add_left ((Nat.mul_le_mul_left #S hchoose_mono).trans hsum_choose) _
    have h2 : ((#K).choose 3 + #S * d.choose 2) * (⊤ : SimpleGraph V).maxEdgeDisjointTriangles ≤
        (Fintype.card V).choose 3 * G.maxEdgeDisjointTriangles :=
      (Nat.mul_le_mul_right _ h1).trans hcor8
    have h6 := Nat.mul_le_mul_left 6 h2
    have h6k := six_mul_choose_three_nat #K
    have h2d := two_mul_choose_two_nat d
    have h6n := six_mul_choose_three_nat (Fintype.card V)
    calc (#K * (#K - 1) * (#K - 2) + 3 * (Fintype.card V - #K) * (d * (d - 1))) *
            (⊤ : SimpleGraph V).maxEdgeDisjointTriangles
        = 6 * (((#K).choose 3 + #S * d.choose 2) *
            (⊤ : SimpleGraph V).maxEdgeDisjointTriangles) := by
          rw [← h6k, ← h2d, ← hS_eq]; ring
      _ ≤ 6 * ((Fintype.card V).choose 3 * G.maxEdgeDisjointTriangles) := h6
      _ = Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 2) *
            G.maxEdgeDisjointTriangles := by rw [← h6n]; ring
  exact five_to_eight_arith hlo hhi rfl (hd_le.trans hdk) (by omega) hτ hν hKn

private lemma dense_split_case1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {K S : Finset V}
    (hKS : IsSplitGraphPartition G K S)
    (hdeg : 3 * Fintype.card V ≤ 5 * G.minDegree)
    (h2 : 2 ≤ Fintype.card V) (hkS : #K ≤ #S) :
    G.SatisfiesTuzaBound := by
  rw [SimpleGraph.satisfiesTuzaBound_iff]
  have hcard_sum : #K + #S = Fintype.card V := hKS.card_add_card_eq
  have hS_pos : 0 < #S := by omega
  have hcor9 := max_card_mul_maxEdgeDisjointTriangles_ge_splitCrossTriangles G hKS
  rw [Nat.max_eq_left hkS, card_splitCrossTriangles_eq G hKS] at hcor9
  have hsum_choose : #S * (G.minDegree).choose 2 ≤ ∑ u ∈ S, (G.degree u).choose 2 := by
    calc #S * (G.minDegree).choose 2 = ∑ _u ∈ S, (G.minDegree).choose 2 := by simp
      _ ≤ ∑ u ∈ S, (G.degree u).choose 2 := Finset.sum_le_sum fun u _ ↦
          Nat.choose_le_choose 2 (G.minDegree_le_degree u)
  have hν_ge : (G.minDegree).choose 2 ≤ G.maxEdgeDisjointTriangles :=
    Nat.le_of_mul_le_mul_left (hsum_choose.trans hcor9) hS_pos
  have hτ_le : G.minTriangleHitting ≤ (#K).choose 2 :=
    minTriangleHitting_le_choose_two_of_isSplitGraphPartition G hKS
  have h2τ := two_mul_choose_two_nat #K
  have h2ν := two_mul_choose_two_nat G.minDegree
  have hδ_pos : 2 ≤ G.minDegree := by omega
  have hτ_bound : 8 * G.minTriangleHitting ≤ Fintype.card V * (Fintype.card V - 2) := by
    have hk2 : 2 * #K ≤ Fintype.card V := by omega
    have h4mul : 4 * (#K * (#K - 1)) ≤ (2 * #K) * (2 * #K - 2) := by
      cases #K with
      | zero => simp
      | succ m =>
        rw [Nat.add_sub_cancel, show 2 * (m + 1) - 2 = 2 * m by omega]
        linarith
    calc 8 * G.minTriangleHitting ≤ 4 * (2 * (#K).choose 2) := by omega
      _ = 4 * (#K * (#K - 1)) := by rw [h2τ]
      _ ≤ (2 * #K) * (2 * #K - 2) := h4mul
      _ ≤ Fintype.card V * (Fintype.card V - 2) := Nat.mul_le_mul hk2 (Nat.sub_le_sub_right hk2 2)
  have hν_bound : Fintype.card V * (Fintype.card V - 2) ≤ 16 * G.maxEdgeDisjointTriangles := by
    have h1 : 25 * (Fintype.card V * (Fintype.card V - 2)) ≤
        25 * (4 * (G.minDegree * (G.minDegree - 1))) := by
      have h5d' : 3 * Fintype.card V - 5 ≤ 5 * G.minDegree - 5 := Nat.sub_le_sub_right hdeg 5
      have hmul : (3 * Fintype.card V) * (3 * Fintype.card V - 5) ≤
          (5 * G.minDegree) * (5 * G.minDegree - 5) := Nat.mul_le_mul hdeg h5d'
      have hlhs : 4 * ((5 * G.minDegree) * (5 * G.minDegree - 5)) =
          25 * (4 * (G.minDegree * (G.minDegree - 1))) := by
        obtain ⟨m, hm⟩ : ∃ m, G.minDegree = m + 1 := ⟨G.minDegree - 1, by omega⟩
        rw [hm, show 5 * (m + 1) - 5 = 5 * m by omega, show m + 1 - 1 = m by omega]
        ring
      have hrhs : 25 * (Fintype.card V * (Fintype.card V - 2)) ≤
          4 * ((3 * Fintype.card V) * (3 * Fintype.card V - 5)) := by
        obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 2 := ⟨Fintype.card V - 2, by omega⟩
        rw [hm, show 3 * (m + 2) - 5 = 3 * m + 1 by omega, show m + 2 - 2 = m by omega]
        nlinarith
      omega
    have h2' : Fintype.card V * (Fintype.card V - 2) ≤ 4 * (G.minDegree * (G.minDegree - 1)) := by
      omega
    calc Fintype.card V * (Fintype.card V - 2) ≤ 4 * (G.minDegree * (G.minDegree - 1)) := h2'
      _ = 4 * (2 * (G.minDegree).choose 2) := by rw [h2ν]
      _ ≤ 16 * G.maxEdgeDisjointTriangles := by omega
  omega

private lemma six_mul_maxEdgeDisjointTriangles_top_ge_sq_sub {V : Type*} [Fintype V]
    [DecidableEq V] (hn : 2 ≤ Fintype.card V) :
    (Fintype.card V : ℤ) ^ 2 - 2 * (Fintype.card V : ℤ) - 3 ≤
      6 * ((⊤ : SimpleGraph V).maxEdgeDisjointTriangles : ℤ) := by
  have hlb := maxEdgeDisjointTriangles_top_lower_bound_of_fintype (V := V) hn
  have h6R : (2 * ((Fintype.card V).choose 2 : ℝ) - (Fintype.card V : ℝ) - 3) ≤
      6 * ((⊤ : SimpleGraph V).maxEdgeDisjointTriangles : ℝ) := by linarith
  have h2c : 2 * ((Fintype.card V).choose 2 : ℤ) =
      (Fintype.card V : ℤ) * ((Fintype.card V : ℤ) - 1) := by
    have hz : (2 * ((Fintype.card V).choose 2) : ℤ) =
        ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℤ) := by
      exact_mod_cast two_mul_choose_two_nat (Fintype.card V)
    push_cast at hz
    rw [Int.ofNat_sub (by omega)] at hz
    push_cast at hz
    exact hz
  have h6Z : (2 * ((Fintype.card V).choose 2 : ℤ) - (Fintype.card V : ℤ) - 3) ≤
      6 * ((⊤ : SimpleGraph V).maxEdgeDisjointTriangles : ℤ) := by
    exact_mod_cast h6R
  linarith

private lemma dense_split_case2_of_s_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {K S : Finset V}
    (hKS : IsSplitGraphPartition G K S) (hdeg : 3 * Fintype.card V ≤ 5 * G.minDegree)
    (h5 : 5 ≤ Fintype.card V) (hS0 : #S = 0) :
    G.SatisfiesTuzaBound := by
  rw [SimpleGraph.satisfiesTuzaBound_iff]
  obtain ⟨_, hunion, hK, _⟩ := isSplitGraphPartition_iff.mp hKS
  have hconn : G.Connected :=
    connected_of_isSplitGraphPartition_of_minDegree_pos G hKS (by omega)
  have hprop10 := four_mul_minTriangleHitting_add_card_le_of_connected G hconn
  rw [card_edgeFinset_of_isSplitGraphPartition G hKS] at hprop10
  have hS_emp : S = ∅ := Finset.card_eq_zero.mp hS0
  have hK_eq : K = Finset.univ := by simpa [hS_emp] using hunion
  have hG_iso : G ≃g (⊤ : SimpleGraph V) :=
    ⟨Equiv.refl V, fun {u v} ↦ ⟨fun hne ↦
      hK (hK_eq ▸ Finset.mem_univ u) (hK_eq ▸ Finset.mem_univ v) hne.ne, fun hadj ↦ hadj.ne⟩⟩
  have h6ν := six_mul_maxEdgeDisjointTriangles_top_ge_of_five_le_of_fintype (V := V) h5
  rw [← SimpleGraph.maxEdgeDisjointTriangles_eq_of_iso hG_iso] at h6ν
  have hK_card : #K = Fintype.card V := by have := hKS.card_add_card_eq; omega
  rw [hS_emp, Finset.sum_empty, add_zero, hK_card] at hprop10
  have h2c := two_mul_choose_two_nat (Fintype.card V)
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 5 := ⟨Fintype.card V - 5, by omega⟩
  have h1 : 4 * G.minTriangleHitting ≤ m * m + 8 * m + 16 := by
    rw [hm, show m + 5 - 1 = m + 4 by omega] at h2c
    rw [hm] at hprop10
    have hmul : (m + 5) * (m + 4) = m * m + 9 * m + 20 := by ring
    omega
  have h2 : m * m + 7 * m + 12 ≤ 6 * G.maxEdgeDisjointTriangles := by
    rw [hm, show m + 5 - 2 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega] at h6ν
    have hmul : (m + 3) * (m + 4) = m * m + 7 * m + 12 := by ring
    omega
  omega

private lemma dense_split_case2_arith {n k s δ ν τ D D₂ k2 k3 : ℤ}
    (hn9 : 9 ≤ n) (hs_pos : 0 < s) (hkn : k + s = n) (hδk : δ ≤ k) (h5δ : 3 * n ≤ 5 * δ)
    (hD_ge : s * δ ≤ D) (hcs : D ^ 2 ≤ s * D₂)
    (hk2 : 2 * k2 = k * (k - 1)) (hk3 : 6 * k3 = k * (k - 1) * (k - 2))
    (hν : (n ^ 2 - 2 * n - 3) * (2 * k3 + D₂ - D) ≤ 2 * (n * (n - 1) * (n - 2)) * ν)
    (hτ : 4 * τ + n ≤ 2 * k2 + 2 * D + 1) :
    τ ≤ 2 * ν := by
  let A : ℤ := 4 * (n ^ 2 - 2 * n - 3)
  let B : ℤ := n * (n - 1) * (n - 2)
  have hA_pos : 0 < A := by dsimp [A]; nlinarith
  have hB_pos : 0 < B := by dsimp [B]; nlinarith
  have hν_ineq : A * (2 * k3 + D₂ - D) ≤ 8 * B * ν := by
    dsimp [A, B]; linarith
  have hτ_ineq : 4 * τ ≤ k * (k - 1) + 2 * D + 1 - n := by linarith
  have hmain_s : s * (A * (2 * k3) - B * (k * (k - 1) + 1 - n)) +
      (A * D ^ 2 - (A + 2 * B) * s * D) ≤ 4 * B * s * (2 * ν - τ) := by
    have h8νs : A * s * (2 * k3) + A * D ^ 2 - A * s * D ≤ 8 * B * s * ν := by
      have hmul_s := mul_le_mul_of_nonneg_left hν_ineq hs_pos.le
      have hcs_A : A * D ^ 2 ≤ A * (s * D₂) := mul_le_mul_of_nonneg_left hcs hA_pos.le
      linarith
    have h4τs : 4 * B * s * τ ≤ B * s * (k * (k - 1) + 1 - n) + 2 * B * s * D := by
      have hmul_Bs := mul_le_mul_of_nonneg_left hτ_ineq (mul_nonneg hB_pos.le hs_pos.le)
      linarith
    linarith
  have hpoly_nn : 0 ≤ 14 * n ^ 3 - 38 * n ^ 2 - 52 * n + 60 := by
    have hm_nn : 0 ≤ n - 9 := by linarith
    have hpoly : 14 * n ^ 3 - 38 * n ^ 2 - 52 * n + 60 =
        14 * (n - 9) ^ 3 + 340 * (n - 9) ^ 2 + 2666 * (n - 9) + 6720 := by ring
    rw [hpoly]
    positivity
  have hderiv_pos : 0 ≤ 2 * A * δ - A - 2 * B := by
    have hstep : 14 * n ^ 3 - 38 * n ^ 2 - 52 * n + 60 ≤ 5 * (2 * A * δ - A - 2 * B) := by
      have h1 : 6 * n * A ≤ 10 * A * δ := by nlinarith
      dsimp [A, B] at h1 ⊢
      linarith
    linarith
  have hquad_D : s ^ 2 * (A * δ ^ 2 - (A + 2 * B) * δ) ≤ A * D ^ 2 - (A + 2 * B) * s * D := by
    have hdiff : (A * D ^ 2 - (A + 2 * B) * s * D) - s ^ 2 * (A * δ ^ 2 - (A + 2 * B) * δ) =
        (D - s * δ) * (A * (D - s * δ) + s * (2 * A * δ - A - 2 * B)) := by ring
    have hprod_nn : 0 ≤ (D - s * δ) * (A * (D - s * δ) + s * (2 * A * δ - A - 2 * B)) :=
      mul_nonneg (sub_nonneg.mpr hD_ge)
        (add_nonneg (mul_nonneg hA_pos.le (sub_nonneg.mpr hD_ge))
          (mul_nonneg hs_pos.le hderiv_pos))
    linarith
  have hdiv_s : A * (2 * k3) - B * (k * (k - 1) + 1 - n) +
      s * (A * δ ^ 2 - (A + 2 * B) * δ) ≤ 4 * B * (2 * ν - τ) := by
    have hmul_s : s * (A * (2 * k3) - B * (k * (k - 1) + 1 - n) +
        s * (A * δ ^ 2 - (A + 2 * B) * δ)) ≤ s * (4 * B * (2 * ν - τ)) := by
      linarith
    exact le_of_mul_le_mul_left hmul_s hs_pos
  have hδ_lower : (3 * n) ^ 2 * A - 5 * (A + 2 * B) * (3 * n) ≤
      25 * (A * δ ^ 2 - (A + 2 * B) * δ) := by
    have hdiff : 25 * (A * δ ^ 2 - (A + 2 * B) * δ) -
        ((3 * n) ^ 2 * A - 5 * (A + 2 * B) * (3 * n)) =
        (5 * δ - 3 * n) * (A * (5 * δ - 3 * n) + 3 * n * (2 * A) - 5 * (A + 2 * B)) := by
      ring
    have h2_nn : 0 ≤ A * (5 * δ - 3 * n) + 3 * n * (2 * A) - 5 * (A + 2 * B) := by
      have hpoly : 3 * n * (2 * A) - 5 * (A + 2 * B) =
          14 * n ^ 3 - 38 * n ^ 2 - 52 * n + 60 := by dsimp [A, B]; ring
      nlinarith
    have hprod_nn : 0 ≤ (5 * δ - 3 * n) *
        (A * (5 * δ - 3 * n) + 3 * n * (2 * A) - 5 * (A + 2 * B)) :=
      mul_nonneg (sub_nonneg.mpr h5δ) h2_nn
    linarith
  have hpoly_pos : 0 < 375 * (4 * B * (2 * ν - τ + 1)) := by
    let m : ℤ := n - 9
    let v : ℤ := 5 * k - 3 * n
    have hm_nn : 0 ≤ m := by dsimp [m]; linarith
    have hv_nn : 0 ≤ v := by dsimp [v]; linarith
    have hcomb : 3 * (5 * s) * ((3 * n) ^ 2 * A - 5 * (A + 2 * B) * (3 * n)) +
        375 * (A * (2 * k3) - B * (k * (k - 1) + 1 - n) + 4 * B) ≤
        375 * (4 * B * (2 * ν - τ + 1)) := by
      have hs1 : 3 * s * ((3 * n) ^ 2 * A - 5 * (A + 2 * B) * (3 * n)) ≤
          3 * s * (25 * (A * δ ^ 2 - (A + 2 * B) * δ)) :=
        mul_le_mul_of_nonneg_left hδ_lower (by linarith)
      linarith
    have hident : 3 * (5 * n - 5 * k) * ((3 * n) ^ 2 * A - 5 * (A + 2 * B) * (3 * n)) +
        375 * (A * (2 * k3) - B * (k * (k - 1) + 1 - n) + 4 * B) =
        (8280 + 3519 * m + 480 * m ^ 2 + 21 * m ^ 3) * (v - 3) ^ 2 +
        (2280 + 1919 * m + 380 * m ^ 2 + 21 * m ^ 3) * v +
        (240 + 64 * m + 4 * m ^ 2) * v ^ 3 +
        (476280 + 273015 * m + 62478 * m ^ 2 + 7116 * m ^ 3 + 402 * m ^ 4 + 9 * m ^ 5) := by
      have hk3'' : 3 * (2 * k3) = k * (k - 1) * (k - 2) := by linarith
      calc 3 * (5 * n - 5 * k) * ((3 * n) ^ 2 * A - 5 * (A + 2 * B) * (3 * n)) +
            375 * (A * (2 * k3) - B * (k * (k - 1) + 1 - n) + 4 * B)
          = 3 * (5 * n - 5 * k) * ((3 * n) ^ 2 * A - 5 * (A + 2 * B) * (3 * n)) +
              125 * A * (3 * (2 * k3)) - 375 * (B * (k * (k - 1) + 1 - n) - 4 * B) := by ring
        _ = 3 * (5 * n - 5 * k) * ((3 * n) ^ 2 * A - 5 * (A + 2 * B) * (3 * n)) +
              125 * A * (k * (k - 1) * (k - 2)) -
              375 * (B * (k * (k - 1) + 1 - n) - 4 * B) := by rw [hk3'']
        _ = (8280 + 3519 * m + 480 * m ^ 2 + 21 * m ^ 3) * (v - 3) ^ 2 +
              (2280 + 1919 * m + 380 * m ^ 2 + 21 * m ^ 3) * v +
              (240 + 64 * m + 4 * m ^ 2) * v ^ 3 +
              (476280 + 273015 * m + 62478 * m ^ 2 + 7116 * m ^ 3 +
                402 * m ^ 4 + 9 * m ^ 5) := by
            dsimp [m, v, A, B]; ring
    have hrhs_pos : 0 <
        (8280 + 3519 * m + 480 * m ^ 2 + 21 * m ^ 3) * (v - 3) ^ 2 +
        (2280 + 1919 * m + 380 * m ^ 2 + 21 * m ^ 3) * v +
        (240 + 64 * m + 4 * m ^ 2) * v ^ 3 +
        (476280 + 273015 * m + 62478 * m ^ 2 + 7116 * m ^ 3 + 402 * m ^ 4 + 9 * m ^ 5) := by
      positivity
    have h5s : 5 * s = 5 * n - 5 * k := by linarith
    rw [h5s, hident] at hcomb
    linarith
  have h2ντ : 0 < 2 * ν - τ + 1 := by
    by_contra! hle
    have hbad : 375 * (4 * B * (2 * ν - τ + 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) hle)
    linarith
  linarith

private lemma dense_split_case2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {K S : Finset V}
    (hKS : IsSplitGraphPartition G K S)
    (hdeg : 3 * Fintype.card V ≤ 5 * G.minDegree) (h9 : 9 ≤ Fintype.card V) :
    G.SatisfiesTuzaBound := by
  by_cases hS0 : #S = 0
  · exact dense_split_case2_of_s_zero G hKS hdeg (by omega) hS0
  · rw [SimpleGraph.satisfiesTuzaBound_iff]
    have hS_pos : 0 < #S := Nat.pos_of_ne_zero hS0
    have hconn : G.Connected :=
      connected_of_isSplitGraphPartition_of_minDegree_pos G hKS (by omega)
    have hprop10 := four_mul_minTriangleHitting_add_card_le_of_connected G hconn
    rw [card_edgeFinset_of_isSplitGraphPartition G hKS] at hprop10
    have hcor8 := choose_three_mul_maxEdgeDisjointTriangles_ge G
    rw [triangleCount_of_isSplitGraphPartition G hKS] at hcor8
    have htop := six_mul_maxEdgeDisjointTriangles_top_ge_sq_sub (V := V) (by omega)
    have hdk : G.minDegree ≤ #K := minDegree_le_card_clique_of_isSplitGraphPartition G hKS
    have hcard_sum : #K + #S = Fintype.card V := hKS.card_add_card_eq
    have hδk : (G.minDegree : ℤ) ≤ (#K : ℤ) := Int.ofNat_le.mpr hdk
    have hk_ge9 : 3 ≤ #K := by omega
    have hD_ge : (#S : ℤ) * (G.minDegree : ℤ) ≤ ∑ u ∈ S, (G.degree u : ℤ) := by
      have hnat : #S * G.minDegree ≤ ∑ u ∈ S, G.degree u := by
        calc #S * G.minDegree = ∑ _u ∈ S, G.minDegree := by simp
          _ ≤ ∑ u ∈ S, G.degree u := Finset.sum_le_sum fun u _ ↦ G.minDegree_le_degree u
      exact_mod_cast hnat
    have hcs : (∑ u ∈ S, (G.degree u : ℤ)) ^ 2 ≤
        (#S : ℤ) * ∑ u ∈ S, (G.degree u : ℤ) ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := S) (f := fun u ↦ (G.degree u : ℤ))
    have h6c3 : 6 * ((Fintype.card V).choose 3 : ℤ) =
        (Fintype.card V : ℤ) * ((Fintype.card V : ℤ) - 1) * ((Fintype.card V : ℤ) - 2) := by
      have h : (6 * (Fintype.card V).choose 3 : ℤ) =
          ((Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 2) : ℕ) : ℤ) := by
        exact_mod_cast six_mul_choose_three_nat (Fintype.card V)
      push_cast at h
      rw [Int.ofNat_sub (by omega), Int.ofNat_sub (by omega)] at h
      push_cast at h
      exact h
    have hk3 : 6 * ((#K).choose 3 : ℤ) = (#K : ℤ) * ((#K : ℤ) - 1) * ((#K : ℤ) - 2) := by
      have h : (6 * (#K).choose 3 : ℤ) = ((#K * (#K - 1) * (#K - 2) : ℕ) : ℤ) := by
        exact_mod_cast six_mul_choose_three_nat #K
      push_cast at h
      rw [Int.ofNat_sub (by omega), Int.ofNat_sub (by omega)] at h
      push_cast at h
      exact h
    have hk2 : 2 * ((#K).choose 2 : ℤ) = (#K : ℤ) * ((#K : ℤ) - 1) := by
      have h : (2 * (#K).choose 2 : ℤ) = ((#K * (#K - 1) : ℕ) : ℤ) := by
        exact_mod_cast two_mul_choose_two_nat #K
      push_cast at h
      rw [Int.ofNat_sub (by omega)] at h
      push_cast at h
      exact h
    have hsum_deg : 2 * ∑ u ∈ S, ((G.degree u).choose 2 : ℤ) =
        ∑ u ∈ S, (G.degree u : ℤ) ^ 2 - ∑ u ∈ S, (G.degree u : ℤ) := by
      have hnat : 2 * ∑ u ∈ S, (G.degree u).choose 2 + ∑ u ∈ S, G.degree u =
          ∑ u ∈ S, G.degree u ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have h2c := two_mul_choose_two_nat (G.degree u)
        rcases Nat.eq_zero_or_pos (G.degree u) with h0 | hpos
        · simp [h0]
        · have hz : (2 * (G.degree u).choose 2 : ℤ) =
              ((G.degree u * (G.degree u - 1) : ℕ) : ℤ) := by exact_mod_cast h2c
          push_cast at hz
          rw [Int.ofNat_sub hpos, Nat.cast_one] at hz
          have h1 : (2 * (G.degree u).choose 2 + G.degree u : ℤ) = (G.degree u : ℤ) ^ 2 := by
            linarith
          exact_mod_cast h1
      have hz : (2 * ∑ u ∈ S, (G.degree u).choose 2 + ∑ u ∈ S, G.degree u : ℤ) =
          ((∑ u ∈ S, G.degree u ^ 2 : ℕ) : ℤ) := by exact_mod_cast hnat
      push_cast at hz
      linarith
    have hν_ineq : ((Fintype.card V : ℤ) ^ 2 - 2 * (Fintype.card V : ℤ) - 3) *
        (2 * ((#K).choose 3 : ℤ) + ∑ u ∈ S, (G.degree u : ℤ) ^ 2 - ∑ u ∈ S, (G.degree u : ℤ)) ≤
        2 * ((Fintype.card V : ℤ) * ((Fintype.card V : ℤ) - 1) * ((Fintype.card V : ℤ) - 2)) *
          (G.maxEdgeDisjointTriangles : ℤ) := by
      have hc8Z : ((#K).choose 3 + ∑ u ∈ S, (G.degree u).choose 2 : ℤ) *
          ((⊤ : SimpleGraph V).maxEdgeDisjointTriangles : ℤ) ≤
          ((Fintype.card V).choose 3 : ℤ) * (G.maxEdgeDisjointTriangles : ℤ) := by
        exact_mod_cast hcor8
      have htri_nn : 0 ≤ ((#K).choose 3 + ∑ u ∈ S, (G.degree u).choose 2 : ℤ) := by
        exact_mod_cast Nat.zero_le ((#K).choose 3 + ∑ u ∈ S, (G.degree u).choose 2)
      have h6_top : ((#K).choose 3 + ∑ u ∈ S, (G.degree u).choose 2 : ℤ) *
          ((Fintype.card V : ℤ) ^ 2 - 2 * (Fintype.card V : ℤ) - 3) ≤
          ((Fintype.card V : ℤ) * ((Fintype.card V : ℤ) - 1) * ((Fintype.card V : ℤ) - 2)) *
            (G.maxEdgeDisjointTriangles : ℤ) := by
        calc ((#K).choose 3 + ∑ u ∈ S, (G.degree u).choose 2 : ℤ) *
              ((Fintype.card V : ℤ) ^ 2 - 2 * (Fintype.card V : ℤ) - 3)
            ≤ ((#K).choose 3 + ∑ u ∈ S, (G.degree u).choose 2 : ℤ) *
                (6 * ((⊤ : SimpleGraph V).maxEdgeDisjointTriangles : ℤ)) :=
              mul_le_mul_of_nonneg_left htop htri_nn
          _ = 6 * (((#K).choose 3 + ∑ u ∈ S, (G.degree u).choose 2 : ℤ) *
                ((⊤ : SimpleGraph V).maxEdgeDisjointTriangles : ℤ)) := by ring
          _ ≤ 6 * (((Fintype.card V).choose 3 : ℤ) * (G.maxEdgeDisjointTriangles : ℤ)) := by
              linarith
          _ = (6 * ((Fintype.card V).choose 3 : ℤ)) * (G.maxEdgeDisjointTriangles : ℤ) := by
              ring
          _ = ((Fintype.card V : ℤ) * ((Fintype.card V : ℤ) - 1) * ((Fintype.card V : ℤ) - 2)) *
                (G.maxEdgeDisjointTriangles : ℤ) := by rw [h6c3]
      push_cast at h6_top
      nlinarith [hsum_deg]
    have hτ_ineq : 4 * (G.minTriangleHitting : ℤ) + (Fintype.card V : ℤ) ≤
        2 * ((#K).choose 2 : ℤ) + 2 * ∑ u ∈ S, (G.degree u : ℤ) + 1 := by
      have hz : (4 * G.minTriangleHitting + Fintype.card V : ℤ) ≤
          2 * ((#K).choose 2 + ∑ u ∈ S, G.degree u) + 1 := by exact_mod_cast hprop10
      push_cast at hz
      linarith
    have hres := dense_split_case2_arith (n := Fintype.card V) (k := #K) (s := #S)
      (δ := G.minDegree) (ν := G.maxEdgeDisjointTriangles) (τ := G.minTriangleHitting)
      (D := ∑ u ∈ S, (G.degree u : ℤ)) (D₂ := ∑ u ∈ S, (G.degree u : ℤ) ^ 2)
      (k2 := (#K).choose 2) (k3 := (#K).choose 3)
      (by exact_mod_cast h9) (by exact_mod_cast hS_pos) (by exact_mod_cast hcard_sum) hδk
      (by exact_mod_cast hdeg) hD_ge hcs hk2 hk3 hν_ineq hτ_ineq
    exact_mod_cast hres

/-- **Theorem 5 (`\label{teorema:dense-split}`, `split2.tex:3-5, 77-153`)**:
every finite split graph `G = (K, S)` on `n` vertices with `δ(G) ≥ 3 * n / 5` satisfies Tuza's
conjecture `G.minTriangleHitting ≤ 2 * G.maxEdgeDisjointTriangles`. -/
theorem satisfiesTuzaBound_dense_split {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {K S : Finset V}
    (hKS : IsSplitGraphPartition G K S)
    (hdeg : 3 * (Fintype.card V : ℝ) / 5 ≤ (G.minDegree : ℝ)) :
    G.SatisfiesTuzaBound := by
  by_cases hV4 : Fintype.card V ≤ 4
  · exact G.satisfiesTuzaBound_of_card_le_four hV4
  · have hdeg_nat : 3 * Fintype.card V ≤ 5 * G.minDegree := by
      exact_mod_cast (by linarith : (3 * Fintype.card V : ℝ) ≤ 5 * (G.minDegree : ℝ))
    by_cases hV8 : Fintype.card V ≤ 8
    · exact dense_split_five_to_eight G hKS hdeg_nat (by omega) hV8
    · by_cases hkS : #K ≤ #S
      · exact dense_split_case1 G hKS hdeg_nat (by omega) hkS
      · exact dense_split_case2 G hKS hdeg_nat (by omega)

/-- **Theorem 5 (`\label{teorema:dense-split}`, `split2.tex:3-5, 77-153`), `SimpleGraph.IsSplit`
form**: every finite split graph `G` on `n` vertices with `δ(G) ≥ 3 * n / 5` satisfies Tuza's
conjecture. -/
theorem satisfiesTuzaBound_dense_split_of_isSplit {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hsplit : G.IsSplit)
    (hdeg : 3 * (Fintype.card V : ℝ) / 5 ≤ (G.minDegree : ℝ)) :
    G.SatisfiesTuzaBound := by
  obtain ⟨X, hX⟩ := isKLGraph_iff.mp ((isKLGraph_one_one_iff_isSplit G).mpr hsplit)
  have hKS : IsSplitGraphPartition G (X 0) (X 1) := by
    rw [isSplitGraphPartition_iff_isKLPartition]
    convert hX using 1
    ext i
    fin_cases i <;> rfl
  exact satisfiesTuzaBound_dense_split G hKS hdeg

end TheoremFive

end Papers.arxiv_2405_11409
