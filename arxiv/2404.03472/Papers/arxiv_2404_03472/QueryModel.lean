module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Michel, Alex Scott, "Lower bounds for
   graph reconstruction with maximal independent set queries", arXiv:2404.03472,
   https://arxiv.org/abs/2404.03472v1, DOI: https://doi.org/10.1016/j.tcs.2025.115121. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Sum

/-!
# Maximal Independent Set Query Model and Deterministic/Adaptive Strategies

This module formalizes the maximal independent set (MIS) graph reconstruction query model of
Lukas Michel and Alex Scott, *Lower bounds for graph reconstruction with maximal independent set
queries* (`arXiv:2404.03472v1`, `main.tex`), providing:

1. **Induced maximal independent sets (`IsMaximalIndepOn`)**: domination characterization,
   equivalence with Mathlib's `Maximal (G.induce Q).IsIndepSet`, and finite greedy extension
   from any independent subset of a query.
2. **MIS oracles (`IsMisOracle`) and `cliqueMisOracle`**: MIS oracle predicate and the explicit
   MIS oracle on clique-plus-independent-set graphs whose range over a query `Q` has size at most
   `|Q ∩ U| + 1` (and collapses to `Q \ U` whenever `Q` meets a universal neighbor set `W` of
   `U`).
3. **Deterministic non-adaptive query schemes and strategies (`IsMisQueryScheme`,
   `MisNonAdaptiveStrategy`, `minMisQueries`)**: query schemes with bounded maximum vertex degree,
   reconstruction strategy equivalence, universal `Choose(n, 2)` pair-query upper bound, minimal
   query count `minMisQueries`, and answer-table counting bound
   `MisNonAdaptiveStrategy.card_image_eval_le`.
4. **Adaptive strategies (`MisAdaptiveStrategy`)**: finite-depth adaptive query trees, execution
   `eval`, degree-bounded reconstruction `ReconstructsWithin`, finiteness over finite vertex types,
   and per-query branching bound `MisAdaptiveStrategy.card_image_eval_le`.
5. **Small concrete checks**: explicit 3-query scheme on `Fin 3`, exact value
   `minMisQueries (Fin 2) 1 = 1`, and concrete `cliqueMisOracle` verification on
   `⊤ : SimpleGraph (Fin 3)`.

## Main declarations

- `IsMaximalIndepOn`, `isMaximalIndepOn_def`, `isMaximalIndepOn_iff_maximal_induce`,
  `isMaximalIndepOn_finset_iff`, `exists_isMaximalIndepOn_superset`.
- `IsMisOracle`, `isMisOracle_def`, `cliqueMisOracle`, `cliqueMisOracle_mem_range`,
  `cliqueMisOracle_mem_range'`, `cliqueMisOracle_eq_sdiff_of_forall_adj`,
  `isMisOracle_cliqueMisOracle`.
- `forall_ncard_neighborSet_le_iff_maxDegree_le`, `IsMisQueryScheme`, `isMisQueryScheme_def`,
  `isMisQueryScheme_iff_maxDegree`, `MisNonAdaptiveStrategy`, `MisNonAdaptiveStrategy.eval`,
  `MisNonAdaptiveStrategy.eval_def`, `MisNonAdaptiveStrategy.eval_eq`,
  `MisNonAdaptiveStrategy.eval_congr`, `MisNonAdaptiveStrategy.ReconstructsWithin`,
  `MisNonAdaptiveStrategy.reconstructsWithin_def`, `instFiniteMisNonAdaptiveStrategy`,
  `exists_misNonAdaptiveStrategy_iff_exists_isMisQueryScheme`,
  `exists_isMisQueryScheme_powersetCard_two`, `exists_isMisQueryScheme_card`, `minMisQueries`,
  `minMisQueries_spec`, `minMisQueries_le`, `minMisQueries_le_choose_two`,
  `MisNonAdaptiveStrategy.card_image_eval_le`.
- `MisAdaptiveStrategy`, `MisAdaptiveStrategy.eval`, `MisAdaptiveStrategy.eval_done`,
  `MisAdaptiveStrategy.eval_query`, `MisAdaptiveStrategy.ReconstructsWithin`,
  `MisAdaptiveStrategy.reconstructsWithin_def`, `instFiniteMisAdaptiveStrategy`,
  `MisAdaptiveStrategy.card_image_eval_le`.
- `exists_isMisQueryScheme_fin_three`, `minMisQueries_fin_two_one`,
  `isMisOracle_cliqueMisOracle_top_fin_three`.

## Source correspondence

From `main.tex` (`arXiv:2404.03472v1`):

- Section 1 & Section 3 (L182–235, L362–395): MIS query model (`IsMaximalIndepOn`, `IsMisOracle`),
  query schemes (`IsMisQueryScheme`), and deterministic non-adaptive algorithms
  (`MisNonAdaptiveStrategy`, `minMisQueries`).
- Section 4 (L401–447): adaptive strategies (`MisAdaptiveStrategy`,
  `MisAdaptiveStrategy.card_image_eval_le`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_03472

open SimpleGraph

/-! ### 1. Maximal Independent Sets on Induced Subgraphs -/

section MaximalIndepOn

variable {V : Type*}

/-- A vertex set `I` is a maximal independent set of the subgraph of `G` induced by `Q` when
`I ⊆ Q`, `I` is independent in `G`, and every vertex in `Q \ I` has a `G`-neighbor in `I`. -/
def IsMaximalIndepOn (G : SimpleGraph V) (Q I : Set V) : Prop :=
  I ⊆ Q ∧ G.IsIndepSet I ∧ ∀ v ∈ Q, v ∉ I → ∃ u ∈ I, G.Adj u v

/-- Definitional unfolding of `IsMaximalIndepOn`. -/
theorem isMaximalIndepOn_def (G : SimpleGraph V) (Q I : Set V) :
    IsMaximalIndepOn G Q I ↔
      I ⊆ Q ∧ G.IsIndepSet I ∧ ∀ v ∈ Q, v ∉ I → ∃ u ∈ I, G.Adj u v :=
  Iff.rfl

/-- `IsMaximalIndepOn G Q I` holds if and only if `I ⊆ Q` and the subtype preimage of `I` in `Q`
is an inclusion-maximal independent set of `G.induce Q`. -/
theorem isMaximalIndepOn_iff_maximal_induce {G : SimpleGraph V} {Q I : Set V} :
    IsMaximalIndepOn G Q I ↔
      I ⊆ Q ∧ Maximal (G.induce Q).IsIndepSet ((Subtype.val : Q → V) ⁻¹' I) := by
  constructor
  · rintro ⟨hIQ, hInd, hDom⟩
    refine ⟨hIQ, ?_⟩
    rw [isMaximalIndepSet_iff]
    refine ⟨fun a ha b hb hab hadj ↦ hInd ha hb (Subtype.coe_ne_coe.mpr hab) hadj, ?_⟩
    intro T hT hsub x hxT
    by_contra hxI
    obtain ⟨u, huI, huv⟩ := hDom x.1 x.2 hxI
    have huQ : u ∈ Q := hIQ huI
    have huT : (⟨u, huQ⟩ : Q) ∈ T := hsub huI
    exact hT huT hxT (Subtype.coe_ne_coe.mp huv.ne) huv
  · rintro ⟨hIQ, hMax⟩
    rw [isMaximalIndepSet_iff] at hMax
    refine ⟨hIQ, ?_, fun v hvQ hvI ↦ ?_⟩
    · intro a ha b hb hab hadj
      exact @hMax.1 ⟨a, hIQ ha⟩ ha ⟨b, hIQ hb⟩ hb (Subtype.coe_ne_coe.mp hab) hadj
    · by_contra hno
      push Not at hno
      let vQ : Q := ⟨v, hvQ⟩
      have hTind : (G.induce Q).IsIndepSet (insert vQ ((Subtype.val : Q → V) ⁻¹' I)) := by
        rintro a (rfl | ha) b (rfl | hb) hab
        · exact (hab rfl).elim
        · exact fun hadj ↦ hno b.1 hb hadj.symm
        · exact hno a.1 ha
        · exact hMax.1 ha hb hab
      have hmem := hMax.2 _ hTind (Set.subset_insert vQ _) (Set.mem_insert vQ _)
      exact hvI hmem

/-- Finset version of `IsMaximalIndepOn`. -/
theorem isMaximalIndepOn_finset_iff {G : SimpleGraph V} {Q I : Finset V} :
    IsMaximalIndepOn G (Q : Set V) (I : Set V) ↔
      I ⊆ Q ∧ G.IsIndepSet (I : Set V) ∧ ∀ v ∈ Q, v ∉ I → ∃ u ∈ I, G.Adj u v := by
  simp [isMaximalIndepOn_def, Finset.subset_iff, Set.subset_def]

/-- Any independent subset `I₀ ⊆ Q` in a finite graph extends to a maximal independent set of the
induced subgraph on `Q`. -/
theorem exists_isMaximalIndepOn_superset [Finite V] {G : SimpleGraph V}
    {Q I₀ : Finset V} (hIQ : I₀ ⊆ Q) (hI₀ : G.IsIndepSet (I₀ : Set V)) :
    ∃ I : Finset V, I₀ ⊆ I ∧ IsMaximalIndepOn G (Q : Set V) (I : Set V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  suffices h : ∀ k : ℕ, ∀ I : Finset V, I ⊆ Q → G.IsIndepSet (I : Set V) →
      (Q \ I).card = k → ∃ J : Finset V, I ⊆ J ∧ IsMaximalIndepOn G (Q : Set V) (J : Set V) by
    exact h (Q \ I₀).card I₀ hIQ hI₀ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro I hsub hInd hk
    by_cases hdom : ∀ v ∈ Q, v ∉ I → ∃ u ∈ I, G.Adj u v
    · exact ⟨I, Finset.Subset.rfl, Finset.coe_subset.mpr hsub, hInd, hdom⟩
    · push Not at hdom
      obtain ⟨v, hvQ, hvI, hno⟩ := hdom
      have hsub' : insert v I ⊆ Q := Finset.insert_subset_iff.mpr ⟨hvQ, hsub⟩
      have hInd' : G.IsIndepSet ((insert v I : Finset V) : Set V) := by
        rw [Finset.coe_insert]
        rintro a (rfl | ha) b (rfl | hb) hab
        · exact (hab rfl).elim
        · exact fun hadj ↦ hno b hb hadj.symm
        · exact hno a ha
        · exact hInd ha hb hab
      have hcard' : (Q \ insert v I).card < k := by
        rw [← hk]
        refine Finset.card_lt_card (Finset.ssubset_iff.mpr ⟨v, by simp, ?_⟩)
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_sdiff.mpr ⟨hvQ, hvI⟩
        · exact Finset.mem_sdiff.mpr
            ⟨(Finset.mem_sdiff.mp hx').1,
              fun hxI ↦ (Finset.mem_sdiff.mp hx').2 (Finset.mem_insert_of_mem hxI)⟩
      obtain ⟨J, hIJ, hJ⟩ := ih _ hcard' (insert v I) hsub' hInd' rfl
      exact ⟨J, (Finset.subset_insert v I).trans hIJ, hJ⟩

end MaximalIndepOn

/-! ### 2. MIS Oracles and the Canonical Clique+IS Oracle -/

section Oracles

variable {V : Type*}

/-- A response function `oracle : Finset V → Finset V` is an MIS oracle for `G` if for
every query `Q : Finset V`, `oracle Q` is a maximal independent set of `G[Q]`. -/
def IsMisOracle (G : SimpleGraph V) (oracle : Finset V → Finset V) : Prop :=
  ∀ Q : Finset V, IsMaximalIndepOn G (Q : Set V) (oracle Q : Set V)

/-- Definitional unfolding of `IsMisOracle`. -/
theorem isMisOracle_def (G : SimpleGraph V) (oracle : Finset V → Finset V) :
    IsMisOracle G oracle ↔
      ∀ Q : Finset V, IsMaximalIndepOn G (Q : Set V) (oracle Q : Set V) :=
  Iff.rfl

/-- Canonical MIS oracle for graphs on `V` where `U` is a clique and `V \ U` is independent:
returns `Q \ U` whenever every vertex in `Q ∩ U` has a neighbor in `Q \ U`, and otherwise picks
an undominated vertex `u ∈ Q ∩ U` and returns `insert u (Q \ U)`. -/
noncomputable def cliqueMisOracle (U : Finset V) (G : SimpleGraph V) (Q : Finset V) : Finset V := by
  classical
  exact
    if h : ∃ u ∈ Q, u ∈ U ∧ ∀ w ∈ Q, w ∉ U → ¬ G.Adj u w then
      insert h.choose (Q \ U)
    else
      Q \ U

/-- On any graph and any query `Q`, `cliqueMisOracle U G Q` equals either `(Q : Set V) \ U` or
`insert u ((Q : Set V) \ U)` for some `u ∈ Q` with `u ∈ U`. -/
theorem cliqueMisOracle_mem_range (U : Finset V) (G : SimpleGraph V) (Q : Finset V) :
    (cliqueMisOracle U G Q : Set V) = (Q : Set V) \ U ∨
      ∃ u ∈ Q, u ∈ U ∧ (cliqueMisOracle U G Q : Set V) = insert u ((Q : Set V) \ U) := by
  classical
  dsimp only [cliqueMisOracle]
  split_ifs with h
  · exact Or.inr ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, by simp⟩
  · exact Or.inl (by simp)

/-- Version of `cliqueMisOracle_mem_range` with explicit `[DecidableEq V]`. -/
theorem cliqueMisOracle_mem_range' [DecidableEq V] (U : Finset V) (G : SimpleGraph V)
    (Q : Finset V) :
    cliqueMisOracle U G Q = Q \ U ∨ ∃ u ∈ Q ∩ U, cliqueMisOracle U G Q = insert u (Q \ U) := by
  rcases cliqueMisOracle_mem_range U G Q with h | ⟨u, huQ, huU, h⟩
  · left
    apply Finset.coe_inj.mp
    simpa using h
  · right
    refine ⟨u, Finset.mem_inter.mpr ⟨huQ, huU⟩, ?_⟩
    apply Finset.coe_inj.mp
    simpa using h

/-- If `U` and `W` are disjoint, every vertex of `U` is adjacent to every vertex of `W` in `G`,
and `Q ∩ W` is nonempty, then `cliqueMisOracle U G Q = Q \ U`. -/
theorem cliqueMisOracle_eq_sdiff_of_forall_adj [DecidableEq V] {U W : Finset V}
    {G : SimpleGraph V} {Q : Finset V} (hdisj : Disjoint U W)
    (hadj : ∀ u ∈ U, ∀ w ∈ W, G.Adj u w) (hQW : (Q ∩ W).Nonempty) :
    cliqueMisOracle U G Q = Q \ U := by
  classical
  apply Finset.coe_inj.mp
  dsimp only [cliqueMisOracle]
  split_ifs with h
  · exfalso
    obtain ⟨u, _, huU, hno⟩ := h
    obtain ⟨w, hw⟩ := hQW
    rw [Finset.mem_inter] at hw
    have hwU : w ∉ U := Finset.disjoint_right.mp hdisj hw.2
    exact hno w hw.1 hwU (hadj u huU w hw.2)
  · simp

/-- Whenever `U` is a clique in `G` and `V \ U` is an independent set, `cliqueMisOracle U G` is an
MIS oracle for `G`. -/
theorem isMisOracle_cliqueMisOracle {U : Finset V} {G : SimpleGraph V}
    (hU : G.IsClique (U : Set V)) (hUc : G.IsIndepSet (U : Set V)ᶜ) :
    IsMisOracle G (cliqueMisOracle U G) := by
  classical
  intro Q
  dsimp only [cliqueMisOracle]
  split_ifs with h
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_sdiff] at hx
      rcases hx with rfl | ⟨hxQ, _⟩
      · exact Finset.mem_coe.mpr h.choose_spec.1
      · exact hxQ
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_sdiff] at ha hb
      rcases ha with rfl | ⟨haQ, haU⟩ <;> rcases hb with rfl | ⟨hbQ, hbU⟩
      · exact (hab rfl).elim
      · exact h.choose_spec.2.2 b hbQ hbU
      · exact fun hba ↦ h.choose_spec.2.2 a haQ haU hba.symm
      · exact hUc haU hbU hab
    · intro v hvQ hvI
      have hvU : v ∈ U := by
        by_contra hvUc
        apply hvI
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_sdiff]
        exact Or.inr ⟨hvQ, hvUc⟩
      have huv : h.choose ≠ v := by
        intro heq
        apply hvI
        rw [← heq]
        exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
      exact ⟨h.choose, Finset.mem_coe.mpr (Finset.mem_insert_self _ _),
        hU h.choose_spec.2.1 hvU huv⟩
  · push Not at h
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_sdiff] at hx
      exact hx.1
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_sdiff] at ha hb
      exact hUc ha.2 hb.2 hab
    · intro v hvQ hvI
      have hvU : v ∈ U := by
        by_contra hvUc
        apply hvI
        simp only [Finset.mem_coe, Finset.mem_sdiff]
        exact ⟨hvQ, hvUc⟩
      obtain ⟨w, hwQ, hwU, hvw⟩ := h v hvQ hvU
      exact ⟨w, by simp [hwQ, hwU], hvw.symm⟩

end Oracles

/-! ### 3. Bounded-Degree Graphs, Query Schemes, and Non-Adaptive Strategies -/

section Deterministic

variable {V : Type*}

/-- Equivalence between `∀ v, (G.neighborSet v).ncard ≤ Δ` and `G.maxDegree ≤ Δ`. -/
theorem forall_ncard_neighborSet_le_iff_maxDegree_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} :
    (∀ v : V, (G.neighborSet v).ncard ≤ Δ) ↔ G.maxDegree ≤ Δ := by
  simp_rw [SimpleGraph.ncard_neighborSet]
  exact ⟨G.maxDegree_le_of_forall_degree_le Δ, fun h v ↦ (G.degree_le_maxDegree v).trans h⟩

/-- A family of queries `𝒬 : Finset (Finset V)` is a query scheme for graphs of maximum degree at
most `Δ` if for every pair of distinct graphs `G ≠ H` of maximum degree at most `Δ`, some `Q ∈ 𝒬`
admits no subset `I` that is a maximal independent set of both `G[Q]` and `H[Q]`. -/
def IsMisQueryScheme (Δ : ℕ) (𝒬 : Finset (Finset V)) : Prop :=
  ∀ ⦃G H : SimpleGraph V⦄,
    (∀ v : V, (G.neighborSet v).ncard ≤ Δ) →
    (∀ v : V, (H.neighborSet v).ncard ≤ Δ) →
    G ≠ H →
    ∃ Q ∈ 𝒬, ∀ I : Finset V,
      ¬ (IsMaximalIndepOn G (Q : Set V) (I : Set V) ∧
        IsMaximalIndepOn H (Q : Set V) (I : Set V))

/-- Definitional unfolding of `IsMisQueryScheme`. -/
theorem isMisQueryScheme_def (Δ : ℕ) (𝒬 : Finset (Finset V)) :
    IsMisQueryScheme Δ 𝒬 ↔
      ∀ ⦃G H : SimpleGraph V⦄,
        (∀ v : V, (G.neighborSet v).ncard ≤ Δ) →
        (∀ v : V, (H.neighborSet v).ncard ≤ Δ) →
        G ≠ H →
        ∃ Q ∈ 𝒬, ∀ I : Finset V,
          ¬ (IsMaximalIndepOn G (Q : Set V) (I : Set V) ∧
            IsMaximalIndepOn H (Q : Set V) (I : Set V)) :=
  Iff.rfl

/-- Characterization of `IsMisQueryScheme` using `G.maxDegree ≤ Δ` directly. -/
theorem isMisQueryScheme_iff_maxDegree [Fintype V] (Δ : ℕ) (𝒬 : Finset (Finset V)) :
    IsMisQueryScheme Δ 𝒬 ↔
      ∀ ⦃G H : SimpleGraph V⦄ [DecidableRel G.Adj] [DecidableRel H.Adj],
        G.maxDegree ≤ Δ → H.maxDegree ≤ Δ → G ≠ H →
        ∃ Q ∈ 𝒬, ∀ I : Finset V,
          ¬ (IsMaximalIndepOn G (Q : Set V) (I : Set V) ∧
            IsMaximalIndepOn H (Q : Set V) (I : Set V)) := by
  classical
  constructor
  · intro h G H _ _ hG hH hne
    exact h (forall_ncard_neighborSet_le_iff_maxDegree_le.mpr hG)
      (forall_ncard_neighborSet_le_iff_maxDegree_le.mpr hH) hne
  · intro h G H hG hH hne
    let _ := Classical.decRel G.Adj
    let _ := Classical.decRel H.Adj
    exact h (forall_ncard_neighborSet_le_iff_maxDegree_le.mp hG)
      (forall_ncard_neighborSet_le_iff_maxDegree_le.mp hH) hne

/-- A deterministic non-adaptive graph-reconstruction strategy over `V`: a query family `queries`
together with a reconstruction map `reconstruct`. -/
@[ext]
structure MisNonAdaptiveStrategy (V : Type*) where
  /-- The fixed collection of vertex-subset queries submitted in parallel. -/
  queries : Finset (Finset V)
  /-- Reconstruction rule applied to the oracle's answers. -/
  reconstruct : (Finset V → Finset V) → SimpleGraph V

/-- Evaluation of a non-adaptive strategy `S` on an answer table `ans`, masking all queries not
in `S.queries` to `∅` so that evaluation depends solely on answers to queries in `S.queries`. -/
noncomputable def MisNonAdaptiveStrategy.eval (S : MisNonAdaptiveStrategy V)
    (ans : Finset V → Finset V) : SimpleGraph V := by
  classical
  exact S.reconstruct fun Q ↦ if Q ∈ S.queries then ans Q else ∅

/-- Definitional unfolding of `MisNonAdaptiveStrategy.eval`. -/
theorem MisNonAdaptiveStrategy.eval_def (S : MisNonAdaptiveStrategy V)
    (ans : Finset V → Finset V) :
    S.eval ans = @S.reconstruct (fun Q ↦ @ite _ (Q ∈ S.queries) (Classical.propDecidable _)
      (ans Q) ∅) := by
  classical
  dsimp only [MisNonAdaptiveStrategy.eval]
  congr 1
  ext Q
  by_cases hQ : Q ∈ S.queries <;> simp [hQ]

/-- Decidable-equality evaluation identity for `MisNonAdaptiveStrategy.eval`. -/
theorem MisNonAdaptiveStrategy.eval_eq (S : MisNonAdaptiveStrategy V) [DecidableEq V]
    (ans : Finset V → Finset V) :
    S.eval ans = S.reconstruct fun Q ↦ if Q ∈ S.queries then ans Q else ∅ := by
  classical
  dsimp only [MisNonAdaptiveStrategy.eval]
  congr 1
  ext Q
  split_ifs <;> rfl

/-- Evaluation of a non-adaptive strategy depends only on `ans` restricted to `S.queries`. -/
theorem MisNonAdaptiveStrategy.eval_congr {S : MisNonAdaptiveStrategy V}
    {ans₁ ans₂ : Finset V → Finset V} (h : ∀ Q ∈ S.queries, ans₁ Q = ans₂ Q) :
    S.eval ans₁ = S.eval ans₂ := by
  classical
  dsimp only [MisNonAdaptiveStrategy.eval]
  congr 1
  ext Q
  by_cases hQ : Q ∈ S.queries
  · simp [hQ, h Q hQ]
  · simp [hQ]

/-- A non-adaptive strategy reconstructs all graphs of maximum degree at most `Δ` if it recovers
every such graph against every MIS oracle. -/
def MisNonAdaptiveStrategy.ReconstructsWithin (S : MisNonAdaptiveStrategy V)
    (Δ : ℕ) : Prop :=
  ∀ ⦃G : SimpleGraph V⦄, (∀ v : V, (G.neighborSet v).ncard ≤ Δ) →
    ∀ oracle, IsMisOracle G oracle → S.eval oracle = G

/-- Definitional unfolding of `MisNonAdaptiveStrategy.ReconstructsWithin`. -/
theorem MisNonAdaptiveStrategy.reconstructsWithin_def
    (S : MisNonAdaptiveStrategy V) (Δ : ℕ) :
    S.ReconstructsWithin Δ ↔
      ∀ ⦃G : SimpleGraph V⦄, (∀ v : V, (G.neighborSet v).ncard ≤ Δ) →
        ∀ oracle, IsMisOracle G oracle → S.eval oracle = G :=
  Iff.rfl

/-- Over a finite vertex type, `MisNonAdaptiveStrategy V` is finite. -/
noncomputable instance instFiniteMisNonAdaptiveStrategy [Finite V] :
    Finite (MisNonAdaptiveStrategy V) := by
  have : Fintype V := Fintype.ofFinite V
  have : Finite (Finset (Finset V) × ((Finset V → Finset V) → SimpleGraph V)) := inferInstance
  refine Finite.of_injective (fun S : MisNonAdaptiveStrategy V ↦ (S.queries, S.reconstruct)) ?_
  intro S₁ S₂ h
  cases S₁; cases S₂
  cases h
  rfl

/-- There exists a deterministic non-adaptive strategy with at most `t` queries reconstructing all
graphs of maximum degree at most `Δ` if and only if there exists a query scheme of cardinality at
most `t`. -/
theorem exists_misNonAdaptiveStrategy_iff_exists_isMisQueryScheme [Finite V] (Δ t : ℕ) :
    (∃ S : MisNonAdaptiveStrategy V, S.queries.card ≤ t ∧ S.ReconstructsWithin Δ) ↔
      ∃ 𝒬 : Finset (Finset V), 𝒬.card ≤ t ∧ IsMisQueryScheme Δ 𝒬 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  constructor
  · rintro ⟨S, hcard, hrec⟩
    refine ⟨S.queries, hcard, ?_⟩
    intro G H hG hH hne
    by_contra hbad
    push Not at hbad
    choose I hIG hIH using hbad
    have hvalidG : ∀ Q : Finset V, ∃ J : Finset V, IsMaximalIndepOn G (Q : Set V) (J : Set V) :=
      fun Q ↦ by
        have h0 : G.IsIndepSet ((∅ : Finset V) : Set V) := by simp [IsIndepSet]
        obtain ⟨J, _, hJ⟩ := exists_isMaximalIndepOn_superset (Finset.empty_subset Q) h0
        exact ⟨J, hJ⟩
    have hvalidH : ∀ Q : Finset V, ∃ J : Finset V, IsMaximalIndepOn H (Q : Set V) (J : Set V) :=
      fun Q ↦ by
        have h0 : H.IsIndepSet ((∅ : Finset V) : Set V) := by simp [IsIndepSet]
        obtain ⟨J, _, hJ⟩ := exists_isMaximalIndepOn_superset (Finset.empty_subset Q) h0
        exact ⟨J, hJ⟩
    let oG : Finset V → Finset V := fun Q ↦
      if hQ : Q ∈ S.queries then I Q hQ else (hvalidG Q).choose
    let oH : Finset V → Finset V := fun Q ↦
      if hQ : Q ∈ S.queries then I Q hQ else (hvalidH Q).choose
    have hoG : IsMisOracle G oG := fun Q ↦ by
      by_cases hQ : Q ∈ S.queries
      · simp only [oG, hQ, ↓reduceDIte]
        exact hIG Q hQ
      · simp only [oG, hQ, ↓reduceDIte]
        exact (hvalidG Q).choose_spec
    have hoH : IsMisOracle H oH := fun Q ↦ by
      by_cases hQ : Q ∈ S.queries
      · simp only [oH, hQ, ↓reduceDIte]
        exact hIH Q hQ
      · simp only [oH, hQ, ↓reduceDIte]
        exact (hvalidH Q).choose_spec
    have heq : S.eval oG = S.eval oH :=
      MisNonAdaptiveStrategy.eval_congr fun Q hQ ↦ by simp [oG, oH, hQ]
    rw [hrec hG oG hoG, hrec hH oH hoH] at heq
    exact hne heq
  · rintro ⟨𝒬, hcard, hqs⟩
    let recFn : (Finset V → Finset V) → SimpleGraph V := fun ans ↦
      if h : ∃ G : SimpleGraph V, (∀ v : V, (G.neighborSet v).ncard ≤ Δ) ∧
          ∀ Q ∈ 𝒬, IsMaximalIndepOn G (Q : Set V) (ans Q : Set V) then
        h.choose
      else
        ⊥
    refine ⟨⟨𝒬, recFn⟩, hcard, fun G hG oracle horacle ↦ ?_⟩
    have hex : ∃ H : SimpleGraph V, (∀ v : V, (H.neighborSet v).ncard ≤ Δ) ∧
        ∀ Q ∈ 𝒬,
          IsMaximalIndepOn H (Q : Set V) ((fun Q ↦ if Q ∈ 𝒬 then oracle Q else ∅) Q : Set V) :=
      ⟨G, hG, fun Q hQ ↦ by simp [hQ, horacle Q]⟩
    have heval : (⟨𝒬, recFn⟩ : MisNonAdaptiveStrategy V).eval oracle = hex.choose := by
      dsimp only [MisNonAdaptiveStrategy.eval, recFn]
      split_ifs with h
      · rfl
      · exact absurd (by simpa using hex) h
    rw [heval]
    by_contra hne
    obtain ⟨Q, hQ, hno⟩ := hqs hex.choose_spec.1 hG hne
    have h1 := hex.choose_spec.2 Q hQ
    simp only [hQ, ite_true] at h1
    exact hno (oracle Q) ⟨h1, horacle Q⟩

/-- The collection of all `2`-element subsets of `V` is unconditionally a query scheme for every
maximum degree bound `Δ`. -/
theorem exists_isMisQueryScheme_powersetCard_two [Fintype V] (Δ : ℕ) :
    IsMisQueryScheme Δ (Finset.univ.powersetCard 2 : Finset (Finset V)) := by
  classical
  intro G H _ _ hne
  have hex : ∃ u v : V, u ≠ v ∧ (G.Adj u v ↔ ¬ H.Adj u v) := by
    by_contra hno
    push Not at hno
    apply hne
    ext u v
    by_cases huv : u = v
    · subst huv; simp
    · have := hno u v huv
      tauto
  obtain ⟨u, v, huv, hadj⟩ := hex
  refine ⟨{u, v}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair huv⟩,
    fun I ⟨hIG, hIH⟩ ↦ ?_⟩
  by_cases hGuv : G.Adj u v
  · have hHuv : ¬ H.Adj u v := hadj.mp hGuv
    have huQ : u ∈ ({u, v} : Finset V) := Finset.mem_insert_self _ _
    have hvQ : v ∈ ({u, v} : Finset V) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have huI : u ∈ I := by
      by_contra hu
      obtain ⟨w, hwI, hwu⟩ := hIH.2.2 u huQ hu
      have hwQ : w ∈ ({u, v} : Finset V) := hIH.1 hwI
      rcases Finset.mem_insert.mp hwQ with rfl | hw'
      · exact hwu.ne rfl
      · rw [Finset.mem_singleton.mp hw'] at hwu
        exact hHuv hwu.symm
    have hvI : v ∈ I := by
      by_contra hv
      obtain ⟨w, hwI, hwv⟩ := hIH.2.2 v hvQ hv
      have hwQ : w ∈ ({u, v} : Finset V) := hIH.1 hwI
      rcases Finset.mem_insert.mp hwQ with rfl | hw'
      · exact hHuv hwv
      · rw [Finset.mem_singleton.mp hw'] at hwv
        exact hwv.ne rfl
    exact hIG.2.1 huI hvI huv hGuv
  · have hHuv : H.Adj u v := by tauto
    have huQ : u ∈ ({u, v} : Finset V) := Finset.mem_insert_self _ _
    have hvQ : v ∈ ({u, v} : Finset V) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have huI : u ∈ I := by
      by_contra hu
      obtain ⟨w, hwI, hwu⟩ := hIG.2.2 u huQ hu
      have hwQ : w ∈ ({u, v} : Finset V) := hIG.1 hwI
      rcases Finset.mem_insert.mp hwQ with rfl | hw'
      · exact hwu.ne rfl
      · rw [Finset.mem_singleton.mp hw'] at hwu
        exact hGuv hwu.symm
    have hvI : v ∈ I := by
      by_contra hv
      obtain ⟨w, hwI, hwv⟩ := hIG.2.2 v hvQ hv
      have hwQ : w ∈ ({u, v} : Finset V) := hIG.1 hwI
      rcases Finset.mem_insert.mp hwQ with rfl | hw'
      · exact hGuv hwv
      · rw [Finset.mem_singleton.mp hw'] at hwv
        exact hwv.ne rfl
    exact hIH.2.1 huI hvI huv hHuv

/-- Existence of a query scheme of some cardinality for every `[Finite V]` and `Δ`. -/
theorem exists_isMisQueryScheme_card (V : Type*) [Finite V] (Δ : ℕ) :
    ∃ t : ℕ, ∃ 𝒬 : Finset (Finset V), 𝒬.card = t ∧ IsMisQueryScheme Δ 𝒬 := by
  have : Fintype V := Fintype.ofFinite V
  exact ⟨_, Finset.univ.powersetCard 2, rfl, exists_isMisQueryScheme_powersetCard_two Δ⟩

/-- The minimum number of queries of a deterministic non-adaptive algorithm reconstructing all
graphs on `V` of maximum degree at most `Δ`. -/
noncomputable def minMisQueries (V : Type*) [Finite V] (Δ : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_isMisQueryScheme_card V Δ)

/-- There exists a query scheme of cardinality `minMisQueries V Δ` for maximum degree `Δ`. -/
theorem minMisQueries_spec (V : Type*) [Finite V] (Δ : ℕ) :
    ∃ 𝒬 : Finset (Finset V), 𝒬.card = minMisQueries V Δ ∧ IsMisQueryScheme Δ 𝒬 := by
  classical
  exact Nat.find_spec (exists_isMisQueryScheme_card V Δ)

/-- Any query scheme `𝒬` for maximum degree `Δ` satisfies `minMisQueries V Δ ≤ 𝒬.card`. -/
theorem minMisQueries_le [Finite V] {Δ : ℕ} {𝒬 : Finset (Finset V)}
    (h𝒬 : IsMisQueryScheme Δ 𝒬) : minMisQueries V Δ ≤ 𝒬.card := by
  classical
  exact Nat.find_min' (exists_isMisQueryScheme_card V Δ) ⟨𝒬, rfl, h𝒬⟩

/-- Every `n`-vertex graph reconstruction instance has `minMisQueries V Δ ≤ n.choose 2`. -/
theorem minMisQueries_le_choose_two (V : Type*) [Fintype V] (Δ : ℕ) :
    minMisQueries V Δ ≤ (Fintype.card V).choose 2 := by
  have h := minMisQueries_le (exists_isMisQueryScheme_powersetCard_two (V := V) Δ)
  simpa [Finset.card_powersetCard, Finset.card_univ] using h

/-- Image-counting bound for a non-adaptive strategy `S`: if for every graph `G ∈ 𝒢` and every
query `Q ∈ S.queries` the oracle output lies in `options Q`, then `S` can produce at most
`∏ Q ∈ S.queries, (options Q).card` distinct output graphs on `𝒢`. -/
theorem MisNonAdaptiveStrategy.card_image_eval_le [DecidableEq (SimpleGraph V)]
    (S : MisNonAdaptiveStrategy V)
    {𝒢 : Finset (SimpleGraph V)} {oracle : SimpleGraph V → Finset V → Finset V}
    {options : Finset V → Finset (Finset V)}
    (hopt : ∀ G ∈ 𝒢, ∀ Q ∈ S.queries, oracle G Q ∈ options Q) :
    (𝒢.image fun G ↦ S.eval (oracle G)).card ≤ ∏ Q ∈ S.queries, (options Q).card := by
  classical
  let tables : Finset (∀ Q : S.queries, Finset V) :=
    Fintype.piFinset fun Q : S.queries ↦ options Q.1
  let decode : (∀ Q : S.queries, Finset V) → SimpleGraph V := fun tbl ↦
    S.eval fun Q ↦ if hQ : Q ∈ S.queries then tbl ⟨Q, hQ⟩ else ∅
  have hsub : 𝒢.image (fun G ↦ S.eval (oracle G)) ⊆ tables.image decode := by
    intro H hH
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hH
    refine Finset.mem_image.mpr ⟨fun Q : S.queries ↦ oracle G Q.1, ?_, ?_⟩
    · exact Fintype.mem_piFinset.mpr fun Q ↦ hopt G hG Q.1 Q.2
    · exact MisNonAdaptiveStrategy.eval_congr fun Q hQ ↦ by simp [hQ]
  calc
    (𝒢.image fun G ↦ S.eval (oracle G)).card ≤ (tables.image decode).card :=
      Finset.card_le_card hsub
    _ ≤ tables.card := Finset.card_image_le
    _ = ∏ Q : S.queries, (options Q.1).card := Fintype.card_piFinset _
    _ = ∏ Q ∈ S.queries, (options Q).card :=
      Finset.prod_coe_sort S.queries (fun Q ↦ (options Q).card)

end Deterministic

/-! ### 4. Adaptive Strategies -/

section Adaptive

variable {V : Type*}

/-- A deterministic adaptive MIS query strategy of depth at most `t` over vertex type `V`:
either terminates immediately returning a reconstructed graph (`done`), or queries a vertex
subset `Q` and branches on the oracle's response (`query`). -/
inductive MisAdaptiveStrategy (V : Type*) : ℕ → Type _
  /-- Terminate with reconstructed graph `G`. -/
  | done {t : ℕ} (G : SimpleGraph V) : MisAdaptiveStrategy V t
  /-- Query vertex subset `Q` and continue with `next (oracle Q)`. -/
  | query {t : ℕ} (Q : Finset V) (next : Finset V → MisAdaptiveStrategy V t) :
      MisAdaptiveStrategy V (t + 1)

/-- Execute a deterministic adaptive strategy `S` against an answer table `oracle`. -/
@[expose]
def MisAdaptiveStrategy.eval {V : Type*} :
    ∀ {t : ℕ}, MisAdaptiveStrategy V t → (Finset V → Finset V) → SimpleGraph V
  | _, .done G, _ => G
  | _, .query Q next, oracle => (next (oracle Q)).eval oracle

/-- Evaluation of a terminating adaptive strategy `.done G` returns `G`. -/
@[simp, grind =]
theorem MisAdaptiveStrategy.eval_done {t : ℕ} (G : SimpleGraph V)
    (oracle : Finset V → Finset V) :
    (MisAdaptiveStrategy.done (t := t) G).eval oracle = G :=
  rfl

/-- Evaluation of a branching adaptive strategy `.query Q next` evaluates `next (oracle Q)`. -/
@[simp, grind =]
theorem MisAdaptiveStrategy.eval_query {t : ℕ} (Q : Finset V)
    (next : Finset V → MisAdaptiveStrategy V t) (oracle : Finset V → Finset V) :
    (MisAdaptiveStrategy.query Q next).eval oracle = (next (oracle Q)).eval oracle :=
  rfl

/-- An adaptive strategy of depth at most `t` reconstructs all graphs of maximum degree at most
`Δ` if it recovers every such graph against every MIS oracle. -/
def MisAdaptiveStrategy.ReconstructsWithin {t : ℕ}
    (S : MisAdaptiveStrategy V t) (Δ : ℕ) : Prop :=
  ∀ ⦃G : SimpleGraph V⦄, (∀ v : V, (G.neighborSet v).ncard ≤ Δ) →
    ∀ oracle, IsMisOracle G oracle → S.eval oracle = G

/-- Definitional unfolding of `MisAdaptiveStrategy.ReconstructsWithin`. -/
theorem MisAdaptiveStrategy.reconstructsWithin_def {t : ℕ}
    (S : MisAdaptiveStrategy V t) (Δ : ℕ) :
    S.ReconstructsWithin Δ ↔
      ∀ ⦃G : SimpleGraph V⦄, (∀ v : V, (G.neighborSet v).ncard ≤ Δ) →
        ∀ oracle, IsMisOracle G oracle → S.eval oracle = G :=
  Iff.rfl

/-- Over a finite vertex type, the type of depth-`t` adaptive strategies is finite. -/
noncomputable instance instFiniteMisAdaptiveStrategy [Finite V] (t : ℕ) :
    Finite (MisAdaptiveStrategy V t) := by
  induction t with
  | zero =>
    refine Finite.of_injective
      (fun S : MisAdaptiveStrategy V 0 ↦ match S with | .done G => G) ?_
    intro S₁ S₂ h
    cases S₁
    cases S₂
    simp only at h
    subst h
    rfl
  | succ t ih =>
    have : Fintype V := Fintype.ofFinite V
    have : Finite (MisAdaptiveStrategy V t) := ih
    let encode : MisAdaptiveStrategy V (t + 1) →
        SimpleGraph V ⊕ (Finset V × (Finset V → MisAdaptiveStrategy V t))
      | .done G => Sum.inl G
      | .query Q next => Sum.inr (Q, next)
    refine Finite.of_injective encode ?_
    intro S₁ S₂ h
    cases S₁ with
    | done G₁ =>
      cases S₂ with
      | done G₂ =>
        simp only [encode, Sum.inl.injEq] at h
        rw [h]
      | query _ _ =>
        simp [encode] at h
    | query Q₁ next₁ =>
      cases S₂ with
      | done _ =>
        simp [encode] at h
      | query Q₂ next₂ =>
        simp only [encode, Sum.inr.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rfl

/-- Image-counting bound for an adaptive strategy `S` of depth at most `t`: if `1 ≤ B` and on
every query `Q : Finset V` the oracle outputs across `𝒢` lie in some option set of size at most
`B`, then `S` produces at most `B ^ t` distinct output graphs on `𝒢`. -/
theorem MisAdaptiveStrategy.card_image_eval_le [DecidableEq (SimpleGraph V)]
    {t : ℕ} (S : MisAdaptiveStrategy V t)
    {B : ℕ} (hB : 1 ≤ B) {𝒢 : Finset (SimpleGraph V)}
    {oracle : SimpleGraph V → Finset V → Finset V}
    (hopt : ∀ Q : Finset V, ∃ opts : Finset (Finset V),
      opts.card ≤ B ∧ ∀ G ∈ 𝒢, oracle G Q ∈ opts) :
    (𝒢.image fun G ↦ S.eval (oracle G)).card ≤ B ^ t := by
  classical
  induction S generalizing 𝒢 with
  | @done t' G₀ =>
    have hsub :
        (𝒢.image fun G ↦ (MisAdaptiveStrategy.done (t := t') G₀).eval (oracle G)) ⊆ {G₀} := by
      intro H hH
      obtain ⟨G, _, rfl⟩ := Finset.mem_image.mp hH
      simp
    calc
      (𝒢.image fun G ↦ (MisAdaptiveStrategy.done (t := t') G₀).eval (oracle G)).card ≤
          ({G₀} : Finset (SimpleGraph V)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton G₀
      _ ≤ B ^ t' := Nat.one_le_pow t' B hB
  | @query t' Q next ih =>
    obtain ⟨opts, hopts_card, hopts_mem⟩ := hopt Q
    have hsub : (𝒢.image fun G ↦ (MisAdaptiveStrategy.query Q next).eval (oracle G)) ⊆
        opts.biUnion fun A ↦
          (𝒢.filter fun G ↦ oracle G Q = A).image fun G ↦ (next A).eval (oracle G) := by
      intro H hH
      obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hH
      refine Finset.mem_biUnion.mpr ⟨oracle G Q, hopts_mem G hG, ?_⟩
      exact Finset.mem_image.mpr ⟨G, Finset.mem_filter.mpr ⟨hG, rfl⟩, rfl⟩
    have hterm : ∀ A ∈ opts,
        ((𝒢.filter fun G ↦ oracle G Q = A).image fun G ↦ (next A).eval (oracle G)).card ≤
          B ^ t' := by
      intro A _
      refine ih A fun Q' ↦ ?_
      obtain ⟨opts', hcard', hmem'⟩ := hopt Q'
      exact ⟨opts', hcard', fun G hG ↦ hmem' G (Finset.mem_filter.mp hG).1⟩
    calc
      (𝒢.image fun G ↦ (MisAdaptiveStrategy.query Q next).eval (oracle G)).card ≤
          (opts.biUnion fun A ↦
            (𝒢.filter fun G ↦ oracle G Q = A).image fun G ↦
              (next A).eval (oracle G)).card := Finset.card_le_card hsub
      _ ≤ ∑ A ∈ opts,
          ((𝒢.filter fun G ↦ oracle G Q = A).image fun G ↦ (next A).eval (oracle G)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _A ∈ opts, B ^ t' := Finset.sum_le_sum hterm
      _ = opts.card * B ^ t' := by simp
      _ ≤ B * B ^ t' := Nat.mul_le_mul_right _ hopts_card
      _ = B ^ (t' + 1) := by rw [pow_succ']

end Adaptive

/-! ### 5. Small Concrete Checks -/

section ConcreteChecks

/-- Explicit 3-query reconstruction scheme on `Fin 3` consisting of all 2-element vertex sets. -/
theorem exists_isMisQueryScheme_fin_three (Δ : ℕ) :
    ∃ 𝒬 : Finset (Finset (Fin 3)), 𝒬.card = 3 ∧ IsMisQueryScheme Δ 𝒬 :=
  ⟨Finset.univ.powersetCard 2, by simp [Finset.card_powersetCard],
    exists_isMisQueryScheme_powersetCard_two Δ⟩

/-- Exact non-adaptive query complexity on two vertices with degree bound `1`:
`minMisQueries (Fin 2) 1 = 1`. -/
theorem minMisQueries_fin_two_one : minMisQueries (Fin 2) 1 = 1 := by
  classical
  refine le_antisymm ?_ ?_
  · refine (minMisQueries_le (𝒬 := {Finset.univ}) ?_).trans_eq (Finset.card_singleton _)
    intro G H _ _ hne
    refine ⟨Finset.univ, Finset.mem_singleton_self _, fun I ⟨hIG, hIH⟩ ↦ ?_⟩
    have hdiff : ¬ (G.Adj 0 1 ↔ H.Adj 0 1) := by
      intro hiff
      apply hne
      ext u v
      rcases Fin.exists_fin_two.mp ⟨u, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_two.mp ⟨v, rfl⟩ with rfl | rfl
      · simp
      · exact hiff
      · simp [adj_comm, hiff]
      · simp
    by_cases hG : G.Adj 0 1
    · have hH : ¬ H.Adj 0 1 := fun h ↦ hdiff (iff_of_true hG h)
      have h0I : (0 : Fin 2) ∈ I := by
        by_contra h0
        obtain ⟨u, _, hu⟩ := hIH.2.2 0 (Finset.mem_univ _) h0
        rcases Fin.exists_fin_two.mp ⟨u, rfl⟩ with rfl | rfl
        · exact hu.ne rfl
        · exact hH hu.symm
      have h1I : (1 : Fin 2) ∈ I := by
        by_contra h1
        obtain ⟨u, _, hu⟩ := hIH.2.2 1 (Finset.mem_univ _) h1
        rcases Fin.exists_fin_two.mp ⟨u, rfl⟩ with rfl | rfl
        · exact hH hu
        · exact hu.ne rfl
      exact hIG.2.1 h0I h1I (by decide) hG
    · have hH : H.Adj 0 1 := by
        by_contra hHn
        exact hdiff (iff_of_false hG hHn)
      have h0I : (0 : Fin 2) ∈ I := by
        by_contra h0
        obtain ⟨u, _, hu⟩ := hIG.2.2 0 (Finset.mem_univ _) h0
        rcases Fin.exists_fin_two.mp ⟨u, rfl⟩ with rfl | rfl
        · exact hu.ne rfl
        · exact hG hu.symm
      have h1I : (1 : Fin 2) ∈ I := by
        by_contra h1
        obtain ⟨u, _, hu⟩ := hIG.2.2 1 (Finset.mem_univ _) h1
        rcases Fin.exists_fin_two.mp ⟨u, rfl⟩ with rfl | rfl
        · exact hG hu
        · exact hu.ne rfl
      exact hIH.2.1 h0I h1I (by decide) hH
  · by_contra hlt
    push Not at hlt
    have hzero : minMisQueries (Fin 2) 1 = 0 := Nat.lt_one_iff.mp hlt
    obtain ⟨𝒬, hcard, h𝒬⟩ := minMisQueries_spec (Fin 2) 1
    rw [hzero, Finset.card_eq_zero] at hcard
    have hbot : ∀ v : Fin 2, ((⊥ : SimpleGraph (Fin 2)).neighborSet v).ncard ≤ 1 := by
      intro v
      simp
    have htop : ∀ v : Fin 2, ((⊤ : SimpleGraph (Fin 2)).neighborSet v).ncard ≤ 1 := by
      rw [forall_ncard_neighborSet_le_iff_maxDegree_le]
      simp
    have hne : (⊥ : SimpleGraph (Fin 2)) ≠ (⊤ : SimpleGraph (Fin 2)) := by
      intro heq
      have htop_adj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by simp
      rw [← heq] at htop_adj
      simp at htop_adj
    obtain ⟨Q, hQ, _⟩ := h𝒬 hbot htop hne
    rw [hcard] at hQ
    exact Finset.notMem_empty Q hQ

/-- Concrete verification of `cliqueMisOracle` on `⊤ : SimpleGraph (Fin 3)` with clique `{0, 1}`
and independent complement `{2}`. -/
theorem isMisOracle_cliqueMisOracle_top_fin_three :
    IsMisOracle (⊤ : SimpleGraph (Fin 3))
      (cliqueMisOracle ({0, 1} : Finset (Fin 3)) (⊤ : SimpleGraph (Fin 3))) := by
  refine isMisOracle_cliqueMisOracle ?_ ?_
  · intro a _ b _ hab
    exact hab
  · intro a ha b hb hab
    exfalso
    have ha' : a ≠ 0 ∧ a ≠ 1 := by simpa [Finset.mem_insert, Finset.mem_singleton] using ha
    have hb' : b ≠ 0 ∧ b ≠ 1 := by simpa [Finset.mem_insert, Finset.mem_singleton] using hb
    apply hab
    ext
    omega

end ConcreteChecks

end Papers.arxiv_2404_03472
