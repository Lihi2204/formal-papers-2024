module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiamiao Zhao, Mei Lu, "Generalized Turán
   problems for a matching and long cycles", arXiv:2412.18853 (v1),
   https://arxiv.org/abs/2412.18853.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2412_18853.Defs
public import Papers.arxiv_2412_18853.TutteBerge
public import Papers.arxiv_2412_18853.StarBlockDecomp
public import PaperLib.Combinatorics.ExtremalGraphTheory.AlphaCoreDisintegration
public import PaperLib.Combinatorics.ExtremalGraphTheory.LuoCliqueCircumference
public import PaperLib.Combinatorics.ExtremalGraphTheory.ExtremalSplitConnectivity
public import PaperLib.Combinatorics.ExtremalGraphTheory.DiracLongCycle

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2412_18853.KopylovWoodallEquality

/-!
# Section 1 Background Theorems, Section 2 Textbook Lemmas, and Repaired Corollaries 1.3 & 1.5

Formalizes and recalls the literature theorems cited in Sections 1 and 2 of Xiamiao Zhao and
Mei Lu, *Generalized Turán problems for a matching and long cycles* (`arXiv:2412.18853v1`),
together with sharp repairs, concrete counterexamples, and literal disproofs for the unguarded
boundary statements of Corollaries 1.3 and 1.5:
- Theorem 1.1 (Kopylov–Woodall bound and full extremal characterization for all `5 ≤ k ≤ n`,
  plus large-`n` uniqueness) and Theorem 1.2 (Fan et al. bound and full extremal
  characterization for all `2 ≤ k ≤ n - 1`, including small-`k` vacuity for `2 ≤ k ≤ 4`),
- Repaired Corollary 1.3 (`5 ≤ k ≤ n`), explicit `k = 4, n = 5` counterexamples, and literal
  disproof `not_cor_1_3_literal`,
- Theorem 1.4 (Luo 2018 bound, large-`n` equality characterization for
  `2 ≤ r ≤ ⌊(k - 1)/2⌋ + 1`, and unrestricted-`r` counterexample `K_{2,4}` at
  `(n, k, r) = (6, 5, 4)`),
- Repaired Corollary 1.5 (`2 ≤ r ≤ ⌊(k - 1)/2⌋ + 1`), explicit `k = 7, r = 5` counterexamples,
  and literal disproof `not_cor_1_5_literal`,
- Lemma 2.1 (star graph matching bound), Theorem 2.2 (Dirac), Theorem 2.3 (Erdős–Gallai), and
  Lemma 2.4 (Tutte–Berge).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_18853

open SimpleGraph Finset

/-! ### Section 1: Theorems 1.1–1.2, Repaired Corollary 1.3, and Literal Disproof -/

/-- Theorem 1.1 (Kopylov–Woodall): for `5 ≤ k ≤ |V|`, every `2`-connected `C_{≥ k}`-free graph
has at most `max (f_2(|V|, k, 2)) (f_2(|V|, k, ⌊(k - 1) / 2⌋))` edges, and attaining equality
forces `G` to be isomorphic to `H_{|V|, k, 2}` or `H_{|V|, k, ⌊(k - 1) / 2⌋}`. -/
theorem kopylov_woodall_bound {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hk : 5 ≤ k) (hn : k ≤ Fintype.card V)
    (h2 : G.IsVertexConnected 2) (hcyc : G.IsLongCycleFree k) :
    G.edgeFinset.card ≤
      max (extremalCliqueCount (Fintype.card V) k 2 2)
          (extremalCliqueCount (Fintype.card V) k ((k - 1) / 2) 2) ∧
    (G.edgeFinset.card =
      max (extremalCliqueCount (Fintype.card V) k 2 2)
          (extremalCliqueCount (Fintype.card V) k ((k - 1) / 2) 2) →
      Nonempty (G ≃g extremalSplitGraph (Fintype.card V) k 2) ∨
      Nonempty (G ≃g extremalSplitGraph (Fintype.card V) k ((k - 1) / 2))) := by
  classical
  refine ⟨?_, fun heq ↦ kopylov_woodall_eq_or hk hn h2 hcyc heq⟩
  rw [card_edgeFinset_eq_card_cliqueFinset_two]
  exact SimpleGraph.card_cliqueFinset_le_max_extremalCliqueCount_of_isVertexConnected_two
    hk hn le_rfl h2 hcyc

/-- Theorem 1.1 (Kopylov–Woodall, disjunction form): for `5 ≤ k ≤ |V|`, if `G` is `2`-connected
and `e(G) ≥ max (f_2(|V|, k, 2)) (f_2(|V|, k, ⌊(k - 1) / 2⌋))`, then either `G` contains a
cycle of length at least `k`, or `G ≃g H_{|V|, k, 2}`, or `G ≃g H_{|V|, k, ⌊(k - 1) / 2⌋}`. -/
theorem kopylov_woodall_theorem {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hk : 5 ≤ k) (hn : k ≤ Fintype.card V) (h2 : G.IsVertexConnected 2)
    (hge : max (extremalCliqueCount (Fintype.card V) k 2 2)
               (extremalCliqueCount (Fintype.card V) k ((k - 1) / 2) 2) ≤
      G.edgeFinset.card) :
    ¬ G.IsLongCycleFree k ∨
    Nonempty (G ≃g extremalSplitGraph (Fintype.card V) k 2) ∨
    Nonempty (G ≃g extremalSplitGraph (Fintype.card V) k ((k - 1) / 2)) := by
  by_cases hcyc : G.IsLongCycleFree k
  · obtain ⟨hle, heq_or⟩ := kopylov_woodall_bound hk hn h2 hcyc
    exact Or.inr (heq_or (Nat.le_antisymm hle hge))
  · exact Or.inl hcyc

/-- Large-`n` specialization of Theorem 1.1 (Kopylov–Woodall): for `5 ≤ k` and sufficiently large
`|V|`, every `2`-connected `C_{≥ k}`-free graph has at most `f_2(|V|, k, ⌊(k - 1) / 2⌋)` edges,
with equality if and only if `G ≃g H_{|V|, k, ⌊(k - 1) / 2⌋}`. -/
theorem kopylov_woodall_large_n {k : ℕ} (hk : 5 ≤ k) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → G.IsVertexConnected 2 → G.IsLongCycleFree k →
      G.edgeFinset.card ≤ extremalCliqueCount (Fintype.card V) k ((k - 1) / 2) 2 ∧
      (G.edgeFinset.card = extremalCliqueCount (Fintype.card V) k ((k - 1) / 2) 2 ↔
        Nonempty (G ≃g extremalSplitGraph (Fintype.card V) k ((k - 1) / 2))) := by
  obtain ⟨N, hN⟩ := SimpleGraph.exists_card_cliqueFinset_le_and_eq_iff_extremalSplitGraph_half
    hk (r := 2) le_rfl (by omega)
  refine ⟨N, fun G _ hn h2 hcyc ↦ ?_⟩
  classical
  rw [card_edgeFinset_eq_card_cliqueFinset_two]
  exact hN G hn h2 hcyc

private lemma degree_ge_two_of_isVertexConnected_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (v : V) :
    2 ≤ G.degree v := by
  classical
  obtain ⟨_, hconn, hcut⟩ := SimpleGraph.isVertexConnected_two_iff.mp h2
  have hcard3 : 3 ≤ Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using h2.add_one_le_natCard (n := 2)
  by_contra hlt
  by_cases h0 : G.degree v = 0
  · obtain ⟨w, hvw⟩ : ∃ w : V, w ≠ v := by
      by_contra hno; push Not at hno
      have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b ↦
        (hno a).trans (hno b).symm
      omega
    obtain ⟨p⟩ := hconn v w
    cases p with
    | nil => exact hvw rfl
    | @cons _ u _ huv _ =>
      have hmem : u ∈ G.neighborFinset v := by
        rw [SimpleGraph.mem_neighborFinset]; exact huv
      have hpos : 0 < G.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨u, hmem⟩
      omega
  · have hdeg1 : G.degree v = 1 := by omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg1
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hdeg1
    have hvu : G.Adj v u := by
      rw [← SimpleGraph.mem_neighborFinset, hu]; exact Finset.mem_singleton_self u
    obtain ⟨w, hwv, hwu⟩ : ∃ w : V, w ≠ v ∧ w ≠ u := by
      have hlt2 : ({v, u} : Finset V).card < (Finset.univ : Finset V).card := by
        rw [Finset.card_univ, Finset.card_pair hvu.ne]; omega
      obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      exact ⟨w, hw.1, hw.2⟩
    refine hcut u (SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support.mpr
      ⟨v, w, hvu.ne, hwu, hconn v w, fun p ↦ ?_⟩)
    cases p with
    | nil => exact (hwv rfl).elim
    | @cons _ y _ hvy _ =>
      have hyu : y = u := Finset.mem_singleton.mp
        (hu ▸ (by rw [SimpleGraph.mem_neighborFinset]; exact hvy))
      exact List.mem_cons_of_mem _ (hyu ▸ SimpleGraph.Walk.start_mem_support _)

/-- No `2`-connected graph on `n` vertices is `C_{≥ k}`-free when `2 ≤ k ≤ 4` and `k ≤ n - 1`.
In particular, any `2`-connected graph on at least `4` vertices contains a cycle of length at
least `4`. -/
theorem not_isLongCycleFree_of_isVertexConnected_two_of_le_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ}
    (hk2 : 2 ≤ k) (hk4 : k ≤ 4) (hkn : k ≤ Fintype.card V - 1)
    (h2 : G.IsVertexConnected 2) : ¬ G.IsLongCycleFree k := by
  classical
  intro hcyc
  have hlt := SimpleGraph.IsLongCycleFree.min_card_two_mul_lt_of_isVertexConnected_two
    hcyc h2 le_rfl (degree_ge_two_of_isVertexConnected_two h2)
  omega

/-- Theorem 1.2 (Fan et al.): for all `2 ≤ k ≤ |V| - 1`, every `2`-connected `C_{≥ k}`-free graph
has at most `max (f_2(|V|, k, 2)) (f_2(|V|, k, ⌊(k - 1) / 2⌋))` edges, and attaining equality
forces `G` to be isomorphic to `H_{|V|, k, 2}` or `H_{|V|, k, ⌊(k - 1) / 2⌋}`. For `5 ≤ k` this
follows from Theorem 1.1, while for `2 ≤ k ≤ 4` no `2`-connected `C_{≥ k}`-free graph exists. -/
theorem fan_et_al_bound {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hk : 2 ≤ k) (hn : k ≤ Fintype.card V - 1)
    (h2 : G.IsVertexConnected 2) (hcyc : G.IsLongCycleFree k) :
    G.edgeFinset.card ≤
      max (extremalCliqueCount (Fintype.card V) k 2 2)
          (extremalCliqueCount (Fintype.card V) k ((k - 1) / 2) 2) ∧
    (G.edgeFinset.card =
      max (extremalCliqueCount (Fintype.card V) k 2 2)
          (extremalCliqueCount (Fintype.card V) k ((k - 1) / 2) 2) →
      Nonempty (G ≃g extremalSplitGraph (Fintype.card V) k 2) ∨
      Nonempty (G ≃g extremalSplitGraph (Fintype.card V) k ((k - 1) / 2))) := by
  by_cases hk5 : 5 ≤ k
  · exact kopylov_woodall_bound hk5 (by omega) h2 hcyc
  · exact (not_isLongCycleFree_of_isVertexConnected_two_of_le_four
      hk (by omega) hn h2 hcyc).elim

/-- Theorem 1.2 (Fan et al., disjunction form): for all `2 ≤ k ≤ |V| - 1`, if `G` is
`2`-connected and `e(G) ≥ max (f_2(|V|, k, 2)) (f_2(|V|, k, ⌊(k - 1) / 2⌋))`, then either `G`
contains a cycle of length at least `k`, or `G ≃g H_{|V|, k, 2}`, or
`G ≃g H_{|V|, k, ⌊(k - 1) / 2⌋}`. -/
theorem fan_et_al_theorem {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hk : 2 ≤ k) (hn : k ≤ Fintype.card V - 1) (h2 : G.IsVertexConnected 2)
    (hge : max (extremalCliqueCount (Fintype.card V) k 2 2)
               (extremalCliqueCount (Fintype.card V) k ((k - 1) / 2) 2) ≤
      G.edgeFinset.card) :
    ¬ G.IsLongCycleFree k ∨
    Nonempty (G ≃g extremalSplitGraph (Fintype.card V) k 2) ∨
    Nonempty (G ≃g extremalSplitGraph (Fintype.card V) k ((k - 1) / 2)) := by
  by_cases hcyc : G.IsLongCycleFree k
  · obtain ⟨hle, heq_or⟩ := fan_et_al_bound hk hn h2 hcyc
    exact Or.inr (heq_or (Nat.le_antisymm hle hge))
  · exact Or.inl hcyc

/-- Repaired Corollary 1.3: for `5 ≤ k ≤ |V|`, every `2`-connected `{C_{≥ k}, M_{s+1}}`-free graph
has at most `max (extremalCliqueCount |V| k 2 2) (extremalCliqueCount |V| k ((k - 1) / 2) 2)` edges.
(Attainment for `(k + 1) / 2 ≤ s` is given by `extremalSplitGraph_two_and_half_witness`.) -/
theorem card_edgeFinset_le_max_of_isVertexConnected_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k s : ℕ}
    (hk : 5 ≤ k) (hn : k ≤ Fintype.card V)
    (h2 : G.IsVertexConnected 2) (hG : IsCycleMatchingFree G k s) :
    G.edgeFinset.card ≤
      max (extremalCliqueCount (Fintype.card V) k 2 2)
          (extremalCliqueCount (Fintype.card V) k ((k - 1) / 2) 2) := by
  classical
  rw [card_edgeFinset_eq_card_cliqueFinset_two]
  exact SimpleGraph.card_cliqueFinset_le_max_extremalCliqueCount_of_isVertexConnected_two
    hk hn le_rfl h2 (isCycleMatchingFree_iff.mp hG).1

/-- Both extremal split graphs `extremalSplitGraph n k 2` and `extremalSplitGraph n k ((k - 1) / 2)`
are `2`-connected, `{C_{≥ k}, M_{s+1}}`-free, and attain the two edge-count bounds in Repaired
Corollary 1.3. -/
theorem extremalSplitGraph_two_and_half_witness {n k s : ℕ}
    (hk : 5 ≤ k) (hn : k ≤ n) (hs : (k + 1) / 2 ≤ s) :
    ((extremalSplitGraph n k 2).IsVertexConnected 2 ∧
      IsCycleMatchingFree (extremalSplitGraph n k 2) k s ∧
      (extremalSplitGraph n k 2).edgeFinset.card = extremalCliqueCount n k 2 2) ∧
    ((extremalSplitGraph n k ((k - 1) / 2)).IsVertexConnected 2 ∧
      IsCycleMatchingFree (extremalSplitGraph n k ((k - 1) / 2)) k s ∧
      (extremalSplitGraph n k ((k - 1) / 2)).edgeFinset.card =
        extremalCliqueCount n k ((k - 1) / 2) 2) := by
  refine ⟨⟨SimpleGraph.isVertexConnected_two_extremalSplitGraph le_rfl (by omega) hn,
      isCycleMatchingFree_iff.mpr
        ⟨SimpleGraph.isLongCycleFree_extremalSplitGraph (by omega) (by omega), ?_⟩,
      SimpleGraph.card_edgeFinset_extremalSplitGraph (by omega) (by omega)⟩,
    ⟨SimpleGraph.isVertexConnected_two_extremalSplitGraph (by omega) (by omega) hn,
      isCycleMatchingFree_iff.mpr
        ⟨SimpleGraph.isLongCycleFree_extremalSplitGraph (by omega) (by omega), ?_⟩,
      SimpleGraph.card_edgeFinset_extremalSplitGraph (by omega) (by omega)⟩⟩
  · rw [SimpleGraph.matchingNumber_extremalSplitGraph (by omega) hn]; omega
  · rw [SimpleGraph.matchingNumber_extremalSplitGraph (by omega) hn]; omega

/-- Counterexample showing that the literal parameter range `2 ≤ k ≤ n - 1` in Corollary 1.3 fails
at `k = 4, n = 5`: `extremalSplitGraph 5 4 2` contains a `4`-cycle. -/
theorem not_isLongCycleFree_extremalSplitGraph_five_four_two :
    ¬ (extremalSplitGraph 5 4 2).IsLongCycleFree 4 := by
  rw [SimpleGraph.isLongCycleFree_def]; push Not
  let v0 : Fin 5 := ⟨0, by omega⟩
  let v1 : Fin 5 := ⟨1, by omega⟩
  let v2 : Fin 5 := ⟨2, by omega⟩
  let v3 : Fin 5 := ⟨3, by omega⟩
  have h02 : (extremalSplitGraph 5 4 2).Adj v0 v2 := by
    rw [SimpleGraph.extremalSplitGraph_adj]; exact ⟨by decide, Or.inl (by decide)⟩
  have h21 : (extremalSplitGraph 5 4 2).Adj v2 v1 := by
    rw [SimpleGraph.extremalSplitGraph_adj]; exact ⟨by decide, Or.inr (Or.inl (by decide))⟩
  have h13 : (extremalSplitGraph 5 4 2).Adj v1 v3 := by
    rw [SimpleGraph.extremalSplitGraph_adj]; exact ⟨by decide, Or.inl (by decide)⟩
  have h30 : (extremalSplitGraph 5 4 2).Adj v3 v0 := by
    rw [SimpleGraph.extremalSplitGraph_adj]; exact ⟨by decide, Or.inr (Or.inl (by decide))⟩
  let c : (extremalSplitGraph 5 4 2).Walk v0 v0 :=
    .cons h02 (.cons h21 (.cons h13 (.cons h30 .nil)))
  refine ⟨v0, c, ?_, le_rfl⟩
  refine ⟨⟨⟨?_⟩, by simp [c]⟩, ?_⟩
  · simp [c, v0, v1, v2, v3]
  · simp [c, v0, v1, v2, v3]

/-- No `2`-connected `C_{≥ 4}`-free graph on `5` vertices exists (and hence none attains
`max (f_2(5, 4, 2)) (f_2(5, 4, 1)) = 7` edges). -/
theorem not_exists_isVertexConnected_two_isLongCycleFree_four_fin_five :
    ¬ ∃ (G : SimpleGraph (Fin 5)), G.IsVertexConnected 2 ∧ G.IsLongCycleFree 4 := by
  rintro ⟨G, h2, hcyc⟩
  exact not_isLongCycleFree_of_isVertexConnected_two_of_le_four (k := 4)
    (by decide) le_rfl (by simp) h2 hcyc

/-- Literal disproof of Corollary 1.3 over the unguarded range `2 ≤ k ≤ n - 1`: at `n = 5,
k = 4, s = 2`, neither `H_{5,4,2}` nor `H_{5,4,1}` is a `2`-connected `{C_{≥ 4}, M_3}`-free
graph attaining `max (f_2(5, 4, 2)) (f_2(5, 4, 1))` edges. -/
theorem not_cor_1_3_literal :
    ¬ (∀ (n k s : ℕ), 2 ≤ k → k ≤ n - 1 → (k + 1) / 2 ≤ s →
      (∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.IsVertexConnected 2 → IsCycleMatchingFree G k s →
        G.edgeFinset.card ≤
          max (extremalCliqueCount n k 2 2) (extremalCliqueCount n k ((k - 1) / 2) 2)) ∧
      (((extremalSplitGraph n k 2).IsVertexConnected 2 ∧
        IsCycleMatchingFree (extremalSplitGraph n k 2) k s ∧
        (extremalSplitGraph n k 2).edgeFinset.card =
          max (extremalCliqueCount n k 2 2) (extremalCliqueCount n k ((k - 1) / 2) 2)) ∨
      ((extremalSplitGraph n k ((k - 1) / 2)).IsVertexConnected 2 ∧
        IsCycleMatchingFree (extremalSplitGraph n k ((k - 1) / 2)) k s ∧
        (extremalSplitGraph n k ((k - 1) / 2)).edgeFinset.card =
          max (extremalCliqueCount n k 2 2) (extremalCliqueCount n k ((k - 1) / 2) 2)))) := by
  intro h
  obtain ⟨_, h2_542 | h2_541⟩ := h 5 4 2 (by omega) (by omega) (by decide)
  · exact not_isLongCycleFree_extremalSplitGraph_five_four_two
      (isCycleMatchingFree_iff.mp h2_542.2.1).1
  · exact not_exists_isVertexConnected_two_isLongCycleFree_four_fin_five
      ⟨extremalSplitGraph 5 4 1, h2_541.1, (isCycleMatchingFree_iff.mp h2_541.2.1).1⟩

/-! ### Section 1 (cont.): Theorem 1.4, Repaired Corollary 1.5, and Literal Disproof -/

/-- Theorem 1.4 (Luo 2018): for `5 ≤ k ≤ |V|` and `2 ≤ r`, every `2`-connected `C_{≥ k}`-free
graph has at most `max (f_r(|V|, k, 2)) (f_r(|V|, k, ⌊(k - 1) / 2⌋))` cliques of order `r`.
Large-`n` extremal uniqueness for `2 ≤ r ≤ ⌊(k - 1) / 2⌋ + 1` is given by `luo_large_n`, while
`counterexample_luo_k24_six_five_four` and `not_luo_extremal_uniqueness_unrestricted_r` show that
extremal uniqueness fails without an upper bound on `r`. -/
theorem luo_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k r : ℕ}
    (hk : 5 ≤ k) (hn : k ≤ Fintype.card V) (hr : 2 ≤ r)
    (h2 : G.IsVertexConnected 2) (hcyc : G.IsLongCycleFree k) :
    (G.cliqueFinset r).card ≤
      max (extremalCliqueCount (Fintype.card V) k 2 r)
          (extremalCliqueCount (Fintype.card V) k ((k - 1) / 2) r) :=
  SimpleGraph.card_cliqueFinset_le_max_extremalCliqueCount_of_isVertexConnected_two
    hk hn hr h2 hcyc

/-- Large-`n` equality characterization in Theorem 1.4 (Luo 2018): for `5 ≤ k` and
`2 ≤ r ≤ ⌊(k - 1) / 2⌋ + 1`, every sufficiently large `2`-connected `C_{≥ k}`-free graph has at
most `f_r(|V|, k, ⌊(k - 1) / 2⌋)` cliques of order `r`, with equality if and only if
`G ≃g H_{|V|, k, ⌊(k - 1) / 2⌋}`. -/
theorem luo_large_n {k r : ℕ} (hk : 5 ≤ k) (hr2 : 2 ≤ r) (hr : r ≤ (k - 1) / 2 + 1) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → G.IsVertexConnected 2 → G.IsLongCycleFree k →
      (G.cliqueFinset r).card ≤ extremalCliqueCount (Fintype.card V) k ((k - 1) / 2) r ∧
      ((G.cliqueFinset r).card = extremalCliqueCount (Fintype.card V) k ((k - 1) / 2) r ↔
        Nonempty (G ≃g extremalSplitGraph (Fintype.card V) k ((k - 1) / 2))) :=
  SimpleGraph.exists_card_cliqueFinset_le_and_eq_iff_extremalSplitGraph_half hk hr2 hr

private def completeBipartiteTwoFour : SimpleGraph (Fin 6) where
  Adj u v := (u.1 < 2 ∧ 2 ≤ v.1) ∨ (v.1 < 2 ∧ 2 ≤ u.1)
  symm := ⟨fun _ _ h ↦ h.elim Or.inr Or.inl⟩
  loopless := ⟨fun _ h ↦ by omega⟩

private local instance instDecidableRelCompleteBipartiteTwoFour :
    DecidableRel completeBipartiteTwoFour.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.1 < 2 ∧ 2 ≤ v.1) ∨ (v.1 < 2 ∧ 2 ≤ u.1)))

private lemma isVertexConnected_two_completeBipartiteTwoFour :
    completeBipartiteTwoFour.IsVertexConnected 2 := by
  refine SimpleGraph.isVertexConnected_two_iff.mpr ⟨?_, ?_, ?_⟩
  · rw [ENat.card_eq_coe_fintype_card]; decide
  · refine ⟨fun u v ↦ ?_⟩
    by_cases hu : u.1 < 2 <;> by_cases hv : v.1 < 2
    · have hu2 : completeBipartiteTwoFour.Adj u 2 := Or.inl ⟨hu, by decide⟩
      have h2v : completeBipartiteTwoFour.Adj 2 v := Or.inr ⟨hv, by decide⟩
      exact ⟨Walk.cons hu2 (Walk.cons h2v .nil)⟩
    · have huv : completeBipartiteTwoFour.Adj u v := Or.inl ⟨hu, by omega⟩
      exact ⟨Walk.cons huv .nil⟩
    · have huv : completeBipartiteTwoFour.Adj u v := Or.inr ⟨hv, by omega⟩
      exact ⟨Walk.cons huv .nil⟩
    · have hu0 : completeBipartiteTwoFour.Adj u 0 := Or.inr ⟨by decide, by omega⟩
      have h0v : completeBipartiteTwoFour.Adj 0 v := Or.inl ⟨by decide, by omega⟩
      exact ⟨Walk.cons hu0 (Walk.cons h0v .nil)⟩
  · intro x
    rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
    rintro ⟨u, w, hux, hwx, _, hwalk⟩
    let a : Fin 6 := if x = 0 then 1 else 0
    let r : Fin 6 := if x = 2 then 3 else 2
    have ha_ne : a ≠ x := by fin_cases x <;> decide
    have hr_ne : r ≠ x := by fin_cases x <;> decide
    have ha_lt : a.1 < 2 := by fin_cases x <;> decide
    have hr_ge : 2 ≤ r.1 := by fin_cases x <;> decide
    have walk_to_a : ∀ y : Fin 6, y ≠ x →
        ∃ p : completeBipartiteTwoFour.Walk y a, x ∉ p.support := fun y hyx ↦ by
      by_cases hy : y.1 < 2
      · have hyr : completeBipartiteTwoFour.Adj y r := Or.inl ⟨hy, hr_ge⟩
        have hra : completeBipartiteTwoFour.Adj r a := Or.inr ⟨ha_lt, hr_ge⟩
        refine ⟨Walk.cons hyr (Walk.cons hra .nil), ?_⟩
        simp [hyx.symm, hr_ne.symm, ha_ne.symm]
      · have hya : completeBipartiteTwoFour.Adj y a := Or.inr ⟨ha_lt, by omega⟩
        refine ⟨Walk.cons hya .nil, ?_⟩
        simp [hyx.symm, ha_ne.symm]
    obtain ⟨p1, hp1⟩ := walk_to_a u hux
    obtain ⟨p2, hp2⟩ := walk_to_a w hwx
    have hmem := hwalk (p1.append p2.reverse)
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hmem
    exact hmem.elim hp1 hp2

private lemma isLongCycleFree_five_completeBipartiteTwoFour :
    completeBipartiteTwoFour.IsLongCycleFree 5 := by
  rw [SimpleGraph.isLongCycleFree_def]; intro w c hc; by_contra hge
  have h5 : 5 ≤ c.length := by omega
  have halt : ∀ i < c.length,
      (c.getVert i).val < 2 ↔ 2 ≤ (c.getVert (i + 1)).val := fun i hi ↦ by
    rcases c.adj_getVert_succ hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hne5 : c.length ≠ 5 := fun hlen5 ↦ by
    have h0 := halt 0 (by omega); have h1 := halt 1 (by omega); have h2 := halt 2 (by omega)
    have h3 := halt 3 (by omega); have h4 := halt 4 (by omega)
    simp only [Nat.reduceAdd] at h0 h1 h2 h3 h4
    have h50 : c.getVert 5 = c.getVert 0 := by
      rw [← hlen5, Walk.getVert_length, Walk.getVert_zero]
    rw [h50] at h4; omega
  have h6 : 6 ≤ c.length := by omega
  have hdist : ∀ i j, 1 ≤ i → i ≤ c.length → 1 ≤ j → j ≤ c.length → i ≠ j →
      c.getVert i ≠ c.getVert j := fun i j hi1 hi2 hj1 hj2 hne heq ↦ by
    have hget : ∀ m (hm1 : 1 ≤ m) (hm2 : m ≤ c.length),
        c.getVert m = c.support.tail[m - 1]'(by
          rw [List.length_tail, Walk.length_support]; omega) := fun m hm1 hm2 ↦ by
      rw [Walk.getVert_eq_support_getElem c hm2, List.getElem_tail]; congr 1; omega
    rw [hget i hi1 hi2, hget j hj1 hj2] at heq
    have := (List.Nodup.getElem_inj_iff hc.support_nodup).mp heq; omega
  have pigeon : ∀ i j k, 1 ≤ i → i ≤ c.length → 1 ≤ j → j ≤ c.length →
      1 ≤ k → k ≤ c.length → i ≠ j → i ≠ k → j ≠ k →
      (c.getVert i).val < 2 → (c.getVert j).val < 2 → (c.getVert k).val < 2 → False :=
    fun i j k hi1 hi2 hj1 hj2 hk1 hk2 hij hik hjk ha hb hd ↦ by
      have := Fin.val_ne_of_ne (hdist i j hi1 hi2 hj1 hj2 hij)
      have := Fin.val_ne_of_ne (hdist i k hi1 hi2 hk1 hk2 hik)
      have := Fin.val_ne_of_ne (hdist j k hj1 hj2 hk1 hk2 hjk); omega
  have h1 := halt 1 (by omega); have h2 := halt 2 (by omega); have h3 := halt 3 (by omega)
  have h4 := halt 4 (by omega); have h5' := halt 5 (by omega)
  simp only [Nat.reduceAdd] at h1 h2 h3 h4 h5'
  by_cases h1v : (c.getVert 1).val < 2
  · exact pigeon 1 3 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) h1v (by omega) (by omega)
  · exact pigeon 2 4 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma card_cliqueFinset_four_completeBipartiteTwoFour :
    (completeBipartiteTwoFour.cliqueFinset 4).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro S hS
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at hS
  have hsub : S.filter (fun v : Fin 6 ↦ v.1 < 2) ⊆ ({0, 1} : Finset (Fin 6)) := by
    intro v hv
    have hv1 := (Finset.mem_filter.mp hv).2
    fin_cases v <;> simp_all
  have hlt2 : (S.filter (fun v : Fin 6 ↦ v.1 < 2)).card ≤ 2 :=
    (Finset.card_le_card hsub).trans (by decide)
  have hpart := Finset.card_filter_add_card_filter_not (s := S) (p := fun v : Fin 6 ↦ v.1 < 2)
  have hge2 : 2 ≤ (S.filter (fun v : Fin 6 ↦ ¬ v.1 < 2)).card := by
    rw [hS.2] at hpart; omega
  obtain ⟨a, ha, b, hb, hab⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (S.filter (fun v : Fin 6 ↦ ¬ v.1 < 2)).card)
  rw [Finset.mem_filter] at ha hb
  have hadj := hS.1 ha.1 hb.1 hab
  rcases hadj with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact ha.2 h1
  · exact hb.2 h1

/-- Counterexample showing that Theorem 1.4 (`luo_bound`) does not admit extremal split-graph
uniqueness without an upper bound on `r`: at `(n, k, r) = (6, 5, 4)`, `K_{2,4}` on `Fin 6` is
`2`-connected and `C_{≥ 5}`-free, attains `N_4(K_{2,4}) = max (f_4(6, 5, 2)) (f_4(6, 5, 2)) = 0`,
yet is not isomorphic to `H_{6, 5, 2}` (having `8` edges vs. `9`). -/
theorem counterexample_luo_k24_six_five_four :
    ∃ (G : SimpleGraph (Fin 6)) (_ : DecidableRel G.Adj),
      G.IsVertexConnected 2 ∧ G.IsLongCycleFree 5 ∧
      (G.cliqueFinset 4).card =
        max (extremalCliqueCount 6 5 2 4) (extremalCliqueCount 6 5 ((5 - 1) / 2) 4) ∧
      ¬ Nonempty (G ≃g extremalSplitGraph 6 5 2) := by
  refine ⟨completeBipartiteTwoFour, instDecidableRelCompleteBipartiteTwoFour,
    isVertexConnected_two_completeBipartiteTwoFour, isLongCycleFree_five_completeBipartiteTwoFour,
    ?_, ?_⟩
  · rw [card_cliqueFinset_four_completeBipartiteTwoFour, SimpleGraph.extremalCliqueCount_def]
    norm_num
  · rintro ⟨e⟩
    have hedge : completeBipartiteTwoFour.edgeFinset.card =
        (extremalSplitGraph 6 5 2).edgeFinset.card := by
      rw [card_edgeFinset_eq_card_cliqueFinset_two, card_edgeFinset_eq_card_cliqueFinset_two,
        Iso.card_cliqueFinset_eq e 2]
    have h1 : completeBipartiteTwoFour.edgeFinset.card = 8 := by
      have hsum : ∑ v : Fin 6, completeBipartiteTwoFour.degree v = 16 := by decide
      have htwice := completeBipartiteTwoFour.sum_degrees_eq_twice_card_edges
      omega
    have h2 : (extremalSplitGraph 6 5 2).edgeFinset.card = 9 := by
      rw [SimpleGraph.card_edgeFinset_extremalSplitGraph (by omega) (by omega),
        SimpleGraph.extremalCliqueCount_def]
      norm_num
    omega

/-- Without an upper bound on `r`, extremal uniqueness fails in Theorem 1.4: at
`(n, k, r) = (6, 5, 4)`, the graph `K_{2,4}` is `2`-connected and `C_{≥ 5}`-free and attains
`max (f_4(6, 5, 2)) (f_4(6, 5, 2)) = 0` `4`-cliques without being isomorphic to `H_{6, 5, 2}`. -/
theorem not_luo_extremal_uniqueness_unrestricted_r :
    ¬ (∀ (n k r : ℕ), 5 ≤ k → k ≤ n → 2 ≤ r →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.IsVertexConnected 2 → G.IsLongCycleFree k →
        (G.cliqueFinset r).card =
          max (extremalCliqueCount n k 2 r) (extremalCliqueCount n k ((k - 1) / 2) r) →
        Nonempty (G ≃g extremalSplitGraph n k 2) ∨
        Nonempty (G ≃g extremalSplitGraph n k ((k - 1) / 2))) := by
  intro h
  obtain ⟨G, _, h2, hcyc, hcard, hne⟩ := counterexample_luo_k24_six_five_four
  rcases h 6 5 4 (by omega) (by omega) (by omega) G h2 hcyc hcard with hiso | hiso
  · exact hne hiso
  · exact hne hiso

/-- Repaired Corollary 1.5: for `5 ≤ k`, `(k + 1) / 2 ≤ s`, and `2 ≤ r ≤ (k - 1) / 2 + 1`, for all
sufficiently large `n`, `extremalSplitGraph n k ((k - 1) / 2)` is `2`-connected and
`{C_{≥ k}, M_{s+1}}`-free with `extremalCliqueCount n k ((k - 1) / 2) r` cliques of order `r`, and
every `2`-connected `{C_{≥ k}, M_{s+1}}`-free graph on `|V| ≥ N` vertices has at most
`extremalCliqueCount |V| k ((k - 1) / 2) r` cliques of order `r`, with equality if and only if
`G ≃g extremalSplitGraph |V| k ((k - 1) / 2)`. -/
theorem exists_card_cliqueFinset_le_and_eq_iff_of_isVertexConnected_two
    {k r s : ℕ} (hk : 5 ≤ k) (hs : (k + 1) / 2 ≤ s) (hr2 : 2 ≤ r)
    (hr : r ≤ (k - 1) / 2 + 1) :
    ∃ N : ℕ,
      (∀ n : ℕ, N ≤ n →
        (extremalSplitGraph n k ((k - 1) / 2)).IsVertexConnected 2 ∧
        IsCycleMatchingFree (extremalSplitGraph n k ((k - 1) / 2)) k s ∧
        ((extremalSplitGraph n k ((k - 1) / 2)).cliqueFinset r).card =
          extremalCliqueCount n k ((k - 1) / 2) r) ∧
      (∀ {V : Type*} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj],
        N ≤ Fintype.card V → G.IsVertexConnected 2 → IsCycleMatchingFree G k s →
        (G.cliqueFinset r).card ≤
          extremalCliqueCount (Fintype.card V) k ((k - 1) / 2) r ∧
        ((G.cliqueFinset r).card =
          extremalCliqueCount (Fintype.card V) k ((k - 1) / 2) r ↔
          Nonempty (G ≃g extremalSplitGraph (Fintype.card V) k ((k - 1) / 2)))) := by
  obtain ⟨N, hN⟩ :=
    SimpleGraph.exists_card_cliqueFinset_le_and_eq_iff_extremalSplitGraph_half hk hr2 hr
  refine ⟨max N k, fun n hn ↦ ?_, fun G _ hn h2 hG ↦
    hN G (le_trans (le_max_left N k) hn) h2 (isCycleMatchingFree_iff.mp hG).1⟩
  have hkn : k ≤ n := le_trans (le_max_right N k) hn
  refine ⟨SimpleGraph.isVertexConnected_two_extremalSplitGraph (by omega) (by omega) hkn,
    isCycleMatchingFree_iff.mpr
      ⟨SimpleGraph.isLongCycleFree_extremalSplitGraph (by omega) (by omega), ?_⟩,
    SimpleGraph.card_cliqueFinset_extremalSplitGraph (by omega) (by omega) (by omega)⟩
  rw [SimpleGraph.matchingNumber_extremalSplitGraph (by omega) hkn]
  omega

/-- Counterexample showing that the hypothesis `r ≤ (k - 1) / 2 + 1` cannot be omitted from
Corollary 1.5: for every `n ≥ 7`, `extremalSplitGraph n 7 2` is `2`-connected and
`{C_{≥ 7}, M_5}`-free yet has strictly more `5`-cliques than `extremalCliqueCount n 7 3 5`. -/
theorem counterexample_cor_1_5_seven_five {n : ℕ} (hn : 7 ≤ n) :
    (extremalSplitGraph n 7 2).IsVertexConnected 2 ∧
    IsCycleMatchingFree (extremalSplitGraph n 7 2) 7 4 ∧
    extremalCliqueCount n 7 3 5 < ((extremalSplitGraph n 7 2).cliqueFinset 5).card := by
  refine ⟨SimpleGraph.isVertexConnected_two_extremalSplitGraph le_rfl (by omega) hn,
    isCycleMatchingFree_iff.mpr
      ⟨SimpleGraph.isLongCycleFree_extremalSplitGraph (by omega) (by omega), ?_⟩, ?_⟩
  · rw [SimpleGraph.matchingNumber_extremalSplitGraph (by omega) hn]; omega
  · rw [SimpleGraph.card_cliqueFinset_extremalSplitGraph (by omega) (by omega) (by omega),
      SimpleGraph.extremalCliqueCount_def, SimpleGraph.extremalCliqueCount_def]
    norm_num

/-- Literal disproof of Corollary 1.5 without the bound `r ≤ ⌊(k - 1) / 2⌋ + 1`: at
`k = 7, r = 5, s = 4`, for every threshold `N` the graph `H_{max N 7, 7, 2}` is `2`-connected and
`{C_{≥ 7}, M_5}`-free on at least `N` vertices yet has strictly more `5`-cliques than
`f_5(n, 7, 3)`. -/
theorem not_cor_1_5_literal :
    ¬ (∀ (k r s : ℕ), 5 ≤ k → (k + 1) / 2 ≤ s → 2 ≤ r →
      ∃ N : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj],
        N ≤ Fintype.card V → G.IsVertexConnected 2 → IsCycleMatchingFree G k s →
        (G.cliqueFinset r).card ≤
          extremalCliqueCount (Fintype.card V) k ((k - 1) / 2) r) := by
  intro h
  obtain ⟨N, hN⟩ := h 7 5 4 (by omega) (by omega) (by omega)
  let n := max N 7
  obtain ⟨h2, hcm, hlt⟩ := counterexample_cor_1_5_seven_five (n := n) (le_max_right N 7)
  have hle := hN (extremalSplitGraph n 7 2) (by simp [n]) h2 hcm
  simp only [Fintype.card_fin, show (7 - 1) / 2 = 3 by decide] at hle
  omega

/-! ### Section 2: Literature Lemmas and Theorems (Lemma 2.1, Theorems 2.2–2.3, Lemma 2.4) -/

/-- Lemma 2.1: Given a connected graph `H` on at least `2` vertices, a block `B₁` of `H`, and
`u₁ ∈ B₁`, there exists a star graph `S` of `H` centered at `u₁` with root block `B₁` (preserving
`r`-clique counts for `r ≥ 2` and `C_{≥ a}`-freeness) such that every matching `M` of `S` that
either avoids `u₁` or matches `u₁` inside `B₁` has size at most `H.matchingNumber`. -/
theorem lemma_2_1_matching_star {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hcard : 2 ≤ Fintype.card V)
    (hconn : H.Connected) (B₁ : Set V) (hB₁ : H.IsBlock B₁) (u₁ : V) (hu₁ : u₁ ∈ B₁) :
    ∃ (S : SimpleGraph V) (_ : DecidableRel S.Adj) (d : StarBlockData S u₁),
      (d.blocks ⟨0, d.h_pos⟩ : Set V) = B₁ ∧
      S.induce B₁ = H.induce B₁ ∧
      (∀ (M : S.Subgraph), M.IsMatching → (u₁ ∉ M.verts ∨ ∃ v ∈ B₁, M.Adj u₁ v) →
        M.coe.edgeSet.ncard ≤ H.matchingNumber) ∧
      (∀ a : ℕ, H.IsLongCycleFree a → S.IsLongCycleFree a) ∧
      (∀ r : ℕ, 2 ≤ r → (S.cliqueFinset r).card = (H.cliqueFinset r).card) := by
  obtain ⟨S, instS, d, h0, hind, _, _, hmatch, hcyc, hclq⟩ :=
    exists_starGraph_of_connected H hcard hconn B₁ hB₁ u₁ hu₁
  exact ⟨S, instS, d, h0, hind, hmatch, hcyc, hclq⟩

/-- Theorem 2.2 (Dirac): If `G` is `2`-connected on at least `2 * k` vertices (`k ≥ 2`) and every
vertex of `G` has degree at least `k`, then `G` contains a cycle of length at least `2 * k`. -/
theorem dirac_long_cycle {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (h2 : G.IsVertexConnected 2) (hk : 2 ≤ k) (hcard : 2 * k ≤ Fintype.card V)
    (hdeg : ∀ v : V, k ≤ G.degree v) :
    ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ 2 * k ≤ c.length := by
  obtain ⟨w, c, hc, hlen⟩ :=
    SimpleGraph.exists_isCycle_length_ge_min_of_isVertexConnected_two h2 hk hdeg
  exact ⟨w, c, hc, (Nat.le_min.mpr ⟨hcard, le_rfl⟩).trans hlen⟩

/-- Theorem 2.3 (Erdős–Gallai): If `u` is non-isolated in `G`, every vertex distinct from `u`
has degree at least `k ≥ 2`, and `|V| ≤ 2 * k - 1`, then `G` has a Hamiltonian path starting at
`u`. -/
theorem erdos_gallai_hamiltonian_path_from {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (u : V) (hu : 0 < G.degree u) {k : ℕ}
    (hk : 2 ≤ k) (hcard : Fintype.card V ≤ 2 * k - 1)
    (hdeg : ∀ v : V, v ≠ u → k ≤ G.degree v) :
    ∃ (v : V) (p : G.Walk u v), p.IsHamiltonian :=
  SimpleGraph.exists_isHamiltonian_walk_from_of_degree_ge u hu hk hcard hdeg

/-- Lemma 2.4 (Tutte–Berge matching bound): `G.matchingNumber ≤ s` if and only if there exists
`X : Finset V` such that `|X| + ∑ C, ⌊|V(C)| / 2⌋ ≤ s`, where the sum runs over the connected
components of `G - X`. -/
theorem lemma_2_4_tutte_berge {V : Type*} [Fintype V] (G : SimpleGraph V) {s : ℕ} :
    G.matchingNumber ≤ s ↔ ∃ X : Finset V, tutteBergeSum G X ≤ s :=
  tutte_berge_le_iff G

end Papers.arxiv_2412_18853
