module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurice Genevieva Almeida, Tarkeshwar
   Singh, "Some Results on Local Distance Antimagic Chromatic Number of Graphs",
   arXiv:2410.19674, https://arxiv.org/abs/2410.19674. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LocalDistanceAntimagic
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.FailedZeroForcing.Products
import PaperLib.Combinatorics.SimpleGraph.AdditiveColoring
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2410_19674.KnownCyclesPaths
import Papers.arxiv_2410_19674.MatricesAndBipartiteLex

/-!
# Counterexamples and Proof-Discrepancy Witnesses (`arXiv:2410.19674`)

Formalizes concrete counterexamples to every refuted literal claim and proof-only discrepancy in
Almeida and Singh, *"Some Results on Local Distance Antimagic Chromatic Number of Graphs"*
(`arXiv:2410.19674`, compiled `work1.tex`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Refutation of Eq. `(1)` / `work1.tex:222-228`**:
   `eq1_counterexample` constructs a connected 7-vertex graph `eq1CEGraph` with no isolated
   vertices, `χ_{ld}(G) = 3` realized by `![2, 5, 7, 1, 6, 3, 4]`, satisfying Eq. `(1)` at `n = 2`
   on every adjacent pair, yet `4 ≤ χ_{ld}(G[K_2^c])` (`four_le_eq1CEGraph_lexProd_bot`).
2. **Refutation of `work1.tex:396-398` at `m = 3`**:
   `path_three_lexProd_bot_counterexample` proves `χ_{ld}(P_3[K_n^c]) = 2 < 3` for all `n ≥ 2`.
3. **Refutation of `\label{cyclewithemptyeven}` (`work1.tex:559-561`)**:
   `cyclewithemptyeven_counterexample` proves `χ_{ld}(C_m[K_n^c]) = 2 ≠ 3` for even `m ≥ 6` with
   `3 ∣ m` (e.g., `m = 6`) and even `n ≥ 2`.
4. **Refutation of `work1.tex:563-570` (`n = 1`) and `\label{cyclewithemptyodd}`
   (`work1.tex:600-602`)**:
   `regular_threeColorable_odd_n_one_counterexample` constructs `G = C_9` with `n = 1` (odd)
   satisfying all stated 3-coloring and regularity hypotheses, yet `χ_{ld}(C_9[K_1^c]) = 5 ≠ 3`;
   `cyclewithemptyodd_counterexample` records both the `m = 6, n = 3` (`χ_{ld} = 2`) and
   `m = 9, n = 1` (`χ_{ld} = 5`) counterexamples.
5. **Join and Lexicographic-Join Proof Discrepancies
   (`work1.tex:152,157-163,174-175,182,189,785`)**:
   `join_eq0_algebraic_discrepancy`, `join_proof_labeling_collision_of_C4_K4`,
   `joinwithempty2_proof_labeling_collision`, and `join_proof_nonregular_weight_split`.
6. **Literal Refutations of `\label{jointhm1}` (`work1.tex:149-154`) and `\label{joincor}`
   (`work1.tex:181-183`)**:
   `joinCEGraph` (`K_{1,2} ⊔ K_{2,2}`) with `joinCEGraph_chi_ld`,
   `five_le_joinCEGraph_join_self`, `joinCEGraph_join_self_chi_ld`,
   `join_refuted_hypotheses_nonvacuous`, `jointhm1_refuted`, and `joincor_refuted`.
-/

public section

namespace Papers.arxiv_2410_19674

open SimpleGraph

/-! ### 1. Connected Counterexample to `Eq. (1)` (`work1.tex:222-228`) -/

private def eq1CEPairs : List (ℕ × ℕ) :=
  [(0, 1), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 5), (2, 6)]

/-- Connected 7-vertex graph with edges `{0,1}, {0,3}, {0,4}, {1,2}, {1,3}, {1,4}, {2,5}, {2,6}`
refuting the lexicographic-product upper bound (`work1.tex:222-228`). -/
def eq1CEGraph : SimpleGraph (Fin 7) where
  Adj u v := (u.val, v.val) ∈ eq1CEPairs ∨ (v.val, u.val) ∈ eq1CEPairs
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp [eq1CEPairs] at h⟩

private instance instDecidableRelEq1CEGraphAdj : DecidableRel eq1CEGraph.Adj :=
  fun u v ↦
    inferInstanceAs <| Decidable ((u.val, v.val) ∈ eq1CEPairs ∨ (v.val, u.val) ∈ eq1CEPairs)

private lemma eq1CEGraph_nbr_0 : eq1CEGraph.neighborFinset 0 = {1, 3, 4} := by decide
private lemma eq1CEGraph_nbr_1 : eq1CEGraph.neighborFinset 1 = {0, 2, 3, 4} := by decide
private lemma eq1CEGraph_nbr_2 : eq1CEGraph.neighborFinset 2 = {1, 5, 6} := by decide
private lemma eq1CEGraph_nbr_3 : eq1CEGraph.neighborFinset 3 = {0, 1} := by decide
private lemma eq1CEGraph_nbr_4 : eq1CEGraph.neighborFinset 4 = {0, 1} := by decide
private lemma eq1CEGraph_nbr_5 : eq1CEGraph.neighborFinset 5 = {2} := by decide
private lemma eq1CEGraph_nbr_6 : eq1CEGraph.neighborFinset 6 = {2} := by decide

private lemma eq1CEGraph_deg (v : Fin 7) :
    eq1CEGraph.degree v = ![3, 4, 3, 2, 2, 1, 1] v := by
  fin_cases v <;> rw [← SimpleGraph.card_neighborFinset_eq_degree] <;> decide

/-- `eq1CEGraph` is connected (and hence has no isolated vertices). -/
theorem eq1CEGraph_connected : eq1CEGraph.Connected := by
  refine Connected.mk ?_
  have h0 : ∀ v : Fin 7, eq1CEGraph.Reachable 0 v := by
    intro v
    have h01 : eq1CEGraph.Reachable 0 1 := Adj.reachable (by decide)
    have h02 : eq1CEGraph.Reachable 0 2 := h01.trans (Adj.reachable (by decide))
    fin_cases v
    · exact Reachable.refl 0
    · exact h01
    · exact h02
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact h02.trans (Adj.reachable (by decide))
    · exact h02.trans (Adj.reachable (by decide))
  exact fun u v ↦ (h0 u).symm.trans (h0 v)

private lemma eq1CEGraph_no_isolated (v : Fin 7) : 0 < eq1CEGraph.degree v := by
  rw [eq1CEGraph_deg]
  fin_cases v <;> decide

private def eq1CELabeling : Fin 7 → ℕ := ![2, 5, 7, 1, 6, 3, 4]

private lemma eq1CELabeling_neighborSum (v : Fin 7) :
    eq1CEGraph.neighborSum eq1CELabeling v = ![12, 16, 12, 7, 7, 7, 7] v := by
  fin_cases v <;> rw [neighborSum_def] <;> decide

private lemma eq1CELabeling_isLDA : eq1CEGraph.IsLocalDistanceAntimagicLabeling eq1CELabeling := by
  rw [isLocalDistanceAntimagicLabeling_iff]
  refine ⟨⟨fun v _ ↦ ⟨by fin_cases v <;> decide, by fin_cases v <;> decide⟩, ?_, ?_⟩, ?_⟩
  · intro u _ v _ heq
    fin_cases u <;> fin_cases v <;> simp_all [eq1CELabeling]
  · intro c hc
    obtain ⟨hc1, hc7⟩ := Set.mem_Icc.mp hc
    rw [Fintype.card_fin] at hc7
    rcases (by omega :
        c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨3, Set.mem_univ _, rfl⟩
    · exact ⟨0, Set.mem_univ _, rfl⟩
    · exact ⟨5, Set.mem_univ _, rfl⟩
    · exact ⟨6, Set.mem_univ _, rfl⟩
    · exact ⟨1, Set.mem_univ _, rfl⟩
    · exact ⟨4, Set.mem_univ _, rfl⟩
    · exact ⟨2, Set.mem_univ _, rfl⟩
  · intro u v huv heq
    rw [eq1CELabeling_neighborSum u, eq1CELabeling_neighborSum v] at heq
    fin_cases u <;> fin_cases v <;>
      first
      | (exfalso; exact absurd huv (by decide))
      | (simp at heq)

private lemma eq1CELabeling_weight_ncard :
    (eq1CEGraph.localDistanceWeightSet eq1CELabeling).ncard = 3 := by
  have hsub : eq1CEGraph.localDistanceWeightSet eq1CELabeling = {7, 12, 16} := by
    ext c
    rw [mem_localDistanceWeightSet_iff]
    constructor
    · rintro ⟨v, rfl⟩
      rw [eq1CELabeling_neighborSum v]
      fin_cases v <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨3, eq1CELabeling_neighborSum 3⟩
      · exact ⟨0, eq1CELabeling_neighborSum 0⟩
      · exact ⟨1, eq1CELabeling_neighborSum 1⟩
  rw [hsub, Set.ncard_insert_of_notMem (by simp) (Set.toFinite _), Set.ncard_pair (by decide)]

/-- `eq1CEGraph` has `χ_{ld}(G) = 3`, achieved by `eq1CELabeling`. -/
theorem eq1CEGraph_chi_ld : eq1CEGraph.localDistanceAntimagicChromaticNumber = 3 := by
  refine le_antisymm ?_ ?_
  · calc eq1CEGraph.localDistanceAntimagicChromaticNumber
        ≤ ((eq1CEGraph.localDistanceWeightSet eq1CELabeling).ncard : ℕ∞) :=
          localDistanceAntimagicChromaticNumber_le_of_labeling eq1CELabeling_isLDA
      _ = 3 := by rw [eq1CELabeling_weight_ncard]; rfl
  · rw [le_localDistanceAntimagicChromaticNumber_iff]
    intro f hf
    have h01 := hf.neighborSum_ne (by decide : eq1CEGraph.Adj 0 1)
    have h03 := hf.neighborSum_ne (by decide : eq1CEGraph.Adj 0 3)
    have h13 := hf.neighborSum_ne (by decide : eq1CEGraph.Adj 1 3)
    have hsub :
        ({eq1CEGraph.neighborSum f 0, eq1CEGraph.neighborSum f 1,
            eq1CEGraph.neighborSum f 3} : Set ℕ) ⊆ eq1CEGraph.localDistanceWeightSet f := by
      rintro c (rfl | rfl | rfl) <;> exact mem_localDistanceWeightSet_iff.mpr ⟨_, rfl⟩
    have hfin : (eq1CEGraph.localDistanceWeightSet f).Finite := by
      rw [localDistanceWeightSet_def]; exact Set.finite_range _
    have h3 :
        ({eq1CEGraph.neighborSum f 0, eq1CEGraph.neighborSum f 1,
            eq1CEGraph.neighborSum f 3} : Set ℕ).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [h01, h03]) (Set.toFinite _), Set.ncard_pair h13]
    exact Nat.cast_le.mpr (h3.symm.trans_le (Set.ncard_le_ncard hsub hfin))

/-- Parity obstruction: `4 ≤ χ_{ld}(eq1CEGraph[K_2^c])`. -/
theorem four_le_eq1CEGraph_lexProd_bot :
    4 ≤ (eq1CEGraph.lexProd (⊥ : SimpleGraph (Fin 2))).localDistanceAntimagicChromaticNumber := by
  rw [le_localDistanceAntimagicChromaticNumber_iff]
  intro g hg
  by_contra hlt
  have hnc :
      ((eq1CEGraph.lexProd (⊥ : SimpleGraph (Fin 2))).localDistanceWeightSet g).ncard ≤ 3 :=
    Nat.lt_succ_iff.mp (by simpa using not_le.mp hlt)
  let s : Fin 7 → ℕ := fun v ↦ ∑ i : Fin 2, g (v, i)
  let w : Fin 7 → ℕ := fun v ↦
    (eq1CEGraph.lexProd (⊥ : SimpleGraph (Fin 2))).neighborSum g (v, 0)
  have hs_pos : ∀ v : Fin 7, 1 ≤ s v := fun v ↦ by
    have h1 : 1 ≤ g (v, 0) := hg.one_le (v, 0)
    have hle : g (v, 0) ≤ s v := by
      dsimp [s]
      rw [Fin.sum_univ_two]
      omega
    omega
  have hs_sum : ∑ v : Fin 7, s v = 105 := by
    have h2 := hg.two_mul_sum_eq
    have hcard : Fintype.card (Fin 7 × Fin 2) = 14 := by decide
    have hprod : ∑ p : Fin 7 × Fin 2, g p = ∑ v : Fin 7, s v := by
      simpa [s] using Fintype.sum_prod_type g
    rw [hcard, hprod] at h2
    omega
  have hw_sum : ∀ v : Fin 7, w v = ∑ u ∈ eq1CEGraph.neighborFinset v, s u := fun v ↦ by
    dsimp [w, s]
    rw [neighborSum_lexProd_bot]
  have hw0 : w 0 = s 1 + s 3 + s 4 := by
    rw [hw_sum 0, eq1CEGraph_nbr_0]
    simp [Finset.sum_insert, add_assoc]
  have hw1 : w 1 = s 0 + s 2 + s 3 + s 4 := by
    rw [hw_sum 1, eq1CEGraph_nbr_1]
    simp [Finset.sum_insert, add_assoc]
  have hw2 : w 2 = s 1 + s 5 + s 6 := by
    rw [hw_sum 2, eq1CEGraph_nbr_2]
    simp [Finset.sum_insert, add_assoc]
  have hw3 : w 3 = s 0 + s 1 := by
    rw [hw_sum 3, eq1CEGraph_nbr_3]
    simp [Finset.sum_insert]
  have hw5 : w 5 = s 2 := by
    rw [hw_sum 5, eq1CEGraph_nbr_5, Finset.sum_singleton]
  have h01 : w 0 ≠ w 1 :=
    hg.neighborSum_ne (lexProd_bot_adj.mpr (by decide : eq1CEGraph.Adj 0 1))
  have h03 : w 0 ≠ w 3 :=
    hg.neighborSum_ne (lexProd_bot_adj.mpr (by decide : eq1CEGraph.Adj 0 3))
  have h13 : w 1 ≠ w 3 :=
    hg.neighborSum_ne (lexProd_bot_adj.mpr (by decide : eq1CEGraph.Adj 1 3))
  have h21 : w 2 ≠ w 1 :=
    hg.neighborSum_ne (lexProd_bot_adj.mpr (by decide : eq1CEGraph.Adj 2 1))
  have h52 : w 5 ≠ w 2 :=
    hg.neighborSum_ne (lexProd_bot_adj.mpr (by decide : eq1CEGraph.Adj 5 2))
  have hW_fin : ((eq1CEGraph.lexProd (⊥ : SimpleGraph (Fin 2))).localDistanceWeightSet g).Finite :=
    by rw [localDistanceWeightSet_def]; exact Set.finite_range _
  have hsub :
      ({w 0, w 1, w 3} : Set ℕ) ⊆
        (eq1CEGraph.lexProd (⊥ : SimpleGraph (Fin 2))).localDistanceWeightSet g := by
    rintro c (rfl | rfl | rfl) <;> exact mem_localDistanceWeightSet_iff.mpr ⟨(_, 0), rfl⟩
  have h3 : ({w 0, w 1, w 3} : Set ℕ).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [h01, h03]) (Set.toFinite _), Set.ncard_pair h13]
  have hWeq :
      ({w 0, w 1, w 3} : Set ℕ) =
        (eq1CEGraph.lexProd (⊥ : SimpleGraph (Fin 2))).localDistanceWeightSet g :=
    Set.eq_of_subset_of_ncard_le hsub (by omega) hW_fin
  have hw2_mem : w 2 = w 0 ∨ w 2 = w 1 ∨ w 2 = w 3 := by
    have hmem : w 2 ∈ ({w 0, w 1, w 3} : Set ℕ) :=
      hWeq ▸ mem_localDistanceWeightSet_iff.mpr ⟨(2, 0), rfl⟩
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
  have hw5_mem : w 5 = w 0 ∨ w 5 = w 1 ∨ w 5 = w 3 := by
    have hmem : w 5 ∈ ({w 0, w 1, w 3} : Set ℕ) :=
      hWeq ▸ mem_localDistanceWeightSet_iff.mpr ⟨(5, 0), rfl⟩
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
  have h51 : w 5 ≠ w 1 := by
    have hs0 := hs_pos 0
    omega
  have htot : s 0 + s 1 + s 2 + s 3 + s 4 + s 5 + s 6 = 105 := by
    have hsum :
        ∑ v : Fin 7, s v = s 0 + (s 1 + (s 2 + (s 3 + (s 4 + (s 5 + s 6))))) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_two]
      rfl
    omega
  rcases hw2_mem with h20 | h21' | h23
  · rcases hw5_mem with h50 | h51' | h53
    · exact h52 (h50.trans h20.symm)
    · exact h51 h51'
    · omega
  · exact h21 h21'
  · rcases hw5_mem with h50 | h51' | h53
    · omega
    · exact h51 h51'
    · exact h52 (h53.trans h23.symm)

/-- **Literal refutation of `Eq. (1)` (`work1.tex:222-228`)**:
there exist a connected graph `G` with no isolated vertices, an optimal local distance antimagic
labeling `f` inducing `χ_{ld}(G)` weights, and `n > 1` such that `Eq. (1)` holds for every pair
of adjacent vertices of `G`, yet `¬ (χ_{ld}(G[K_n^c]) ≤ χ_{ld}(G))`. -/
theorem eq1_counterexample :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (f : V → ℕ) (n : ℕ),
      1 < n ∧ G.Connected ∧ (∀ v, 0 < G.degree v) ∧
      G.IsLocalDistanceAntimagicLabeling f ∧
      ((G.localDistanceWeightSet f).ncard : ℕ∞) = G.localDistanceAntimagicChromaticNumber ∧
      (∀ u v, G.Adj u v →
        (n * (n + 1) / 2) * G.degree v + (G.neighborSum f v - G.degree v) * n ^ 2 ≠
          (n * (n + 1) / 2) * G.degree u + (G.neighborSum f u - G.degree u) * n ^ 2) ∧
      ¬ ((G.lexProd (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber ≤
        G.localDistanceAntimagicChromaticNumber) := by
  refine ⟨Fin 7, inferInstance, eq1CEGraph, inferInstance, eq1CELabeling, 2,
    by decide, eq1CEGraph_connected, eq1CEGraph_no_isolated, eq1CELabeling_isLDA, ?_, ?_, ?_⟩
  · rw [eq1CELabeling_weight_ncard, eq1CEGraph_chi_ld]; rfl
  · intro u v huv
    rw [eq1CEGraph_deg u, eq1CEGraph_deg v,
      eq1CELabeling_neighborSum u, eq1CELabeling_neighborSum v]
    fin_cases u <;> fin_cases v <;>
      first
      | (exfalso; exact absurd huv (by decide))
      | decide
  · rw [eq1CEGraph_chi_ld]
    intro hle
    exact absurd (four_le_eq1CEGraph_lexProd_bot.trans hle) (by decide)

/-! ### 2. Refutations of Path (`m = 3`) and Cycle-Divisible-by-3 Corollaries -/

private def pathThreeIsoCompleteBipartite :
    pathGraph 3 ≃g completeMultipartiteGraphFin ![1, 2] where
  toFun
    | 0 => ⟨1, ⟨0, by decide⟩⟩
    | 1 => ⟨0, ⟨0, by decide⟩⟩
    | 2 => ⟨1, ⟨1, by decide⟩⟩
  invFun
    | ⟨0, _⟩ => 1
    | ⟨1, ⟨0, _⟩⟩ => 0
    | ⟨1, ⟨1, _⟩⟩ => 2
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by
    rcases x with ⟨k, j⟩
    fin_cases k <;> fin_cases j <;> rfl
  map_rel_iff' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide

/-- Exact value `χ_{ld}(P_3[K_n^c]) = 2` for every `n ≥ 2`. -/
theorem path_three_lexProd_bot_eq_two {n : ℕ} (hn : 2 ≤ n) :
    ((pathGraph 3).lexProd
      (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber = 2 := by
  have e := pathThreeIsoCompleteBipartite.lexProdCongr
    (Iso.refl (G := (⊥ : SimpleGraph (Fin n))))
  rw [e.localDistanceAntimagicChromaticNumber_eq]
  exact nonregcomplete hn (le_refl 1) (by decide) (by decide)

/-- **Literal refutation of `work1.tex:396-398` at `m = 3`**:
`P_3` is connected, has no isolated vertices, and is local distance antimagic, yet for every
`n ≥ 2`, `¬ (3 ≤ χ_{ld}(P_3[K_n^c]))`. -/
theorem path_three_lexProd_bot_counterexample {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph 3).Connected ∧ (∀ v, 0 < (pathGraph 3).degree v) ∧
      (pathGraph 3).IsLocalDistanceAntimagic ∧
      ¬ (3 ≤ ((pathGraph 3).lexProd
        (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber) := by
  refine ⟨connected_pathGraph_add_one 2, ?_, ?_, ?_⟩
  · intro v
    fin_cases v <;> rw [← SimpleGraph.card_neighborFinset_eq_degree] <;> decide
  · exact (localDistanceAntimagicChromaticNumber_lt_top_iff _).mp
      (by rw [localDistanceAntimagicChromaticNumber_pathGraph_three]; exact ENat.natCast_lt_top 2)
  · rw [path_three_lexProd_bot_eq_two hn]
    decide

private lemma cycleGraph_no_isolated {k : ℕ} (v : Fin (k + 3)) :
    0 < (cycleGraph (k + 3)).degree v := by
  rw [cycleGraph_degree_three_le]
  decide

/-- **Literal refutation of `\label{cyclewithemptyeven}` (`work1.tex:559-561`)**:
for `m = 6` (divisible by `3`) and `n = 2` (even), `C_6` is connected, has no isolated vertices,
and is local distance antimagic, yet `χ_{ld}(C_6[K_2^c]) = 2 ≠ 3`. More generally,
`χ_{ld}(C_m[K_n^c]) = 2 ≠ 3` for every even `m ≥ 6` divisible by `3` and every `n ≥ 2`. -/
theorem cyclewithemptyeven_counterexample :
    ∃ m n : ℕ, 3 ≤ m ∧ 3 ∣ m ∧ 2 ≤ n ∧ Even n ∧
      (cycleGraph m).Connected ∧ (∀ v, 0 < (cycleGraph m).degree v) ∧
      (cycleGraph m).IsLocalDistanceAntimagic ∧
      ((cycleGraph m).lexProd
        (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber ≠ 3 := by
  refine ⟨6, 2, by decide, by decide, by decide, by decide,
    connected_cycleGraph_add_one, cycleGraph_no_isolated (k := 3), ?_, ?_⟩
  · exact (localDistanceAntimagicChromaticNumber_lt_top_iff _).mp
      (by rw [localDistanceAntimagicChromaticNumber_cycleGraph_six]; exact ENat.natCast_lt_top 4)
  · rw [cycleemptycomposition1 (by decide) (by decide) (by decide)]
    decide

/-- **Literal refutation of `work1.tex:563-570` at `n = 1`**:
`C_9` is connected, has no isolated vertices, is local distance antimagic, `2`-regular, and has
`χ(C_9) = 3` with a 3-coloring whose color classes all have odd size `3` and in which every vertex
has `1` neighbor in each of the other two color classes, yet for odd `n = 1`,
`χ_{ld}(C_9[K_1^c]) = 5 ≠ 3`. -/
theorem regular_threeColorable_odd_n_one_counterexample :
    Odd 1 ∧ (cycleGraph 9).Connected ∧ (∀ v, 0 < (cycleGraph 9).degree v) ∧
      (cycleGraph 9).IsLocalDistanceAntimagic ∧
      (cycleGraph 9).IsRegularOfDegree (2 * 1) ∧
      (cycleGraph 9).chromaticNumber = 3 ∧
      (∃ c : (cycleGraph 9).Coloring (Fin 3),
        (∀ i : Fin 3, Odd (Finset.univ.filter fun v : Fin 9 ↦ c v = i).card) ∧
        (∀ v : Fin 9, ∀ i : Fin 3, i ≠ c v →
          (Finset.univ.filter fun w ↦ (cycleGraph 9).Adj v w ∧ c w = i).card = 1)) ∧
      ((cycleGraph 9).lexProd
        (⊥ : SimpleGraph (Fin 1))).localDistanceAntimagicChromaticNumber ≠ 3 := by
  let f9 : Fin 9 → Fin 3 := fun v ↦ ⟨v.val % 3, Nat.mod_lt _ (by decide)⟩
  have hf9_adj : ∀ u v : Fin 9, (cycleGraph 9).Adj u v → f9 u ≠ f9 v := by decide
  let c : (cycleGraph 9).Coloring (Fin 3) := Coloring.mk f9 fun {u v} h ↦ hf9_adj u v h
  have hc_eq : ∀ v : Fin 9, c v = f9 v := fun _ ↦ rfl
  have hodd_card : ∀ i : Fin 3, (Finset.univ.filter fun v : Fin 9 ↦ f9 v = i).card = 3 := by
    decide
  have hodd : ∀ i : Fin 3, Odd (Finset.univ.filter fun v : Fin 9 ↦ c v = i).card := fun i ↦ by
    simp only [hc_eq, hodd_card]
    decide
  have hsplit_card : ∀ v : Fin 9, ∀ i : Fin 3, i ≠ f9 v →
      (Finset.univ.filter fun w ↦ (cycleGraph 9).Adj v w ∧ f9 w = i).card = 1 := by
    decide
  have hsplit : ∀ v : Fin 9, ∀ i : Fin 3, i ≠ c v →
      (Finset.univ.filter fun w ↦ (cycleGraph 9).Adj v w ∧ c w = i).card = 1 := by
    intro v i hiv
    simp only [hc_eq] at hiv ⊢
    exact hsplit_card v i hiv
  have hiso := lexProdUniqueRightIso (cycleGraph 9) (⊥ : SimpleGraph (Fin 1))
  refine ⟨by decide, connected_cycleGraph_add_one,
    cycleGraph_no_isolated (k := 6), ?_,
    fun _ ↦ by simpa using cycleGraph_degree_three_le (n := 6),
    chromaticNumber_cycleGraph_of_odd 9 (by decide) (by decide), ⟨c, hodd, hsplit⟩, ?_⟩
  · exact (localDistanceAntimagicChromaticNumber_lt_top_iff _).mp
      (by rw [localDistanceAntimagicChromaticNumber_cycleGraph_nine]; exact ENat.natCast_lt_top 5)
  · rw [hiso.localDistanceAntimagicChromaticNumber_eq,
      localDistanceAntimagicChromaticNumber_cycleGraph_nine]
    decide

/-- **Literal refutations of `\label{cyclewithemptyodd}` (`work1.tex:600-602`)**:
both `(m, n) = (6, 3)` (`m` even, `3 ∣ m`, `n` odd `≥ 3`, giving `χ_{ld} = 2 ≠ 3`) and
`(m, n) = (9, 1)` (`m` odd, `3 ∣ m`, `n = 1` odd, giving `χ_{ld} = 5 ≠ 3`) refute the stated
unrestricted corollary. -/
theorem cyclewithemptyodd_counterexample :
    ((cycleGraph 6).Connected ∧ (∀ v, 0 < (cycleGraph 6).degree v) ∧
      (cycleGraph 6).IsLocalDistanceAntimagic ∧
      3 ∣ 6 ∧ Odd 3 ∧
      ((cycleGraph 6).lexProd
        (⊥ : SimpleGraph (Fin 3))).localDistanceAntimagicChromaticNumber = 2) ∧
    ((cycleGraph 9).Connected ∧ (∀ v, 0 < (cycleGraph 9).degree v) ∧
      (cycleGraph 9).IsLocalDistanceAntimagic ∧
      3 ∣ 9 ∧ Odd 1 ∧
      ((cycleGraph 9).lexProd
        (⊥ : SimpleGraph (Fin 1))).localDistanceAntimagicChromaticNumber = 5) := by
  have h6 : (cycleGraph 6).IsLocalDistanceAntimagic :=
    (localDistanceAntimagicChromaticNumber_lt_top_iff _).mp
      (by rw [localDistanceAntimagicChromaticNumber_cycleGraph_six]; exact ENat.natCast_lt_top 4)
  have h9 : (cycleGraph 9).IsLocalDistanceAntimagic :=
    (localDistanceAntimagicChromaticNumber_lt_top_iff _).mp
      (by rw [localDistanceAntimagicChromaticNumber_cycleGraph_nine]; exact ENat.natCast_lt_top 5)
  have hiso := lexProdUniqueRightIso (cycleGraph 9) (⊥ : SimpleGraph (Fin 1))
  exact ⟨⟨connected_cycleGraph_add_one, cycleGraph_no_isolated (k := 3),
    h6, by decide, by decide, cycleemptycomposition1 (by decide) (by decide) (by decide)⟩,
    ⟨connected_cycleGraph_add_one, cycleGraph_no_isolated (k := 6),
    h9, by decide, by decide, by
      rw [hiso.localDistanceAntimagicChromaticNumber_eq,
        localDistanceAntimagicChromaticNumber_cycleGraph_nine]⟩⟩

/-! ### 3. Join and Lexicographic-Join Proof Discrepancies -/

/-- **Algebraic discrepancy in `Eq. (0)` (`work1.tex:152,174-175`)**:
subtracting `\label{equation1}` from `\label{equation2}` over `ℤ` yields the
`1 * n * m` coefficient (`m*(m+1)/2 + n*m - n*(n+1)/2 = n*m + (m-n)*(m+n+1)/2`), strictly less
than the paper's `2 * n * m + (m-n)*(m+n+1)/2` whenever `n ≥ 1` and `m ≥ 1`. Consequently, there
exist admissible parameters `(n, m, ΔH, δG)` satisfying the paper's `2nm` inequality while
violating the corrected `1nm` bound. -/
theorem join_eq0_algebraic_discrepancy :
    (∀ n m : ℤ,
      m * (m + 1) / 2 + n * m - n * (n + 1) / 2 =
        n * m + (m - n) * (m + n + 1) / 2) ∧
    (∃ n m dH dG : ℕ, n ≤ m ∧
      2 * (dH * (m + n)) <
        4 * (n * m) + (m - n) * (m + n + 1) + dH * (dH - 1) + dG * (dG + 1) ∧
      ¬ (2 * (dH * (m + n)) <
        2 * (n * m) + (m - n) * (m + n + 1) + dH * (dH - 1) + dG * (dG + 1))) := by
  refine ⟨fun n m ↦ ?_, ⟨4, 4, 3, 2, le_rfl, by decide, by decide⟩⟩
  have h1 : 2 * (m * (m + 1) / 2) = m * (m + 1) := by
    rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have : (k + k) * (k + k + 1) = 2 * (k * (k + k + 1)) := by ring
      omega
    · have : (2 * k + 1) * (2 * k + 1 + 1) = 2 * ((2 * k + 1) * (k + 1)) := by ring
      omega
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have : (k + k) * (k + k + 1) = 2 * (k * (k + k + 1)) := by ring
      omega
    · have : (2 * k + 1) * (2 * k + 1 + 1) = 2 * ((2 * k + 1) * (k + 1)) := by ring
      omega
  have h3 : 2 * ((m - n) * (m + n + 1) / 2) = (m - n) * (m + n + 1) := by
    rcases Int.even_or_odd (m - n) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have : (m - n) * (m + n + 1) = 2 * (k * (m + n + 1)) := by
        rw [show m - n = k + k from hk]; ring
      omega
    · have hmn : m + n + 1 = 2 * (k + n + 1) := by omega
      have : (m - n) * (m + n + 1) = 2 * ((m - n) * (k + n + 1)) := by rw [hmn]; ring
      omega
  nlinarith

/-- **Proof-labeling failure for `\label{jointhm1}` and `\label{joincor}`
(`work1.tex:152,157-162,182`)**: for `G = C_4` (`n = 4, δ_G = 2`, optimal 2-weight labeling
`f = ![1, 3, 2, 4]`) and `H = K_4` (`m = 4, Δ_H = 3 ≤ n = 4`, optimal labeling
`g = ![1, 2, 3, 4]`), all stated hypotheses of `\label{jointhm1}` (`2nm` Eq. `(0)`) and
`\label{joincor}` (`n ≤ m`, `Δ_H ≤ n`) hold, yet the proof's labeling
`h = Sum.elim f (fun x ↦ g x + 4)` gives `w(inl 1) = 29 = w(inr 2)` across the join edge
`inl 1 ~ inr 2`, so `h` is not local distance antimagic. -/
theorem join_proof_labeling_collision_of_C4_K4 :
    let G := cycleGraph 4
    let H := (⊤ : SimpleGraph (Fin 4))
    let f : Fin 4 → ℕ := ![1, 3, 2, 4]
    let g : Fin 4 → ℕ := ![1, 2, 3, 4]
    let h : Fin 4 ⊕ Fin 4 → ℕ := Sum.elim f fun x ↦ g x + 4
    G.IsLocalDistanceAntimagicLabeling f ∧
      (G.localDistanceWeightSet f).ncard = 2 ∧
      H.IsLocalDistanceAntimagicLabeling g ∧
      (H.localDistanceWeightSet g).ncard = 4 ∧
      Fintype.card (Fin 4) ≤ Fintype.card (Fin 4) ∧
      (∀ x : Fin 4, H.degree x ≤ Fintype.card (Fin 4)) ∧
      (G.join H).Adj (.inl 1) (.inr 2) ∧
      (G.join H).neighborSum h (.inl 1) = (G.join H).neighborSum h (.inr 2) := by
  dsimp only
  have hf_lda : (cycleGraph 4).IsLocalDistanceAntimagicLabeling ![1, 3, 2, 4] := by
    rw [isLocalDistanceAntimagicLabeling_iff]
    refine ⟨⟨fun v _ ↦ ⟨by fin_cases v <;> decide, by fin_cases v <;> decide⟩, ?_, ?_⟩, ?_⟩
    · intro u _ v _ heq
      fin_cases u <;> fin_cases v <;> simp_all
    · intro c hc
      obtain ⟨hc1, hc4⟩ := Set.mem_Icc.mp hc
      rw [Fintype.card_fin] at hc4
      rcases (by omega : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4) with rfl | rfl | rfl | rfl
      · exact ⟨0, Set.mem_univ _, rfl⟩
      · exact ⟨2, Set.mem_univ _, rfl⟩
      · exact ⟨1, Set.mem_univ _, rfl⟩
      · exact ⟨3, Set.mem_univ _, rfl⟩
    · intro u v huv heq
      fin_cases u <;> fin_cases v <;>
        first | (exfalso; exact absurd huv (by decide)) | (revert heq; decide)
  have hf_nc : ((cycleGraph 4).localDistanceWeightSet ![1, 3, 2, 4]).ncard = 2 := by
    have hsub : (cycleGraph 4).localDistanceWeightSet ![1, 3, 2, 4] = {3, 7} := by
      ext c
      rw [mem_localDistanceWeightSet_iff]
      constructor
      · rintro ⟨v, rfl⟩
        fin_cases v <;> (rw [neighborSum_def]; decide)
      · rintro (rfl | rfl)
        · exact ⟨1, by rw [neighborSum_def]; decide⟩
        · exact ⟨0, by rw [neighborSum_def]; decide⟩
    rw [hsub, Set.ncard_pair (by decide)]
  have hg_lda : (⊤ : SimpleGraph (Fin 4)).IsLocalDistanceAntimagicLabeling ![1, 2, 3, 4] := by
    rw [isLocalDistanceAntimagicLabeling_top_iff]
    refine ⟨fun v _ ↦ ⟨by fin_cases v <;> decide, by fin_cases v <;> decide⟩, ?_, ?_⟩
    · intro u _ v _ heq
      fin_cases u <;> fin_cases v <;> simp_all
    · intro c hc
      obtain ⟨hc1, hc4⟩ := Set.mem_Icc.mp hc
      rw [Fintype.card_fin] at hc4
      rcases (by omega : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4) with rfl | rfl | rfl | rfl
      · exact ⟨0, Set.mem_univ _, rfl⟩
      · exact ⟨1, Set.mem_univ _, rfl⟩
      · exact ⟨2, Set.mem_univ _, rfl⟩
      · exact ⟨3, Set.mem_univ _, rfl⟩
  have hg_nc : ((⊤ : SimpleGraph (Fin 4)).localDistanceWeightSet ![1, 2, 3, 4]).ncard = 4 := by
    have hsub :
        (⊤ : SimpleGraph (Fin 4)).localDistanceWeightSet ![1, 2, 3, 4] = {6, 7, 8, 9} := by
      ext c
      rw [mem_localDistanceWeightSet_iff]
      constructor
      · rintro ⟨v, rfl⟩
        fin_cases v <;> (rw [neighborSum_def]; decide)
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨3, by rw [neighborSum_def]; decide⟩
        · exact ⟨2, by rw [neighborSum_def]; decide⟩
        · exact ⟨1, by rw [neighborSum_def]; decide⟩
        · exact ⟨0, by rw [neighborSum_def]; decide⟩
    rw [hsub, Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
      Set.ncard_insert_of_notMem (by simp) (Set.toFinite _), Set.ncard_pair (by decide)]
  refine ⟨hf_lda, hf_nc, hg_lda, hg_nc, le_rfl, fun x ↦ by fin_cases x <;> decide,
    join_adj_inl_inr 1 2, ?_⟩
  rw [neighborSum_join_inl, neighborSum_join_inr]
  decide

/-- **Proof-labeling failure for `\label{joinwithempty2}` (`work1.tex:188-190`)**:
for `G = K_4` (`n = 4, Δ = 3`) and `m = 3 < 4`, the paper's `2nm` inequality (`18 < 28`) holds
while the corrected `1nm` bound (`18 < 16`) fails, and the join proof's labeling
`Sum.elim ![1, 2, 3] (fun x ↦ g x + 3)` on `K_3^c + K_4` yields equal weights `22 = 22` on the
adjacent pair `(.inl 0, .inr 2)`. -/
theorem joinwithempty2_proof_labeling_collision :
    let K := (⊥ : SimpleGraph (Fin 3))
    let G := (⊤ : SimpleGraph (Fin 4))
    let f : Fin 3 → ℕ := ![1, 2, 3]
    let g : Fin 4 → ℕ := ![1, 2, 3, 4]
    let h : Fin 3 ⊕ Fin 4 → ℕ := Sum.elim f fun x ↦ g x + 3
    (3 : ℕ) < 4 ∧
      (∀ x : Fin 4, G.degree x = 3) ∧
      2 * (3 * (3 + 4)) < 4 * (3 * 4) + (4 - 3) * (4 + 3 + 1) + 3 * (3 - 1) ∧
      ¬ (2 * (3 * (3 + 4)) < 2 * (3 * 4) + (4 - 3) * (4 + 3 + 1) + 3 * (3 - 1)) ∧
      (K.join G).Adj (.inl 0) (.inr 2) ∧
      (K.join G).neighborSum h (.inl 0) = (K.join G).neighborSum h (.inr 2) := by
  dsimp only
  refine ⟨by decide, fun x ↦ by fin_cases x <;> decide, by decide, by decide,
    join_adj_inl_inr 0 2, ?_⟩
  rw [neighborSum_join_inl, neighborSum_join_inr]
  decide

/-- **Non-regular weight-splitting in `work1.tex:157-163` and `work1.tex:789`**:
for `G = K_2` (`n = 2, δ_G = 1`, `f = ![1, 2]`) and `H = P_5` (`m = 5, Δ_H = 2`), the corrected
`1nm` Eq. `(0)` bound holds (`2 * 2 * 7 < 2 * 10 + 3 * 8 + 2 + 2`, i.e., `28 < 48`), yet because
`P_5` is non-regular, the labeling `h = Sum.elim f (fun x ↦ g x + 2)` splits the `3` distinct
weights of `g = ![1, 5, 3, 4, 2]` on `P_5` into `5` distinct weights `{9, 10, 11, 12, 16}` on
the `H`-side of `K_2 + P_5` (resulting in `7 > 5 = χ_{ld}(K_2) + χ_{ld}(P_5)` weights). -/
theorem join_proof_nonregular_weight_split :
    let G := (⊤ : SimpleGraph (Fin 2))
    let H := pathGraph 5
    let f : Fin 2 → ℕ := ![1, 2]
    let g : Fin 5 → ℕ := ![1, 5, 3, 4, 2]
    let h : Fin 2 ⊕ Fin 5 → ℕ := Sum.elim f fun x ↦ g x + 2
    2 * (2 * (5 + 2)) < 2 * (2 * 5) + (5 - 2) * (5 + 2 + 1) + 2 * (2 - 1) + 1 * (1 + 1) ∧
      (H.localDistanceWeightSet g).ncard = 3 ∧
      ((Set.range fun x : Fin 5 ↦ (G.join H).neighborSum h (.inr x)).ncard = 5) ∧
      (((G.join H).localDistanceWeightSet h).ncard = 7) := by
  dsimp only
  refine ⟨by decide, ?_, ?_, ?_⟩
  · have hsub : (pathGraph 5).localDistanceWeightSet ![1, 5, 3, 4, 2] = {4, 5, 9} := by
      ext c
      rw [mem_localDistanceWeightSet_iff]
      constructor
      · rintro ⟨v, rfl⟩
        fin_cases v <;> (rw [neighborSum_def]; decide)
      · rintro (rfl | rfl | rfl)
        · exact ⟨1, by rw [neighborSum_def]; decide⟩
        · exact ⟨0, by rw [neighborSum_def]; decide⟩
        · exact ⟨2, by rw [neighborSum_def]; decide⟩
    rw [hsub, Set.ncard_insert_of_notMem (by simp) (Set.toFinite _), Set.ncard_pair (by decide)]
  · have heq :
        (Set.range fun x : Fin 5 ↦
          ((⊤ : SimpleGraph (Fin 2)).join (pathGraph 5)).neighborSum
            (Sum.elim ![1, 2] fun y ↦ (![1, 5, 3, 4, 2] : Fin 5 → ℕ) y + 2) (.inr x)) =
          {9, 10, 11, 12, 16} := by
      ext c
      rw [Set.mem_range]
      constructor
      · rintro ⟨x, rfl⟩
        rw [neighborSum_join_inr]
        fin_cases x <;> decide
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · exact ⟨4, by rw [neighborSum_join_inr]; decide⟩
        · exact ⟨0, by rw [neighborSum_join_inr]; decide⟩
        · exact ⟨1, by rw [neighborSum_join_inr]; decide⟩
        · exact ⟨3, by rw [neighborSum_join_inr]; decide⟩
        · exact ⟨2, by rw [neighborSum_join_inr]; decide⟩
    rw [heq, Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
      Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
      Set.ncard_insert_of_notMem (by simp) (Set.toFinite _), Set.ncard_pair (by decide)]
  · have heq :
        ((⊤ : SimpleGraph (Fin 2)).join (pathGraph 5)).localDistanceWeightSet
          (Sum.elim ![1, 2] fun y ↦ (![1, 5, 3, 4, 2] : Fin 5 → ℕ) y + 2) =
          {9, 10, 11, 12, 16, 26, 27} := by
      ext c
      rw [mem_localDistanceWeightSet_iff]
      constructor
      · rintro ⟨z, rfl⟩
        rcases z with u | x
        · rw [neighborSum_join_inl]; fin_cases u <;> decide
        · rw [neighborSum_join_inr]; fin_cases x <;> decide
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨.inr 4, by rw [neighborSum_join_inr]; decide⟩
        · exact ⟨.inr 0, by rw [neighborSum_join_inr]; decide⟩
        · exact ⟨.inr 1, by rw [neighborSum_join_inr]; decide⟩
        · exact ⟨.inr 3, by rw [neighborSum_join_inr]; decide⟩
        · exact ⟨.inr 2, by rw [neighborSum_join_inr]; decide⟩
        · exact ⟨.inl 1, by rw [neighborSum_join_inl]; decide⟩
        · exact ⟨.inl 0, by rw [neighborSum_join_inl]; decide⟩
    rw [heq, Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
      Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
      Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
      Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
      Set.ncard_insert_of_notMem (by simp) (Set.toFinite _), Set.ncard_pair (by decide)]

/-! ### 4. Literal Refutations of `\label{jointhm1}` and `\label{joincor}` (`work1.tex:149-183`) -/

private def joinCEPairs : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (3, 5), (3, 6), (4, 5), (4, 6)]

/-- Disjoint union `K_{1,2} ⊔ K_{2,2}` on `Fin 7` (no isolated vertices, `δ = 1`, `Δ = 2`,
`χ_{ld} = 2`), providing a literal counterexample to both `\label{jointhm1}` (`work1.tex:149-154`)
and `\label{joincor}` (`work1.tex:181-183`) under all standing and local hypotheses. -/
def joinCEGraph : SimpleGraph (Fin 7) where
  Adj u v := (u.val, v.val) ∈ joinCEPairs ∨ (v.val, u.val) ∈ joinCEPairs
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp [joinCEPairs] at h⟩

private instance instDecidableRelJoinCEGraphAdj : DecidableRel joinCEGraph.Adj :=
  fun u v ↦
    inferInstanceAs <| Decidable ((u.val, v.val) ∈ joinCEPairs ∨ (v.val, u.val) ∈ joinCEPairs)

private lemma joinCEGraph_nbr_0 : joinCEGraph.neighborFinset 0 = {1, 2} := by decide
private lemma joinCEGraph_nbr_1 : joinCEGraph.neighborFinset 1 = {0} := by decide
private lemma joinCEGraph_nbr_3 : joinCEGraph.neighborFinset 3 = {5, 6} := by decide
private lemma joinCEGraph_nbr_5 : joinCEGraph.neighborFinset 5 = {3, 4} := by decide

private lemma joinCEGraph_deg (v : Fin 7) :
    joinCEGraph.degree v = ![2, 1, 1, 2, 2, 2, 2] v := by
  fin_cases v <;> rw [← SimpleGraph.card_neighborFinset_eq_degree] <;> decide

private lemma joinCEGraph_no_isolated (v : Fin 7) : 0 < joinCEGraph.degree v := by
  rw [joinCEGraph_deg]
  fin_cases v <;> decide

private def joinCELabeling : Fin 7 → ℕ := ![6, 1, 7, 3, 5, 2, 4]

private lemma joinCELabeling_neighborSum (v : Fin 7) :
    joinCEGraph.neighborSum joinCELabeling v = ![8, 6, 6, 6, 6, 8, 8] v := by
  fin_cases v <;> rw [neighborSum_def] <;> decide

private lemma joinCELabeling_isLDA :
    joinCEGraph.IsLocalDistanceAntimagicLabeling joinCELabeling := by
  rw [isLocalDistanceAntimagicLabeling_iff]
  refine ⟨⟨fun v _ ↦ ⟨by fin_cases v <;> decide, by fin_cases v <;> decide⟩, ?_, ?_⟩, ?_⟩
  · intro u _ v _ heq
    fin_cases u <;> fin_cases v <;> simp_all [joinCELabeling]
  · intro c hc
    obtain ⟨hc1, hc7⟩ := Set.mem_Icc.mp hc
    rw [Fintype.card_fin] at hc7
    rcases (by omega :
        c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, Set.mem_univ _, rfl⟩
    · exact ⟨5, Set.mem_univ _, rfl⟩
    · exact ⟨3, Set.mem_univ _, rfl⟩
    · exact ⟨6, Set.mem_univ _, rfl⟩
    · exact ⟨4, Set.mem_univ _, rfl⟩
    · exact ⟨0, Set.mem_univ _, rfl⟩
    · exact ⟨2, Set.mem_univ _, rfl⟩
  · intro u v huv heq
    rw [joinCELabeling_neighborSum u, joinCELabeling_neighborSum v] at heq
    fin_cases u <;> fin_cases v <;>
      first
      | (exfalso; exact absurd huv (by decide))
      | (simp at heq)

private lemma joinCELabeling_weight_ncard :
    (joinCEGraph.localDistanceWeightSet joinCELabeling).ncard = 2 := by
  have hsub : joinCEGraph.localDistanceWeightSet joinCELabeling = {6, 8} := by
    ext c
    rw [mem_localDistanceWeightSet_iff]
    constructor
    · rintro ⟨v, rfl⟩
      rw [joinCELabeling_neighborSum v]
      fin_cases v <;> simp
    · rintro (rfl | rfl)
      · exact ⟨1, joinCELabeling_neighborSum 1⟩
      · exact ⟨0, joinCELabeling_neighborSum 0⟩
  rw [hsub, Set.ncard_pair (by decide)]

/-- `joinCEGraph` is local distance antimagic with `χ_{ld}(joinCEGraph) = 2`. -/
theorem joinCEGraph_chi_ld : joinCEGraph.localDistanceAntimagicChromaticNumber = 2 := by
  refine le_antisymm ?_ ?_
  · calc joinCEGraph.localDistanceAntimagicChromaticNumber
        ≤ ((joinCEGraph.localDistanceWeightSet joinCELabeling).ncard : ℕ∞) :=
          localDistanceAntimagicChromaticNumber_le_of_labeling joinCELabeling_isLDA
      _ = 2 := by rw [joinCELabeling_weight_ncard]; rfl
  · rw [le_localDistanceAntimagicChromaticNumber_iff]
    intro f hf
    have h01 := hf.neighborSum_ne (by decide : joinCEGraph.Adj 0 1)
    have hsub :
        ({joinCEGraph.neighborSum f 0, joinCEGraph.neighborSum f 1} : Set ℕ) ⊆
          joinCEGraph.localDistanceWeightSet f := by
      rintro c (rfl | rfl) <;> exact mem_localDistanceWeightSet_iff.mpr ⟨_, rfl⟩
    have hfin : (joinCEGraph.localDistanceWeightSet f).Finite := by
      rw [localDistanceWeightSet_def]; exact Set.finite_range _
    exact Nat.cast_le.mpr ((Set.ncard_pair h01).symm.trans_le (Set.ncard_le_ncard hsub hfin))

private lemma sum_fin_seven {α : Type*} [AddCommMonoid α] (f : Fin 7 → α) :
    ∑ i : Fin 7, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_two]
  dsimp [Fin.succ]
  simp only [add_assoc]

/-- Parity lower bound: `5 ≤ χ_{ld}(joinCEGraph + joinCEGraph)`. Any `4`-coloring forces both
copy label sums to be even (`2 * (a₀ + a₁ + a₂)`), contradicting `∑_{k=1}^{14} k = 105`. -/
theorem five_le_joinCEGraph_join_self :
    5 ≤ (joinCEGraph.join joinCEGraph).localDistanceAntimagicChromaticNumber := by
  rw [le_localDistanceAntimagicChromaticNumber_iff]
  intro g hg
  by_contra hlt
  let J := joinCEGraph.join joinCEGraph
  have hnc : (J.localDistanceWeightSet g).ncard ≤ 4 :=
    Nat.lt_succ_iff.mp (by simpa using not_le.mp hlt)
  let w : Fin 7 ⊕ Fin 7 → ℕ := J.neighborSum g
  have hL01 : w (.inl 0) ≠ w (.inl 1) :=
    hg.neighborSum_ne (join_adj_inl.mpr (by decide : joinCEGraph.Adj 0 1))
  have hR01 : w (.inr 0) ≠ w (.inr 1) :=
    hg.neighborSum_ne (join_adj_inr.mpr (by decide : joinCEGraph.Adj 0 1))
  have hLR : ∀ i j : Fin 7, w (.inl i) ≠ w (.inr j) := fun i j ↦
    hg.neighborSum_ne (join_adj_inl_inr i j)
  have hfin : (J.localDistanceWeightSet g).Finite := by
    rw [localDistanceWeightSet_def]; exact Set.finite_range _
  let W4 : Set ℕ := {w (.inl 0), w (.inl 1), w (.inr 0), w (.inr 1)}
  have hW4_sub : W4 ⊆ J.localDistanceWeightSet g := by
    rintro c (rfl | rfl | rfl | rfl) <;> exact mem_localDistanceWeightSet_iff.mpr ⟨_, rfl⟩
  have hW4_card : W4.ncard = 4 := by
    have h1 : w (.inl 1) ∉ ({w (.inr 0), w (.inr 1)} : Set ℕ) := by
      simp [hLR 1 0, hLR 1 1]
    have h0 : w (.inl 0) ∉ ({w (.inl 1), w (.inr 0), w (.inr 1)} : Set ℕ) := by
      simp [hL01, hLR 0 0, hLR 0 1]
    dsimp [W4]
    rw [Set.ncard_insert_of_notMem h0 (Set.toFinite _),
      Set.ncard_insert_of_notMem h1 (Set.toFinite _), Set.ncard_pair hR01]
  have hWeq : W4 = J.localDistanceWeightSet g :=
    Set.eq_of_subset_of_ncard_le hW4_sub (by omega) hfin
  have hL_mem : ∀ v : Fin 7, w (.inl v) = w (.inl 0) ∨ w (.inl v) = w (.inl 1) := fun v ↦ by
    have hmem : w (.inl v) ∈ W4 := hWeq ▸ mem_localDistanceWeightSet_iff.mpr ⟨.inl v, rfl⟩
    rcases hmem with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (hLR v 0)
    · exact absurd h (hLR v 1)
  have hR_mem : ∀ x : Fin 7, w (.inr x) = w (.inr 0) ∨ w (.inr x) = w (.inr 1) := fun x ↦ by
    have hmem : w (.inr x) ∈ W4 := hWeq ▸ mem_localDistanceWeightSet_iff.mpr ⟨.inr x, rfl⟩
    rcases hmem with h | h | h | h
    · exact absurd h.symm (hLR 0 x)
    · exact absurd h.symm (hLR 1 x)
    · exact Or.inl h
    · exact Or.inr h
  have hL35 : w (.inl 3) ≠ w (.inl 5) :=
    hg.neighborSum_ne (join_adj_inl.mpr (by decide : joinCEGraph.Adj 3 5))
  have hR35 : w (.inr 3) ≠ w (.inr 5) :=
    hg.neighborSum_ne (join_adj_inr.mpr (by decide : joinCEGraph.Adj 3 5))
  have hL_sum_eq : w (.inl 0) + w (.inl 1) = w (.inl 3) + w (.inl 5) := by
    rcases hL_mem 3 with h3 | h3 <;> rcases hL_mem 5 with h5 | h5
    · exact absurd (h3.trans h5.symm) hL35
    · omega
    · omega
    · exact absurd (h3.trans h5.symm) hL35
  have hR_sum_eq : w (.inr 0) + w (.inr 1) = w (.inr 3) + w (.inr 5) := by
    rcases hR_mem 3 with h3 | h3 <;> rcases hR_mem 5 with h5 | h5
    · exact absurd (h3.trans h5.symm) hR35
    · omega
    · omega
    · exact absurd (h3.trans h5.symm) hR35
  let sumL : ℕ := ∑ u : Fin 7, g (.inl u)
  let sumR : ℕ := ∑ x : Fin 7, g (.inr x)
  have hL0 : w (.inl 0) = g (.inl 1) + g (.inl 2) + sumR := by
    dsimp [w, J, sumR]
    rw [neighborSum_join_inl]
    change joinCEGraph.neighborSum (g ∘ Sum.inl) 0 + sumR = _
    rw [neighborSum_def, joinCEGraph_nbr_0, Finset.sum_pair (by decide)]
    rfl
  have hL1 : w (.inl 1) = g (.inl 0) + sumR := by
    dsimp [w, J, sumR]
    rw [neighborSum_join_inl]
    change joinCEGraph.neighborSum (g ∘ Sum.inl) 1 + sumR = _
    rw [neighborSum_def, joinCEGraph_nbr_1, Finset.sum_singleton]
    rfl
  have hL3 : w (.inl 3) = g (.inl 5) + g (.inl 6) + sumR := by
    dsimp [w, J, sumR]
    rw [neighborSum_join_inl]
    change joinCEGraph.neighborSum (g ∘ Sum.inl) 3 + sumR = _
    rw [neighborSum_def, joinCEGraph_nbr_3, Finset.sum_pair (by decide)]
    rfl
  have hL5 : w (.inl 5) = g (.inl 3) + g (.inl 4) + sumR := by
    dsimp [w, J, sumR]
    rw [neighborSum_join_inl]
    change joinCEGraph.neighborSum (g ∘ Sum.inl) 5 + sumR = _
    rw [neighborSum_def, joinCEGraph_nbr_5, Finset.sum_pair (by decide)]
    rfl
  have hR0 : w (.inr 0) = g (.inr 1) + g (.inr 2) + sumL := by
    dsimp [w, J, sumL]
    rw [neighborSum_join_inr]
    change joinCEGraph.neighborSum (g ∘ Sum.inr) 0 + sumL = _
    rw [neighborSum_def, joinCEGraph_nbr_0, Finset.sum_pair (by decide)]
    rfl
  have hR1 : w (.inr 1) = g (.inr 0) + sumL := by
    dsimp [w, J, sumL]
    rw [neighborSum_join_inr]
    change joinCEGraph.neighborSum (g ∘ Sum.inr) 1 + sumL = _
    rw [neighborSum_def, joinCEGraph_nbr_1, Finset.sum_singleton]
    rfl
  have hR3 : w (.inr 3) = g (.inr 5) + g (.inr 6) + sumL := by
    dsimp [w, J, sumL]
    rw [neighborSum_join_inr]
    change joinCEGraph.neighborSum (g ∘ Sum.inr) 3 + sumL = _
    rw [neighborSum_def, joinCEGraph_nbr_3, Finset.sum_pair (by decide)]
    rfl
  have hR5 : w (.inr 5) = g (.inr 3) + g (.inr 4) + sumL := by
    dsimp [w, J, sumL]
    rw [neighborSum_join_inr]
    change joinCEGraph.neighborSum (g ∘ Sum.inr) 5 + sumL = _
    rw [neighborSum_def, joinCEGraph_nbr_5, Finset.sum_pair (by decide)]
    rfl
  have hsumL_exp : sumL = g (.inl 0) + g (.inl 1) + g (.inl 2) +
      g (.inl 3) + g (.inl 4) + g (.inl 5) + g (.inl 6) :=
    sum_fin_seven (fun u ↦ g (.inl u))
  have hsumR_exp : sumR = g (.inr 0) + g (.inr 1) + g (.inr 2) +
      g (.inr 3) + g (.inr 4) + g (.inr 5) + g (.inr 6) :=
    sum_fin_seven (fun x ↦ g (.inr x))
  have htot : sumL + sumR = 105 := by
    have h2 := hg.two_mul_sum_eq
    have hcard : Fintype.card (Fin 7 ⊕ Fin 7) = 14 := by decide
    have hsum : ∑ z : Fin 7 ⊕ Fin 7, g z = sumL + sumR := Fintype.sum_sum_type g
    rw [hcard, hsum] at h2
    omega
  omega

private def joinCESelfLabeling : Fin 7 ⊕ Fin 7 → ℕ :=
  Sum.elim joinCELabeling (fun x ↦ joinCELabeling x + 7)

private lemma joinCESelfLabeling_neighborSum (z : Fin 7 ⊕ Fin 7) :
    (joinCEGraph.join joinCEGraph).neighborSum joinCESelfLabeling z =
      Sum.elim ![85, 83, 83, 83, 83, 85, 85] ![50, 41, 41, 48, 48, 50, 50] z := by
  have hsL : ∑ u : Fin 7, joinCELabeling u = 28 := by
    rw [sum_fin_seven]; decide
  have hsR : ∑ x : Fin 7, (joinCELabeling x + 7) = 77 := by
    rw [sum_fin_seven]; decide
  rcases z with u | x
  · rw [neighborSum_join_inl]
    change joinCEGraph.neighborSum joinCELabeling u +
      ∑ y : Fin 7, (joinCELabeling y + 7) = ![85, 83, 83, 83, 83, 85, 85] u
    rw [joinCELabeling_neighborSum u, hsR]
    fin_cases u <;> decide
  · rw [neighborSum_join_inr]
    change joinCEGraph.neighborSum (fun y ↦ joinCELabeling y + 7) x +
      ∑ v : Fin 7, joinCELabeling v = ![50, 41, 41, 48, 48, 50, 50] x
    rw [hsL]
    fin_cases x <;> rw [neighborSum_def] <;> decide

private lemma joinCESelfLabeling_isLDA :
    (joinCEGraph.join joinCEGraph).IsLocalDistanceAntimagicLabeling joinCESelfLabeling := by
  rw [isLocalDistanceAntimagicLabeling_iff]
  have hbnd : ∀ z : Fin 7 ⊕ Fin 7,
      1 ≤ joinCESelfLabeling z ∧ joinCESelfLabeling z ≤ Fintype.card (Fin 7 ⊕ Fin 7) := by
    rw [Fintype.card_sum, Fintype.card_fin]
    rintro (u | x)
    · fin_cases u <;> decide
    · fin_cases x <;> decide
  have hinj : Function.Injective joinCESelfLabeling := by
    rintro (u₁ | x₁) (u₂ | x₂) heq
    · congr 1
      dsimp [joinCESelfLabeling] at heq
      fin_cases u₁ <;> fin_cases u₂ <;> simp_all [joinCELabeling]
    · dsimp [joinCESelfLabeling] at heq
      fin_cases u₁ <;> fin_cases x₂ <;> simp [joinCELabeling] at heq
    · dsimp [joinCESelfLabeling] at heq
      fin_cases x₁ <;> fin_cases u₂ <;> simp [joinCELabeling] at heq
    · congr 1
      dsimp [joinCESelfLabeling] at heq
      have heq' : joinCELabeling x₁ = joinCELabeling x₂ := by omega
      fin_cases x₁ <;> fin_cases x₂ <;> simp_all [joinCELabeling]
  have hbij :
      Set.BijOn joinCESelfLabeling Set.univ (Set.Icc 1 (Fintype.card (Fin 7 ⊕ Fin 7))) := by
    refine ⟨fun z _ ↦ hbnd z, hinj.injOn, fun c hc ↦ ?_⟩
    have himg : Finset.univ.image joinCESelfLabeling = Finset.Icc 1 14 := by
      refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
      · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy
        have hz := hbnd z
        rw [Fintype.card_sum, Fintype.card_fin] at hz
        exact Finset.mem_Icc.mpr hz
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
          Fintype.card_sum, Fintype.card_fin, Nat.card_Icc]
    have hc' : c ∈ Finset.Icc 1 14 := by
      rw [Fintype.card_sum, Fintype.card_fin] at hc
      exact Finset.mem_Icc.mpr hc
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp (himg ▸ hc')
    exact ⟨z, Set.mem_univ z, hz⟩
  refine ⟨hbij, fun z₁ z₂ hadj heq ↦ ?_⟩
  rw [joinCESelfLabeling_neighborSum z₁, joinCESelfLabeling_neighborSum z₂] at heq
  rcases z₁ with u₁ | x₁ <;> rcases z₂ with u₂ | x₂
  · have hadjL : joinCEGraph.Adj u₁ u₂ := join_adj_inl.mp hadj
    fin_cases u₁ <;> fin_cases u₂ <;>
      first | exact absurd hadjL (by decide) | (simp at heq)
  · have hL : 83 ≤ (![85, 83, 83, 83, 83, 85, 85] : Fin 7 → ℕ) u₁ := by
      fin_cases u₁ <;> decide
    have hR : (![50, 41, 41, 48, 48, 50, 50] : Fin 7 → ℕ) x₂ ≤ 50 := by
      fin_cases x₂ <;> decide
    dsimp [Sum.elim] at heq
    omega
  · have hL : 83 ≤ (![85, 83, 83, 83, 83, 85, 85] : Fin 7 → ℕ) u₂ := by
      fin_cases u₂ <;> decide
    have hR : (![50, 41, 41, 48, 48, 50, 50] : Fin 7 → ℕ) x₁ ≤ 50 := by
      fin_cases x₁ <;> decide
    dsimp [Sum.elim] at heq
    omega
  · have hadjR : joinCEGraph.Adj x₁ x₂ := join_adj_inr.mp hadj
    fin_cases x₁ <;> fin_cases x₂ <;>
      first | exact absurd hadjR (by decide) | (simp at heq)

/-- Exact chromatic value `χ_{ld}(joinCEGraph + joinCEGraph) = 5` (establishing in particular
that the join `joinCEGraph + joinCEGraph` itself is local distance antimagic). -/
theorem joinCEGraph_join_self_chi_ld :
    (joinCEGraph.join joinCEGraph).localDistanceAntimagicChromaticNumber = 5 := by
  refine le_antisymm ?_ five_le_joinCEGraph_join_self
  have hsub : (joinCEGraph.join joinCEGraph).localDistanceWeightSet joinCESelfLabeling ⊆
      {41, 48, 50, 83, 85} := by
    intro c hc
    obtain ⟨z, rfl⟩ := mem_localDistanceWeightSet_iff.mp hc
    rw [joinCESelfLabeling_neighborSum z]
    rcases z with u | x
    · fin_cases u <;> simp
    · fin_cases x <;> simp
  have h5 : ({41, 48, 50, 83, 85} : Set ℕ).ncard ≤ 5 :=
    (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans
      (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ
        ((Set.ncard_insert_le _ _).trans (by simp)))))))
  have hnc : ((joinCEGraph.join joinCEGraph).localDistanceWeightSet
      joinCESelfLabeling).ncard ≤ 5 :=
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans h5
  exact (localDistanceAntimagicChromaticNumber_le_of_labeling joinCESelfLabeling_isLDA).trans
    (Nat.cast_le.mpr hnc)

/-- **Standing and local hypothesis non-vacuity witness** for the join refutations
`jointhm1_refuted` and `joincor_refuted`: `joinCEGraph` (`K_{1,2} ⊔ K_{2,2}`) and
`joinCEGraph + joinCEGraph` satisfy every standing hypothesis (finite, simple, no isolated
vertices, local distance antimagic) together with `n ≤ m`, exact `δ_G = 1`, exact `Δ_H = 2`,
`2 * Δ_H < n`, and both the `2nm` and `1nm` forms of Eq. `(0)`. -/
theorem join_refuted_hypotheses_nonvacuous :
    ∃ (_ : DecidableRel joinCEGraph.Adj),
      (∀ v : Fin 7, 0 < joinCEGraph.degree v) ∧
      joinCEGraph.IsLocalDistanceAntimagic ∧
      (joinCEGraph.join joinCEGraph).IsLocalDistanceAntimagic ∧
      Fintype.card (Fin 7) ≤ Fintype.card (Fin 7) ∧
      ((∀ v : Fin 7, 1 ≤ joinCEGraph.degree v) ∧ ∃ v : Fin 7, joinCEGraph.degree v = 1) ∧
      ((∀ x : Fin 7, joinCEGraph.degree x ≤ 2) ∧ ∃ x : Fin 7, joinCEGraph.degree x = 2) ∧
      2 * 2 < Fintype.card (Fin 7) ∧
      2 * (2 * (Fintype.card (Fin 7) + Fintype.card (Fin 7))) <
        2 * (Fintype.card (Fin 7) * Fintype.card (Fin 7)) +
          (Fintype.card (Fin 7) - Fintype.card (Fin 7)) *
            (Fintype.card (Fin 7) + Fintype.card (Fin 7) + 1) +
          2 * (2 - 1) + 1 * (1 + 1) ∧
      2 * (2 * (Fintype.card (Fin 7) + Fintype.card (Fin 7))) <
        4 * (Fintype.card (Fin 7) * Fintype.card (Fin 7)) +
          (Fintype.card (Fin 7) - Fintype.card (Fin 7)) *
            (Fintype.card (Fin 7) + Fintype.card (Fin 7) + 1) +
          2 * (2 - 1) + 1 * (1 + 1) := by
  have hlda : joinCEGraph.IsLocalDistanceAntimagic :=
    (localDistanceAntimagicChromaticNumber_lt_top_iff _).mp
      (by rw [joinCEGraph_chi_ld]; exact ENat.natCast_lt_top 2)
  have hJlda : (joinCEGraph.join joinCEGraph).IsLocalDistanceAntimagic :=
    (localDistanceAntimagicChromaticNumber_lt_top_iff _).mp
      (by rw [joinCEGraph_join_self_chi_ld]; exact ENat.natCast_lt_top 5)
  refine ⟨inferInstance, joinCEGraph_no_isolated, hlda, hJlda, le_rfl,
    ⟨fun v ↦ ?_, ⟨1, ?_⟩⟩, ⟨fun x ↦ ?_, ⟨0, ?_⟩⟩, by decide, by decide, by decide⟩
  · rw [joinCEGraph_deg]; fin_cases v <;> decide
  · rw [joinCEGraph_deg]; decide
  · rw [joinCEGraph_deg]; fin_cases x <;> decide
  · rw [joinCEGraph_deg]; decide

/-- **Literal refutation of `Theorem \ref{jointhm1}` (`work1.tex:149-154`)**: there exist finite
simple graphs `G, H` with no isolated vertices, such that `G`, `H`, and `G + H` are all local
distance antimagic, `|V| ≤ |W|`, exact minimum degree `δ_G` and maximum degree `Δ_H`, satisfying
both the paper's `2nm` Eq. `(0)` and the algebraically corrected `1nm` bound, yet
`¬ (χ_{ld}(G + H) ≤ χ_{ld}(G) + χ_{ld}(H))` (`5 = χ_{ld}(G + H)` vs `2 + 2 = 4`). -/
theorem jointhm1_refuted :
    ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W)
      (G : SimpleGraph V) (H : SimpleGraph W)
      (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj) (δG ΔH : ℕ),
      (∀ v, 0 < G.degree v) ∧ (∀ x, 0 < H.degree x) ∧
      G.IsLocalDistanceAntimagic ∧ H.IsLocalDistanceAntimagic ∧
      (G.join H).IsLocalDistanceAntimagic ∧
      Fintype.card V ≤ Fintype.card W ∧
      ((∀ v, δG ≤ G.degree v) ∧ ∃ v, G.degree v = δG) ∧
      ((∀ x, H.degree x ≤ ΔH) ∧ ∃ x, H.degree x = ΔH) ∧
      2 * (ΔH * (Fintype.card W + Fintype.card V)) <
        4 * (Fintype.card V * Fintype.card W) +
          (Fintype.card W - Fintype.card V) * (Fintype.card W + Fintype.card V + 1) +
          ΔH * (ΔH - 1) + δG * (δG + 1) ∧
      2 * (ΔH * (Fintype.card W + Fintype.card V)) <
        2 * (Fintype.card V * Fintype.card W) +
          (Fintype.card W - Fintype.card V) * (Fintype.card W + Fintype.card V + 1) +
          ΔH * (ΔH - 1) + δG * (δG + 1) ∧
      ¬ ((G.join H).localDistanceAntimagicChromaticNumber ≤
        G.localDistanceAntimagicChromaticNumber + H.localDistanceAntimagicChromaticNumber) := by
  obtain ⟨d, hno, hlda, hJlda, hmn, hδ, hΔ, _, h1nm, h2nm⟩ := join_refuted_hypotheses_nonvacuous
  refine ⟨Fin 7, Fin 7, inferInstance, inferInstance, joinCEGraph, joinCEGraph,
    d, d, 1, 2, hno, hno, hlda, hlda, hJlda, hmn, hδ, hΔ, h2nm, h1nm, ?_⟩
  rw [joinCEGraph_chi_ld]
  intro hle
  have h5 := five_le_joinCEGraph_join_self.trans hle
  exact absurd h5 (by decide)

/-- **Literal refutation of `Corollary \ref{joincor}` (`work1.tex:181-183`)**: there exist finite
simple graphs `G, H` with no isolated vertices, such that `G`, `H`, and `G + H` are all local
distance antimagic, `|V| ≤ |W|`, exact maximum degree `Δ_H` satisfying `Δ_H ≤ |V|` (and even
`2 * Δ_H < |V|`), yet
`¬ (χ_{ld}(G + H) ≤ χ_{ld}(G) + χ_{ld}(H))` (`5 = χ_{ld}(G + H)` vs `2 + 2 = 4`). -/
theorem joincor_refuted :
    ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W)
      (G : SimpleGraph V) (H : SimpleGraph W)
      (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj) (ΔH : ℕ),
      (∀ v, 0 < G.degree v) ∧ (∀ x, 0 < H.degree x) ∧
      G.IsLocalDistanceAntimagic ∧ H.IsLocalDistanceAntimagic ∧
      (G.join H).IsLocalDistanceAntimagic ∧
      Fintype.card V ≤ Fintype.card W ∧
      ((∀ x, H.degree x ≤ ΔH) ∧ ∃ x, H.degree x = ΔH) ∧
      ΔH ≤ Fintype.card V ∧ 2 * ΔH < Fintype.card V ∧
      ¬ ((G.join H).localDistanceAntimagicChromaticNumber ≤
        G.localDistanceAntimagicChromaticNumber + H.localDistanceAntimagicChromaticNumber) := by
  obtain ⟨d, hno, hlda, hJlda, hmn, _, hΔ, h2Δ, _, _⟩ := join_refuted_hypotheses_nonvacuous
  refine ⟨Fin 7, Fin 7, inferInstance, inferInstance, joinCEGraph, joinCEGraph,
    d, d, 2, hno, hno, hlda, hlda, hJlda, hmn, hΔ, by omega, h2Δ, ?_⟩
  rw [joinCEGraph_chi_ld]
  intro hle
  have h5 := five_le_joinCEGraph_join_self.trans hle
  exact absurd h5 (by decide)

end Papers.arxiv_2410_19674
