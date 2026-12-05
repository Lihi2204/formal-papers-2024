module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Brezovnik, Matthias Dehmer, Niko
   Tratnik, Petra Žigert Pleteršek, "On the Wiener-like root-indices of graphs",
   arXiv:2411.05513v1, https://arxiv.org/abs/2411.05513v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2411_05513.RootIndex

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Phenanthrene Example and Topological-Index Quality Measures

Formalizes the worked chemical-graph example of phenanthrene (Figure 1) and the topological-index
quality measures from Section 5 of Brezovnik, Dehmer, Tratnik, and Žigert Pleteršek,
*On the Wiener-like root-indices of graphs* (`arXiv:2411.05513`).

## Main declarations

* `phenanthreneGraph`: the 14-vertex, 16-edge chemical graph of phenanthrene.
* `connected_phenanthreneGraph`, `hosoyaPoly_phenanthreneGraph`,
  `edgeHosoyaPoly_phenanthreneGraph`, `schultzPoly_phenanthreneGraph`,
  `gutmanPoly_phenanthreneGraph`: connectivity and exact degree-distance polynomials.
* `maxHosoyaCoeff_phenanthreneGraph`, `maxEdgeHosoyaCoeff_phenanthreneGraph`,
  `maxSchultzCoeff_phenanthreneGraph`, `maxGutmanCoeff_phenanthreneGraph`,
  `phenanthreneGraph_lower_bounds`: maximum coefficients and geometric-series lower bounds.
* `wienerRootIndex_phenanthreneGraph_mem_Ioo`, `edgeWienerRootIndex_phenanthreneGraph_mem_Ioo`,
  `schultzRootIndex_phenanthreneGraph_mem_Ioo`, `gutmanRootIndex_phenanthreneGraph_mem_Ioo`:
  verified 5-decimal root enclosures.
* `degenerateGraphs`, `discrimination`, `IsOneEdgeAddition`, `IsOneEdgeAdditionSet`,
  `structureSensitivity1`, `abruptness1`, `structureSensitivity2`, `abruptness2`,
  `familySS1`, `familyAbr1`, `familySS2`, `familyAbr2`, `saQuotient1`, `saQuotient2`:
  discrimination, structure sensitivity, abruptness, and the $SA^i$ quotient measures together
  with their structural bounds.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2411_05513

open SimpleGraph Polynomial

/-! ### General distance-table certification and pair-counting helpers -/

private lemma exists_walk_of_distTable {V : Type*} {G : SimpleGraph V} {d : V → V → ℕ}
    (hdiag : ∀ u v, d u v = 0 → u = v)
    (hstep : ∀ u v, 0 < d u v → ∃ w, G.Adj u w ∧ d w v + 1 = d u v) :
    ∀ n u v, d u v = n → ∃ p : G.Walk u v, p.length = n := by
  intro n
  induction n with
  | zero =>
    intro u v h0
    obtain rfl := hdiag u v h0
    exact ⟨Walk.nil, rfl⟩
  | succ k ih =>
    intro u v hk
    obtain ⟨w, hadj, hw⟩ := hstep u v (by omega)
    obtain ⟨q, hq⟩ := ih w v (by omega)
    exact ⟨Walk.cons hadj q, by simp [hq]⟩

private lemma distTable_le_walk_length {V : Type*} {G : SimpleGraph V} {d : V → V → ℕ}
    (h0 : ∀ u, d u u = 0) (hlip : ∀ u w, G.Adj u w → ∀ v, d u v ≤ d w v + 1)
    {u v : V} (p : G.Walk u v) : d u v ≤ p.length := by
  induction p with
  | nil => rw [h0]; exact Nat.zero_le _
  | cons hadj _ ih => exact (hlip _ _ hadj _).trans (Nat.add_le_add_right ih 1)

private lemma preconnected_and_dist_eq_of_table {V : Type*} {G : SimpleGraph V} {d : V → V → ℕ}
    (h0 : ∀ u, d u u = 0) (hdiag : ∀ u v, d u v = 0 → u = v)
    (hlip : ∀ u w, G.Adj u w → ∀ v, d u v ≤ d w v + 1)
    (hstep : ∀ u v, 0 < d u v → ∃ w, G.Adj u w ∧ d w v + 1 = d u v) :
    G.Preconnected ∧ ∀ u v, G.dist u v = d u v := by
  have hpre : G.Preconnected := fun u v ↦
    let ⟨p, _⟩ := exists_walk_of_distTable hdiag hstep (d u v) u v rfl
    ⟨p⟩
  refine ⟨hpre, fun u v ↦ le_antisymm ?_ ?_⟩
  · obtain ⟨p, hp⟩ := exists_walk_of_distTable hdiag hstep (d u v) u v rfl
    exact hp ▸ G.dist_le p
  · obtain ⟨p, hp⟩ := (hpre u v).exists_walk_length_eq_dist
    exact hp ▸ distTable_le_walk_length h0 hlip p

private lemma two_mul_sum_distPairSet_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → V → ℕ) (hw : ∀ a b, w a b = w b a) (k : ℕ) :
    2 * ∑ p ∈ distPairSet G k, Sym2.lift ⟨w, hw⟩ p =
      ∑ a : V, ∑ b : V, if a ≠ b ∧ G.dist a b = k then w a b else 0 := by
  classical
  have h := two_mul_sum_unorderedDistinctPairs_nat
    (fun a b ↦ if G.dist a b = k then w a b else 0)
    (fun a b ↦ by rw [G.dist_comm, hw])
  rw [distPairSet_def, Finset.sum_filter]
  have hlhs :
      (∑ p ∈ unorderedDistinctPairs V,
        if Sym2.lift ⟨G.dist, fun _ _ ↦ G.dist_comm⟩ p = k then Sym2.lift ⟨w, hw⟩ p else 0) =
      ∑ p ∈ unorderedDistinctPairs V,
        Sym2.lift ⟨fun a b ↦ if G.dist a b = k then w a b else 0,
          fun a b ↦ by dsimp only; rw [G.dist_comm, hw]⟩ p := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    induction p using Sym2.ind with
    | _ a b => rfl
  rw [hlhs, h]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs <;> simp_all

private lemma two_mul_distPairCount_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) :
    2 * distPairCount G k =
      ∑ a : V, ∑ b : V, if a ≠ b ∧ G.dist a b = k then (1 : ℕ) else 0 := by
  rw [distPairCount_def, Finset.card_eq_sum_ones]
  have h := two_mul_sum_distPairSet_eq G (fun _ _ ↦ 1) (fun _ _ ↦ rfl) k
  convert h using 2
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  induction p using Sym2.ind with
  | _ a b => rfl

private lemma two_mul_schultzCoeff_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    2 * schultzCoeff G k =
      ∑ a : V, ∑ b : V, if a ≠ b ∧ G.dist a b = k then G.degree a + G.degree b else 0 := by
  rw [schultzCoeff_def]
  have h := two_mul_sum_distPairSet_eq G (fun a b ↦ G.degree a + G.degree b)
    (fun _ _ ↦ add_comm _ _) k
  convert h using 2
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  induction p using Sym2.ind with
  | _ a b =>
    simp only [Sym2.lift_mk]
    congr 1 <;> convert rfl

private lemma two_mul_gutmanCoeff_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    2 * gutmanCoeff G k =
      ∑ a : V, ∑ b : V, if a ≠ b ∧ G.dist a b = k then G.degree a * G.degree b else 0 := by
  rw [gutmanCoeff_def]
  have h := two_mul_sum_distPairSet_eq G (fun a b ↦ G.degree a * G.degree b)
    (fun _ _ ↦ mul_comm _ _) k
  convert h using 2
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  induction p using Sym2.ind with
  | _ a b =>
    simp only [Sym2.lift_mk]
    congr 1 <;> convert rfl

private lemma sum_fin_eq_list_sum {n : ℕ} (f : Fin n → ℕ) :
    (∑ a : Fin n, f a) = ((List.finRange n).map f).sum := by
  simp [Fin.sum_univ_def]

private def listPairSum (n : ℕ) (d w : Fin n → Fin n → ℕ) (k : ℕ) : ℕ :=
  ((List.finRange n).map fun a ↦
    ((List.finRange n).map fun b ↦ if a ≠ b ∧ d a b = k then w a b else 0).sum).sum

private lemma sum_eq_listPairSum {n : ℕ} (d w : Fin n → Fin n → ℕ) (k : ℕ) :
    (∑ a : Fin n, ∑ b : Fin n, if a ≠ b ∧ d a b = k then w a b else 0) =
      listPairSum n d w k := by
  simp only [listPairSum, sum_fin_eq_list_sum]

private lemma listPairSum_eq_zero_of_gt {n : ℕ} {d w : Fin n → Fin n → ℕ} {M k : ℕ}
    (hM : ∀ a b, d a b ≤ M) (hk : M < k) : listPairSum n d w k = 0 := by
  rw [← sum_eq_listPairSum]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  have hle := hM a b
  split_ifs with h
  · omega
  · rfl

private lemma eval_mono_of_nonneg {Q : Polynomial ℝ} (hnonneg : ∀ k, 0 ≤ Q.coeff k)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : Q.eval x ≤ Q.eval y := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy i) (hnonneg i)

private lemma rootIndex_mem_Ioo_of_eval {Q : Polynomial ℝ} (hQ : HasPositiveRootPoly Q)
    {a b : ℝ} (hb : 0 ≤ b) (hQa : Q.eval a < 1) (hQb : 1 < Q.eval b) :
    rootIndex Q ∈ Set.Ioo a b := by
  have hnonneg : ∀ k, 0 ≤ Q.coeff k := ((hasPositiveRootPoly_iff Q).mp hQ).2.1
  have hpos : 0 < rootIndex Q := rootIndex_pos hQ
  have heq : Q.eval (rootIndex Q) = 1 := eval_rootIndex_eq_one hQ
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    have := eval_mono_of_nonneg hnonneg hpos.le hle
    linarith
  · by_contra hle
    push Not at hle
    have := eval_mono_of_nonneg hnonneg hb hle
    linarith

/-! ### Part 1: Chemical graph of phenanthrene (Figure 1) -/

private def phenEdges : Fin 16 → Fin 14 × Fin 14 :=
  ![(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0),
    (2, 6), (6, 7), (7, 8), (8, 9), (9, 3),
    (6, 10), (10, 11), (11, 12), (12, 13), (13, 7)]

private def phenAdj (u v : Fin 14) : Bool :=
  (List.finRange 16).any fun i ↦
    let e := phenEdges i
    (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

/-- The 14-vertex, 16-edge chemical graph of phenanthrene consisting of three angularly fused
hexagons. -/
def phenanthreneGraph : SimpleGraph (Fin 14) where
  Adj u v := phenAdj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance instDecidableRelPhenanthreneGraph : DecidableRel phenanthreneGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (phenAdj u v = true))

private def phenDistTable : List (List ℕ) :=
  [ [0, 1, 2, 3, 2, 1, 3, 4, 5, 4, 4, 5, 6, 5],
    [1, 0, 1, 2, 3, 2, 2, 3, 4, 3, 3, 4, 5, 4],
    [2, 1, 0, 1, 2, 3, 1, 2, 3, 2, 2, 3, 4, 3],
    [3, 2, 1, 0, 1, 2, 2, 3, 2, 1, 3, 4, 5, 4],
    [2, 3, 2, 1, 0, 1, 3, 4, 3, 2, 4, 5, 6, 5],
    [1, 2, 3, 2, 1, 0, 4, 5, 4, 3, 5, 6, 7, 6],
    [3, 2, 1, 2, 3, 4, 0, 1, 2, 3, 1, 2, 3, 2],
    [4, 3, 2, 3, 4, 5, 1, 0, 1, 2, 2, 3, 2, 1],
    [5, 4, 3, 2, 3, 4, 2, 1, 0, 1, 3, 4, 3, 2],
    [4, 3, 2, 1, 2, 3, 3, 2, 1, 0, 4, 5, 4, 3],
    [4, 3, 2, 3, 4, 5, 1, 2, 3, 4, 0, 1, 2, 3],
    [5, 4, 3, 4, 5, 6, 2, 3, 4, 5, 1, 0, 1, 2],
    [6, 5, 4, 5, 6, 7, 3, 2, 3, 4, 2, 1, 0, 1],
    [5, 4, 3, 4, 5, 6, 2, 1, 2, 3, 3, 2, 1, 0] ]

private def phenDist (u v : Fin 14) : ℕ :=
  (phenDistTable.getD u.val []).getD v.val 0

private lemma phenDist_axioms :
    (∀ u : Fin 14, phenDist u u = 0) ∧
    (∀ u v : Fin 14, phenDist u v = 0 → u = v) ∧
    (∀ u w : Fin 14, phenAdj u w = true → ∀ v : Fin 14, phenDist u v ≤ phenDist w v + 1) ∧
    (∀ u v : Fin 14, 0 < phenDist u v →
      ∃ w : Fin 14, phenAdj u w = true ∧ phenDist w v + 1 = phenDist u v) := by
  decide

private lemma phenanthreneGraph_preconnected_and_dist :
    phenanthreneGraph.Preconnected ∧ ∀ u v : Fin 14, phenanthreneGraph.dist u v = phenDist u v :=
  preconnected_and_dist_eq_of_table phenDist_axioms.1 phenDist_axioms.2.1
    phenDist_axioms.2.2.1 phenDist_axioms.2.2.2

/-- The chemical graph of phenanthrene is connected. -/
theorem connected_phenanthreneGraph : phenanthreneGraph.Connected :=
  ⟨phenanthreneGraph_preconnected_and_dist.1⟩

private lemma phenanthreneGraph_dist_eq (u v : Fin 14) :
    phenanthreneGraph.dist u v = phenDist u v :=
  phenanthreneGraph_preconnected_and_dist.2 u v

private def phenDeg (u : Fin 14) : ℕ :=
  ((List.finRange 14).filter fun v ↦ phenAdj u v).length

private lemma phenanthreneGraph_degree_eq (u : Fin 14) :
    phenanthreneGraph.degree u = phenDeg u := by
  rw [SimpleGraph.degree]
  have hset : phenanthreneGraph.neighborFinset u =
      (Finset.univ : Finset (Fin 14)).filter fun v ↦ phenanthreneGraph.Adj u v := by
    ext v; simp [SimpleGraph.mem_neighborFinset]
  rw [hset, Finset.card_filter, sum_fin_eq_list_sum]
  revert u
  decide

private def phenLineAdj (i j : Fin 16) : Bool :=
  let e₁ := phenEdges i
  let e₂ := phenEdges j
  (i != j) && (e₁.1 == e₂.1 || e₁.1 == e₂.2 || e₁.2 == e₂.1 || e₁.2 == e₂.2)

private def phenLineGraph : SimpleGraph (Fin 16) where
  Adj i j := phenLineAdj i j = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private def phenLineDistTable : List (List ℕ) :=
  [ [0, 1, 2, 3, 2, 1, 2, 3, 4, 4, 3, 3, 4, 5, 5, 4],
    [1, 0, 1, 2, 3, 2, 1, 2, 3, 3, 2, 2, 3, 4, 4, 3],
    [2, 1, 0, 1, 2, 3, 1, 2, 3, 2, 1, 2, 3, 4, 4, 3],
    [3, 2, 1, 0, 1, 2, 2, 3, 3, 2, 1, 3, 4, 5, 5, 4],
    [2, 3, 2, 1, 0, 1, 3, 4, 4, 3, 2, 4, 5, 6, 6, 5],
    [1, 2, 3, 2, 1, 0, 3, 4, 5, 4, 3, 4, 5, 6, 6, 5],
    [2, 1, 1, 2, 3, 3, 0, 1, 2, 3, 2, 1, 2, 3, 3, 2],
    [3, 2, 2, 3, 4, 4, 1, 0, 1, 2, 3, 1, 2, 3, 2, 1],
    [4, 3, 3, 3, 4, 5, 2, 1, 0, 1, 2, 2, 3, 3, 2, 1],
    [4, 3, 2, 2, 3, 4, 3, 2, 1, 0, 1, 3, 4, 4, 3, 2],
    [3, 2, 1, 1, 2, 3, 2, 3, 2, 1, 0, 3, 4, 5, 4, 3],
    [3, 2, 2, 3, 4, 4, 1, 1, 2, 3, 3, 0, 1, 2, 3, 2],
    [4, 3, 3, 4, 5, 5, 2, 2, 3, 4, 4, 1, 0, 1, 2, 3],
    [5, 4, 4, 5, 6, 6, 3, 3, 3, 4, 5, 2, 1, 0, 1, 2],
    [5, 4, 4, 5, 6, 6, 3, 2, 2, 3, 4, 3, 2, 1, 0, 1],
    [4, 3, 3, 4, 5, 5, 2, 1, 1, 2, 3, 2, 3, 2, 1, 0] ]

private def phenLineDist (i j : Fin 16) : ℕ :=
  (phenLineDistTable.getD i.val []).getD j.val 0

private lemma phenLineDist_axioms :
    (∀ i : Fin 16, phenLineDist i i = 0) ∧
    (∀ i j : Fin 16, phenLineDist i j = 0 → i = j) ∧
    (∀ i k : Fin 16, phenLineAdj i k = true →
      ∀ j : Fin 16, phenLineDist i j ≤ phenLineDist k j + 1) ∧
    (∀ i j : Fin 16, 0 < phenLineDist i j →
      ∃ k : Fin 16, phenLineAdj i k = true ∧ phenLineDist k j + 1 = phenLineDist i j) := by
  decide

private lemma phenLineGraph_dist_eq (i j : Fin 16) :
    phenLineGraph.dist i j = phenLineDist i j :=
  (preconnected_and_dist_eq_of_table phenLineDist_axioms.1 phenLineDist_axioms.2.1
    phenLineDist_axioms.2.2.1 phenLineDist_axioms.2.2.2).2 i j

private lemma phenEdges_mem_edgeSet (i : Fin 16) :
    s((phenEdges i).1, (phenEdges i).2) ∈ phenanthreneGraph.edgeSet := by
  change phenAdj (phenEdges i).1 (phenEdges i).2 = true
  revert i
  decide

private lemma phenEdges_toEdge_bijective :
    Function.Bijective
      (fun i : Fin 16 ↦ (⟨s((phenEdges i).1, (phenEdges i).2),
        phenEdges_mem_edgeSet i⟩ : phenanthreneGraph.edgeSet)) := by
  constructor
  · intro i j h
    have hs : s((phenEdges i).1, (phenEdges i).2) = s((phenEdges j).1, (phenEdges j).2) :=
      congrArg Subtype.val h
    have hdec : ∀ a b : Fin 16,
        ((phenEdges a).1 = (phenEdges b).1 ∧ (phenEdges a).2 = (phenEdges b).2 ∨
          (phenEdges a).1 = (phenEdges b).2 ∧ (phenEdges a).2 = (phenEdges b).1) → a = b := by
      decide
    exact hdec i j (Sym2.eq_iff.mp hs)
  · rintro ⟨p, hp⟩
    induction p using Sym2.ind with
    | _ u v =>
      have hadj : phenAdj u v = true := hp
      have hex : ∀ a b : Fin 14, phenAdj a b = true →
          ∃ i : Fin 16, ((phenEdges i).1 = a ∧ (phenEdges i).2 = b) ∨
            ((phenEdges i).1 = b ∧ (phenEdges i).2 = a) := by
        decide
      obtain ⟨i, hi⟩ := hex u v hadj
      exact ⟨i, Subtype.ext (Sym2.eq_iff.mpr hi)⟩

private noncomputable def phenLineGraphIso : phenLineGraph ≃g phenanthreneGraph.lineGraph where
  toEquiv := Equiv.ofBijective _ phenEdges_toEdge_bijective
  map_rel_iff' := by
    intro i j
    change phenanthreneGraph.lineGraph.Adj
      ⟨s((phenEdges i).1, (phenEdges i).2), phenEdges_mem_edgeSet i⟩
      ⟨s((phenEdges j).1, (phenEdges j).2), phenEdges_mem_edgeSet j⟩ ↔
      phenLineAdj i j = true
    rw [lineGraph_adj_iff_exists]
    have hne : (⟨s((phenEdges i).1, (phenEdges i).2), phenEdges_mem_edgeSet i⟩ :
        phenanthreneGraph.edgeSet) ≠
        ⟨s((phenEdges j).1, (phenEdges j).2), phenEdges_mem_edgeSet j⟩ ↔ i ≠ j :=
      phenEdges_toEdge_bijective.1.ne_iff
    simp only [hne, Sym2.mem_iff]
    revert i j
    decide

private lemma phenDist_le_seven : ∀ u v : Fin 14, phenDist u v ≤ 7 := by decide
private lemma phenLineDist_le_six : ∀ i j : Fin 16, phenLineDist i j ≤ 6 := by decide

private def phenHosoyaTable : List ℕ := [0, 16, 22, 22, 16, 10, 4, 1]
private def phenEdgeHosoyaTable : List ℕ := [0, 22, 31, 33, 20, 10, 4]
private def phenSchultzTable : List ℕ := [0, 76, 106, 102, 70, 42, 16, 4]
private def phenGutmanTable : List ℕ := [0, 91, 126, 117, 76, 44, 16, 4]

private lemma list_getD_eq_zero_of_le {tbl : List ℕ} {k : ℕ} (hk : tbl.length ≤ k) :
    tbl.getD k 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]
  rfl

private lemma coeff_eq_table {n M : ℕ} {d w : Fin n → Fin n → ℕ} {f : ℕ → ℕ} {tbl : List ℕ}
    (h2 : ∀ k, 2 * f k = listPairSum n d w k) (hM : ∀ a b, d a b ≤ M)
    (hlen : tbl.length = M + 1)
    (hcheck : ∀ k : Fin (M + 1), listPairSum n d w k.val = 2 * tbl.getD k.val 0) (k : ℕ) :
    f k = tbl.getD k 0 := by
  by_cases hk : k < M + 1
  · have h1 := h2 k
    have h3 := hcheck ⟨k, hk⟩
    dsimp only at h3
    omega
  · have h1 := h2 k
    have h0 := listPairSum_eq_zero_of_gt (w := w) hM (by omega : M < k)
    have ht : tbl.getD k 0 = 0 := list_getD_eq_zero_of_le (by omega)
    omega

private lemma distPairCount_phenanthreneGraph (k : ℕ) :
    distPairCount phenanthreneGraph k = phenHosoyaTable.getD k 0 := by
  refine coeff_eq_table (n := 14) (M := 7) (d := phenDist) (w := fun _ _ ↦ 1) ?_
    phenDist_le_seven rfl (by decide) k
  intro j
  rw [two_mul_distPairCount_eq, ← sum_eq_listPairSum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [phenanthreneGraph_dist_eq]

private lemma edgeDistPairCount_phenanthreneGraph (k : ℕ) :
    edgeDistPairCount phenanthreneGraph k = phenEdgeHosoyaTable.getD k 0 := by
  have heq_poly : edgeHosoyaPoly phenanthreneGraph = hosoyaPoly phenLineGraph := by
    let _ : Fintype phenanthreneGraph.edgeSet := Fintype.ofFinite _
    rw [edgeHosoyaPoly_eq_hosoyaPoly_lineGraph]
    exact Iso.hosoyaPoly_eq phenLineGraphIso.symm
  refine coeff_eq_table (n := 16) (M := 6) (d := phenLineDist) (w := fun _ _ ↦ 1) ?_
    phenLineDist_le_six rfl (by decide) k
  intro j
  have heq : edgeDistPairCount phenanthreneGraph j = distPairCount phenLineGraph j := by
    have hc := congrArg (fun P ↦ P.coeff j) heq_poly
    rw [edgeHosoyaPoly_coeff, hosoyaPoly_coeff] at hc
    exact_mod_cast hc
  rw [heq, two_mul_distPairCount_eq, ← sum_eq_listPairSum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [phenLineGraph_dist_eq]

private lemma schultzCoeff_phenanthreneGraph (k : ℕ) :
    schultzCoeff phenanthreneGraph k = phenSchultzTable.getD k 0 := by
  refine coeff_eq_table (n := 14) (M := 7) (d := phenDist)
    (w := fun a b ↦ phenDeg a + phenDeg b) ?_ phenDist_le_seven rfl (by decide) k
  intro j
  rw [two_mul_schultzCoeff_eq, ← sum_eq_listPairSum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [phenanthreneGraph_dist_eq, phenanthreneGraph_degree_eq, phenanthreneGraph_degree_eq]

private lemma gutmanCoeff_phenanthreneGraph (k : ℕ) :
    gutmanCoeff phenanthreneGraph k = phenGutmanTable.getD k 0 := by
  refine coeff_eq_table (n := 14) (M := 7) (d := phenDist)
    (w := fun a b ↦ phenDeg a * phenDeg b) ?_ phenDist_le_seven rfl (by decide) k
  intro j
  rw [two_mul_gutmanCoeff_eq, ← sum_eq_listPairSum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [phenanthreneGraph_dist_eq, phenanthreneGraph_degree_eq, phenanthreneGraph_degree_eq]

/-- Exact Hosoya polynomial of phenanthrene:
$H(G, x) = x^7 + 4x^6 + 10x^5 + 16x^4 + 22x^3 + 22x^2 + 16x$. -/
theorem hosoyaPoly_phenanthreneGraph :
    hosoyaPoly phenanthreneGraph =
      X ^ 7 + (4 : ℝ) • X ^ 6 + (10 : ℝ) • X ^ 5 + (16 : ℝ) • X ^ 4 +
        (22 : ℝ) • X ^ 3 + (22 : ℝ) • X ^ 2 + (16 : ℝ) • X := by
  ext k
  rw [hosoyaPoly_coeff, distPairCount_phenanthreneGraph]
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    simp [phenHosoyaTable, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  | k + 8 =>
    rw [list_getD_eq_zero_of_le (by simp [phenHosoyaTable])]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]

/-- Exact edge-Hosoya polynomial of phenanthrene:
$H_e(G, x) = 4x^6 + 10x^5 + 20x^4 + 33x^3 + 31x^2 + 22x$. -/
theorem edgeHosoyaPoly_phenanthreneGraph :
    edgeHosoyaPoly phenanthreneGraph =
      (4 : ℝ) • X ^ 6 + (10 : ℝ) • X ^ 5 + (20 : ℝ) • X ^ 4 + (33 : ℝ) • X ^ 3 +
        (31 : ℝ) • X ^ 2 + (22 : ℝ) • X := by
  ext k
  rw [edgeHosoyaPoly_coeff, edgeDistPairCount_phenanthreneGraph]
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
    simp [phenEdgeHosoyaTable, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  | k + 7 =>
    rw [list_getD_eq_zero_of_le (by simp [phenEdgeHosoyaTable])]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]

/-- Exact Schultz polynomial of phenanthrene:
$Sc(G, x) = 4x^7 + 16x^6 + 42x^5 + 70x^4 + 102x^3 + 106x^2 + 76x$. -/
theorem schultzPoly_phenanthreneGraph :
    schultzPoly phenanthreneGraph =
      (4 : ℝ) • X ^ 7 + (16 : ℝ) • X ^ 6 + (42 : ℝ) • X ^ 5 + (70 : ℝ) • X ^ 4 +
        (102 : ℝ) • X ^ 3 + (106 : ℝ) • X ^ 2 + (76 : ℝ) • X := by
  ext k
  rw [schultzPoly_coeff, schultzCoeff_phenanthreneGraph]
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    simp [phenSchultzTable, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  | k + 8 =>
    rw [list_getD_eq_zero_of_le (by simp [phenSchultzTable])]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]

/-- Exact Gutman polynomial of phenanthrene:
$Gut(G, x) = 4x^7 + 16x^6 + 44x^5 + 76x^4 + 117x^3 + 126x^2 + 91x$. -/
theorem gutmanPoly_phenanthreneGraph :
    gutmanPoly phenanthreneGraph =
      (4 : ℝ) • X ^ 7 + (16 : ℝ) • X ^ 6 + (44 : ℝ) • X ^ 5 + (76 : ℝ) • X ^ 4 +
        (117 : ℝ) • X ^ 3 + (126 : ℝ) • X ^ 2 + (91 : ℝ) • X := by
  ext k
  rw [gutmanPoly_coeff, gutmanCoeff_phenanthreneGraph]
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    simp [phenGutmanTable, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  | k + 8 =>
    rw [list_getD_eq_zero_of_le (by simp [phenGutmanTable])]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]

private lemma list_getD_le_of_forall {tbl : List ℕ} {m : ℕ}
    (h : ∀ i : Fin tbl.length, tbl.getD i.val 0 ≤ m) (k : ℕ) : tbl.getD k 0 ≤ m := by
  by_cases hk : k < tbl.length
  · exact h ⟨k, hk⟩
  · rw [list_getD_eq_zero_of_le (by omega)]
    exact Nat.zero_le _

/-- Maximum Hosoya coefficient of phenanthrene: $MH(G) = 22$. -/
theorem maxHosoyaCoeff_phenanthreneGraph : maxHosoyaCoeff phenanthreneGraph = 22 := by
  refine le_antisymm ?_ ?_
  · rw [maxHosoyaCoeff_def]
    refine Finset.sup_le fun k _ ↦ ?_
    rw [distPairCount_phenanthreneGraph]
    exact list_getD_le_of_forall (by decide) k
  · have hle := distPairCount_le_maxHosoyaCoeff phenanthreneGraph (by omega : 1 ≤ 2)
    rw [distPairCount_phenanthreneGraph] at hle
    exact hle

/-- Maximum edge-Hosoya coefficient of phenanthrene: $MH_e(G) = 33$. -/
theorem maxEdgeHosoyaCoeff_phenanthreneGraph : maxEdgeHosoyaCoeff phenanthreneGraph = 33 := by
  let _ : Fintype phenanthreneGraph.edgeSet := Fintype.ofFinite _
  refine le_antisymm ?_ ?_
  · rw [maxEdgeHosoyaCoeff_eq_lineGraph, maxHosoyaCoeff_def]
    refine Finset.sup_le fun k _ ↦ ?_
    rw [← edgeDistPairCount_eq_lineGraph, edgeDistPairCount_phenanthreneGraph]
    exact list_getD_le_of_forall (by decide) k
  · have hle := edgeDistPairCount_le_maxEdgeHosoyaCoeff phenanthreneGraph (by omega : 1 ≤ 3)
    rw [edgeDistPairCount_phenanthreneGraph] at hle
    exact hle

/-- Maximum Schultz coefficient of phenanthrene: $MS(G) = 106$. -/
theorem maxSchultzCoeff_phenanthreneGraph : maxSchultzCoeff phenanthreneGraph = 106 := by
  refine le_antisymm ?_ ?_
  · rw [maxSchultzCoeff_def]
    refine Finset.sup_le fun k _ ↦ ?_
    rw [schultzCoeff_phenanthreneGraph]
    exact list_getD_le_of_forall (by decide) k
  · have hle := schultzCoeff_le_maxSchultzCoeff phenanthreneGraph (by omega : 1 ≤ 2)
    rw [schultzCoeff_phenanthreneGraph] at hle
    exact hle

/-- Maximum Gutman coefficient of phenanthrene: $MG(G) = 126$. -/
theorem maxGutmanCoeff_phenanthreneGraph : maxGutmanCoeff phenanthreneGraph = 126 := by
  refine le_antisymm ?_ ?_
  · rw [maxGutmanCoeff_def]
    refine Finset.sup_le fun k _ ↦ ?_
    rw [gutmanCoeff_phenanthreneGraph]
    exact list_getD_le_of_forall (by decide) k
  · have hle := gutmanCoeff_le_maxGutmanCoeff phenanthreneGraph (by omega : 1 ≤ 2)
    rw [gutmanCoeff_phenanthreneGraph] at hle
    exact hle

/-- Lower bounds for the four Wiener-like root-indices of phenanthrene from `theorem_th_do`. -/
theorem phenanthreneGraph_lower_bounds :
    (1 / 23 : ℝ) < wienerRootIndex phenanthreneGraph ∧
    (1 / 34 : ℝ) < edgeWienerRootIndex phenanthreneGraph ∧
    (1 / 107 : ℝ) < schultzRootIndex phenanthreneGraph ∧
    (1 / 127 : ℝ) < gutmanRootIndex phenanthreneGraph := by
  have h := theorem_th_do connected_phenanthreneGraph (by decide : 3 ≤ Fintype.card (Fin 14))
  rw [maxHosoyaCoeff_phenanthreneGraph, maxSchultzCoeff_phenanthreneGraph,
    maxGutmanCoeff_phenanthreneGraph, maxEdgeHosoyaCoeff_phenanthreneGraph] at h
  norm_num at h
  exact ⟨h.1, h.2.2.2, h.2.1, h.2.2.1⟩

private lemma phenanthreneGraph_edgeSet_nonempty : phenanthreneGraph.edgeSet.Nonempty :=
  Connected.edgeSet_nonempty_of_two_le_card connected_phenanthreneGraph
    (by decide : 2 ≤ Fintype.card (Fin 14))

/-- Five-decimal enclosure for the Wiener root-index of phenanthrene ($\approx 0.05765$). -/
theorem wienerRootIndex_phenanthreneGraph_mem_Ioo :
    wienerRootIndex phenanthreneGraph ∈ Set.Ioo (0.05764 : ℝ) (0.05766 : ℝ) := by
  rw [wienerRootIndex_def]
  refine rootIndex_mem_Ioo_of_eval
    (hasPositiveRootPoly_hosoyaPoly connected_phenanthreneGraph
      phenanthreneGraph_edgeSet_nonempty) (by norm_num) ?_ ?_ <;>
    · rw [hosoyaPoly_phenanthreneGraph]
      simp only [eval_add, eval_smul, eval_pow, eval_X, smul_eq_mul]
      norm_num

/-- Five-decimal enclosure for the edge-Wiener root-index of phenanthrene ($\approx 0.04276$). -/
theorem edgeWienerRootIndex_phenanthreneGraph_mem_Ioo :
    edgeWienerRootIndex phenanthreneGraph ∈ Set.Ioo (0.04275 : ℝ) (0.04277 : ℝ) := by
  let _ : Fintype phenanthreneGraph.edgeSet := Fintype.ofFinite _
  have he2 : 2 ≤ Fintype.card phenanthreneGraph.edgeSet :=
    two_le_card_edgeSet_of_three_le_card connected_phenanthreneGraph
      (by decide : 3 ≤ Fintype.card (Fin 14))
  rw [edgeWienerRootIndex_def]
  refine rootIndex_mem_Ioo_of_eval
    (hasPositiveRootPoly_edgeHosoyaPoly connected_phenanthreneGraph he2) (by norm_num) ?_ ?_ <;>
    · rw [edgeHosoyaPoly_phenanthreneGraph]
      simp only [eval_add, eval_smul, eval_pow, eval_X, smul_eq_mul]
      norm_num

/-- Five-decimal enclosure for the Schultz root-index of phenanthrene ($\approx 0.01292$). -/
theorem schultzRootIndex_phenanthreneGraph_mem_Ioo :
    schultzRootIndex phenanthreneGraph ∈ Set.Ioo (0.01291 : ℝ) (0.01293 : ℝ) := by
  rw [schultzRootIndex_def]
  refine rootIndex_mem_Ioo_of_eval
    (hasPositiveRootPoly_schultzPoly connected_phenanthreneGraph
      phenanthreneGraph_edgeSet_nonempty) (by norm_num) ?_ ?_ <;>
    · rw [schultzPoly_phenanthreneGraph]
      simp only [eval_add, eval_smul, eval_pow, eval_X, smul_eq_mul]
      norm_num

/-- Five-decimal enclosure for the Gutman root-index of phenanthrene ($\approx 0.01082$). -/
theorem gutmanRootIndex_phenanthreneGraph_mem_Ioo :
    gutmanRootIndex phenanthreneGraph ∈ Set.Ioo (0.01081 : ℝ) (0.01083 : ℝ) := by
  rw [gutmanRootIndex_def]
  refine rootIndex_mem_Ioo_of_eval
    (hasPositiveRootPoly_gutmanPoly connected_phenanthreneGraph
      phenanthreneGraph_edgeSet_nonempty) (by norm_num) ?_ ?_ <;>
    · rw [gutmanPoly_phenanthreneGraph]
      simp only [eval_add, eval_smul, eval_pow, eval_X, smul_eq_mul]
      norm_num

/-! ### Part 2: Section 5 Quality Measures -/

/-- The set $\mathcal{C}$ of graphs in `F` that cannot be distinguished by the topological index
`I` from some non-isomorphic graph in `F`. -/
noncomputable def degenerateGraphs {V : Type*} (F : Finset (SimpleGraph V))
    (I : SimpleGraph V → ℝ) : Finset (SimpleGraph V) :=
  let _ := Classical.decPred fun G : SimpleGraph V ↦
    ∃ H ∈ F, IsEmpty (G ≃g H) ∧ I G = I H
  F.filter fun G ↦ ∃ H ∈ F, IsEmpty (G ≃g H) ∧ I G = I H

/-- Definitional unfolding of `degenerateGraphs`. -/
theorem degenerateGraphs_def {V : Type*} (F : Finset (SimpleGraph V)) (I : SimpleGraph V → ℝ) :
    degenerateGraphs F I =
      let _ := Classical.decPred fun G : SimpleGraph V ↦
        ∃ H ∈ F, IsEmpty (G ≃g H) ∧ I G = I H
      F.filter fun G ↦ ∃ H ∈ F, IsEmpty (G ≃g H) ∧ I G = I H := by rfl

/-- Membership characterization for `degenerateGraphs`. -/
@[simp] theorem mem_degenerateGraphs {V : Type*} {F : Finset (SimpleGraph V)}
    {I : SimpleGraph V → ℝ} {G : SimpleGraph V} :
    G ∈ degenerateGraphs F I ↔ G ∈ F ∧ ∃ H ∈ F, IsEmpty (G ≃g H) ∧ I G = I H := by
  classical
  simp [degenerateGraphs]

/-- Every degenerate graph belongs to the ambient family `F`. -/
theorem degenerateGraphs_subset {V : Type*} (F : Finset (SimpleGraph V))
    (I : SimpleGraph V → ℝ) : degenerateGraphs F I ⊆ F :=
  fun _ hG ↦ (mem_degenerateGraphs.mp hG).1

/-- The discrimination (sensitivity) $Dis(I) = (|\mathcal{F}| - ND) / |\mathcal{F}|$ of a
topological index `I` on a finite family `F`. -/
noncomputable def discrimination {V : Type*} (F : Finset (SimpleGraph V))
    (I : SimpleGraph V → ℝ) : ℝ :=
  ((F.card : ℝ) - ((degenerateGraphs F I).card : ℝ)) / (F.card : ℝ)

/-- Definitional unfolding of `discrimination`. -/
theorem discrimination_def {V : Type*} (F : Finset (SimpleGraph V)) (I : SimpleGraph V → ℝ) :
    discrimination F I =
      ((F.card : ℝ) - ((degenerateGraphs F I).card : ℝ)) / (F.card : ℝ) := by rfl

/-- Discrimination is always nonnegative. -/
theorem discrimination_nonneg {V : Type*} (F : Finset (SimpleGraph V))
    (I : SimpleGraph V → ℝ) : 0 ≤ discrimination F I := by
  rw [discrimination_def]
  have hle : ((degenerateGraphs F I).card : ℝ) ≤ (F.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (degenerateGraphs_subset F I)
  exact div_nonneg (by linarith) (Nat.cast_nonneg _)

/-- Discrimination is always at most `1`. -/
theorem discrimination_le_one {V : Type*} (F : Finset (SimpleGraph V))
    (I : SimpleGraph V → ℝ) : discrimination F I ≤ 1 := by
  rw [discrimination_def]
  by_cases hF : F.card = 0
  · simp [hF]
  · have hpos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hF
    rw [div_le_one hpos]
    linarith [Nat.cast_nonneg (α := ℝ) (degenerateGraphs F I).card]

/-- On a nonempty family `F`, `discrimination F I = 1` holds if and only if `I` distinguishes
all non-isomorphic graphs in `F`. -/
theorem discrimination_eq_one_iff {V : Type*} {F : Finset (SimpleGraph V)} (hF : F.Nonempty)
    (I : SimpleGraph V → ℝ) :
    discrimination F I = 1 ↔ ∀ G ∈ F, ∀ H ∈ F, I G = I H → Nonempty (G ≃g H) := by
  have hpos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast hF.card_pos
  rw [discrimination_def, div_eq_one_iff_eq hpos.ne']
  have hcard0 : ((F.card : ℝ) - ((degenerateGraphs F I).card : ℝ) = (F.card : ℝ)) ↔
      degenerateGraphs F I = ∅ := by
    constructor
    · intro h
      have h0 : ((degenerateGraphs F I).card : ℝ) = 0 := by linarith
      exact Finset.card_eq_zero.mp (by exact_mod_cast h0)
    · intro h; simp [h]
  rw [hcard0, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h G hG H hH hI
    by_contra hne
    exact h G (mem_degenerateGraphs.mpr ⟨hG, H, hH, not_nonempty_iff.mp hne, hI⟩)
  · intro h G hmem
    obtain ⟨hG, H, hH, hemp, hI⟩ := mem_degenerateGraphs.mp hmem
    exact hemp.elim (h G hG H hH hI).some

/-- `G'` is obtained from `G` by adding a single non-edge. -/
def IsOneEdgeAddition {V : Type*} (G G' : SimpleGraph V) : Prop :=
  ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ G' = G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}

/-- Characterization of `IsOneEdgeAddition`. -/
theorem isOneEdgeAddition_iff {V : Type*} (G G' : SimpleGraph V) :
    IsOneEdgeAddition G G' ↔
      ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ G' = G ⊔ SimpleGraph.fromEdgeSet {s(u, v)} := by rfl

/-- `S` represents $\mathcal{S}(G)$, a complete set of pairwise non-isomorphic graphs obtained
from `G` by adding a single edge. -/
def IsOneEdgeAdditionSet {V : Type*} (G : SimpleGraph V) (S : Finset (SimpleGraph V)) : Prop :=
  (∀ G' ∈ S, IsOneEdgeAddition G G') ∧
  (∀ G₁ ∈ S, ∀ G₂ ∈ S, G₁ ≠ G₂ → IsEmpty (G₁ ≃g G₂)) ∧
  (∀ H, IsOneEdgeAddition G H → ∃ G' ∈ S, Nonempty (H ≃g G'))

/-- Characterization of `IsOneEdgeAdditionSet`. -/
theorem isOneEdgeAdditionSet_iff {V : Type*} (G : SimpleGraph V)
    (S : Finset (SimpleGraph V)) :
    IsOneEdgeAdditionSet G S ↔
      (∀ G' ∈ S, IsOneEdgeAddition G G') ∧
      (∀ G₁ ∈ S, ∀ G₂ ∈ S, G₁ ≠ G₂ → IsEmpty (G₁ ≃g G₂)) ∧
      (∀ H, IsOneEdgeAddition G H → ∃ G' ∈ S, Nonempty (H ≃g G')) := by rfl

/-- Every finite graph `G` admits a complete finite set `S` of pairwise non-isomorphic
one-edge-addition supergraphs satisfying `IsOneEdgeAdditionSet G S`. -/
theorem exists_isOneEdgeAdditionSet {V : Type*} [Finite V]
    (G : SimpleGraph V) : ∃ S : Finset (SimpleGraph V), IsOneEdgeAdditionSet G S := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  let cand : Finset (SimpleGraph V) :=
    ((unorderedDistinctPairs V).filter fun p ↦ p ∉ G.edgeSet).image
      fun p ↦ G ⊔ SimpleGraph.fromEdgeSet {p}
  have hcand : ∀ H, H ∈ cand ↔ IsOneEdgeAddition G H := by
    intro H
    simp only [cand, Finset.mem_image, Finset.mem_filter, mem_unorderedDistinctPairs,
      IsOneEdgeAddition]
    constructor
    · rintro ⟨p, ⟨hdiag, hnot⟩, rfl⟩
      induction p using Sym2.ind with
      | _ u v =>
        rw [Sym2.mk_isDiag_iff] at hdiag
        exact ⟨u, v, hdiag, hnot, rfl⟩
    · rintro ⟨u, v, huv, hnadj, rfl⟩
      refine ⟨s(u, v), ⟨?_, hnadj⟩, rfl⟩
      rwa [Sym2.mk_isDiag_iff]
  have hsub : ∀ T : Finset (SimpleGraph V), ∃ S : Finset (SimpleGraph V),
      S ⊆ T ∧
      (∀ G₁ ∈ S, ∀ G₂ ∈ S, G₁ ≠ G₂ → IsEmpty (G₁ ≃g G₂)) ∧
      (∀ H ∈ T, ∃ G' ∈ S, Nonempty (H ≃g G')) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    | @insert H T _ ih =>
      obtain ⟨S, hST, hpair, hcov⟩ := ih
      by_cases hex : ∃ G' ∈ S, Nonempty (H ≃g G')
      · refine ⟨S, hST.trans (Finset.subset_insert _ _), hpair, ?_⟩
        intro X hX
        rcases Finset.mem_insert.mp hX with rfl | hXT
        · exact hex
        · exact hcov X hXT
      · refine ⟨insert H S, Finset.insert_subset_insert H hST, ?_, ?_⟩
        · intro G₁ hG₁ G₂ hG₂ hne
          rcases Finset.mem_insert.mp hG₁ with rfl | hG₁S <;>
            rcases Finset.mem_insert.mp hG₂ with rfl | hG₂S
          · exact absurd rfl hne
          · exact ⟨fun iso ↦ hex ⟨G₂, hG₂S, ⟨iso⟩⟩⟩
          · exact ⟨fun iso ↦ hex ⟨G₁, hG₁S, ⟨iso.symm⟩⟩⟩
          · exact hpair G₁ hG₁S G₂ hG₂S hne
        · intro X hX
          rcases Finset.mem_insert.mp hX with rfl | hXT
          · exact ⟨X, Finset.mem_insert_self _ _, ⟨Iso.refl⟩⟩
          · obtain ⟨G', hG'S, hiso⟩ := hcov X hXT
            exact ⟨G', Finset.mem_insert_of_mem hG'S, hiso⟩
  obtain ⟨S, hScand, hpair, hcov⟩ := hsub cand
  exact ⟨S, ⟨fun G' hG' ↦ (hcand G').mp (hScand hG'), hpair,
    fun H hH ↦ hcov H ((hcand H).mpr hH)⟩⟩

/-- First structure sensitivity
$SS^1_G(I) = \frac{1}{|S|} \sum_{G' \in S} |(I(G) - I(G'))/I(G)|$. -/
noncomputable def structureSensitivity1 {V : Type*} (G : SimpleGraph V)
    (S : Finset (SimpleGraph V)) (I : SimpleGraph V → ℝ) : ℝ :=
  (1 / (S.card : ℝ)) * ∑ G' ∈ S, |(I G - I G') / I G|

/-- Definitional unfolding of `structureSensitivity1`. -/
theorem structureSensitivity1_def {V : Type*} (G : SimpleGraph V)
    (S : Finset (SimpleGraph V)) (I : SimpleGraph V → ℝ) :
    structureSensitivity1 G S I =
      (1 / (S.card : ℝ)) * ∑ G' ∈ S, |(I G - I G') / I G| := by rfl

/-- First abruptness
$Abr^1_G(I) = \max_{G' \in S} |(I(G) - I(G'))/I(G)|$ (with `0` when `S = ∅`). -/
noncomputable def abruptness1 {V : Type*} (G : SimpleGraph V)
    (S : Finset (SimpleGraph V)) (I : SimpleGraph V → ℝ) : ℝ :=
  if h : S.Nonempty then S.sup' h (fun G' ↦ |(I G - I G') / I G|) else 0

/-- Definitional unfolding of `abruptness1`. -/
theorem abruptness1_def {V : Type*} (G : SimpleGraph V)
    (S : Finset (SimpleGraph V)) (I : SimpleGraph V → ℝ) :
    abruptness1 G S I =
      if h : S.Nonempty then S.sup' h (fun G' ↦ |(I G - I G') / I G|) else 0 := by rfl

/-- Second structure sensitivity
$SS^2_G(I) = \sqrt{\frac{1}{|S|} \sum_{G' \in S} (I(G) - I(G'))^2}$. -/
noncomputable def structureSensitivity2 {V : Type*} (G : SimpleGraph V)
    (S : Finset (SimpleGraph V)) (I : SimpleGraph V → ℝ) : ℝ :=
  Real.sqrt ((1 / (S.card : ℝ)) * ∑ G' ∈ S, (I G - I G') ^ 2)

/-- Definitional unfolding of `structureSensitivity2`. -/
theorem structureSensitivity2_def {V : Type*} (G : SimpleGraph V)
    (S : Finset (SimpleGraph V)) (I : SimpleGraph V → ℝ) :
    structureSensitivity2 G S I =
      Real.sqrt ((1 / (S.card : ℝ)) * ∑ G' ∈ S, (I G - I G') ^ 2) := by rfl

/-- Second abruptness $Abr^2_G(I) = \max_{G' \in S} |I(G) - I(G')|$ (with `0` when `S = ∅`). -/
noncomputable def abruptness2 {V : Type*} (G : SimpleGraph V)
    (S : Finset (SimpleGraph V)) (I : SimpleGraph V → ℝ) : ℝ :=
  if h : S.Nonempty then S.sup' h (fun G' ↦ |I G - I G'|) else 0

/-- Definitional unfolding of `abruptness2`. -/
theorem abruptness2_def {V : Type*} (G : SimpleGraph V)
    (S : Finset (SimpleGraph V)) (I : SimpleGraph V → ℝ) :
    abruptness2 G S I =
      if h : S.Nonempty then S.sup' h (fun G' ↦ |I G - I G'|) else 0 := by rfl

/-- Family-averaged first structure sensitivity $SS^1(I)$. -/
noncomputable def familySS1 {V : Type*} (F : Finset (SimpleGraph V))
    (S : SimpleGraph V → Finset (SimpleGraph V)) (I : SimpleGraph V → ℝ) : ℝ :=
  (1 / (F.card : ℝ)) * ∑ G ∈ F, structureSensitivity1 G (S G) I

/-- Definitional unfolding of `familySS1`. -/
theorem familySS1_def {V : Type*} (F : Finset (SimpleGraph V))
    (S : SimpleGraph V → Finset (SimpleGraph V)) (I : SimpleGraph V → ℝ) :
    familySS1 F S I = (1 / (F.card : ℝ)) * ∑ G ∈ F, structureSensitivity1 G (S G) I := by rfl

/-- Family-averaged first abruptness $Abr^1(I)$. -/
noncomputable def familyAbr1 {V : Type*} (F : Finset (SimpleGraph V))
    (S : SimpleGraph V → Finset (SimpleGraph V)) (I : SimpleGraph V → ℝ) : ℝ :=
  (1 / (F.card : ℝ)) * ∑ G ∈ F, abruptness1 G (S G) I

/-- Definitional unfolding of `familyAbr1`. -/
theorem familyAbr1_def {V : Type*} (F : Finset (SimpleGraph V))
    (S : SimpleGraph V → Finset (SimpleGraph V)) (I : SimpleGraph V → ℝ) :
    familyAbr1 F S I = (1 / (F.card : ℝ)) * ∑ G ∈ F, abruptness1 G (S G) I := by rfl

/-- Family-averaged second structure sensitivity $SS^2(I)$. -/
noncomputable def familySS2 {V : Type*} (F : Finset (SimpleGraph V))
    (S : SimpleGraph V → Finset (SimpleGraph V)) (I : SimpleGraph V → ℝ) : ℝ :=
  (1 / (F.card : ℝ)) * ∑ G ∈ F, structureSensitivity2 G (S G) I

/-- Definitional unfolding of `familySS2`. -/
theorem familySS2_def {V : Type*} (F : Finset (SimpleGraph V))
    (S : SimpleGraph V → Finset (SimpleGraph V)) (I : SimpleGraph V → ℝ) :
    familySS2 F S I = (1 / (F.card : ℝ)) * ∑ G ∈ F, structureSensitivity2 G (S G) I := by rfl

/-- Family-averaged second abruptness $Abr^2(I)$. -/
noncomputable def familyAbr2 {V : Type*} (F : Finset (SimpleGraph V))
    (S : SimpleGraph V → Finset (SimpleGraph V)) (I : SimpleGraph V → ℝ) : ℝ :=
  (1 / (F.card : ℝ)) * ∑ G ∈ F, abruptness2 G (S G) I

/-- Definitional unfolding of `familyAbr2`. -/
theorem familyAbr2_def {V : Type*} (F : Finset (SimpleGraph V))
    (S : SimpleGraph V → Finset (SimpleGraph V)) (I : SimpleGraph V → ℝ) :
    familyAbr2 F S I = (1 / (F.card : ℝ)) * ∑ G ∈ F, abruptness2 G (S G) I := by rfl

/-- The quotient measure $SA^1(I) = SS^1(I) / Abr^1(I)$. -/
noncomputable def saQuotient1 {V : Type*} (F : Finset (SimpleGraph V))
    (S : SimpleGraph V → Finset (SimpleGraph V)) (I : SimpleGraph V → ℝ) : ℝ :=
  familySS1 F S I / familyAbr1 F S I

/-- Definitional unfolding of `saQuotient1`. -/
theorem saQuotient1_def {V : Type*} (F : Finset (SimpleGraph V))
    (S : SimpleGraph V → Finset (SimpleGraph V)) (I : SimpleGraph V → ℝ) :
    saQuotient1 F S I = familySS1 F S I / familyAbr1 F S I := by rfl

/-- The quotient measure $SA^2(I) = SS^2(I) / Abr^2(I)$. -/
noncomputable def saQuotient2 {V : Type*} (F : Finset (SimpleGraph V))
    (S : SimpleGraph V → Finset (SimpleGraph V)) (I : SimpleGraph V → ℝ) : ℝ :=
  familySS2 F S I / familyAbr2 F S I

/-- Definitional unfolding of `saQuotient2`. -/
theorem saQuotient2_def {V : Type*} (F : Finset (SimpleGraph V))
    (S : SimpleGraph V → Finset (SimpleGraph V)) (I : SimpleGraph V → ℝ) :
    saQuotient2 F S I = familySS2 F S I / familyAbr2 F S I := by rfl

/-- `structureSensitivity1` is nonnegative. -/
theorem structureSensitivity1_nonneg {V : Type*} (G : SimpleGraph V)
    (S : Finset (SimpleGraph V)) (I : SimpleGraph V → ℝ) :
    0 ≤ structureSensitivity1 G S I :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- `abruptness1` is nonnegative. -/
theorem abruptness1_nonneg {V : Type*} (G : SimpleGraph V)
    (S : Finset (SimpleGraph V)) (I : SimpleGraph V → ℝ) :
    0 ≤ abruptness1 G S I := by
  rw [abruptness1_def]
  split_ifs with h
  · obtain ⟨G', hG'⟩ := h
    exact (abs_nonneg _).trans (Finset.le_sup' (fun H ↦ |(I G - I H) / I G|) hG')
  · exact le_rfl

/-- First structure sensitivity never exceeds first abruptness. -/
theorem structureSensitivity1_le_abruptness1 {V : Type*} (G : SimpleGraph V)
    (S : Finset (SimpleGraph V)) (I : SimpleGraph V → ℝ) :
    structureSensitivity1 G S I ≤ abruptness1 G S I := by
  rw [structureSensitivity1_def, abruptness1_def]
  split_ifs with h
  · have hcard : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast h.card_pos
    have hsum : ∑ G' ∈ S, |(I G - I G') / I G| ≤
        (S.card : ℝ) * S.sup' h (fun H ↦ |(I G - I H) / I G|) :=
      (Finset.sum_le_sum fun G' hG' ↦ Finset.le_sup' (fun H ↦ |(I G - I H) / I G|) hG').trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
    calc
      (1 / (S.card : ℝ)) * ∑ G' ∈ S, |(I G - I G') / I G|
          ≤ (1 / (S.card : ℝ)) * ((S.card : ℝ) * S.sup' h (fun H ↦ |(I G - I H) / I G|)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = S.sup' h (fun H ↦ |(I G - I H) / I G|) := by field_simp [hcard.ne']
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- `structureSensitivity2` is nonnegative. -/
theorem structureSensitivity2_nonneg {V : Type*} (G : SimpleGraph V)
    (S : Finset (SimpleGraph V)) (I : SimpleGraph V → ℝ) :
    0 ≤ structureSensitivity2 G S I :=
  Real.sqrt_nonneg _

/-- `abruptness2` is nonnegative. -/
theorem abruptness2_nonneg {V : Type*} (G : SimpleGraph V)
    (S : Finset (SimpleGraph V)) (I : SimpleGraph V → ℝ) :
    0 ≤ abruptness2 G S I := by
  rw [abruptness2_def]
  split_ifs with h
  · obtain ⟨G', hG'⟩ := h
    exact (abs_nonneg _).trans (Finset.le_sup' (fun H ↦ |I G - I H|) hG')
  · exact le_rfl

/-- Second structure sensitivity never exceeds second abruptness. -/
theorem structureSensitivity2_le_abruptness2 {V : Type*} (G : SimpleGraph V)
    (S : Finset (SimpleGraph V)) (I : SimpleGraph V → ℝ) :
    structureSensitivity2 G S I ≤ abruptness2 G S I := by
  rw [structureSensitivity2_def, abruptness2_def]
  split_ifs with h
  · set M := S.sup' h (fun H ↦ |I G - I H|)
    have hM : 0 ≤ M := by
      obtain ⟨G', hG'⟩ := h
      exact (abs_nonneg _).trans (Finset.le_sup' (fun H ↦ |I G - I H|) hG')
    have hcard : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast h.card_pos
    have hsum : ∑ G' ∈ S, (I G - I G') ^ 2 ≤ (S.card : ℝ) * M ^ 2 := by
      refine (Finset.sum_le_sum fun G' hG' ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Finset.le_sup' (fun H ↦ |I G - I H|) hG') 2
    have havg : (1 / (S.card : ℝ)) * ∑ G' ∈ S, (I G - I G') ^ 2 ≤ M ^ 2 :=
      (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hcard.ne'])
    exact (Real.sqrt_le_sqrt havg).trans_eq (Real.sqrt_sq hM)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- Family-averaged first structure sensitivity is nonnegative. -/
theorem familySS1_nonneg {V : Type*} (F : Finset (SimpleGraph V))
    (S : SimpleGraph V → Finset (SimpleGraph V)) (I : SimpleGraph V → ℝ) :
    0 ≤ familySS1 F S I :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun G _ ↦ structureSensitivity1_nonneg G (S G) I)

/-- Family-averaged first abruptness is nonnegative. -/
theorem familyAbr1_nonneg {V : Type*} (F : Finset (SimpleGraph V))
    (S : SimpleGraph V → Finset (SimpleGraph V)) (I : SimpleGraph V → ℝ) :
    0 ≤ familyAbr1 F S I :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun G _ ↦ abruptness1_nonneg G (S G) I)

/-- Family-averaged first structure sensitivity never exceeds family-averaged abruptness. -/
theorem familySS1_le_familyAbr1 {V : Type*} (F : Finset (SimpleGraph V))
    (S : SimpleGraph V → Finset (SimpleGraph V)) (I : SimpleGraph V → ℝ) :
    familySS1 F S I ≤ familyAbr1 F S I :=
  mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun G _ ↦ structureSensitivity1_le_abruptness1 G (S G) I) (by positivity)

/-- Family-averaged second structure sensitivity is nonnegative. -/
theorem familySS2_nonneg {V : Type*} (F : Finset (SimpleGraph V))
    (S : SimpleGraph V → Finset (SimpleGraph V)) (I : SimpleGraph V → ℝ) :
    0 ≤ familySS2 F S I :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun G _ ↦ structureSensitivity2_nonneg G (S G) I)

/-- Family-averaged second abruptness is nonnegative. -/
theorem familyAbr2_nonneg {V : Type*} (F : Finset (SimpleGraph V))
    (S : SimpleGraph V → Finset (SimpleGraph V)) (I : SimpleGraph V → ℝ) :
    0 ≤ familyAbr2 F S I :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun G _ ↦ abruptness2_nonneg G (S G) I)

/-- Family-averaged second structure sensitivity never exceeds family-averaged abruptness. -/
theorem familySS2_le_familyAbr2 {V : Type*} (F : Finset (SimpleGraph V))
    (S : SimpleGraph V → Finset (SimpleGraph V)) (I : SimpleGraph V → ℝ) :
    familySS2 F S I ≤ familyAbr2 F S I :=
  mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun G _ ↦ structureSensitivity2_le_abruptness2 G (S G) I) (by positivity)

/-- The quotient measure `saQuotient1` is nonnegative. -/
theorem saQuotient1_nonneg {V : Type*} (F : Finset (SimpleGraph V))
    (S : SimpleGraph V → Finset (SimpleGraph V)) (I : SimpleGraph V → ℝ) :
    0 ≤ saQuotient1 F S I :=
  div_nonneg (familySS1_nonneg F S I) (familyAbr1_nonneg F S I)

/-- The quotient measure `saQuotient1` is at most `1` whenever `0 < familyAbr1 F S I`. -/
theorem saQuotient1_le_one {V : Type*} (F : Finset (SimpleGraph V))
    (S : SimpleGraph V → Finset (SimpleGraph V)) (I : SimpleGraph V → ℝ)
    (hpos : 0 < familyAbr1 F S I) : saQuotient1 F S I ≤ 1 :=
  (div_le_one hpos).mpr (familySS1_le_familyAbr1 F S I)

/-- The quotient measure `saQuotient2` is nonnegative. -/
theorem saQuotient2_nonneg {V : Type*} (F : Finset (SimpleGraph V))
    (S : SimpleGraph V → Finset (SimpleGraph V)) (I : SimpleGraph V → ℝ) :
    0 ≤ saQuotient2 F S I :=
  div_nonneg (familySS2_nonneg F S I) (familyAbr2_nonneg F S I)

/-- The quotient measure `saQuotient2` is at most `1` whenever `0 < familyAbr2 F S I`. -/
theorem saQuotient2_le_one {V : Type*} (F : Finset (SimpleGraph V))
    (S : SimpleGraph V → Finset (SimpleGraph V)) (I : SimpleGraph V → ℝ)
    (hpos : 0 < familyAbr2 F S I) : saQuotient2 F S I ≤ 1 :=
  (div_le_one hpos).mpr (familySS2_le_familyAbr2 F S I)

end Papers.arxiv_2411_05513

end
