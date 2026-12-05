module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivien Vandaele, "Qubit-count optimization
   using ZX-calculus", arXiv:2407.10171, https://arxiv.org/abs/2407.10171. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.NAEThreeSAT
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# NP-Hardness of Unweighted Simple Max-Cut

This module proves that unweighted **Simple Max-Cut** (`SimpleMaxCut`) is NP-hard under standard
Lean axioms via a polynomial-time many-one reduction from `Cslib.Complexity.NAEEUThreeSAT`
(`Cslib.Complexity.NAEEUThreeSAT_npHard`), supplying the first step of the unconditional
NP-hardness chain for `Cutwidth` and `FixedEndverticesCutwidth` (Theorem 3, `main.tex:503-516`).

Each variable of an exact-3-distinct CNF formula `φ` with `m` clauses is replaced by a complete
bipartite gadget `K_{D, D}` (`D = 3m + 2`) linking positive and negative literal copies, and each
clause is encoded by a vertex-disjoint triangle on fresh copies of its three literals.

## Main definitions

* `Papers.arxiv_2407_10171.simpleCutSize`: cut size of a vertex subset in a finite simple graph.
* `Papers.arxiv_2407_10171.SimpleMaxCutInstance`, `encSimpleMaxCut`, `SimpleMaxCut`.
* `Papers.arxiv_2407_10171.naeToSimpleMaxCut`: reduction from `NAEEUThreeSAT` to `SimpleMaxCut`.

## Main results

* `Papers.arxiv_2407_10171.simpleCutSize_induced_le_edges`: a cut never exceeds the edge count.
* `Papers.arxiv_2407_10171.naeToSimpleMaxCut_mem_iff`: correctness of the reduction.
* `Papers.arxiv_2407_10171.computableInPolyTime_naeToSimpleMaxCut`: polynomial-time bound.
* `Papers.arxiv_2407_10171.simpleMaxCut_npHard`: unweighted `SimpleMaxCut` is NP-hard.
-/

public section

namespace Papers.arxiv_2407_10171

open Cslib.Complexity Cslib.Complexity.Graph Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-- Number of edges of a finite simple graph `G` crossing between `S` and `Sᶜ`. -/
noncomputable def simpleCutSize {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : V × V ↦ p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2).card

/-- Cardinality characterization of `simpleCutSize` for any decidable adjacency relation. -/
theorem simpleCutSize_eq_card {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] (S : Finset V) :
    simpleCutSize G S =
      (Finset.univ.filter fun p : V × V ↦ p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2).card := by
  classical
  unfold simpleCutSize
  rw [Finset.card_filter, Finset.card_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h : p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2 <;> simp [h]

/-- An instance `(graph, bound)` of unweighted **Simple Max-Cut**. -/
@[ext]
structure SimpleMaxCutInstance where
  /-- The underlying undirected simple graph. -/
  graph : Graph
  /-- Lower bound `k` on the number of edges crossing the cut. -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `SimpleMaxCutInstance`. -/
enc_structure encSimpleMaxCut : SimpleMaxCutInstance where
  graph : encGraph,
  bound : encNat

attribute [local fun_prop] encSimpleMaxCut_graph_polyTime encSimpleMaxCut_bound_polyTime
  encSimpleMaxCut_mk_polyTime

/-- Decision language for unweighted **Simple Max-Cut**: graphs admitting a cut of size at least
`bound`. -/
def SimpleMaxCut : Set SimpleMaxCutInstance :=
  {x | ∃ S : Finset {v // v ∈ x.graph.vertices}, x.bound ≤ simpleCutSize x.graph.induced S}

/-- Membership characterization for `SimpleMaxCut`. -/
theorem mem_simpleMaxCut_iff {x : SimpleMaxCutInstance} :
    x ∈ SimpleMaxCut ↔
      ∃ S : Finset {v // v ∈ x.graph.vertices}, x.bound ≤ simpleCutSize x.graph.induced S :=
  Iff.rfl

/-- Any cut in `G.induced` crosses at most `G.edges.length` edges. -/
theorem simpleCutSize_induced_le_edges (G : Graph)
    (S : Finset {v // v ∈ G.vertices}) :
    simpleCutSize G.induced S ≤ G.edges.length := by
  classical
  let Ecut : Finset ({v // v ∈ G.vertices} × {v // v ∈ G.vertices}) :=
    Finset.univ.filter fun p ↦ p.1 ∈ S ∧ p.2 ∉ S ∧ G.induced.Adj p.1 p.2
  have hE : simpleCutSize G.induced S = Ecut.card := by
    unfold simpleCutSize; congr 1; exact Finset.ext fun p ↦ by simp [Ecut]
  rw [hE]
  have hle : Ecut.card ≤ G.edges.toFinset.card := by
    refine Finset.card_le_card_of_injOn
      (fun p ↦ if (p.1.1, p.2.1) ∈ G.edges then (p.1.1, p.2.1) else (p.2.1, p.1.1)) ?_ ?_
    · intro p hp
      have hadj := (Finset.mem_filter.mp hp).2.2.2
      rw [induced_adj, toSimpleGraph_adj] at hadj
      rw [Finset.mem_coe, List.mem_toFinset]
      dsimp only
      split_ifs with h
      · exact h
      · exact hadj.2.resolve_left h
    · intro p hp q hq heq
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      dsimp only at heq
      split_ifs at heq with h1 h2 h2
      · rw [Prod.mk.injEq] at heq
        exact Prod.ext (Subtype.ext heq.1) (Subtype.ext heq.2)
      · rw [Prod.mk.injEq] at heq
        have hpeq : p.1 = q.2 := Subtype.ext heq.1
        exact absurd (hpeq ▸ hp'.1) hq'.2.1
      · rw [Prod.mk.injEq] at heq
        have hpeq : q.1 = p.2 := Subtype.ext heq.1.symm
        exact absurd (hpeq ▸ hq'.1) hp'.2.1
      · rw [Prod.mk.injEq] at heq
        exact Prod.ext (Subtype.ext heq.2) (Subtype.ext heq.1)
  exact hle.trans (List.toFinset_card_le G.edges)

/-! ### Reduction `NAEEUThreeSAT ≤_p SimpleMaxCut` -/

private def naeVid (D i p r : ℕ) : ℕ := (2 * i + p) * D + r

private theorem naeVid_div_D {D i p r : ℕ} (hr : r < D) :
    naeVid D i p r / D = 2 * i + p := by
  unfold naeVid
  rw [Nat.mul_comm (2 * i + p) D, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]

private theorem naeVid_mod_D {D i p r : ℕ} (hr : r < D) :
    naeVid D i p r % D = r := by
  unfold naeVid
  rw [Nat.mul_comm (2 * i + p) D, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private theorem naeVid_div_twoD {D i p r : ℕ} (hp : p < 2) (hr : r < D) :
    naeVid D i p r / (2 * D) = i := by
  unfold naeVid
  have h1 : (2 * i + p) * D + r = (2 * D) * i + (p * D + r) := by ring
  rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by nlinarith), Nat.add_zero]

private theorem naeVid_lt {V D i p r : ℕ} (hi : i < V) (hp : p < 2) (hr : r < D) :
    naeVid D i p r < 2 * V * D := by
  unfold naeVid
  have h1 : 2 * i + p + 1 ≤ 2 * V := by omega
  calc (2 * i + p) * D + r < (2 * i + p) * D + D := by omega
    _ = (2 * i + p + 1) * D := by ring
    _ ≤ (2 * V) * D := Nat.mul_le_mul_right D h1

private theorem naeVid_inj {D i₁ p₁ r₁ i₂ p₂ r₂ : ℕ} (hp₁ : p₁ < 2) (hp₂ : p₂ < 2)
    (hr₁ : r₁ < D) (hr₂ : r₂ < D) (heq : naeVid D i₁ p₁ r₁ = naeVid D i₂ p₂ r₂) :
    i₁ = i₂ ∧ p₁ = p₂ ∧ r₁ = r₂ := by
  have hdiv : 2 * i₁ + p₁ = 2 * i₂ + p₂ := by
    rw [← naeVid_div_D hr₁, ← naeVid_div_D hr₂, heq]
  have hmod : r₁ = r₂ := by
    rw [← naeVid_mod_D hr₁, ← naeVid_mod_D hr₂, heq]
  omega

private def litVid (vs : List ℕ) (D : ℕ) (l : Literal ℕ) (r : ℕ) : ℕ :=
  naeVid D (vs.idxOf l.1) (if l.2 then 0 else 1) r

private def naeGadgetRow (D i a : ℕ) : List (ℕ × ℕ) :=
  (List.range D).map fun b ↦ (naeVid D i 0 a, naeVid D i 1 b)

private def naeGadgetBlock (D i : ℕ) : List (ℕ × ℕ) :=
  (List.range D).flatMap fun a ↦ naeGadgetRow D i a

private def naeGadgetEdges (V D : ℕ) : List (ℕ × ℕ) :=
  (List.range V).flatMap fun i ↦ naeGadgetBlock D i

private def naeClauseTri (φ : CNF ℕ) (j : ℕ) : List (ℕ × ℕ) :=
  let vs := φ.distinctVars
  let D := 3 * φ.length + 2
  let c := φ.getD j []
  let u0 := litVid vs D (c.getD 0 (0, false)) (3 * j)
  let u1 := litVid vs D (c.getD 1 (0, false)) (3 * j + 1)
  let u2 := litVid vs D (c.getD 2 (0, false)) (3 * j + 2)
  [(u0, u1), (u1, u2), (u2, u0)]

private def naeClauseEdges (φ : CNF ℕ) : List (ℕ × ℕ) :=
  (List.range φ.length).flatMap fun j ↦ naeClauseTri φ j

private def naeGraph (φ : CNF ℕ) : Graph :=
  let V := φ.distinctVars.length
  let D := 3 * φ.length + 2
  ⟨List.range (2 * V * D), naeGadgetEdges V D ++ naeClauseEdges φ⟩

/-- Reduction from `NAEEUThreeSAT` to unweighted `SimpleMaxCut`:
each distinct variable gets a `K_{D, D}` gadget (`D = 3 * φ.length + 2`) and each 3-literal
clause gets a disjoint triangle on fresh literal copies. -/
def naeToSimpleMaxCut (φ : CNF ℕ) : SimpleMaxCutInstance :=
  if EUThreeSAT.syntaxCheck φ then
    let V := φ.distinctVars.length
    let m := φ.length
    let D := 3 * m + 2
    ⟨naeGraph φ, V * (D * D) + 2 * m⟩
  else
    ⟨⟨[], []⟩, 1⟩

private theorem mem_naeGadgetEdges_iff {V D x y : ℕ} :
    (x, y) ∈ naeGadgetEdges V D ↔
      ∃ i < V, ∃ a < D, ∃ b < D, naeVid D i 0 a = x ∧ naeVid D i 1 b = y := by
  simp only [naeGadgetEdges, naeGadgetBlock, naeGadgetRow, List.mem_flatMap, List.mem_range,
    List.mem_map, Prod.mk.injEq]

private theorem mem_naeClauseEdges_iff {φ : CNF ℕ} {x y : ℕ} :
    (x, y) ∈ naeClauseEdges φ ↔
      ∃ j < φ.length,
        let vs := φ.distinctVars
        let D := 3 * φ.length + 2
        let c := φ.getD j []
        let u0 := litVid vs D (c.getD 0 (0, false)) (3 * j)
        let u1 := litVid vs D (c.getD 1 (0, false)) (3 * j + 1)
        let u2 := litVid vs D (c.getD 2 (0, false)) (3 * j + 2)
        (x = u0 ∧ y = u1) ∨ (x = u1 ∧ y = u2) ∨ (x = u2 ∧ y = u0) := by
  simp only [naeClauseEdges, naeClauseTri, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq]

private theorem bipCut_le_sq {D a b : ℕ} (ha : a ≤ D) (hb : b ≤ D) :
    a * (D - b) + (D - a) * b ≤ D * D ∧
      (a * (D - b) + (D - a) * b = D * D ↔ (a = 0 ∧ b = D) ∨ (a = D ∧ b = 0)) := by
  have hid : a * (D - b) + (D - a) * b + (a * b + (D - a) * (D - b)) = D * D := by
    zify [ha, hb]; ring
  constructor
  · omega
  · constructor
    · intro heq
      have h1 : a * b = 0 := by omega
      have h2 : (D - a) * (D - b) = 0 := by omega
      rcases Nat.mul_eq_zero.mp h1 with rfl | rfl
      · rcases Nat.mul_eq_zero.mp h2 with _ | _
        · exact Or.inr ⟨by omega, by omega⟩
        · exact Or.inl ⟨rfl, by omega⟩
      · rcases Nat.mul_eq_zero.mp h2 with _ | _
        · exact Or.inr ⟨by omega, rfl⟩
        · exact Or.inl ⟨by omega, by omega⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

private theorem triangleCut_le_two (b0 b1 b2 : Bool) :
    (if b0 ≠ b1 then 1 else 0) + (if b1 ≠ b2 then 1 else 0) + (if b2 ≠ b0 then 1 else 0) ≤ 2 ∧
      ((if b0 ≠ b1 then 1 else 0) + (if b1 ≠ b2 then 1 else 0) + (if b2 ≠ b0 then 1 else 0) = 2 ↔
        ¬ (b0 = b1 ∧ b1 = b2)) := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide

private theorem mem_distinctVars_of_mem_clause {φ : CNF ℕ} {c : Clause ℕ} {l : Literal ℕ}
    (hc : c ∈ φ) (hl : l ∈ c) : l.1 ∈ φ.distinctVars := by
  rw [CNF.mem_distinctVars]
  exact CNF.mem_vars.mpr ⟨c, hc, l.2, hl⟩

private theorem getD_eq_getElem' {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem extract_clause3 {φ : CNF ℕ} (hexact : φ.IsExactThreeDistinct) {j : ℕ}
    (hj : j < φ.length) :
    ∃ l0 l1 l2 : Literal ℕ,
      φ[j] = [l0, l1, l2] ∧ l0.1 ≠ l1.1 ∧ l0.1 ≠ l2.1 ∧ l1.1 ≠ l2.1 ∧
      φ.distinctVars.idxOf l0.1 < φ.distinctVars.length ∧
      φ.distinctVars.idxOf l1.1 < φ.distinctVars.length ∧
      φ.distinctVars.idxOf l2.1 < φ.distinctVars.length ∧
      φ.distinctVars.idxOf l0.1 ≠ φ.distinctVars.idxOf l1.1 ∧
      φ.distinctVars.idxOf l0.1 ≠ φ.distinctVars.idxOf l2.1 ∧
      φ.distinctVars.idxOf l1.1 ≠ φ.distinctVars.idxOf l2.1 := by
  have hc_mem : φ[j] ∈ φ := List.getElem_mem hj
  obtain ⟨l0, l1, l2, hEq, h01, h02, h12⟩ := Clause.isExactThreeDistinct_iff.mp (hexact _ hc_mem)
  have hv0 : l0.1 ∈ φ.distinctVars := mem_distinctVars_of_mem_clause hc_mem (by rw [hEq]; simp)
  have hv1 : l1.1 ∈ φ.distinctVars := mem_distinctVars_of_mem_clause hc_mem (by rw [hEq]; simp)
  have hv2 : l2.1 ∈ φ.distinctVars := mem_distinctVars_of_mem_clause hc_mem (by rw [hEq]; simp)
  exact ⟨l0, l1, l2, hEq, h01, h02, h12,
    List.idxOf_lt_length_of_mem hv0, List.idxOf_lt_length_of_mem hv1,
    List.idxOf_lt_length_of_mem hv2,
    fun h ↦ h01 ((List.idxOf_inj hv0).mp h),
    fun h ↦ h02 ((List.idxOf_inj hv0).mp h),
    fun h ↦ h12 ((List.idxOf_inj hv1).mp h)⟩

private theorem naeClauseEdges_diff_var {φ : CNF ℕ} (hexact : φ.IsExactThreeDistinct)
    {x y : ℕ} (hxy : (x, y) ∈ naeClauseEdges φ) :
    x / (2 * (3 * φ.length + 2)) ≠ y / (2 * (3 * φ.length + 2)) := by
  obtain ⟨j, hj, h⟩ := mem_naeClauseEdges_iff.mp hxy
  obtain ⟨l0, l1, l2, hEq, _, _, _, _, _, _, h01, h02, h12⟩ := extract_clause3 hexact hj
  have hc0 : (φ.getD j []).getD 0 (0, false) = l0 := by rw [getD_eq_getElem' φ j [] hj, hEq]; rfl
  have hc1 : (φ.getD j []).getD 1 (0, false) = l1 := by rw [getD_eq_getElem' φ j [] hj, hEq]; rfl
  have hc2 : (φ.getD j []).getD 2 (0, false) = l2 := by rw [getD_eq_getElem' φ j [] hj, hEq]; rfl
  dsimp only at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hc0, hc1, litVid, litVid, naeVid_div_twoD (by split_ifs <;> omega) (by omega),
      naeVid_div_twoD (by split_ifs <;> omega) (by omega)]; exact h01
  · rw [hc1, hc2, litVid, litVid, naeVid_div_twoD (by split_ifs <;> omega) (by omega),
      naeVid_div_twoD (by split_ifs <;> omega) (by omega)]; exact h12
  · rw [hc2, hc0, litVid, litVid, naeVid_div_twoD (by split_ifs <;> omega) (by omega),
      naeVid_div_twoD (by split_ifs <;> omega) (by omega)]; exact h02.symm

private theorem naeGadgetEdges_same_var {V D x y : ℕ}
    (hxy : (x, y) ∈ naeGadgetEdges V D) : x / (2 * D) = y / (2 * D) := by
  obtain ⟨i, _, a, ha, b, hb, rfl, rfl⟩ := mem_naeGadgetEdges_iff.mp hxy
  rw [naeVid_div_twoD (by omega) ha, naeVid_div_twoD (by omega) hb]

private theorem card_filter_false_eq_sub {D : ℕ} (p : ℕ → Bool) :
    ((Finset.range D).filter fun r ↦ p r = false).card =
      D - ((Finset.range D).filter fun r ↦ p r = true).card := by
  have hsum : ((Finset.range D).filter fun r ↦ p r = true).card +
      ((Finset.range D).filter fun r ↦ p r = false).card = D := by
    rw [← Finset.card_union_of_disjoint]
    · have hunion : ((Finset.range D).filter fun r ↦ p r = true) ∪
          ((Finset.range D).filter fun r ↦ p r = false) = Finset.range D := by
        ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        cases p r <;> simp
      rw [hunion, Finset.card_range]
    · rw [Finset.disjoint_left]; intro r h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      rw [h1'] at h2'; exact Bool.noConfusion h2'
  omega

private def naeGadgetTerm (D : ℕ) (side : ℕ → Bool) (i : ℕ) : ℕ :=
  let a := ((Finset.range D).filter fun r ↦ side (naeVid D i 0 r) = true).card
  let b := ((Finset.range D).filter fun r ↦ side (naeVid D i 1 r) = true).card
  a * (D - b) + (D - a) * b

private def naeClauseTerm (φ : CNF ℕ) (side : ℕ → Bool) (j : ℕ) : ℕ :=
  let vs := φ.distinctVars
  let D := 3 * φ.length + 2
  let c := φ.getD j []
  let b0 := side (litVid vs D (c.getD 0 (0, false)) (3 * j))
  let b1 := side (litVid vs D (c.getD 1 (0, false)) (3 * j + 1))
  let b2 := side (litVid vs D (c.getD 2 (0, false)) (3 * j + 2))
  (if b0 ≠ b1 then 1 else 0) + (if b1 ≠ b2 then 1 else 0) + (if b2 ≠ b0 then 1 else 0)

private theorem card_bipartite_cut_eq {V : Type*} {D : ℕ}
    (side : ℕ → Bool) (i : ℕ) (Ei : Finset (V × V)) (val : V → ℕ)
    (hval_inj : Function.Injective val)
    (hmem_v : ∀ p r, p < 2 → r < D → ∃ v : V, val v = naeVid D i p r)
    (hchar : ∀ p : V × V, p ∈ Ei ↔
      (∃ a ∈ (Finset.range D).filter fun r ↦ side (naeVid D i 0 r) = true,
       ∃ b ∈ (Finset.range D).filter fun r ↦ side (naeVid D i 1 r) = false,
         val p.1 = naeVid D i 0 a ∧ val p.2 = naeVid D i 1 b) ∨
      (∃ a ∈ (Finset.range D).filter fun r ↦ side (naeVid D i 1 r) = true,
       ∃ b ∈ (Finset.range D).filter fun r ↦ side (naeVid D i 0 r) = false,
         val p.1 = naeVid D i 1 a ∧ val p.2 = naeVid D i 0 b)) :
    Ei.card = naeGadgetTerm D side i := by
  classical
  let A0 := (Finset.range D).filter fun r ↦ side (naeVid D i 0 r) = true
  let B0 := (Finset.range D).filter fun r ↦ side (naeVid D i 0 r) = false
  let A1 := (Finset.range D).filter fun r ↦ side (naeVid D i 1 r) = true
  let B1 := (Finset.range D).filter fun r ↦ side (naeVid D i 1 r) = false
  have hB1 : B1.card = D - A1.card := card_filter_false_eq_sub (fun r ↦ side (naeVid D i 1 r))
  have hB0 : B0.card = D - A0.card := card_filter_false_eq_sub (fun r ↦ side (naeVid D i 0 r))
  change Ei.card = A0.card * (D - A1.card) + (D - A0.card) * A1.card
  rw [Nat.mul_comm (D - A0.card) A1.card, ← hB1, ← hB0, ← Finset.card_product,
    ← Finset.card_product]
  let Ei0 := Ei.filter fun p ↦ (val p.1 / D) % 2 = 0
  let Ei1 := Ei.filter fun p ↦ (val p.1 / D) % 2 ≠ 0
  have hsplit : Ei.card = Ei0.card + Ei1.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; refine Finset.ext fun p ↦ ?_
      simp only [Finset.mem_union, Finset.mem_filter, Ei0, Ei1]
      exact ⟨fun hp ↦ by
        by_cases h : (val p.1 / D) % 2 = 0
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, h⟩, fun h ↦ h.elim And.left And.left⟩
    · rw [Finset.disjoint_left]; intro p h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [hsplit]
  congr 1
  · refine Finset.card_bij (fun p _ ↦ (val p.1 % D, val p.2 % D)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpi, h0⟩ := Finset.mem_filter.mp hp
      rcases (hchar p).mp hpi with ⟨a, ha, b, hb, h1, h2⟩ | ⟨a, ha, _, _, h1, _⟩
      · have haD := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have hbD := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        rw [h1, h2, naeVid_mod_D haD, naeVid_mod_D hbD]
        exact Finset.mem_product.mpr ⟨ha, hb⟩
      · have haD := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        rw [h1, naeVid_div_D haD] at h0; omega
    · intro p hp q hq heq
      rw [Prod.mk.injEq] at heq
      obtain ⟨hpi, hp0⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqi, hq0⟩ := Finset.mem_filter.mp hq
      rcases (hchar p).mp hpi with ⟨ap, hap, bp, hbp, hp1, hp2⟩ | ⟨ap, hap, _, _, hp1, _⟩
      · rcases (hchar q).mp hqi with ⟨aq, haq, bq, hbq, hq1, hq2⟩ | ⟨aq, haq, _, _, hq1, _⟩
        · have hapD := Finset.mem_range.mp (Finset.mem_filter.mp hap).1
          have hbpD := Finset.mem_range.mp (Finset.mem_filter.mp hbp).1
          have haqD := Finset.mem_range.mp (Finset.mem_filter.mp haq).1
          have hbqD := Finset.mem_range.mp (Finset.mem_filter.mp hbq).1
          have h1 : ap = aq := by
            rw [hp1, hq1, naeVid_mod_D hapD, naeVid_mod_D haqD] at heq; exact heq.1
          have h2 : bp = bq := by
            rw [hp2, hq2, naeVid_mod_D hbpD, naeVid_mod_D hbqD] at heq; exact heq.2
          exact Prod.ext (hval_inj (by rw [hp1, hq1, h1])) (hval_inj (by rw [hp2, hq2, h2]))
        · have haqD := Finset.mem_range.mp (Finset.mem_filter.mp haq).1
          rw [hq1, naeVid_div_D haqD] at hq0; omega
      · have hapD := Finset.mem_range.mp (Finset.mem_filter.mp hap).1
        rw [hp1, naeVid_div_D hapD] at hp0; omega
    · rintro ⟨a, b⟩ hab
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      have haD := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hbD := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      obtain ⟨va, hva⟩ := hmem_v 0 a (by omega) haD
      obtain ⟨vb, hvb⟩ := hmem_v 1 b (by omega) hbD
      refine ⟨(va, vb), ?_,
        Prod.ext (by rw [hva, naeVid_mod_D haD]) (by rw [hvb, naeVid_mod_D hbD])⟩
      refine Finset.mem_filter.mpr ⟨(hchar _).mpr (Or.inl ⟨a, ha, b, hb, hva, hvb⟩), ?_⟩
      change (val va / D) % 2 = 0
      rw [hva, naeVid_div_D haD]; omega
  · refine Finset.card_bij (fun p _ ↦ (val p.1 % D, val p.2 % D)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpi, h0⟩ := Finset.mem_filter.mp hp
      rcases (hchar p).mp hpi with ⟨a, ha, _, _, h1, _⟩ | ⟨a, ha, b, hb, h1, h2⟩
      · have haD := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        rw [h1, naeVid_div_D haD] at h0; omega
      · have haD := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have hbD := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        rw [h1, h2, naeVid_mod_D haD, naeVid_mod_D hbD]
        exact Finset.mem_product.mpr ⟨ha, hb⟩
    · intro p hp q hq heq
      rw [Prod.mk.injEq] at heq
      obtain ⟨hpi, hp0⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqi, hq0⟩ := Finset.mem_filter.mp hq
      rcases (hchar p).mp hpi with ⟨ap, hap, _, _, hp1, _⟩ | ⟨ap, hap, bp, hbp, hp1, hp2⟩
      · have hapD := Finset.mem_range.mp (Finset.mem_filter.mp hap).1
        rw [hp1, naeVid_div_D hapD] at hp0; omega
      · rcases (hchar q).mp hqi with ⟨aq, haq, _, _, hq1, _⟩ | ⟨aq, haq, bq, hbq, hq1, hq2⟩
        · have haqD := Finset.mem_range.mp (Finset.mem_filter.mp haq).1
          rw [hq1, naeVid_div_D haqD] at hq0; omega
        · have hapD := Finset.mem_range.mp (Finset.mem_filter.mp hap).1
          have hbpD := Finset.mem_range.mp (Finset.mem_filter.mp hbp).1
          have haqD := Finset.mem_range.mp (Finset.mem_filter.mp haq).1
          have hbqD := Finset.mem_range.mp (Finset.mem_filter.mp hbq).1
          have h1 : ap = aq := by
            rw [hp1, hq1, naeVid_mod_D hapD, naeVid_mod_D haqD] at heq; exact heq.1
          have h2 : bp = bq := by
            rw [hp2, hq2, naeVid_mod_D hbpD, naeVid_mod_D hbqD] at heq; exact heq.2
          exact Prod.ext (hval_inj (by rw [hp1, hq1, h1])) (hval_inj (by rw [hp2, hq2, h2]))
    · rintro ⟨a, b⟩ hab
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      have haD := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hbD := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      obtain ⟨va, hva⟩ := hmem_v 1 a (by omega) haD
      obtain ⟨vb, hvb⟩ := hmem_v 0 b (by omega) hbD
      refine ⟨(va, vb), ?_,
        Prod.ext (by rw [hva, naeVid_mod_D haD]) (by rw [hvb, naeVid_mod_D hbD])⟩
      refine Finset.mem_filter.mpr ⟨(hchar _).mpr (Or.inr ⟨a, ha, b, hb, hva, hvb⟩), ?_⟩
      change (val va / D) % 2 ≠ 0
      rw [hva, naeVid_div_D haD]; omega

private theorem naeGadgetCut_var_eq {φ : CNF ℕ} (hexact : φ.IsExactThreeDistinct)
    (side : ℕ → Bool) {i : ℕ} (hiV : i < φ.distinctVars.length) :
    let G := naeGraph φ
    let D := 3 * φ.length + 2
    let S : Finset {v // v ∈ G.vertices} := Finset.univ.filter fun v ↦ side v.1 = true
    let Eg : Finset ({v // v ∈ G.vertices} × {v // v ∈ G.vertices}) :=
      Finset.univ.filter fun p ↦ p.1 ∈ S ∧ p.2 ∉ S ∧ G.induced.Adj p.1 p.2 ∧
        p.1.1 / (2 * D) = p.2.1 / (2 * D)
    (Eg.filter fun p ↦ p.1.1 / (2 * D) = i).card = naeGadgetTerm D side i := by
  classical
  intro G D S Eg
  set V := φ.distinctVars.length
  let Ei := Eg.filter fun p ↦ p.1.1 / (2 * D) = i
  refine card_bipartite_cut_eq side i Ei Subtype.val Subtype.val_injective
    (fun p r hp hr ↦ ⟨⟨naeVid D i p r, List.mem_range.mpr (naeVid_lt hiV hp hr)⟩, rfl⟩) ?_
  intro p
  rw [Finset.mem_filter]
  have hEg_mem : p ∈ Eg ↔ side p.1.1 = true ∧ ¬ side p.2.1 = true ∧
      G.induced.Adj p.1 p.2 ∧ p.1.1 / (2 * D) = p.2.1 / (2 * D) := by
    simp [Eg, S]
  rw [hEg_mem, induced_adj, toSimpleGraph_adj]
  have hGedges : G.edges = naeGadgetEdges V D ++ naeClauseEdges φ := rfl
  rw [hGedges, List.mem_append, List.mem_append]
  constructor
  · rintro ⟨⟨hside1, hside2, ⟨_, hmem | hmem⟩, hsame⟩, hdiv1⟩
    · rcases hmem with hg | hc
      · obtain ⟨i', _, a, ha, b, hb, h1, h2⟩ := mem_naeGadgetEdges_iff.mp hg
        have hi'_eq : i' = i := by rw [← h1, naeVid_div_twoD (by omega) ha] at hdiv1; exact hdiv1
        subst hi'_eq
        left
        refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, h1 ▸ hside1⟩,
          b, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb, ?_⟩, h1.symm, h2.symm⟩
        rw [h2]; exact Bool.eq_false_iff.mpr hside2
      · exact absurd hsame (naeClauseEdges_diff_var hexact hc)
    · rcases hmem with hg | hc
      · obtain ⟨i', _, b, hb, a, ha, h2, h1⟩ := mem_naeGadgetEdges_iff.mp hg
        have hi'_eq : i' = i := by rw [← h1, naeVid_div_twoD (by omega) ha] at hdiv1; exact hdiv1
        subst hi'_eq
        right
        refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, h1 ▸ hside1⟩,
          b, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb, ?_⟩, h1.symm, h2.symm⟩
        rw [h2]; exact Bool.eq_false_iff.mpr hside2
      · exact absurd hsame.symm (naeClauseEdges_diff_var hexact hc)
  · rintro (⟨a, ha, b, hb, h1, h2⟩ | ⟨a, ha, b, hb, h1, h2⟩)
    · have ha' := Finset.mem_filter.mp ha
      have hb' := Finset.mem_filter.mp hb
      have haD := Finset.mem_range.mp ha'.1
      have hbD := Finset.mem_range.mp hb'.1
      have hne : p.1.1 ≠ p.2.1 := fun heq ↦ by
        have := naeVid_inj (by omega) (by omega) haD hbD (h1.symm.trans (heq.trans h2)); omega
      refine ⟨⟨h1.symm ▸ ha'.2, by rw [h2, hb'.2]; simp,
        ⟨hne, Or.inl (Or.inl (mem_naeGadgetEdges_iff.mpr
          ⟨i, hiV, a, haD, b, hbD, h1.symm, h2.symm⟩))⟩, ?_⟩, ?_⟩
      · rw [h1, h2, naeVid_div_twoD (by omega) haD, naeVid_div_twoD (by omega) hbD]
      · rw [h1, naeVid_div_twoD (by omega) haD]
    · have ha' := Finset.mem_filter.mp ha
      have hb' := Finset.mem_filter.mp hb
      have haD := Finset.mem_range.mp ha'.1
      have hbD := Finset.mem_range.mp hb'.1
      have hne : p.1.1 ≠ p.2.1 := fun heq ↦ by
        have := naeVid_inj (by omega) (by omega) haD hbD (h1.symm.trans (heq.trans h2)); omega
      refine ⟨⟨h1.symm ▸ ha'.2, by rw [h2, hb'.2]; simp,
        ⟨hne, Or.inr (Or.inl (mem_naeGadgetEdges_iff.mpr
          ⟨i, hiV, b, hbD, a, haD, h2.symm, h1.symm⟩))⟩, ?_⟩, ?_⟩
      · rw [h1, h2, naeVid_div_twoD (by omega) haD, naeVid_div_twoD (by omega) hbD]
      · rw [h1, naeVid_div_twoD (by omega) haD]

private theorem naeGadgetCut_eq {φ : CNF ℕ} (hexact : φ.IsExactThreeDistinct) (side : ℕ → Bool) :
    let G := naeGraph φ
    let V := φ.distinctVars.length
    let D := 3 * φ.length + 2
    let S : Finset {v // v ∈ G.vertices} := Finset.univ.filter fun v ↦ side v.1 = true
    (Finset.univ.filter fun p : {v // v ∈ G.vertices} × {v // v ∈ G.vertices} ↦
      p.1 ∈ S ∧ p.2 ∉ S ∧ G.induced.Adj p.1 p.2 ∧
      p.1.1 / (2 * D) = p.2.1 / (2 * D)).card =
      ∑ i ∈ Finset.range V, naeGadgetTerm D side i := by
  classical
  intro G V D S
  let Eg : Finset ({v // v ∈ G.vertices} × {v // v ∈ G.vertices}) :=
    Finset.univ.filter fun p ↦ p.1 ∈ S ∧ p.2 ∉ S ∧ G.induced.Adj p.1 p.2 ∧
      p.1.1 / (2 * D) = p.2.1 / (2 * D)
  have hpart : Eg.card = ∑ i ∈ Finset.range V, (Eg.filter fun p ↦ p.1.1 / (2 * D) = i).card := by
    rw [← Finset.card_biUnion]
    · congr 1; refine Finset.ext fun p ↦ ?_
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hp
        have hlt : p.1.1 < 2 * V * D := List.mem_range.mp p.1.2
        refine ⟨p.1.1 / (2 * D), (Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith), hp, rfl⟩
      · rintro ⟨_, _, hp, _⟩; exact hp
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro p h1 h2
      exact hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  change Eg.card = _
  rw [hpart]
  exact Finset.sum_congr rfl fun i hi ↦ naeGadgetCut_var_eq hexact side (Finset.mem_range.mp hi)

private theorem naeClauseCut_eq {φ : CNF ℕ} (hexact : φ.IsExactThreeDistinct) (side : ℕ → Bool) :
    let G := naeGraph φ
    let m := φ.length
    let D := 3 * m + 2
    let S : Finset {v // v ∈ G.vertices} := Finset.univ.filter fun v ↦ side v.1 = true
    (Finset.univ.filter fun p : {v // v ∈ G.vertices} × {v // v ∈ G.vertices} ↦
      p.1 ∈ S ∧ p.2 ∉ S ∧ G.induced.Adj p.1 p.2 ∧
      p.1.1 / (2 * D) ≠ p.2.1 / (2 * D)).card =
      ∑ j ∈ Finset.range m, naeClauseTerm φ side j := by
  classical
  intro G m D S
  set vs := φ.distinctVars
  let Ec : Finset ({v // v ∈ G.vertices} × {v // v ∈ G.vertices}) :=
    Finset.univ.filter fun p ↦ p.1 ∈ S ∧ p.2 ∉ S ∧ G.induced.Adj p.1 p.2 ∧
      p.1.1 / (2 * D) ≠ p.2.1 / (2 * D)
  have hpart : Ec.card = ∑ j ∈ Finset.range m, (Ec.filter fun p ↦ (p.1.1 % D) / 3 = j).card := by
    rw [← Finset.card_biUnion]
    · congr 1; refine Finset.ext fun p ↦ ?_
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hp
        have hp' := (Finset.mem_filter.mp hp).2
        have hadj := hp'.2.2.1
        rw [induced_adj, toSimpleGraph_adj] at hadj
        have hc : (p.1.1, p.2.1) ∈ naeClauseEdges φ ∨ (p.2.1, p.1.1) ∈ naeClauseEdges φ := by
          rcases hadj.2 with h | h
          · rcases List.mem_append.mp h with hg | hc
            · exact absurd (naeGadgetEdges_same_var hg) hp'.2.2.2
            · exact Or.inl hc
          · rcases List.mem_append.mp h with hg | hc
            · exact absurd (naeGadgetEdges_same_var hg).symm hp'.2.2.2
            · exact Or.inr hc
        have hlt : (p.1.1 % D) / 3 < m := by
          rcases hc with hc | hc
          · obtain ⟨j, hj, h⟩ := mem_naeClauseEdges_iff.mp hc
            dsimp only at h
            rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            all_goals (rw [h1]; unfold litVid; rw [naeVid_mod_D (by omega)]; omega)
          · obtain ⟨j, hj, h⟩ := mem_naeClauseEdges_iff.mp hc
            dsimp only at h
            rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
            all_goals (rw [h2]; unfold litVid; rw [naeVid_mod_D (by omega)]; omega)
        exact ⟨(p.1.1 % D) / 3, hlt, hp, rfl⟩
      · rintro ⟨_, _, hp, _⟩; exact hp
    · intro j₁ _ j₂ _ hj
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro p h1 h2
      exact hj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  change Ec.card = _
  rw [hpart]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j < m := Finset.mem_range.mp hj
  obtain ⟨l0, l1, l2, hEq, _, _, _, hi0, hi1, hi2, h01, h02, h12⟩ := extract_clause3 hexact hjm
  have hc0 : (φ.getD j []).getD 0 (0, false) = l0 := by rw [getD_eq_getElem' φ j [] hjm, hEq]; rfl
  have hc1 : (φ.getD j []).getD 1 (0, false) = l1 := by rw [getD_eq_getElem' φ j [] hjm, hEq]; rfl
  have hc2 : (φ.getD j []).getD 2 (0, false) = l2 := by rw [getD_eq_getElem' φ j [] hjm, hEq]; rfl
  set u0 := litVid vs D l0 (3 * j)
  set u1 := litVid vs D l1 (3 * j + 1)
  set u2 := litVid vs D l2 (3 * j + 2)
  have hu0_mem : u0 ∈ G.vertices :=
    List.mem_range.mpr (naeVid_lt hi0 (by split_ifs <;> omega) (by omega))
  have hu1_mem : u1 ∈ G.vertices :=
    List.mem_range.mpr (naeVid_lt hi1 (by split_ifs <;> omega) (by omega))
  have hu2_mem : u2 ∈ G.vertices :=
    List.mem_range.mpr (naeVid_lt hi2 (by split_ifs <;> omega) (by omega))
  have hdiv0 : u0 / (2 * D) = vs.idxOf l0.1 :=
    naeVid_div_twoD (by split_ifs <;> omega) (by omega)
  have hdiv1 : u1 / (2 * D) = vs.idxOf l1.1 :=
    naeVid_div_twoD (by split_ifs <;> omega) (by omega)
  have hdiv2 : u2 / (2 * D) = vs.idxOf l2.1 :=
    naeVid_div_twoD (by split_ifs <;> omega) (by omega)
  have hmod0 : u0 % D = 3 * j := naeVid_mod_D (by omega)
  have hmod1 : u1 % D = 3 * j + 1 := naeVid_mod_D (by omega)
  have hmod2 : u2 % D = 3 * j + 2 := naeVid_mod_D (by omega)
  have hu01 : u0 ≠ u1 := fun h ↦ by have := congrArg (· % D) h; omega
  have hu12 : u1 ≠ u2 := fun h ↦ by have := congrArg (· % D) h; omega
  have hu20 : u2 ≠ u0 := fun h ↦ by have := congrArg (· % D) h; omega
  let v0 : {v // v ∈ G.vertices} := ⟨u0, hu0_mem⟩
  let v1 : {v // v ∈ G.vertices} := ⟨u1, hu1_mem⟩
  let v2 : {v // v ∈ G.vertices} := ⟨u2, hu2_mem⟩
  let cand : Finset ({v // v ∈ G.vertices} × {v // v ∈ G.vertices}) :=
    {(v0, v1), (v1, v0), (v1, v2), (v2, v1), (v2, v0), (v0, v2)}
  have hsub : Ec.filter (fun p ↦ (p.1.1 % D) / 3 = j) =
      cand.filter (fun p ↦ side p.1.1 = true ∧ side p.2.1 = false) := by
    refine Finset.ext fun p ↦ ?_
    have hL : p ∈ Ec.filter (fun p ↦ (p.1.1 % D) / 3 = j) ↔
        (side p.1.1 = true ∧ ¬ side p.2.1 = true ∧ G.induced.Adj p.1 p.2 ∧
          p.1.1 / (2 * D) ≠ p.2.1 / (2 * D)) ∧ (p.1.1 % D) / 3 = j := by
      simp [Ec, S]
    have hR : p ∈ cand.filter (fun p ↦ side p.1.1 = true ∧ side p.2.1 = false) ↔
        (p = (v0, v1) ∨ p = (v1, v0) ∨ p = (v1, v2) ∨ p = (v2, v1) ∨ p = (v2, v0) ∨
          p = (v0, v2)) ∧ side p.1.1 = true ∧ side p.2.1 = false := by
      simp [cand]
    rw [hL, hR, induced_adj, toSimpleGraph_adj]
    have hGedges : G.edges = naeGadgetEdges φ.distinctVars.length D ++ naeClauseEdges φ := rfl
    rw [hGedges, List.mem_append, List.mem_append]
    constructor
    · rintro ⟨⟨hside1, hside2, ⟨_, hmem | hmem⟩, hdiff⟩, hcj⟩
      · rcases hmem with hg | hc
        · exact absurd (naeGadgetEdges_same_var hg) hdiff
        · obtain ⟨j', hj', h⟩ := mem_naeClauseEdges_iff.mp hc
          dsimp only at h
          have hj'_eq : j' = j := by
            rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            all_goals (
              rw [h1] at hcj; unfold litVid at hcj
              rw [naeVid_mod_D (by omega)] at hcj; omega)
          subst hj'_eq
          have hside2' : side p.2.1 = false := by cases hs : side p.2.1 <;> simp_all
          refine ⟨?_, hside1, hside2'⟩
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact Prod.ext (Subtype.ext (h1.trans (by rw [hc0])))
              (Subtype.ext (h2.trans (by rw [hc1])))
          · right; right; left
            exact Prod.ext (Subtype.ext (h1.trans (by rw [hc1])))
              (Subtype.ext (h2.trans (by rw [hc2])))
          · right; right; right; right; left
            exact Prod.ext (Subtype.ext (h1.trans (by rw [hc2])))
              (Subtype.ext (h2.trans (by rw [hc0])))
      · rcases hmem with hg | hc
        · exact absurd (naeGadgetEdges_same_var hg).symm hdiff
        · obtain ⟨j', hj', h⟩ := mem_naeClauseEdges_iff.mp hc
          dsimp only at h
          have hj'_eq : j' = j := by
            rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
            all_goals (
              rw [h2] at hcj; unfold litVid at hcj
              rw [naeVid_mod_D (by omega)] at hcj; omega)
          subst hj'_eq
          have hside2' : side p.2.1 = false := by cases hs : side p.2.1 <;> simp_all
          refine ⟨?_, hside1, hside2'⟩
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · right; left; exact Prod.ext (Subtype.ext (h2.trans (by rw [hc1])))
              (Subtype.ext (h1.trans (by rw [hc0])))
          · right; right; right; left
            exact Prod.ext (Subtype.ext (h2.trans (by rw [hc2])))
              (Subtype.ext (h1.trans (by rw [hc1])))
          · right; right; right; right; right
            exact Prod.ext (Subtype.ext (h2.trans (by rw [hc0])))
              (Subtype.ext (h1.trans (by rw [hc2])))
    · rintro ⟨hp, hside1, hside2⟩
      have hce01 : (u0, u1) ∈ naeClauseEdges φ :=
        mem_naeClauseEdges_iff.mpr ⟨j, hjm, Or.inl ⟨by rw [hc0], by rw [hc1]⟩⟩
      have hce12 : (u1, u2) ∈ naeClauseEdges φ :=
        mem_naeClauseEdges_iff.mpr ⟨j, hjm, Or.inr (Or.inl ⟨by rw [hc1], by rw [hc2]⟩)⟩
      have hce20 : (u2, u0) ∈ naeClauseEdges φ :=
        mem_naeClauseEdges_iff.mpr ⟨j, hjm, Or.inr (Or.inr ⟨by rw [hc2], by rw [hc0]⟩)⟩
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨⟨hside1, by simp [hside2], ⟨hu01, Or.inl (Or.inr hce01)⟩,
          by dsimp only [v0, v1]; rw [hdiv0, hdiv1]; exact h01⟩, by dsimp only [v0]; omega⟩
      · exact ⟨⟨hside1, by simp [hside2], ⟨hu01.symm, Or.inr (Or.inr hce01)⟩,
          by dsimp only [v0, v1]; rw [hdiv1, hdiv0]; exact h01.symm⟩, by dsimp only [v1]; omega⟩
      · exact ⟨⟨hside1, by simp [hside2], ⟨hu12, Or.inl (Or.inr hce12)⟩,
          by dsimp only [v1, v2]; rw [hdiv1, hdiv2]; exact h12⟩, by dsimp only [v1]; omega⟩
      · exact ⟨⟨hside1, by simp [hside2], ⟨hu12.symm, Or.inr (Or.inr hce12)⟩,
          by dsimp only [v1, v2]; rw [hdiv2, hdiv1]; exact h12.symm⟩, by dsimp only [v2]; omega⟩
      · exact ⟨⟨hside1, by simp [hside2], ⟨hu20, Or.inl (Or.inr hce20)⟩,
          by dsimp only [v2, v0]; rw [hdiv2, hdiv0]; exact h02.symm⟩, by dsimp only [v2]; omega⟩
      · exact ⟨⟨hside1, by simp [hside2], ⟨hu20.symm, Or.inr (Or.inr hce20)⟩,
          by dsimp only [v2, v0]; rw [hdiv0, hdiv2]; exact h02⟩, by dsimp only [v0]; omega⟩
  unfold naeClauseTerm
  dsimp only
  rw [hsub, hc0, hc1, hc2]
  have htri_card : ∀ (b0 b1 b2 : Bool), side u0 = b0 → side u1 = b1 → side u2 = b2 →
      (cand.filter fun p ↦ side p.1.1 = true ∧ side p.2.1 = false).card =
        (if b0 ≠ b1 then 1 else 0) + (if b1 ≠ b2 then 1 else 0) + (if b2 ≠ b0 then 1 else 0) := by
    intro b0 b1 b2 hb0 hb1 hb2
    have h6 : ∀ (x y : {v // v ∈ G.vertices}),
        (({(x, y)} : Finset _).filter fun p ↦ side p.1.1 = true ∧ side p.2.1 = false).card =
          if side x.1 = true ∧ side y.1 = false then 1 else 0 := by
      intro x y; rw [Finset.filter_singleton]; split_ifs <;> simp
    have hdisj : (cand.filter fun p ↦ side p.1.1 = true ∧ side p.2.1 = false).card =
        (if side u0 = true ∧ side u1 = false then 1 else 0) +
        (if side u1 = true ∧ side u0 = false then 1 else 0) +
        (if side u1 = true ∧ side u2 = false then 1 else 0) +
        (if side u2 = true ∧ side u1 = false then 1 else 0) +
        (if side u2 = true ∧ side u0 = false then 1 else 0) +
        (if side u0 = true ∧ side u2 = false then 1 else 0) := by
      have hv01 : v0 ≠ v1 := fun h ↦ hu01 (congrArg Subtype.val h)
      have hv12 : v1 ≠ v2 := fun h ↦ hu12 (congrArg Subtype.val h)
      have hv20 : v2 ≠ v0 := fun h ↦ hu20 (congrArg Subtype.val h)
      have hcard_ins : ∀ (a : {v // v ∈ G.vertices} × {v // v ∈ G.vertices})
          (s : Finset ({v // v ∈ G.vertices} × {v // v ∈ G.vertices})), a ∉ s →
          ((insert a s).filter fun p ↦ side p.1.1 = true ∧ side p.2.1 = false).card =
            (if side a.1.1 = true ∧ side a.2.1 = false then 1 else 0) +
              (s.filter fun p ↦ side p.1.1 = true ∧ side p.2.1 = false).card := by
        intro a s ha
        rw [Finset.filter_insert]
        split_ifs with h
        · rw [Finset.card_insert_of_notMem (fun hm ↦ ha (Finset.mem_filter.mp hm).1)]; omega
        · omega
      dsimp only [cand]
      rw [hcard_ins _ _ (by simp [hv01, hv12, hv01.symm, hv20.symm]),
        hcard_ins _ _ (by simp [hv01, hv12, hv01.symm, hv20.symm]),
        hcard_ins _ _ (by simp [hv12, hv20, hv01.symm, hv12.symm]),
        hcard_ins _ _ (by simp [hv12, hv20, hv01.symm]),
        hcard_ins _ _ (by simp [hv20]),
        h6 v0 v2]
      dsimp only [v0, v1, v2]; omega
    rw [hdisj, hb0, hb1, hb2]
    cases b0 <;> cases b1 <;> cases b2 <;> decide
  exact htri_card (side u0) (side u1) (side u2) rfl rfl rfl

private theorem naeCut_eq {φ : CNF ℕ} (hexact : φ.IsExactThreeDistinct) (side : ℕ → Bool) :
    let G := naeGraph φ
    let V := φ.distinctVars.length
    let m := φ.length
    let D := 3 * m + 2
    let S : Finset {v // v ∈ G.vertices} := Finset.univ.filter fun v ↦ side v.1 = true
    simpleCutSize G.induced S =
      (∑ i ∈ Finset.range V, naeGadgetTerm D side i) +
      ∑ j ∈ Finset.range m, naeClauseTerm φ side j := by
  classical
  intro G V m D S
  rw [← naeGadgetCut_eq hexact side, ← naeClauseCut_eq hexact side]
  unfold simpleCutSize
  rw [← Finset.card_union_of_disjoint]
  · congr 1; refine Finset.ext fun p ↦ ?_
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S]
    tauto
  · rw [Finset.disjoint_left]; intro p h1 h2
    exact (Finset.mem_filter.mp h2).2.2.2.2 (Finset.mem_filter.mp h1).2.2.2.2

/-- Correctness of `naeToSimpleMaxCut`: `naeToSimpleMaxCut φ ∈ SimpleMaxCut ↔ φ ∈ NAEEUThreeSAT`. -/
theorem naeToSimpleMaxCut_mem_iff (φ : CNF ℕ) :
    naeToSimpleMaxCut φ ∈ SimpleMaxCut ↔ φ ∈ NAEEUThreeSAT := by
  classical
  rw [naeToSimpleMaxCut, NAEEUThreeSAT, Set.mem_ofPred_eq]
  cases hsyn : EUThreeSAT.syntaxCheck φ
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hnot : ¬ φ.IsExactThreeDistinct := fun h ↦ by
      have := (EUThreeSAT.syntaxCheck_iff φ).mpr h; rw [hsyn] at this; exact Bool.noConfusion this
    simp only [hnot, false_and, iff_false, SimpleMaxCut, Set.mem_ofPred_eq, not_exists, not_le]
    intro S
    have hzero : simpleCutSize (⟨[], []⟩ : Graph).induced S = 0 := by
      unfold simpleCutSize
      exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun p _ ↦
        absurd p.1.2 List.not_mem_nil)
    omega
  · simp only [↓reduceIte]
    have hexact : φ.IsExactThreeDistinct := (EUThreeSAT.syntaxCheck_iff φ).mp hsyn
    simp only [hexact, true_and, SimpleMaxCut, Set.mem_ofPred_eq]
    set vs := φ.distinctVars
    set V := vs.length
    set m := φ.length
    set D := 3 * m + 2
    let G := naeGraph φ
    constructor
    · rintro ⟨S, hS⟩
      let side : ℕ → Bool := fun v ↦
        if hv : v ∈ G.vertices then decide (⟨v, hv⟩ ∈ S) else false
      have hS_eq : S = Finset.univ.filter (fun v : {v // v ∈ G.vertices} ↦ side v.1 = true) := by
        ext v; simp [side, G, v.2]
      rw [hS_eq] at hS
      change V * (D * D) + 2 * m ≤ simpleCutSize G.induced _ at hS
      rw [naeCut_eq hexact side] at hS
      change V * (D * D) + 2 * m ≤
        (∑ i ∈ Finset.range V, naeGadgetTerm D side i) +
        ∑ j ∈ Finset.range m, naeClauseTerm φ side j at hS
      have hle_g : ∀ i ∈ Finset.range V, naeGadgetTerm D side i ≤ D * D := fun i _ ↦
        (bipCut_le_sq
          ((Finset.card_filter_le _ _).trans (by rw [Finset.card_range]))
          ((Finset.card_filter_le _ _).trans (by rw [Finset.card_range]))).1
      have hle_c : ∀ j ∈ Finset.range m, naeClauseTerm φ side j ≤ 2 := fun j _ ↦
        (triangleCut_le_two _ _ _).1
      have hsum_g : (∑ i ∈ Finset.range V, naeGadgetTerm D side i) ≤ V * (D * D) :=
        (Finset.sum_le_sum hle_g).trans (by simp)
      have hsum_c : (∑ j ∈ Finset.range m, naeClauseTerm φ side j) ≤ 2 * m :=
        (Finset.sum_le_sum hle_c).trans (by simp [Nat.mul_comm])
      have hg_eq : (∑ i ∈ Finset.range V, naeGadgetTerm D side i) =
          ∑ _i ∈ Finset.range V, D * D := by
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
      have hc_eq : (∑ j ∈ Finset.range m, naeClauseTerm φ side j) =
          ∑ _j ∈ Finset.range m, 2 := by
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
      have hterm_g := (Finset.sum_eq_sum_iff_of_le hle_g).mp hg_eq
      have hterm_c := (Finset.sum_eq_sum_iff_of_le hle_c).mp hc_eq
      let σ : ℕ → Bool := fun v ↦ side (naeVid D (vs.idxOf v) 0 0)
      have hlit_side : ∀ (l : Literal ℕ) (r : ℕ), l.1 ∈ vs → r < D →
          side (litVid vs D l r) = l.eval σ := by
        intro l r hlv hr
        set i := vs.idxOf l.1
        have hiV : i < V := List.idxOf_lt_length_of_mem hlv
        have hgi := (bipCut_le_sq
          ((Finset.card_filter_le _ _).trans (by rw [Finset.card_range]))
          ((Finset.card_filter_le _ _).trans (by rw [Finset.card_range]))).2.mp
          (hterm_g i (Finset.mem_range.mpr hiV))
        rcases hgi with ⟨ha0, hbD⟩ | ⟨haD, hb0⟩
        · have hall0 : ∀ r' < D, side (naeVid D i 0 r') = false := by
            intro r' hr'
            have hemp := Finset.card_eq_zero.mp ha0
            have hnot : r' ∉ (Finset.range D).filter fun r ↦ side (naeVid D i 0 r) = true := by
              rw [hemp]; exact Finset.notMem_empty _
            simp only [Finset.mem_filter, Finset.mem_range, hr', true_and] at hnot
            cases h : side (naeVid D i 0 r') <;> simp_all
          have hall1 : ∀ r' < D, side (naeVid D i 1 r') = true := by
            intro r' hr'
            have hfull : (Finset.range D).filter (fun r ↦ side (naeVid D i 1 r) = true) =
                Finset.range D := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
                  (by rw [Finset.card_range, hbD])
            have hmem : r' ∈ (Finset.range D).filter fun r ↦ side (naeVid D i 1 r) = true := by
              rw [hfull]; exact Finset.mem_range.mpr hr'
            exact (Finset.mem_filter.mp hmem).2
          have hσ0 : σ l.1 = false := hall0 0 (by omega)
          rcases l with ⟨v, b⟩
          cases b <;> simp [litVid, Literal.eval, hσ0, hall1 r hr, hall0 r hr, i]
        · have hall0 : ∀ r' < D, side (naeVid D i 0 r') = true := by
            intro r' hr'
            have hfull : (Finset.range D).filter (fun r ↦ side (naeVid D i 0 r) = true) =
                Finset.range D := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
                  (by rw [Finset.card_range, haD])
            have hmem : r' ∈ (Finset.range D).filter fun r ↦ side (naeVid D i 0 r) = true := by
              rw [hfull]; exact Finset.mem_range.mpr hr'
            exact (Finset.mem_filter.mp hmem).2
          have hall1 : ∀ r' < D, side (naeVid D i 1 r') = false := by
            intro r' hr'
            have hemp := Finset.card_eq_zero.mp hb0
            have hnot : r' ∉ (Finset.range D).filter fun r ↦ side (naeVid D i 1 r) = true := by
              rw [hemp]; exact Finset.notMem_empty _
            simp only [Finset.mem_filter, Finset.mem_range, hr', true_and] at hnot
            cases h : side (naeVid D i 1 r') <;> simp_all
          have hσ0 : σ l.1 = true := hall0 0 (by omega)
          rcases l with ⟨v, b⟩
          cases b <;> simp [litVid, Literal.eval, hσ0, hall1 r hr, hall0 r hr, i]
      refine ⟨σ, ?_⟩
      rw [CNF.evalNAE, Bool.and_eq_true, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
      have hclause_nae : ∀ c ∈ φ, c.eval σ = true ∧ c.eval (fun v ↦ !σ v) = true := by
        intro c hc
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
        obtain ⟨l0, l1, l2, hEq, _, _, _, _, _, _, _, _, _⟩ := extract_clause3 hexact hj
        have hcj := (triangleCut_le_two _ _ _).2.mp (hterm_c j (Finset.mem_range.mpr hj))
        have hc0 : (φ.getD j []).getD 0 (0, false) = l0 := by
          rw [getD_eq_getElem' φ j [] hj, hEq]; rfl
        have hc1 : (φ.getD j []).getD 1 (0, false) = l1 := by
          rw [getD_eq_getElem' φ j [] hj, hEq]; rfl
        have hc2 : (φ.getD j []).getD 2 (0, false) = l2 := by
          rw [getD_eq_getElem' φ j [] hj, hEq]; rfl
        rw [hc0, hc1, hc2,
          hlit_side l0 (3 * j) (mem_distinctVars_of_mem_clause hc (by rw [hEq]; simp)) (by omega),
          hlit_side l1 (3 * j + 1) (mem_distinctVars_of_mem_clause hc (by rw [hEq]; simp))
            (by omega),
          hlit_side l2 (3 * j + 2) (mem_distinctVars_of_mem_clause hc (by rw [hEq]; simp))
            (by omega)] at hcj
        rw [hEq]
        simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true]
        have hneg : ∀ l : Literal ℕ, l.eval (fun v ↦ !σ v) = !(l.eval σ) := by
          rintro ⟨v, b⟩; cases b <;> cases σ v <;> rfl
        rw [hneg l0, hneg l1, hneg l2]
        cases h0 : l0.eval σ <;> cases h1 : l1.eval σ <;> cases h2 : l2.eval σ <;> simp_all
      exact ⟨fun c hc ↦ (hclause_nae c hc).1, fun c hc ↦ (hclause_nae c hc).2⟩
    · rintro ⟨σ, hσ⟩
      let side : ℕ → Bool := fun v ↦
        let i := v / (2 * D)
        let p := (v / D) % 2
        if p = 0 then σ (vs.getD i 0) else !σ (vs.getD i 0)
      let S : Finset {v // v ∈ G.vertices} := Finset.univ.filter fun v ↦ side v.1 = true
      refine ⟨S, ?_⟩
      change V * (D * D) + 2 * m ≤ simpleCutSize G.induced S
      rw [naeCut_eq hexact side]
      change V * (D * D) + 2 * m ≤
        (∑ i ∈ Finset.range V, naeGadgetTerm D side i) +
        ∑ j ∈ Finset.range m, naeClauseTerm φ side j
      have hside_vid : ∀ i p r, p < 2 → r < D →
          side (naeVid D i p r) = if p = 0 then σ (vs.getD i 0) else !σ (vs.getD i 0) := by
        intro i p r hp hr
        simp only [side, naeVid_div_twoD hp hr, naeVid_div_D hr]
        have : (2 * i + p) % 2 = p := by omega
        rw [this]
      have hsum_g : (∑ i ∈ Finset.range V, naeGadgetTerm D side i) = V * (D * D) := by
        have hterm : ∀ i ∈ Finset.range V, naeGadgetTerm D side i = D * D := by
          intro i _
          unfold naeGadgetTerm; dsimp only
          cases hσi : σ (vs.getD i 0)
          · have ha : ((Finset.range D).filter fun r ↦ side (naeVid D i 0 r) = true) = ∅ := by
              ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
              rintro ⟨hr, h⟩; rw [hside_vid i 0 r (by omega) hr] at h
              simp only [↓reduceIte] at h; rw [hσi] at h; exact Bool.noConfusion h
            have hb : ((Finset.range D).filter fun r ↦ side (naeVid D i 1 r) = true) =
                Finset.range D := by
              ext r; simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
              intro hr; rw [hside_vid i 1 r (by omega) hr]
              simp only [Nat.one_ne_zero, ↓reduceIte]; rw [hσi]; rfl
            rw [ha, hb, Finset.card_empty, Finset.card_range]; simp
          · have ha : ((Finset.range D).filter fun r ↦ side (naeVid D i 0 r) = true) =
                Finset.range D := by
              ext r; simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
              intro hr; rw [hside_vid i 0 r (by omega) hr]
              simp only [↓reduceIte]; exact hσi
            have hb : ((Finset.range D).filter fun r ↦ side (naeVid D i 1 r) = true) = ∅ := by
              ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
              rintro ⟨hr, h⟩; rw [hside_vid i 1 r (by omega) hr] at h
              simp only [Nat.one_ne_zero, ↓reduceIte] at h; rw [hσi] at h; exact Bool.noConfusion h
            rw [ha, hb, Finset.card_empty, Finset.card_range]; simp
        rw [Finset.sum_congr rfl hterm]; simp
      have hsum_c : (∑ j ∈ Finset.range m, naeClauseTerm φ side j) = 2 * m := by
        have hterm : ∀ j ∈ Finset.range m, naeClauseTerm φ side j = 2 := by
          intro j hj
          have hjm : j < m := Finset.mem_range.mp hj
          obtain ⟨l0, l1, l2, hEq, _, _, _, hi0, hi1, hi2, _, _, _⟩ := extract_clause3 hexact hjm
          have hc0 : (φ.getD j []).getD 0 (0, false) = l0 := by
            rw [getD_eq_getElem' φ j [] hjm, hEq]; rfl
          have hc1 : (φ.getD j []).getD 1 (0, false) = l1 := by
            rw [getD_eq_getElem' φ j [] hjm, hEq]; rfl
          have hc2 : (φ.getD j []).getD 2 (0, false) = l2 := by
            rw [getD_eq_getElem' φ j [] hjm, hEq]; rfl
          have hlit_eval : ∀ (l : Literal ℕ) (r : ℕ), vs.idxOf l.1 < V → r < D →
              side (litVid vs D l r) = l.eval σ := by
            intro l r hil hr
            unfold litVid
            rw [hside_vid _ _ _ (by split_ifs <;> omega) hr]
            have hget : vs.getD (vs.idxOf l.1) 0 = l.1 := by
              rw [getD_eq_getElem' vs _ 0 hil]; exact List.getElem_idxOf hil
            rw [hget]; rcases l with ⟨v, b⟩; cases b <;> simp [Literal.eval]
          unfold naeClauseTerm; dsimp only
          rw [hc0, hc1, hc2, hlit_eval l0 _ hi0 (by omega), hlit_eval l1 _ hi1 (by omega),
            hlit_eval l2 _ hi2 (by omega), (triangleCut_le_two _ _ _).2]
          rw [CNF.evalNAE, Bool.and_eq_true, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff] at hσ
          have hc_mem : φ[j] ∈ φ := List.getElem_mem hjm
          have hp1 := hσ.1 _ hc_mem
          have hp2 := hσ.2 _ hc_mem
          rw [hEq] at hp1 hp2
          simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
            Bool.or_eq_true] at hp1 hp2
          have hneg : ∀ l : Literal ℕ, l.eval (fun v ↦ !σ v) = !(l.eval σ) := by
            rintro ⟨v, b⟩; cases b <;> cases σ v <;> rfl
          rw [hneg l0, hneg l1, hneg l2] at hp2
          cases h0 : l0.eval σ <;> cases h1 : l1.eval σ <;> cases h2 : l2.eval σ <;> simp_all
        rw [Finset.sum_congr rfl hterm]; simp [Nat.mul_comm]
      omega

private theorem computableInPolyTime_naeVid_comp {α : Type} {encA : α ↪ List Bool}
    {fD fi fp fr : α → ℕ}
    (hD : ComputableInPolyTime fD encA encUnary)
    (hi : ComputableInPolyTime fi encA encUnary)
    (hp : ComputableInPolyTime fp encA encUnary)
    (hr : ComputableInPolyTime fr encA encUnary) :
    ComputableInPolyTime (fun x ↦ naeVid (fD x) (fi x) (fp x) (fr x)) encA encNat := by
  unfold naeVid
  have h2ip : ComputableInPolyTime (fun x ↦ 2 * fi x + fp x) encA encUnary :=
    unary_add.comp ((unary_mul.comp ((const 2).prod hi)).prod hp)
  exact unary_to_binary.comp (unary_add.comp ((unary_mul.comp (h2ip.prod hD)).prod hr))

private theorem computableInPolyTime_naeGadgetRow :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ naeGadgetRow p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) (encList (encPair encNat encNat)) := by
  unfold naeGadgetRow
  refine mapWithInput (range.comp ((fst encUnary encUnary).comp (fst _ _))) ?_
  have hD : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.1.1)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hi : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.1.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have ha : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary :=
    (snd _ _).comp (fst _ _)
  have hb : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary := snd _ _
  exact (computableInPolyTime_naeVid_comp hD hi (const 0) ha).prod
    (computableInPolyTime_naeVid_comp hD hi (const 1) hb)

private theorem computableInPolyTime_naeGadgetBlock :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ naeGadgetBlock p.1 p.2)
      (encPair encUnary encUnary) (encList (encPair encNat encNat)) := by
  unfold naeGadgetBlock
  exact flatMapWithInput (range.comp (fst encUnary encUnary)) computableInPolyTime_naeGadgetRow

private theorem computableInPolyTime_naeGadgetEdges :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ naeGadgetEdges p.1 p.2)
      (encPair encUnary encUnary) (encList (encPair encNat encNat)) := by
  unfold naeGadgetEdges
  refine flatMapWithInput (range.comp (fst encUnary encUnary)) ?_
  exact computableInPolyTime_naeGadgetBlock.comp
    (((snd encUnary encUnary).comp (fst _ _)).prod (snd _ _))

private theorem computableInPolyTime_naeClauseTri :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ naeClauseTri p.1 p.2)
      (encPair encCNF encUnary) (encList (encPair encNat encNat)) := by
  unfold naeClauseTri
  have hvs : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars) encCNF (encList encNat) :=
    SAT.computableInPolyTime_distinctVars
  have hm : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.length) encCNF encUnary := by
    simpa only [encCNF] using length_list (encList (encPair encNat encBool))
  have hD : ComputableInPolyTime (fun φ : CNF ℕ ↦ 3 * φ.length + 2) encCNF encUnary :=
    unary_add.comp ((unary_mul.comp ((const 3).prod hm)).prod (const 2))
  have hc : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ p.1.getD p.2 [])
      (encPair encCNF encUnary) (encList (encPair encNat encBool)) := by
    simpa only [encCNF] using listGetDWithInput (fst encCNF encUnary) (snd encCNF encUnary) []
  have hlit : ∀ (k : ℕ) (fr : CNF ℕ × ℕ → ℕ),
      ComputableInPolyTime fr (encPair encCNF encUnary) encUnary →
      ComputableInPolyTime
        (fun p : CNF ℕ × ℕ ↦
          litVid p.1.distinctVars (3 * p.1.length + 2)
            ((p.1.getD p.2 []).getD k (0, false)) (fr p))
        (encPair encCNF encUnary) encNat := by
    intro k fr hfr
    have hlk : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ ↦ (p.1.getD p.2 []).getD k (0, false))
        (encPair encCNF encUnary) (encPair encNat encBool) :=
      (EUThreeSAT.computableInPolyTime_literalAt k).comp hc
    have hidx : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ ↦ p.1.distinctVars.idxOf ((p.1.getD p.2 []).getD k (0, false)).1)
        (encPair encCNF encUnary) encUnary :=
      idxOfWithInput (hvs.comp (fst _ _)) ((fst _ _).comp hlk)
    have hpol : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ ↦ if ((p.1.getD p.2 []).getD k (0, false)).2 then (0 : ℕ) else 1)
        (encPair encCNF encUnary) encUnary :=
      ((snd _ _).comp hlk).ite (const 0) (const 1)
    unfold litVid
    exact computableInPolyTime_naeVid_comp (hD.comp (fst _ _)) hidx hpol hfr
  have hr0 : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ 3 * p.2)
      (encPair encCNF encUnary) encUnary :=
    unary_mul.comp ((const 3).prod (snd _ _))
  have hr1 : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ 3 * p.2 + 1)
      (encPair encCNF encUnary) encUnary :=
    unary_add.comp (hr0.prod (const 1))
  have hr2 : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ 3 * p.2 + 2)
      (encPair encCNF encUnary) encUnary :=
    unary_add.comp (hr0.prod (const 2))
  have hu0 := hlit 0 _ hr0
  have hu1 := hlit 1 _ hr1
  have hu2 := hlit 2 _ hr2
  exact (cons _).comp ((hu0.prod hu1).prod
    ((cons _).comp ((hu1.prod hu2).prod
      ((cons _).comp ((hu2.prod hu0).prod (const []))))))

private theorem computableInPolyTime_naeClauseEdges :
    ComputableInPolyTime naeClauseEdges encCNF (encList (encPair encNat encNat)) := by
  unfold naeClauseEdges
  have hm : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.length) encCNF encUnary := by
    simpa only [encCNF] using length_list (encList (encPair encNat encBool))
  exact flatMapWithInput (range.comp hm) computableInPolyTime_naeClauseTri

/-- `naeToSimpleMaxCut` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_naeToSimpleMaxCut :
    ComputableInPolyTime naeToSimpleMaxCut encCNF encSimpleMaxCut := by
  have hvs : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars) encCNF (encList encNat) :=
    SAT.computableInPolyTime_distinctVars
  have hV : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars.length) encCNF encUnary :=
    (length_list encNat).comp hvs
  have hm : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.length) encCNF encUnary := by
    simpa only [encCNF] using length_list (encList (encPair encNat encBool))
  have hD : ComputableInPolyTime (fun φ : CNF ℕ ↦ 3 * φ.length + 2) encCNF encUnary :=
    unary_add.comp ((unary_mul.comp ((const 3).prod hm)).prod (const 2))
  have h2VD : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ 2 * φ.distinctVars.length * (3 * φ.length + 2)) encCNF encUnary :=
    unary_mul.comp ((unary_mul.comp ((const 2).prod hV)).prod hD)
  have hverts : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ List.range (2 * φ.distinctVars.length * (3 * φ.length + 2)))
      encCNF (encList encNat) :=
    ((map unary_to_binary).comp (range.comp h2VD)).of_enc_eq fun _ ↦
      congrArg (encList encNat) (List.map_id' _).symm
  have hgEdges : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ naeGadgetEdges φ.distinctVars.length (3 * φ.length + 2))
      encCNF (encList (encPair encNat encNat)) :=
    computableInPolyTime_naeGadgetEdges.comp (hV.prod hD)
  have hgraph : ComputableInPolyTime naeGraph encCNF encGraph :=
    encGraph_mk_polyTime hverts
      ((listAppend _).comp (hgEdges.prod computableInPolyTime_naeClauseEdges))
  have hbound : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ φ.distinctVars.length * ((3 * φ.length + 2) * (3 * φ.length + 2)) +
        2 * φ.length) encCNF encNat :=
    unary_to_binary.comp (unary_add.comp
      ((unary_mul.comp (hV.prod (unary_mul.comp (hD.prod hD)))).prod
        (unary_mul.comp ((const 2).prod hm))))
  exact EUThreeSAT.computableInPolyTime_syntaxCheck.ite
    (encSimpleMaxCut_mk_polyTime hgraph hbound)
    (const (⟨⟨[], []⟩, 1⟩ : SimpleMaxCutInstance))

/-- Polynomial-time many-one reduction from `NAEEUThreeSAT` to `SimpleMaxCut`. -/
theorem polyTimeReducible_NAEEUThreeSAT_SimpleMaxCut :
    PolyTimeReducible encCNF encSimpleMaxCut NAEEUThreeSAT SimpleMaxCut :=
  ⟨naeToSimpleMaxCut, computableInPolyTime_naeToSimpleMaxCut,
    fun φ ↦ (naeToSimpleMaxCut_mem_iff φ).symm⟩

/-- Unweighted `SimpleMaxCut` is NP-hard. -/
theorem simpleMaxCut_npHard : NPHard encSimpleMaxCut SimpleMaxCut :=
  NAEEUThreeSAT_npHard.trans polyTimeReducible_NAEEUThreeSAT_SimpleMaxCut

end Papers.arxiv_2407_10171
