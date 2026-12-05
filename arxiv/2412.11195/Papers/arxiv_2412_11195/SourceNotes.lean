module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fraigniaud, Maël Luce, Frédéric
   Magniez, Ioan Todinca, "Deterministic Even-Cycle Detection in Broadcast CONGEST",
   arXiv:2412.11195, https://arxiv.org/abs/2412.11195. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11195.Density

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Interval.Finset.Nat

/-!
# Literal Virtual Broadcast and Source Discrepancy Witnesses

This file formalizes the literal edge-broadcast recurrence Eq. (3) (`eq:IN_recur`,
`main.tex:458`) from Section 4.2 of Fraigniaud, Luce, Magniez, and Todinca,
*Deterministic Even-Cycle Detection in Broadcast CONGEST* (`arXiv:2412.11195`), establishes
literal Fact 5 (`fact:OUT_to_IN`, `main.tex:541-548`), and ships compiling counterexamples
under standard Lean axioms for the two Case-1 statement discrepancies documented in
`Papers/arxiv_2412_11195/README.md`:

1. **Lemma 5 (`lem:path_to_z`, `main.tex:550-552`) under literal Eq. (3):** on a connected
   `229`-vertex simple graph satisfying all standing hypotheses of Section 4 (`k = 3`, `ℓ = 2`,
   `∑_{w ∈ R_2(v)} deg(w) > 6 · 6^2 · n`, and a dense bipartite subgraph `H = (X, Y, E_H)` from
   Section 4.1), an edge `s(x0, y0) ∈ E_H` propagates via `x0 → w0 → x0` into `literalIn 2 x0`
   because `w0` also has another neighbor in `X`, yet no simple path of length `2` begins and ends
   at `x0` (`counterexample_literal_lemma5`).
2. **Lemma 7 (`lem:ker`, `main.tex:689-691`) index range `i ∈ {1, …, ℓ - 1}`:** on the connected
   complete graph `K_26` with `k = 2` and `ℓ = 1` (satisfying all standing hypotheses of Section 4,
   since `∑_{w ∈ R_1(0)} deg(w) = 625 > 624 = 6 · 4^1 · 26`), the index set
   `Finset.Icc 1 (ℓ - 1)` is empty (`counterexample_literal_lemma7_index`).

Both discrepancies are cleanly repaired in `Density.lean` (path-consistent `inEdges` for Lemma 5
and `i ∈ Finset.Icc 1 ℓ` for Lemma 7), restoring Theorem 2 (`lem:density`) and Theorem 1
(`theo:c2k`) in full generality.

## Main definitions

* `Papers.arxiv_2412_11195.literalIn`, `literalOut`, `literalCoreEdges`: the literal
  virtual broadcast recurrence from Eqs. (2)–(6) (`main.tex:447-535`).
* `Papers.arxiv_2412_11195.ceGraph`: the connected `229`-vertex graph witnessing the
  counterexample to literal Lemma 5 (`lem:path_to_z`).

## Main results

* `Papers.arxiv_2412_11195.literalOut_subset_literalIn`: literal Fact 5 (`fact:OUT_to_IN`).
* `Papers.arxiv_2412_11195.counterexample_literal_lemma5`: compiling counterexample to
  literal Lemma 5 (`lem:path_to_z`) under all standing hypotheses of Section 4.
* `Papers.arxiv_2412_11195.counterexample_literal_lemma7_index`: compiling counterexample to
  the literal `i ∈ {1, …, ℓ - 1}` index bound in Lemma 7 (`lem:ker`) at `k = 2, ℓ = 1`, which
  also witnesses non-vacuity of Theorem 2 (`lem:density`).
-/

public section

namespace Papers.arxiv_2412_11195

open SimpleGraph

/-! ### Literal Eqs. (2)–(6) virtual broadcast and Fact 5 (`fact:OUT_to_IN`) -/

section LiteralBroadcast

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (H : SimpleGraph V) [DecidableRel H.Adj]
  (X Y : Finset V) (k : ℕ)

/-- Literal Eqs. (2)–(6) virtual broadcast recursion (`main.tex:447-524`): at round `i + 1`,
`literalIn (i + 1) u` merges `literalOut i w` over all neighbors `w ∈ N_G(u)` admitting some
length-`i` simple path from `X` to `w` avoiding `u`. -/
noncomputable def literalStep : ℕ → (V → Finset (Sym2 V) × Finset (Sym2 V))
  | 0 => fun u =>
      let init := if u ∈ X then incEdges H.edgeFinset u else ∅
      (init, init)
  | i + 1 =>
      let prev := literalStep i
      fun u => by
        classical
        let elig := (G.neighborFinset u).filter fun w =>
          ∃ x ∈ X, ∃ p : G.Walk x w, p.IsPath ∧ p.length = i ∧ u ∉ p.support
        let Ein := elig.biUnion fun w => (prev w).2
        exact (Ein, (peelBipartite k X Y ((2 * k) ^ (i + 1)) Ein).Facc)

/-- Literal received edge set `in_i(u)` from Eq. (3) (`eq:IN_recur`, `main.tex:458`). -/
noncomputable def literalIn (i : ℕ) (u : V) : Finset (Sym2 V) :=
  (literalStep G H X Y k i u).1

/-- Literal forwarded edge set `out_i(u)` from Eqs. (2), (4), (6) (`main.tex:448-524`). -/
noncomputable def literalOut (i : ℕ) (u : V) : Finset (Sym2 V) :=
  (literalStep G H X Y k i u).2

/-- Literal core edge set `Core_i(u)` under literal Eq. (3). -/
noncomputable def literalCoreEdges (i : ℕ) (u : V) : Finset (Sym2 V) :=
  peelCoreEdges k X Y ((2 * k) ^ i) (literalIn G H X Y k i u)

/-- Base-round identity for `literalOut` (`eq:OUT_init`). -/
theorem literalOut_zero (u : V) :
    literalOut G H X Y k 0 u = if u ∈ X then incEdges H.edgeFinset u else ∅ := by
  unfold literalOut literalStep
  rfl

/-- Membership characterization of `literalIn` at round `i + 1` (`eq:IN_recur`). -/
theorem mem_literalIn_succ {i : ℕ} {u : V} {e : Sym2 V} :
    e ∈ literalIn G H X Y k (i + 1) u ↔
      ∃ w ∈ G.neighborFinset u,
        (∃ x ∈ X, ∃ p : G.Walk x w, p.IsPath ∧ p.length = i ∧ u ∉ p.support) ∧
        e ∈ literalOut G H X Y k i w := by
  classical
  unfold literalIn literalOut
  simp only [literalStep, Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨w, ⟨hwN, hpath⟩, he⟩
    exact ⟨w, hwN, hpath, he⟩
  · rintro ⟨w, hwN, hpath, he⟩
    exact ⟨w, ⟨hwN, hpath⟩, he⟩

/-- Recursive identity for `literalOut` at round `i + 1`. -/
theorem literalOut_succ (i : ℕ) (u : V) :
    literalOut G H X Y k (i + 1) u =
      (peelBipartite k X Y ((2 * k) ^ (i + 1)) (literalIn G H X Y k (i + 1) u)).Facc := by
  unfold literalOut literalIn literalStep
  rfl

/-- Fact 5 (`fact:OUT_to_IN`, `main.tex:541-548`): for every simple path `p` of length `ℓ` starting
at `u_0 ∈ X` and every `i ∈ {1, …, ℓ}`,
`literalOut (i - 1) (p.getVert (i - 1)) ⊆ literalIn i (p.getVert i)`. -/
theorem literalOut_subset_literalIn {u0 v : V} {ℓ i : ℕ} {p : G.Walk u0 v}
    (hp : p.IsPath) (hlen : p.length = ℓ) (hu0 : u0 ∈ X) (hi1 : 1 ≤ i) (hiℓ : i ≤ ℓ) :
    literalOut G H X Y k (i - 1) (p.getVert (i - 1)) ⊆
      literalIn G H X Y k i (p.getVert i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  intro e he
  rw [mem_literalIn_succ]
  have hm_lt : m < p.length := by omega
  have hadj : G.Adj (p.getVert (m + 1)) (p.getVert m) := (Walk.adj_getVert_succ p hm_lt).symm
  refine ⟨p.getVert m, (G.mem_neighborFinset _ _).mpr hadj,
    ⟨u0, hu0, p.take m, hp.take m, ?_, ?_⟩, by simpa using he⟩
  · rw [Walk.take_length, Nat.min_eq_left (by omega)]
  · intro hmem
    obtain ⟨j, hget, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
    rw [Walk.take_length, Nat.min_eq_left (by omega)] at hj_le
    rw [Walk.take_getVert, Nat.min_eq_right hj_le] at hget
    have hjm : j = m + 1 := by
      have h2 : p.support[j]'(by rw [Walk.length_support]; omega) =
          p.support[m + 1]'(by rw [Walk.length_support]; omega) := by
        rwa [← Walk.getVert_eq_support_getElem p (by omega),
          ← Walk.getVert_eq_support_getElem p (by omega)]
      exact (List.Nodup.getElem_inj_iff hp.support_nodup).mp h2
    omega

end LiteralBroadcast

/-! ### Counterexample 1: Literal Lemma 7 (`lem:ker`) index range at `k = 2, ℓ = 1` -/

/-- Disproof of the literal `i ∈ {1, …, ℓ - 1}` index range in Lemma 7 (`lem:ker`,
`main.tex:689-691`) at `k = 2, ℓ = 1` on the connected complete graph `K_26`, also serving as a
non-vacuity witness for Theorem 2 (`lem:density`). -/
theorem counterexample_literal_lemma7_index :
    ∃ (G : SimpleGraph (Fin 26)) (_ : DecidableRel G.Adj) (v : Fin 26),
      G.Connected ∧
      6 * (2 * 2) ^ 1 * Fintype.card (Fin 26) < ∑ u ∈ reachableByPath G 1 v, G.degree u ∧
      ∃ (H : SimpleGraph (Fin 26)) (_ : DecidableRel H.Adj) (X Y : Finset (Fin 26)),
        H ≤ G ∧ Disjoint X Y ∧ X ⊆ reachableByPath G 1 v ∧
        H.IsBipartiteWith (X : Set (Fin 26)) (Y : Set (Fin 26)) ∧
        (2 * 2) ^ 1 * Fintype.card (Fin 26) < H.edgeFinset.card ∧
        (¬ ∃ i ∈ Finset.Icc 1 (1 - 1), ∃ u : Fin 26, (coreEdges G H X Y 2 i u).Nonempty) ∧
        (¬ ∃ i ∈ Finset.Icc 1 (1 - 1), ∃ u : Fin 26,
          (literalCoreEdges G H X Y 2 i u).Nonempty) := by
  let G : SimpleGraph (Fin 26) := ⊤
  have hsum : 6 * (2 * 2) ^ 1 * Fintype.card (Fin 26) <
      ∑ u ∈ reachableByPath G 1 0, G.degree u := by
    rw [reachableByPath_one]
    have hdeg : ∀ u : Fin 26, G.degree u = 25 := fun u => by
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
        show G.neighborFinset u = Finset.univ.erase u from by
          ext w; simp [G],
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
    have hcard : (G.neighborFinset 0).card = 25 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg 0]
    calc 6 * (2 * 2) ^ 1 * Fintype.card (Fin 26)
        = 624 := by decide
      _ < 25 * 25 := by decide
      _ = ∑ _u ∈ G.neighborFinset 0, 25 := by rw [Finset.sum_const, smul_eq_mul, hcard]
      _ = ∑ u ∈ G.neighborFinset 0, G.degree u := Finset.sum_congr rfl fun u _ => (hdeg u).symm
  obtain ⟨H, hHdec, X, Y, hHG, hdisj, hXR, hbip, h6E⟩ :=
    exists_dense_bipartite_subgraph G (reachableByPath G 1 0)
  have hdense : (2 * 2) ^ 1 * Fintype.card (Fin 26) < H.edgeFinset.card := by
    rw [Nat.mul_assoc] at hsum
    omega
  refine ⟨G, inferInstance, 0, SimpleGraph.connected_top, hsum, H, hHdec, X, Y, hHG, hdisj, hXR,
    hbip, hdense, ?_, ?_⟩
  · rintro ⟨i, hi, _⟩
    simp at hi
  · rintro ⟨i, hi, _⟩
    simp at hi

/-! ### Counterexample 2: Literal Lemma 5 (`lem:path_to_z`) under literal Eq. (3) -/

/-- Vertex type for the `229`-vertex connected counterexample to literal Lemma 5 (`lem:path_to_z`):
a `225`-clique (`Sum.inl a`) augmented with a 4-vertex gadget `(w0, x0, y0, z0)`
(`Sum.inr 0..3`). -/
abbrev CEVert : Type := Fin 225 ⊕ Fin 4

private abbrev ceV : CEVert := Sum.inl 0
private abbrev ceX1 : CEVert := Sum.inl 1
private abbrev ceW0 : CEVert := Sum.inr 0
private abbrev ceX0 : CEVert := Sum.inr 1
private abbrev ceY0 : CEVert := Sum.inr 2
private abbrev ceZ0 : CEVert := Sum.inr 3

/-- Adjacency of the connected `229`-vertex counterexample graph `ceGraph`:
a complete graph on `Sum.inl a`, plus the gadget edges
`(v, w0)`, `(x1, w0)`, `(w0, x0)`, `(x0, y0)`, `(y0, z0)`, `(z0, v)`. -/
def ceAdj (u v : CEVert) : Prop :=
  match u, v with
  | Sum.inl a, Sum.inl b => a ≠ b
  | Sum.inl a, Sum.inr j => (a = 0 ∧ (j = 0 ∨ j = 3)) ∨ (a = 1 ∧ j = 0)
  | Sum.inr j, Sum.inl a => (a = 0 ∧ (j = 0 ∨ j = 3)) ∨ (a = 1 ∧ j = 0)
  | Sum.inr i, Sum.inr j =>
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
      (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)

private instance instDecidableRelCeAdj : DecidableRel ceAdj := fun u v => by
  cases u <;> cases v <;> dsimp only [ceAdj] <;> infer_instance

/-- The `229`-vertex connected simple graph witnessing the counterexample to literal Lemma 5
(`lem:path_to_z`, `main.tex:550-552`) under literal Eq. (3) (`eq:IN_recur`). -/
def ceGraph : SimpleGraph CEVert where
  Adj := ceAdj
  symm := ⟨fun u v h => by
    cases u <;> cases v <;> dsimp only [ceAdj] at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · tauto⟩
  loopless := ⟨fun u h => by
    cases u with
    | inl a => exact h rfl
    | inr i =>
      dsimp only [ceAdj] at h
      rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
        exact absurd h (by decide)⟩

private instance instDecidableRelCeGraph : DecidableRel ceGraph.Adj := instDecidableRelCeAdj

private def isCeX : CEVert → Prop
  | Sum.inl a => 1 ≤ a.val ∧ a.val ≤ 112
  | Sum.inr j => j = 1

private def isCeY : CEVert → Prop
  | Sum.inl a => 113 ≤ a.val
  | Sum.inr j => j = 0 ∨ j = 2

private instance instDecidablePredIsCeX : DecidablePred isCeX := fun u => by
  cases u <;> dsimp only [isCeX] <;> infer_instance

private instance instDecidablePredIsCeY : DecidablePred isCeY := fun u => by
  cases u <;> dsimp only [isCeY] <;> infer_instance

private def ceX : Finset CEVert := Finset.univ.filter isCeX
private def ceY : Finset CEVert := Finset.univ.filter isCeY

private def ceH : SimpleGraph CEVert where
  Adj a b := ceGraph.Adj a b ∧ ((isCeX a ∧ isCeY b) ∨ (isCeY a ∧ isCeX b))
  symm := ⟨fun _ _ h => ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h => ceGraph.loopless.irrefl _ h.1⟩

private instance instDecidableRelCeH : DecidableRel ceH.Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

private theorem ceGraph_connected : ceGraph.Connected := by
  refine ⟨fun u v => ?_⟩
  have hreach : ∀ w : CEVert, ceGraph.Reachable ceV w := by
    intro w
    cases w with
    | inl a =>
      by_cases ha : a = 0
      · subst ha; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (show ceGraph.Adj ceV (Sum.inl a) from Ne.symm ha)
    | inr i =>
      fin_cases i
      · exact SimpleGraph.Adj.reachable (show ceGraph.Adj ceV ceW0 by simp [ceGraph, ceAdj])
      · exact (SimpleGraph.Adj.reachable
            (show ceGraph.Adj ceV ceW0 by simp [ceGraph, ceAdj])).trans
          (SimpleGraph.Adj.reachable (show ceGraph.Adj ceW0 ceX0 by simp [ceGraph, ceAdj]))
      · exact (SimpleGraph.Adj.reachable
            (show ceGraph.Adj ceV ceZ0 by simp [ceGraph, ceAdj])).trans
          (SimpleGraph.Adj.reachable (show ceGraph.Adj ceZ0 ceY0 by simp [ceGraph, ceAdj]))
      · exact SimpleGraph.Adj.reachable (show ceGraph.Adj ceV ceZ0 by simp [ceGraph, ceAdj])
  exact (hreach u).symm.trans (hreach v)

private theorem ceGraph_inl_mem_R2 {a : Fin 225} (ha : a ≠ 0) :
    Sum.inl a ∈ reachableByPath ceGraph 2 ceV := by
  rw [mem_reachableByPath]
  let b : Fin 225 := if a = 1 then 2 else 1
  have hb0 : (0 : Fin 225) ≠ b := by
    dsimp only [b]; split_ifs <;> decide
  have hba : b ≠ a := by
    dsimp only [b]
    split_ifs with h1
    · subst h1; decide
    · exact Ne.symm h1
  have h1 : ceGraph.Adj ceV (Sum.inl b) := hb0
  have h2 : ceGraph.Adj (Sum.inl b) (Sum.inl a) := hba
  refine ⟨Walk.cons h1 (Walk.cons h2 Walk.nil), ?_, rfl⟩
  rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
  refine ⟨⟨Walk.IsPath.nil, by simp [hba]⟩, ?_⟩
  simp [hb0, ha.symm]

private theorem ceGraph_x0_mem_R2 : ceX0 ∈ reachableByPath ceGraph 2 ceV := by
  rw [mem_reachableByPath]
  have h1 : ceGraph.Adj ceV ceW0 := by simp [ceGraph, ceAdj]
  have h2 : ceGraph.Adj ceW0 ceX0 := by simp [ceGraph, ceAdj]
  refine ⟨Walk.cons h1 (Walk.cons h2 Walk.nil), ?_, rfl⟩
  rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
  exact ⟨⟨Walk.IsPath.nil, by simp [ceW0, ceX0]⟩, by simp [ceV, ceW0, ceX0]⟩

private theorem ceGraph_sum_degree_gt :
    6 * (2 * 3) ^ 2 * Fintype.card CEVert <
      ∑ u ∈ reachableByPath ceGraph 2 ceV, ceGraph.degree u := by
  let clq : Finset CEVert := (Finset.univ.erase (0 : Fin 225)).image Sum.inl
  have hsub : clq ⊆ reachableByPath ceGraph 2 ceV := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
    exact ceGraph_inl_mem_R2 (Finset.mem_erase.mp ha).1
  have hdeg : ∀ u ∈ clq, 224 ≤ ceGraph.degree u := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨a, _, rfl⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hinj : (Finset.univ.erase a).image (Sum.inl : Fin 225 → CEVert) ⊆
        ceGraph.neighborFinset (Sum.inl a) := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨b, hb, rfl⟩
      exact (ceGraph.mem_neighborFinset _ _).mpr (Ne.symm (Finset.mem_erase.mp hb).1)
    have hcard := Finset.card_le_card hinj
    rw [Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  have hclq_card : clq.card = 224 := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin 225)), Finset.card_univ, Fintype.card_fin]
  have hsum_clq : 224 * 224 ≤ ∑ u ∈ clq, ceGraph.degree u := by
    calc 224 * 224 = ∑ _u ∈ clq, 224 := by rw [Finset.sum_const, smul_eq_mul, hclq_card]
      _ ≤ ∑ u ∈ clq, ceGraph.degree u := Finset.sum_le_sum hdeg
  have hcardV : Fintype.card CEVert = 229 := by simp [CEVert]
  have hmono : ∑ u ∈ clq, ceGraph.degree u ≤
      ∑ u ∈ reachableByPath ceGraph 2 ceV, ceGraph.degree u :=
    Finset.sum_le_sum_of_subset hsub
  omega

private theorem ceX_disjoint_ceY : Disjoint ceX ceY := by
  rw [Finset.disjoint_left]
  intro w hwX hwY
  have hx : isCeX w := (Finset.mem_filter.mp hwX).2
  have hy : isCeY w := (Finset.mem_filter.mp hwY).2
  cases w with
  | inl a => dsimp only [isCeX, isCeY] at hx hy; omega
  | inr j =>
    dsimp only [isCeX, isCeY] at hx hy
    subst hx
    rcases hy with h | h <;> exact absurd h (by decide)

private theorem ceX_subset_R2 : ceX ⊆ reachableByPath ceGraph 2 ceV := by
  intro w hw
  have hx : isCeX w := (Finset.mem_filter.mp hw).2
  cases w with
  | inl a =>
    dsimp only [isCeX] at hx
    exact ceGraph_inl_mem_R2 (fun h => by subst h; simp at hx)
  | inr j =>
    dsimp only [isCeX] at hx
    subst hx
    exact ceGraph_x0_mem_R2

private theorem ceH_isBipartiteWith :
    ceH.IsBipartiteWith (ceX : Set CEVert) (ceY : Set CEVert) := by
  refine ⟨Finset.disjoint_coe.mpr ceX_disjoint_ceY, fun a b h => ?_⟩
  rcases h.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
  · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩

private theorem ceH_card_gt : (2 * 3) ^ 2 * Fintype.card CEVert < ceH.edgeFinset.card := by
  let f : Fin 112 × Fin 112 → ceH.edgeFinset := fun p =>
    ⟨s(Sum.inl ⟨p.1.val + 1, by omega⟩, Sum.inl ⟨p.2.val + 113, by omega⟩), by
      rw [SimpleGraph.mem_edgeFinset]
      refine ⟨show (⟨p.1.val + 1, _⟩ : Fin 225) ≠ ⟨p.2.val + 113, _⟩ by
          intro h; have := congrArg Fin.val h; dsimp at this; omega,
        Or.inl ⟨⟨by dsimp only [isCeX]; omega, by dsimp only [isCeX]; omega⟩,
          by dsimp only [isCeY]; omega⟩⟩⟩
  have hf : Function.Injective f := by
    intro p1 p2 hEq
    have hval := congrArg Subtype.val hEq
    dsimp only [f] at hval
    rw [Sym2.eq_iff] at hval
    rcases hval with ⟨h1, h2⟩ | ⟨h1, _⟩
    · have hv1 := congrArg Fin.val (Sum.inl.inj h1)
      have hv2 := congrArg Fin.val (Sum.inl.inj h2)
      dsimp at hv1 hv2
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · have hv1 := congrArg Fin.val (Sum.inl.inj h1)
      dsimp at hv1
      omega
  have hle : Fintype.card (Fin 112 × Fin 112) ≤ Fintype.card ceH.edgeFinset :=
    Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] at hle
  have hV : Fintype.card CEVert = 229 := by simp [CEVert]
  omega

private theorem ceH_incEdges_y0_card_le : (incEdges ceH.edgeFinset ceY0).card ≤ 1 := by
  have hsub : incEdges ceH.edgeFinset ceY0 ⊆ {s(ceX0, ceY0)} := by
    intro e he
    rcases mem_incEdges.mp he with ⟨heH', hy0e⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : ceH.Adj a b := SimpleGraph.mem_edgeFinset.mp heH'
      have hcheck : ∀ z : CEVert, ceH.Adj ceY0 z → z = ceX0 := by
        intro z hz
        cases z with
        | inl c => simp [ceH, ceGraph, ceAdj] at hz
        | inr j =>
          fin_cases j
          · simp [ceH, ceGraph, ceAdj] at hz
          · rfl
          · simp [ceH, ceGraph, ceAdj] at hz
          · exfalso
            rcases hz.2 with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact absurd h1 (by decide)
            · exact absurd h2 (by decide)
      rcases Sym2.mem_iff.mp hy0e with rfl | rfl
      · rw [hcheck b hab, Sym2.eq_swap]; exact Finset.mem_singleton_self _
      · rw [hcheck a hab.symm]; exact Finset.mem_singleton_self _
  exact (Finset.card_le_card hsub).trans (by simp)

private theorem ceGraph_mem_literalIn_two :
    s(ceX0, ceY0) ∈ literalIn ceGraph ceH ceX ceY 3 2 ceX0 := by
  have hx0X : ceX0 ∈ ceX := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hx1X : ceX1 ∈ ceX := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [isCeX]⟩
  have heH : s(ceX0, ceY0) ∈ ceH.edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset]
    exact ⟨by simp [ceGraph, ceAdj], Or.inl ⟨rfl, Or.inr rfl⟩⟩
  have hout0 : s(ceX0, ceY0) ∈ literalOut ceGraph ceH ceX ceY 3 0 ceX0 := by
    rw [literalOut_zero]
    simp only [hx0X, ↓reduceIte]
    exact mem_incEdges.mpr ⟨heH, Sym2.mem_mk_left _ _⟩
  have hin1 : s(ceX0, ceY0) ∈ literalIn ceGraph ceH ceX ceY 3 1 ceW0 := by
    rw [mem_literalIn_succ]
    refine ⟨ceX0, (ceGraph.mem_neighborFinset _ _).mpr (by simp [ceGraph, ceAdj]),
      ⟨ceX0, hx0X, Walk.nil, Walk.IsPath.nil, rfl, by simp [ceW0, ceX0]⟩, hout0⟩
  have hin1_sub_H : literalIn ceGraph ceH ceX ceY 3 1 ceW0 ⊆ ceH.edgeFinset := by
    intro e he
    rcases (mem_literalIn_succ ceGraph ceH ceX ceY 3).mp he with ⟨w, _, _, hw⟩
    rw [literalOut_zero] at hw
    split_ifs at hw
    · exact incEdges_subset _ _ hw
    · exact absurd hw (Finset.notMem_empty _)
  have hout1 : s(ceX0, ceY0) ∈ literalOut ceGraph ceH ceX ceY 3 1 ceW0 := by
    rw [literalOut_succ]
    have hlt6 : (incEdges (literalIn ceGraph ceH ceX ceY 3 1 ceW0) ceY0).card < (2 * 3) ^ 1 := by
      have hle : (incEdges (literalIn ceGraph ceH ceX ceY 3 1 ceW0) ceY0).card ≤
          (incEdges ceH.edgeFinset ceY0).card :=
        Finset.card_le_card fun e he =>
          mem_incEdges.mpr ⟨hin1_sub_H (mem_incEdges.mp he).1, (mem_incEdges.mp he).2⟩
      have h1 := ceH_incEdges_y0_card_le
      omega
    have hbip1 : IsBipEdgeSet ceX ceY (literalIn ceGraph ceH ceX ceY 3 1 ceW0) := by
      refine ⟨ceX_disjoint_ceY, fun e he => ?_⟩
      have heH' := hin1_sub_H he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : ceH.Adj a b := SimpleGraph.mem_edgeFinset.mp heH'
        rcases ceH_isBipartiteWith.mem_of_adj hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact ⟨a, ha, b, hb, rfl⟩
        · exact ⟨b, hb, a, ha, Sym2.eq_swap⟩
    exact peelBipartite_mem_Facc_of_lt hbip1 hx0X hin1 hlt6
  rw [mem_literalIn_succ]
  have hadj_x1w0 : ceGraph.Adj ceX1 ceW0 := by simp [ceGraph, ceAdj]
  have hpath1 : (Walk.cons hadj_x1w0 Walk.nil).IsPath := by
    rw [Walk.cons_isPath_iff]
    exact ⟨Walk.IsPath.nil, by simp [ceX1, ceW0]⟩
  refine ⟨ceW0, (ceGraph.mem_neighborFinset _ _).mpr (by simp [ceGraph, ceAdj]),
    ⟨ceX1, hx1X, Walk.cons hadj_x1w0 Walk.nil, hpath1, rfl, by simp [ceX0, ceX1, ceW0]⟩, hout1⟩

/-- Disproof of literal Lemma 5 (`lem:path_to_z`, `main.tex:550-552`) under literal Eq. (3)
(`eq:IN_recur`, `main.tex:458`): there exist a connected simple graph `G`, `k = 3`, `ℓ = 2`,
root `v`, dense `R_2(v)` satisfying `∑_{w ∈ R_2(v)} deg(w) > 6 · (2k)^ℓ · n`, and a bipartite
subgraph `H = (X, Y, E_H) ≤ G` with `X ⊆ R_2(v)` and `|E_H| > (2k)^ℓ · n`, together with
`e = s(x0, y0) ∈ literalIn G H X Y 3 2 x0` (`x0 ∈ X`, `y0 ∈ Y`) such that no simple path of
length `2` in `G` has endpoints `x0` and `x0`. -/
theorem counterexample_literal_lemma5 :
    ∃ (G : SimpleGraph CEVert) (_ : DecidableRel G.Adj) (v : CEVert),
      G.Connected ∧
      6 * (2 * 3) ^ 2 * Fintype.card CEVert < ∑ w ∈ reachableByPath G 2 v, G.degree w ∧
      ∃ (H : SimpleGraph CEVert) (_ : DecidableRel H.Adj) (X Y : Finset CEVert),
        H ≤ G ∧ Disjoint X Y ∧ X ⊆ reachableByPath G 2 v ∧
        H.IsBipartiteWith (X : Set CEVert) (Y : Set CEVert) ∧
        (2 * 3) ^ 2 * Fintype.card CEVert < H.edgeFinset.card ∧
        ∃ (i : ℕ) (_ : i ≤ 2) (u x y : CEVert),
          x ∈ X ∧ y ∈ Y ∧ s(x, y) ∈ literalIn G H X Y 3 i u ∧
          ¬ ∃ p : G.Walk x u, p.IsPath ∧ p.length = i ∧
            ∀ j : ℕ, j < i → s(x, y) ∈ incEdges (literalOut G H X Y 3 j (p.getVert j)) y := by
  have hx0X : ceX0 ∈ ceX := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hy0Y : ceY0 ∈ ceY := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩
  refine ⟨ceGraph, inferInstance, ceV, ceGraph_connected, ceGraph_sum_degree_gt,
    ceH, inferInstance, ceX, ceY, fun _ _ h => h.1, ceX_disjoint_ceY, ceX_subset_R2,
    ceH_isBipartiteWith, ceH_card_gt, 2, le_rfl, ceX0, ceX0, ceY0, hx0X, hy0Y,
    ceGraph_mem_literalIn_two, ?_⟩
  rintro ⟨p, hpPath, hplen, _⟩
  cases p with
  | nil => simp at hplen
  | cons hadj q =>
    have hmem : ceX0 ∈ q.support := Walk.end_mem_support q
    exact ((Walk.cons_isPath_iff hadj q).mp hpPath).2 hmem

end Papers.arxiv_2412_11195
