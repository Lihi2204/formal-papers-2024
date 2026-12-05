module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dohun Kim, Minyoung Kim, Sarah Meng Li,
   Michele Mosca, "Improving the Fidelity of CNOT Circuits on NISQ Hardware", arXiv:2405.19891
   (v1), https://arxiv.org/abs/2405.19891. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19891.BenchmarkMetrics
public import Papers.arxiv_2405_19891.PermRowCol

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Noise-Aware Tree Traversals and No-Crossover Lemmas (`NAPermRowCol`)

Formalization of path costs, cheapest-path Steiner tree traversals, and no-crossover lemmas from
Section 4 (`NAPermRowCol`) of Dohun Kim, Minyoung Kim, Sarah Meng Li, and Michele Mosca,
"Improving the Fidelity of CNOT Circuits on NISQ Hardware" (`arXiv:2405.19891v1`), under standard
Lean axioms. Corresponds to `scripts/4-newalgo.tex`. Errata: none.
-/

namespace Papers.arxiv_2405_19891

open SimpleGraph Finset

public section

/-! ### 1. Path and Traversal Cost on Hardware Graphs -/

section PathCost
variable {V : Type*} {G : SimpleGraph V}

/-- Noise-aware fidelity cost of row operations `ops : List (V × V)` at width `n`
(`eqn:cost of path`). -/
noncomputable def rowOpsCost (w : V → V → ℝ) (n : ℕ) (ops : List (V × V)) : ℝ :=
  circuitCost n (ops.map fun p ↦ w p.1 p.2)

lemma rowOpsCost_def (w : V → V → ℝ) (n : ℕ) (ops : List (V × V)) :
    rowOpsCost w n ops = circuitCost n (ops.map fun p ↦ w p.1 p.2) := by rfl
@[simp, grind =] lemma rowOpsCost_nil (w : V → V → ℝ) (n : ℕ) : rowOpsCost w n [] = 0 := by
  simp [rowOpsCost_def]
@[simp] lemma rowOpsCost_cons (w : V → V → ℝ) (n : ℕ) (p : V × V) (ops : List (V × V)) :
    rowOpsCost w n (p :: ops) =
      1 - (1 - alphaFactor n * w p.1 p.2) * (1 - rowOpsCost w n ops) := by
  simp [rowOpsCost_def]
lemma rowOpsCost_append (w : V → V → ℝ) (n : ℕ) (ops₁ ops₂ : List (V × V)) :
    rowOpsCost w n (ops₁ ++ ops₂) =
      1 - (1 - rowOpsCost w n ops₁) * (1 - rowOpsCost w n ops₂) := by
  simp [rowOpsCost_def, circuitCost_append]

/-- Under symmetric edge weights, reversing and swapping endpoints preserves `rowOpsCost`. -/
lemma rowOpsCost_reverse_swap {w : V → V → ℝ} (hsymm : ∀ x y, w x y = w y x) (n : ℕ)
    (ops : List (V × V)) : rowOpsCost w n (ops.reverse.map Prod.swap) = rowOpsCost w n ops := by
  have hmap : (ops.reverse.map Prod.swap).map (fun p : V × V ↦ w p.1 p.2) =
      (ops.map fun p : V × V ↦ w p.1 p.2).reverse := by
    rw [List.map_map, ← List.map_reverse]; exact List.map_congr_left fun p _ ↦ hsymm p.2 p.1
  rw [rowOpsCost_def, rowOpsCost_def, hmap, circuitCost_def, circuitCost_def,
    List.map_reverse, List.prod_reverse]

private lemma circuitCost_lt_one (n : ℕ) (ps : List ℝ) (hps : ∀ p ∈ ps, p < 1 / alphaFactor n) :
    circuitCost n ps < 1 := by
  have hpos : 0 < (ps.map fun p ↦ 1 - alphaFactor n * p).prod := List.prod_pos fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    linarith [(lt_div_iff₀' (alphaFactor_pos n)).mp (hps p hp)]
  rw [circuitCost_def]; linarith

private lemma circuitCost_pos (n : ℕ) {ps : List ℝ} (hne : ps ≠ [])
    (hps : ∀ p ∈ ps, 0 < p ∧ p < 1 / alphaFactor n) : 0 < circuitCost n ps := by
  induction ps with
  | nil => exact absurd rfl hne
  | cons p ps ih =>
    obtain ⟨hp0, hp1⟩ := hps p List.mem_cons_self
    have hap0 := mul_pos (alphaFactor_pos n) hp0
    have hap1 := (lt_div_iff₀' (alphaFactor_pos n)).mp hp1
    rw [circuitCost_cons]; rcases eq_or_ne ps [] with rfl | hps_ne
    · simp [hap0]
    · have := ih hps_ne fun q hq ↦ hps q (List.mem_cons_of_mem p hq)
      have := circuitCost_lt_one n ps fun q hq ↦ (hps q (List.mem_cons_of_mem p hq)).2
      nlinarith

private lemma prod_sublist_ge {ps₁ ps₂ : List ℝ} (hsub : ps₁.Sublist ps₂)
    (hps₂ : ∀ p ∈ ps₂, 0 ≤ p ∧ p ≤ 1) : ps₂.prod ≤ ps₁.prod := by
  induction hsub with
  | slnil => rfl
  | @cons _ l₂ a _ ih =>
    have ha := hps₂ a List.mem_cons_self
    have h0 : 0 ≤ l₂.prod := List.prod_nonneg fun p hp ↦ (hps₂ p (List.mem_cons_of_mem a hp)).1
    simpa [List.prod_cons] using (mul_le_mul_of_nonneg_right ha.2 h0).trans
      (by simpa using ih fun p hp ↦ hps₂ p (List.mem_cons_of_mem a hp))
  | @cons_cons _ _ a _ ih =>
    simpa [List.prod_cons] using mul_le_mul_of_nonneg_left
      (ih fun p hp ↦ hps₂ p (List.mem_cons_of_mem a hp)) (hps₂ a List.mem_cons_self).1

/-- Ordered list of directed edges `(u, v)` traversed along a graph walk `W : G.Walk u v`. -/
def walkDirEdges {G : SimpleGraph V} : ∀ {u v : V}, G.Walk u v → List (V × V)
  | _, _, .nil => []
  | u, _, @Walk.cons _ _ _ b _ _ p => (u, b) :: walkDirEdges p

@[simp, grind =] lemma walkDirEdges_nil (u : V) :
    walkDirEdges (Walk.nil : G.Walk u u) = [] := by rfl
@[simp, grind =] lemma walkDirEdges_cons {u b v : V} (h : G.Adj u b) (p : G.Walk b v) :
    walkDirEdges (Walk.cons h p) = (u, b) :: walkDirEdges p := by rfl
@[simp] lemma walkDirEdges_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    walkDirEdges (p.append q) = walkDirEdges p ++ walkDirEdges q := by
  induction p with | nil => rfl | cons _ _ ih => simp [ih]

private lemma walkDirEdges_length {u v : V} (p : G.Walk u v) :
    (walkDirEdges p).length = p.length := by
  induction p with | nil => rfl | cons _ _ ih => simp [ih]

lemma walkDirEdges_reverse {u v : V} (p : G.Walk u v) :
    walkDirEdges p.reverse = (walkDirEdges p).reverse.map Prod.swap := by
  suffices ∀ {w : V} (q : G.Walk u w), walkDirEdges (Walk.reverseAux p q) =
      (walkDirEdges p).reverse.map Prod.swap ++ walkDirEdges q by
    simpa [Walk.reverse] using this .nil
  intro w q; induction p generalizing w with
  | nil => simp [Walk.reverseAux]
  | cons _ _ ih => simp [Walk.reverseAux, ih, List.map_append, List.append_assoc]

lemma adj_of_mem_walkDirEdges {u v : V} {p : G.Walk u v} {e : V × V}
    (he : e ∈ walkDirEdges p) : G.Adj e.1 e.2 := by
  induction p with
  | nil => simp at he
  | cons h _ ih => exact (List.mem_cons.mp he).elim (· ▸ h) ih

private lemma exists_walk_decomp_of_mem_walkDirEdges {u v a b : V} {p : G.Walk u v}
    (he : (a, b) ∈ walkDirEdges p) :
    ∃ (p₁ : G.Walk u a) (p₂ : G.Walk b v),
      G.Adj a b ∧ walkDirEdges p = walkDirEdges p₁ ++ (a, b) :: walkDirEdges p₂ := by
  induction p with
  | nil => simp at he
  | cons h p ih =>
    rcases List.mem_cons.mp he with heq | hmem
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨.nil, p, h, rfl⟩
    · rcases ih hmem with ⟨p₁, p₂, hadj, hdec⟩
      exact ⟨Walk.cons h p₁, p₂, hadj, by simp [hdec]⟩

private lemma walkDirEdges_bypass_sublist [DecidableEq V] {u v : V} (p : G.Walk u v) :
    (walkDirEdges p.bypass).Sublist (walkDirEdges p) := by
  induction p with
  | nil => simp [Walk.bypass]
  | cons _ p ih =>
    simp only [Walk.bypass]; split_ifs with hmem
    · have hspec := congrArg walkDirEdges (p.bypass.take_spec hmem)
      rw [walkDirEdges_append] at hspec
      have hdrop : (walkDirEdges (p.bypass.dropUntil _ hmem)).Sublist (walkDirEdges p.bypass) := by
        rw [← hspec]; exact List.sublist_append_right _ _
      exact (hdrop.trans ih).cons _
    · exact ih.cons_cons _

/-- Projected row-operation sequence on `V` induced by a walk `W` in a subgraph `T`. -/
def walkRowOps (T : G.Subgraph) {u v : T.verts} (W : T.coe.Walk u v) : List (V × V) :=
  (walkDirEdges W).map fun p ↦ (p.1.1, p.2.1)

lemma walkRowOps_def (T : G.Subgraph) {u v : T.verts} (W : T.coe.Walk u v) :
    walkRowOps T W = (walkDirEdges W).map fun p ↦ (p.1.1, p.2.1) := by rfl
@[simp] lemma walkRowOps_nil (T : G.Subgraph) (u : T.verts) :
    walkRowOps T (Walk.nil : T.coe.Walk u u) = [] := by rfl
@[simp] lemma walkRowOps_cons (T : G.Subgraph) {u b v : T.verts} (h : T.coe.Adj u b)
    (p : T.coe.Walk b v) : walkRowOps T (Walk.cons h p) = (u.1, b.1) :: walkRowOps T p := by rfl
@[simp] lemma walkRowOps_append (T : G.Subgraph) {u v w : T.verts} (p : T.coe.Walk u v)
    (q : T.coe.Walk v w) : walkRowOps T (p.append q) = walkRowOps T p ++ walkRowOps T q := by
  simp [walkRowOps_def]

private lemma adj_of_mem_walkRowOps (T : G.Subgraph) {u v : T.verts} {W : T.coe.Walk u v}
    {p : V × V} (hp : p ∈ walkRowOps T W) : T.Adj p.1 p.2 := by
  rw [walkRowOps_def, List.mem_map] at hp; rcases hp with ⟨e, he, rfl⟩
  exact adj_of_mem_walkDirEdges he

/-- Unique simple-path row-operation sequence from `u` to `v` in a tree subgraph `T`. -/
noncomputable def treePathOps (T : G.Subgraph) (hT : T.coe.IsTree) (u v : T.verts) :
    List (V × V) := walkRowOps T (hT.uniquePath u v)

lemma treePathOps_def (T : G.Subgraph) (hT : T.coe.IsTree) (u v : T.verts) :
    treePathOps T hT u v = walkRowOps T (hT.uniquePath u v) := by rfl
@[simp] lemma treePathOps_self (T : G.Subgraph) (hT : T.coe.IsTree) (u : T.verts) :
    treePathOps T hT u u = [] := by simp [treePathOps_def]

/-- Every row operation in `treePathOps T hT u v` acts along an edge of `T` (hence of `G`). -/
theorem treePathOps_allowed (T : G.Subgraph) (hT : T.coe.IsTree) (u v : T.verts) :
    IsAllowedRowOps G (treePathOps T hT u v) := by
  rw [isAllowedRowOps_iff]; exact fun _ hp ↦ T.adj_sub (adj_of_mem_walkRowOps T hp)

lemma treePathOps_adj_sub (T : G.Subgraph) (hT : T.coe.IsTree) {u v : T.verts} {p : V × V}
    (hp : p ∈ treePathOps T hT u v) : T.Adj p.1 p.2 := adj_of_mem_walkRowOps T hp

lemma treePathOps_reverse_swap (T : G.Subgraph) (hT : T.coe.IsTree) (u v : T.verts) :
    (treePathOps T hT u v).reverse.map Prod.swap = treePathOps T hT v u := by
  rw [treePathOps_def, treePathOps_def, ← hT.uniquePath_reverse u v, walkRowOps_def,
    walkRowOps_def, walkDirEdges_reverse, ← List.map_reverse, List.map_map, List.map_map]; rfl

/-- Symmetry of tree-path cost under symmetric weights. -/
theorem treePathOps_symm_cost {w : V → V → ℝ} (hsymm : ∀ x y, w x y = w y x) (n : ℕ)
    (T : G.Subgraph) (hT : T.coe.IsTree) (u v : T.verts) :
    rowOpsCost w n (treePathOps T hT u v) = rowOpsCost w n (treePathOps T hT v u) := by
  rw [← treePathOps_reverse_swap T hT u v, rowOpsCost_reverse_swap hsymm]

/-- Shortest-walk optimality in `T`: `treePathOps T hT u v` has cost ≤ any walk `W`. -/
theorem rowOpsCost_treePathOps_le_walkRowOps {w : V → V → ℝ} {n : ℕ} (T : G.Subgraph)
    (hT : T.coe.IsTree) {u v : T.verts} (W : T.coe.Walk u v)
    (hw : ∀ x y, T.Adj x y → 0 ≤ w x y ∧ w x y ≤ 1 / alphaFactor n) :
    rowOpsCost w n (treePathOps T hT u v) ≤ rowOpsCost w n (walkRowOps T W) := by
  classical
  have hsub : ((treePathOps T hT u v).map fun p ↦ w p.1 p.2).Sublist
      ((walkRowOps T W).map fun p ↦ w p.1 p.2) := by
    rw [treePathOps_def, ← hT.uniquePath_eq_of_isPath (Walk.bypass_isPath W), walkRowOps_def,
      walkRowOps_def]; exact ((walkDirEdges_bypass_sublist W).map _).map _
  rw [rowOpsCost_def, rowOpsCost_def, circuitCost_def, circuitCost_def]
  have hge := prod_sublist_ge (hsub.map fun p ↦ 1 - alphaFactor n * p) fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    have ha := alphaFactor_pos n; have hq' := hw q.1 q.2 (adj_of_mem_walkRowOps T hq)
    exact ⟨by linarith [(le_div_iff₀' ha).mp hq'.2], by linarith [mul_nonneg ha.le hq'.1]⟩
  linarith

private lemma uniquePath_snoc_treeParent {T : G.Subgraph} (hT : T.coe.IsTree) {o v : T.verts}
    (hv : v ≠ o) : hT.uniquePath o v =
      (hT.uniquePath o (hT.treeParent o v)).append (Walk.cons (hT.adj_treeParent hv) .nil) := by
  have hp := (hT.isAncestor_def o (hT.treeParent o v) v).mp (hT.treeParent_isAncestor hv)
  have h1 : (Walk.cons (hT.adj_treeParent hv) .nil).IsPath :=
    Walk.IsPath.cons Walk.IsPath.nil (by simp [(hT.isChild_treeParent hv).ne])
  rw [← hT.uniquePath_append_of_mem_support hp, ← hT.uniquePath_eq_of_isPath h1]

private lemma mem_treePathOps_iff (T : G.Subgraph) (hT : T.coe.IsTree) (o v : T.verts)
    (e : V × V) : e ∈ treePathOps T hT o v ↔ ∃ y : T.verts,
      y ∈ (hT.uniquePath o v).support ∧ y ≠ o ∧ e = ((hT.treeParent o y).1, y.1) := by
  suffices ∀ k : ℕ, ∀ w : T.verts, T.coe.vertexLength o w = k → (e ∈ treePathOps T hT o w ↔
      ∃ y : T.verts, y ∈ (hT.uniquePath o w).support ∧ y ≠ o ∧
        e = ((hT.treeParent o y).1, y.1)) from this _ v rfl
  intro k; induction k with
  | zero => intro w hk; obtain rfl := hT.vertexLength_eq_zero_iff.mp hk; simp
  | succ k ih =>
    intro w hk
    have hwo : w ≠ o := fun h ↦ by rw [h, SimpleGraph.vertexLength_self] at hk; omega
    have hsnoc := uniquePath_snoc_treeParent hT hwo
    have hops : treePathOps T hT o w =
        treePathOps T hT o (hT.treeParent o w) ++ [((hT.treeParent o w).1, w.1)] := by
      rw [treePathOps_def, hsnoc, walkRowOps_append, walkRowOps_cons, walkRowOps_nil,
        ← treePathOps_def]
    have hsupp : ∀ y : T.verts, y ∈ (hT.uniquePath o w).support ↔
        y ∈ (hT.uniquePath o (hT.treeParent o w)).support ∨ y = w := fun y ↦ by
      rw [hsnoc, Walk.support_append]; simp
    have hlen := hT.vertexLength_treeParent_add_one hwo
    rw [hops, List.mem_append, List.mem_singleton, ih (hT.treeParent o w) (by omega)]
    exact ⟨fun h ↦ h.elim (fun ⟨y, hy, hyo, he⟩ ↦ ⟨y, (hsupp y).mpr (.inl hy), hyo, he⟩)
        (fun h ↦ ⟨w, (hsupp w).mpr (.inr rfl), hwo, h⟩),
      fun ⟨y, hy, hyo, he⟩ ↦ (hsupp y).mp hy |>.elim (fun hp ↦ .inl ⟨y, hp, hyo, he⟩)
        (fun h ↦ .inr (h ▸ he))⟩

end PathCost

/-! ### 2. First Traversal of Column Reduction and No-Crossover Lemma -/

section ColumnFirstTraversal
variable {V W : Type*}

/-- `t ∈ S₀` achieves the minimum `rowOpsCost` from `S₀` to `v` in tree `T`. -/
def IsCheapestColPath (w : V → V → ℝ) (n : ℕ) {G : SimpleGraph V} (S₀ : Finset V)
    (T : G.Subgraph) (hT : T.coe.IsTree) (t v : T.verts) : Prop :=
  t.1 ∈ S₀ ∧ ∀ u : T.verts, u.1 ∈ S₀ →
    rowOpsCost w n (treePathOps T hT t v) ≤ rowOpsCost w n (treePathOps T hT u v)

lemma isCheapestColPath_def (w : V → V → ℝ) (n : ℕ) {G : SimpleGraph V} (S₀ : Finset V)
    (T : G.Subgraph) (hT : T.coe.IsTree) (t v : T.verts) :
    IsCheapestColPath w n S₀ T hT t v = (t.1 ∈ S₀ ∧ ∀ u : T.verts, u.1 ∈ S₀ →
      rowOpsCost w n (treePathOps T hT t v) ≤ rowOpsCost w n (treePathOps T hT u v)) := by rfl

@[simp, grind =] lemma isCheapestColPath_iff {w : V → V → ℝ} {n : ℕ} {G : SimpleGraph V}
    {S₀ : Finset V} {T : G.Subgraph} {hT : T.coe.IsTree} {t v : T.verts} :
    IsCheapestColPath w n S₀ T hT t v ↔ t.1 ∈ S₀ ∧ ∀ u : T.verts, u.1 ∈ S₀ →
      rowOpsCost w n (treePathOps T hT t v) ≤ rowOpsCost w n (treePathOps T hT u v) := by rfl

/-- Two directed row-operation paths cross over on `{a, b}` (`(a, b) ∈ ops₀` and
`(b, a) ∈ ops₁`). -/
def PathsCrossOverOn (ops₀ ops₁ : List (V × V)) (a b : V) : Prop := (a, b) ∈ ops₀ ∧ (b, a) ∈ ops₁

lemma pathsCrossOverOn_def (ops₀ ops₁ : List (V × V)) (a b : V) :
    PathsCrossOverOn ops₀ ops₁ a b = ((a, b) ∈ ops₀ ∧ (b, a) ∈ ops₁) := by rfl
@[simp, grind =] lemma pathsCrossOverOn_iff {ops₀ ops₁ : List (V × V)} {a b : V} :
    PathsCrossOverOn ops₀ ops₁ a b ↔ (a, b) ∈ ops₀ ∧ (b, a) ∈ ops₁ := by rfl

private lemma walkDirEdges_mem_coe {G : SimpleGraph V} {T : G.Subgraph} {u v : T.verts}
    {W : T.coe.Walk u v} {a b : V} (hab : (a, b) ∈ walkRowOps T W) :
    ∃ ha : a ∈ T.verts, ∃ hb : b ∈ T.verts, (⟨a, ha⟩, ⟨b, hb⟩) ∈ walkDirEdges W := by
  rw [walkRowOps_def, List.mem_map] at hab
  rcases hab with ⟨⟨⟨x, hx'⟩, ⟨y, hy'⟩⟩, hxy, heq⟩
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨hx', hy', hxy⟩

private lemma rowOpsCost_le_of_append_le {w : V → V → ℝ} {n : ℕ} {ops₁ ops₂ tail : List (V × V)}
    (hle : rowOpsCost w n (ops₁ ++ tail) ≤ rowOpsCost w n (ops₂ ++ tail))
    (htail : 0 < 1 - rowOpsCost w n tail) : rowOpsCost w n ops₁ ≤ rowOpsCost w n ops₂ := by
  rw [rowOpsCost_append, rowOpsCost_append] at hle
  linarith [le_of_mul_le_mul_right (by linarith :
    (1 - rowOpsCost w n ops₂) * (1 - rowOpsCost w n tail) ≤
      (1 - rowOpsCost w n ops₁) * (1 - rowOpsCost w n tail)) htail]

/-- General graph-walk no-crossover lemma for first traversal of column reduction
(`lem: first traverse column reduc`, `fig:column reduction first traversal`):
for any weighted graph `G` (without requiring `T₀` to be a tree) with symmetric edge weights
satisfying `0 < w(e) < 1 / α(n)` on `T₀`, two walks `w₀` from `t₀` to `a` and `w₁` from `t₁` to
`b` cannot be extended across `(a, b)` into mutually optimal paths `ℓ₀ = w₀ ++ [(a, b)]` and
`ℓ₁ = w₁ ++ [(b, a)]`. -/
theorem no_crossover_walk_col {G : HardwareGraph V} {n : ℕ}
    (hsymm : ∀ x y, G.weight x y = G.weight y x)
    (hw : ∀ x y, G.graph.Adj x y → 0 < G.weight x y ∧ G.weight x y < 1 / alphaFactor n)
    {T₀ : G.graph.Subgraph} {t₀ t₁ a b : T₀.verts}
    (w₀ : T₀.coe.Walk t₀ a) (w₁ : T₀.coe.Walk t₁ b) (hab : T₀.Adj a.1 b.1)
    (h₀ : rowOpsCost G.weight n (walkRowOps T₀ w₀ ++ [(a.1, b.1)]) ≤
      rowOpsCost G.weight n (walkRowOps T₀ w₁))
    (h₁ : rowOpsCost G.weight n (walkRowOps T₀ w₁ ++ [(b.1, a.1)]) ≤
      rowOpsCost G.weight n (walkRowOps T₀ w₀)) : False := by
  have hwt_lt : ∀ {x y : T₀.verts} (W : T₀.coe.Walk x y),
      ∀ p ∈ (walkRowOps T₀ W).map fun e ↦ G.weight e.1 e.2, p < 1 / alphaFactor n := by
    intro _ _ W _ hp; rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
    exact (hw e.1 e.2 (T₀.adj_sub (adj_of_mem_walkRowOps T₀ he))).2
  rw [rowOpsCost_def, rowOpsCost_def, List.map_append, List.map_cons, List.map_nil] at h₀ h₁
  rw [hsymm b.1 a.1] at h₁
  exact not_circuitCost_snoc_le_and_le n _ _ (hwt_lt w₀) (hwt_lt w₁)
    (hw a.1 b.1 (T₀.adj_sub hab)).1 ⟨h₀, h₁⟩

/-- No-crossover lemma for first traversal of column reduction on a Steiner tree
(`lem: first traverse column reduc`). -/
theorem no_crossover_first_traverse_col {G : HardwareGraph V} {n : ℕ}
    (hsymm : ∀ x y, G.weight x y = G.weight y x)
    (hw : ∀ x y, G.graph.Adj x y → 0 < G.weight x y ∧ G.weight x y < 1 / alphaFactor n)
    {S₀ : Finset V} {T₀ : G.graph.Subgraph} (hT₀ : IsSteinerTreeSolution G.graph (S₀ : Set V) T₀)
    {t₀ v₀ t₁ v₁ : T₀.verts} (ht₀ : IsCheapestColPath G.weight n S₀ T₀ hT₀.isTree t₀ v₀)
    (ht₁ : IsCheapestColPath G.weight n S₀ T₀ hT₀.isTree t₁ v₁) (a b : V) :
    ¬ PathsCrossOverOn (treePathOps T₀ hT₀.isTree t₀ v₀)
        (treePathOps T₀ hT₀.isTree t₁ v₁) a b := by
  rintro ⟨hab₀, hba₁⟩
  have hT_wt : ∀ x y, T₀.Adj x y → 0 ≤ G.weight x y ∧ G.weight x y ≤ 1 / alphaFactor n :=
    fun x y hxy ↦ ⟨(hw x y (T₀.adj_sub hxy)).1.le, (hw x y (T₀.adj_sub hxy)).2.le⟩
  obtain ⟨_, _, he₀⟩ := walkDirEdges_mem_coe hab₀; obtain ⟨_, _, he₁⟩ := walkDirEdges_mem_coe hba₁
  obtain ⟨p₀, u₀, hadj_ab, hdec₀⟩ := exists_walk_decomp_of_mem_walkDirEdges he₀
  obtain ⟨p₁, u₁, _, hdec₁⟩ := exists_walk_decomp_of_mem_walkDirEdges he₁
  have hwt_lt : ∀ {x y : T₀.verts} (W : T₀.coe.Walk x y),
      ∀ p ∈ (walkRowOps T₀ W).map fun e ↦ G.weight e.1 e.2, p < 1 / alphaFactor n := by
    intro _ _ W _ hp; rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
    exact (hw e.1 e.2 (T₀.adj_sub (adj_of_mem_walkRowOps T₀ he))).2
  have hstep : ∀ {x₀ x₁ y₀ a₀ b₀ : T₀.verts} {q : V × V} (pre : T₀.coe.Walk x₀ a₀)
      (post : T₀.coe.Walk b₀ y₀) (alt : T₀.coe.Walk x₁ b₀),
      walkDirEdges (hT₀.isTree.uniquePath x₀ y₀) =
        walkDirEdges pre ++ (a₀, b₀) :: walkDirEdges post → (a₀.1, b₀.1) = q →
      IsCheapestColPath G.weight n S₀ T₀ hT₀.isTree x₀ y₀ → x₁.1 ∈ S₀ →
      rowOpsCost G.weight n (walkRowOps T₀ pre ++ [q]) ≤
        rowOpsCost G.weight n (walkRowOps T₀ alt) := by
    intro x₀ x₁ y₀ a₀ b₀ q pre post alt hdec hq hch hx₁
    have hp : treePathOps T₀ hT₀.isTree x₀ y₀ =
        (walkRowOps T₀ pre ++ [q]) ++ walkRowOps T₀ post := by
      rw [treePathOps_def, walkRowOps_def, hdec, List.map_append, List.map_cons,
        ← walkRowOps_def, ← walkRowOps_def, List.append_assoc, hq]; rfl
    have hlt1 : rowOpsCost G.weight n (walkRowOps T₀ post) < 1 := by
      rw [rowOpsCost_def]; exact circuitCost_lt_one n _ (hwt_lt post)
    refine rowOpsCost_le_of_append_le (tail := walkRowOps T₀ post) ?_ (by linarith)
    calc rowOpsCost G.weight n ((walkRowOps T₀ pre ++ [q]) ++ walkRowOps T₀ post)
        = rowOpsCost G.weight n (treePathOps T₀ hT₀.isTree x₀ y₀) := by rw [hp]
      _ ≤ rowOpsCost G.weight n (treePathOps T₀ hT₀.isTree x₁ y₀) := hch.2 x₁ hx₁
      _ ≤ rowOpsCost G.weight n (walkRowOps T₀ (alt.append post)) :=
          rowOpsCost_treePathOps_le_walkRowOps T₀ hT₀.isTree (alt.append post) hT_wt
      _ = rowOpsCost G.weight n (walkRowOps T₀ alt ++ walkRowOps T₀ post) := by
          rw [walkRowOps_append]
  have hsnoc₀ := hstep p₀ u₀ p₁ hdec₀ rfl ht₀ ht₁.1
  have hsnoc₁ := hstep p₁ u₁ p₀ hdec₁ rfl ht₁ ht₀.1
  rw [rowOpsCost_def, rowOpsCost_def, List.map_append, List.map_cons, List.map_nil]
    at hsnoc₀ hsnoc₁
  rw [hsymm b a] at hsnoc₁
  exact not_circuitCost_snoc_le_and_le n _ _ (hwt_lt p₀) (hwt_lt p₁)
    (hw a b (T₀.adj_sub hadj_ab)).1 ⟨hsnoc₀, hsnoc₁⟩

private noncomputable def vertexRank [Fintype V] : V ↪ ℕ :=
  (Fintype.equivFin V).toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩

private lemma existsUnique_lex_min [Fintype V] {G : SimpleGraph V} {T : G.Subgraph}
    {S : Finset V} (hS_ne : S.Nonempty) (hsub : (S : Set V) ⊆ T.verts) (cost : T.verts → ℝ) :
    ∃! t : T.verts, t.1 ∈ S ∧ (∀ u : T.verts, u.1 ∈ S → cost t ≤ cost u) ∧
      (∀ u : T.verts, u.1 ∈ S → cost u ≤ cost t → vertexRank t.1 ≤ vertexRank u.1) := by
  classical
  let U : Finset T.verts := Finset.univ.filter fun u ↦ u.1 ∈ S
  have hU_ne : U.Nonempty := let ⟨x, hx⟩ := hS_ne; ⟨⟨x, hsub hx⟩, by simp [U, hx]⟩
  obtain ⟨t₀, ht₀U, ht₀min⟩ := U.exists_min_image cost hU_ne
  obtain ⟨t, ht_mem, htrank⟩ := (U.filter fun u ↦ ∀ u' ∈ U, cost u ≤ cost u').exists_min_image
    (fun u : T.verts ↦ vertexRank u.1) ⟨t₀, Finset.mem_filter.mpr ⟨ht₀U, ht₀min⟩⟩
  rcases Finset.mem_filter.mp ht_mem with ⟨htU, htmin⟩
  refine ⟨t, ⟨(Finset.mem_filter.mp htU).2, fun u hu ↦ htmin u (by simp [U, hu]),
    fun u hu hle ↦ htrank u (Finset.mem_filter.mpr ⟨by simp [U, hu],
      fun u' hu' ↦ hle.trans (htmin u' hu')⟩)⟩, ?_⟩
  rintro t' ⟨ht'S, ht'min, ht'rank⟩
  have hcost_eq : cost t = cost t' :=
    le_antisymm (htmin t' (by simp [U, ht'S])) (ht'min t (Finset.mem_filter.mp htU).2)
  exact Subtype.ext (vertexRank.injective (le_antisymm
    (ht'rank t (Finset.mem_filter.mp htU).2 hcost_eq.le) (htrank t' (Finset.mem_filter.mpr
      ⟨by simp [U, ht'S], fun u' hu' ↦ ht'min u' (Finset.mem_filter.mp hu').2⟩))))

private noncomputable def lexMinTerminal [Fintype V] {G : SimpleGraph V} (S : Finset V)
    (T : G.Subgraph) (cost : T.verts → ℝ) (v : T.verts) : T.verts := by
  classical exact if h : S.Nonempty ∧ (S : Set V) ⊆ T.verts then
    (existsUnique_lex_min h.1 h.2 cost).choose else v

private lemma lexMinTerminal_spec [Fintype V] {G : SimpleGraph V} {S : Finset V} {T : G.Subgraph}
    (hS_ne : S.Nonempty) (hsub : (S : Set V) ⊆ T.verts) (cost : T.verts → ℝ) (v : T.verts) :
    let t := lexMinTerminal S T cost v
    t.1 ∈ S ∧ (∀ u : T.verts, u.1 ∈ S → cost t ≤ cost u) ∧
      (∀ u : T.verts, u.1 ∈ S → cost u ≤ cost t → vertexRank t.1 ≤ vertexRank u.1) := by
  dsimp only [lexMinTerminal]; split_ifs with h
  · exact (existsUnique_lex_min h.1 h.2 cost).choose_spec.1
  · exact absurd ⟨hS_ne, hsub⟩ h

/-- Deterministic optimal terminal in `S₀` with the cheapest path to `v` in `T`. -/
noncomputable def optColTerminal [Fintype V] (w : V → V → ℝ) (n : ℕ) {G : SimpleGraph V}
    (S₀ : Finset V) (T : G.Subgraph) (hT : T.coe.IsTree) (v : T.verts) : T.verts :=
  lexMinTerminal S₀ T (fun u ↦ rowOpsCost w n (treePathOps T hT u v)) v

private lemma optColTerminal_spec [Fintype V] (w : V → V → ℝ) (n : ℕ) {G : SimpleGraph V}
    {S₀ : Finset V} {T : G.Subgraph} (hT : T.coe.IsTree) (hS_ne : S₀.Nonempty)
    (hsub : (S₀ : Set V) ⊆ T.verts) (v : T.verts) :
    let t := optColTerminal w n S₀ T hT v
    t.1 ∈ S₀ ∧ (∀ u : T.verts, u.1 ∈ S₀ →
      rowOpsCost w n (treePathOps T hT t v) ≤ rowOpsCost w n (treePathOps T hT u v)) ∧
      (∀ u : T.verts, u.1 ∈ S₀ →
        rowOpsCost w n (treePathOps T hT u v) ≤ rowOpsCost w n (treePathOps T hT t v) →
          vertexRank t.1 ≤ vertexRank u.1) := lexMinTerminal_spec hS_ne hsub _ v

/-- `optColTerminal` achieves `IsCheapestColPath`. -/
theorem optColTerminal_isCheapestColPath [Fintype V] (w : V → V → ℝ) (n : ℕ) {G : SimpleGraph V}
    {S₀ : Finset V} {T : G.Subgraph} (hT : T.coe.IsTree) (hS_ne : S₀.Nonempty)
    (hsub : (S₀ : Set V) ⊆ T.verts) (v : T.verts) :
    IsCheapestColPath w n S₀ T hT (optColTerminal w n S₀ T hT v) v :=
  let h := optColTerminal_spec w n hT hS_ne hsub v; ⟨h.1, h.2.1⟩

private lemma optColTerminal_eq_self_of_mem [Fintype V] {w : V → V → ℝ} {n : ℕ}
    {G : SimpleGraph V} {S₀ : Finset V} {T : G.Subgraph} (hT : T.coe.IsTree)
    (hsub : (S₀ : Set V) ⊆ T.verts) (hw : ∀ x y, T.Adj x y → 0 < w x y ∧ w x y < 1 / alphaFactor n)
    {v : T.verts} (hv : v.1 ∈ S₀) : optColTerminal w n S₀ T hT v = v := by
  by_contra hne
  have hle := (optColTerminal_spec w n hT ⟨v.1, hv⟩ hsub v).2.1 v hv
  rw [treePathOps_self, rowOpsCost_nil] at hle
  set t := optColTerminal w n S₀ T hT v
  have hmap_ne : ((treePathOps T hT t v).map fun p ↦ w p.1 p.2) ≠ [] := fun h ↦ by
    have hlen : 0 < (hT.uniquePath t v).length := by
      rw [hT.uniquePath_length_eq_dist]; exact hT.connected.pos_dist_of_ne hne
    have h0 : ((treePathOps T hT t v).map fun p ↦ w p.1 p.2).length = 0 := by rw [h]; rfl
    rw [List.length_map, treePathOps_def, walkRowOps_def, List.length_map,
      walkDirEdges_length] at h0; omega
  have hpos := circuitCost_pos n hmap_ne fun p hp ↦ by
    rcases List.mem_map.mp hp with ⟨e, he, rfl⟩; exact hw e.1 e.2 (treePathOps_adj_sub T hT he)
  rw [rowOpsCost_def] at hle; linarith

private lemma optColTerminal_eq_of_mem_uniquePath [Fintype V] {w : V → V → ℝ} {n : ℕ}
    {G : SimpleGraph V} {S₀ : Finset V} {T : G.Subgraph} (hT : T.coe.IsTree)
    (hS_ne : S₀.Nonempty) (hsub : (S₀ : Set V) ⊆ T.verts)
    (hw : ∀ x y, T.Adj x y → 0 < w x y ∧ w x y < 1 / alphaFactor n)
    {v y : T.verts} (hy : y ∈ (hT.uniquePath (optColTerminal w n S₀ T hT v) v).support) :
    optColTerminal w n S₀ T hT y = optColTerminal w n S₀ T hT v := by
  set u₂ := optColTerminal w n S₀ T hT v; set u₁ := optColTerminal w n S₀ T hT y
  obtain ⟨hu₂S, hu₂min, hu₂rank⟩ := optColTerminal_spec w n hT hS_ne hsub v
  obtain ⟨hu₁S, hu₁min, hu₁rank⟩ := optColTerminal_spec w n hT hS_ne hsub y
  have hT_wt : ∀ x z, T.Adj x z → 0 ≤ w x z ∧ w x z ≤ 1 / alphaFactor n :=
    fun x z hxz ↦ ⟨(hw x z hxz).1.le, (hw x z hxz).2.le⟩
  have hsplit : treePathOps T hT u₂ v = treePathOps T hT u₂ y ++ treePathOps T hT y v := by
    rw [treePathOps_def, ← hT.uniquePath_append_of_mem_support hy, walkRowOps_append]; rfl
  have hu₁v_le : rowOpsCost w n (treePathOps T hT u₁ v) ≤
      rowOpsCost w n (treePathOps T hT u₁ y ++ treePathOps T hT y v) := by
    simpa [walkRowOps_append, treePathOps_def] using rowOpsCost_treePathOps_le_walkRowOps T hT
      ((hT.uniquePath u₁ y).append (hT.uniquePath y v)) hT_wt
  have hy_lt : 0 < 1 - rowOpsCost w n (treePathOps T hT y v) := by
    have hlt := circuitCost_lt_one n ((treePathOps T hT y v).map fun p ↦ w p.1 p.2) fun p hp ↦ by
      rcases List.mem_map.mp hp with ⟨e, he, rfl⟩; exact (hw _ _ (treePathOps_adj_sub T hT he)).2
    rw [rowOpsCost_def]; linarith
  have hu₂y_le : rowOpsCost w n (treePathOps T hT u₂ y) ≤
      rowOpsCost w n (treePathOps T hT u₁ y) :=
    rowOpsCost_le_of_append_le (by rw [← hsplit]; exact (hu₂min u₁ hu₁S).trans hu₁v_le) hy_lt
  have hu₁v_le_u₂v : rowOpsCost w n (treePathOps T hT u₁ v) ≤
      rowOpsCost w n (treePathOps T hT u₂ v) := by
    rw [hsplit, rowOpsCost_append]; rw [rowOpsCost_append, le_antisymm (hu₁min u₂ hu₂S) hu₂y_le]
      at hu₁v_le; exact hu₁v_le
  exact Subtype.ext (vertexRank.injective (le_antisymm (hu₁rank u₂ hu₂S hu₂y_le)
    (hu₂rank u₁ hu₁S hu₁v_le_u₂v)))

private noncomputable def forestAscList [Fintype V] {G : SimpleGraph V} (T : G.Subgraph)
    (S : Finset V) (opt : T.verts → T.verts) : List T.verts := by
  classical
  exact List.mergeSort
    (le := fun u v ↦ decide (T.coe.vertexLength (opt u) u ≤ T.coe.vertexLength (opt v) v))
    (Finset.univ.filter fun v : T.verts ↦ v.1 ∉ S).toList

@[simp] private lemma mem_forestAscList [Fintype V] {G : SimpleGraph V} {T : G.Subgraph}
    {S : Finset V} {opt : T.verts → T.verts} {v : T.verts} :
    v ∈ forestAscList T S opt ↔ v.1 ∉ S := by
  classical
  rw [forestAscList, (List.mergeSort_perm _ _).mem_iff, Finset.mem_toList]
  simp

private lemma forest_asc_props [Fintype V] {G : SimpleGraph V} {S : Finset V} {T : G.Subgraph}
    (hT : T.coe.IsTree) (opt : T.verts → T.verts) (hopt_mem : ∀ v, (opt v).1 ∈ S)
    (hopt_path : ∀ v y, y ∈ (hT.uniquePath (opt v) v).support → opt y = opt v) :
    let d : T.verts → ℕ := fun v ↦ T.coe.vertexLength (opt v) v
    let L := forestAscList T S opt
    let pred : T.verts → T.verts := fun v ↦ hT.treeParent (opt v) v
    L.Nodup ∧ (L.Pairwise fun a b ↦ d a ≤ d b) ∧
      (∀ v ∈ L, (pred v).1 ≠ v.1) ∧ (∀ v ∈ L, pred v ∈ L → d (pred v) < d v) := by
  intro d L pred; refine ⟨(Finset.nodup_toList _).perm (List.mergeSort_perm _ _).symm, ?_, ?_, ?_⟩
  · simpa only [L, forestAscList, decide_eq_true_eq] using List.pairwise_mergeSort
      (le := fun a b : T.verts ↦ decide (d a ≤ d b))
      (fun _ _ _ hab hbc ↦ by simp only [decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
      (fun _ _ ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) _
  · exact fun v hv h ↦ (hT.isChild_treeParent fun heq ↦
      mem_forestAscList.mp hv (by rw [heq]; exact hopt_mem v)).ne (Subtype.ext h)
  · intro v hv _
    have hvt : v ≠ opt v := fun heq ↦ mem_forestAscList.mp hv (by rw [heq]; exact hopt_mem v)
    have hopt := hopt_path v (pred v)
      ((hT.isAncestor_def _ (pred v) v).mp (hT.treeParent_isAncestor hvt))
    have hlen := hT.vertexLength_treeParent_add_one hvt
    dsimp only [d, pred] at hopt hlen ⊢; rw [hopt]; omega

/-- Combined noise-aware first traversal `naColumnWalkPass1`
(`proc: first traverse column reduc`). -/
noncomputable def naColumnWalkPass1 [Fintype V] (w : V → V → ℝ) (n : ℕ) {G : SimpleGraph V}
    (S₀ : Finset V) (T : G.Subgraph) (hT : T.coe.IsTree) : List (V × V) :=
  (forestAscList T S₀ (optColTerminal w n S₀ T hT)).map fun v ↦
    ((hT.treeParent (optColTerminal w n S₀ T hT v) v).1, v.1)

/-- The directed edges emitted by `naColumnWalkPass1` equal the union across cheapest paths. -/
theorem mem_naColumnWalkPass1_iff_exists_steiner_path [Fintype V] {w : V → V → ℝ} {n : ℕ}
    {G : SimpleGraph V} {S₀ : Finset V} {T : G.Subgraph} (hT : T.coe.IsTree)
    (hS_ne : S₀.Nonempty) (hsub : (S₀ : Set V) ⊆ T.verts)
    (hw : ∀ x y, T.Adj x y → 0 < w x y ∧ w x y < 1 / alphaFactor n) (e : V × V) :
    e ∈ naColumnWalkPass1 w n S₀ T hT ↔
      ∃ v : T.verts, v.1 ∉ S₀ ∧ e ∈ treePathOps T hT (optColTerminal w n S₀ T hT v) v := by
  simp only [naColumnWalkPass1, List.mem_map, mem_forestAscList]; constructor
  · rintro ⟨v, hvS, rfl⟩
    have hvt : v ≠ optColTerminal w n S₀ T hT v :=
      fun h ↦ hvS (h ▸ (optColTerminal_spec w n hT hS_ne hsub v).1)
    exact ⟨v, hvS, (mem_treePathOps_iff T hT _ v _).mpr
      ⟨v, (hT.uniquePath _ v).end_mem_support, hvt, rfl⟩⟩
  · rintro ⟨v, _, he⟩
    obtain ⟨y, hy_supp, hy_ne, rfl⟩ := (mem_treePathOps_iff T hT _ v e).mp he
    have hopt_eq := optColTerminal_eq_of_mem_uniquePath hT hS_ne hsub hw hy_supp
    exact ⟨y, fun hyS ↦ hy_ne ((optColTerminal_eq_self_of_mem hT hsub hw hyS).symm.trans hopt_eq),
      by rw [hopt_eq]⟩

/-- Every row operation in `naColumnWalkPass1` acts along an edge of `T` (hence of `G`). -/
theorem naColumnWalkPass1_allowed [Fintype V] (w : V → V → ℝ) (n : ℕ) {G : SimpleGraph V}
    {S₀ : Finset V} {T : G.Subgraph} (hT : T.coe.IsTree) (hS_ne : S₀.Nonempty)
    (hsub : (S₀ : Set V) ⊆ T.verts) : IsAllowedRowOps G (naColumnWalkPass1 w n S₀ T hT) := by
  rw [isAllowedRowOps_iff]; rintro p hp
  simp only [naColumnWalkPass1, List.mem_map, mem_forestAscList] at hp
  rcases hp with ⟨v, hvS, rfl⟩
  exact T.adj_sub (hT.adj_treeParent fun h ↦ hvS (h ▸ (optColTerminal_spec w n hT hS_ne hsub v).1))

lemma naColumnWalkPass1_endpoints_mem [Fintype V] (w : V → V → ℝ) (n : ℕ) {G : SimpleGraph V}
    (S₀ : Finset V) (T : G.Subgraph) (hT : T.coe.IsTree) :
    ∀ p ∈ naColumnWalkPass1 w n S₀ T hT, p.1 ∈ T.verts ∧ p.2 ∈ T.verts ∧ p.2 ∉ S₀ := by
  rintro p hp; simp only [naColumnWalkPass1, List.mem_map, mem_forestAscList] at hp
  rcases hp with ⟨v, hvS, rfl⟩; exact ⟨(hT.treeParent _ v).2, v.2, hvS⟩

private lemma applyRowOpList_forest_to_steiner [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (T : G.Subgraph) (L : List T.verts) (pred : T.verts → T.verts) (d : T.verts → ℕ)
    (hnd : L.Nodup) (hpred_lt : ∀ v ∈ L, pred v ∈ L → d (pred v) < d v)
    (hasc : L.Pairwise fun u v ↦ d u ≤ d v) (M : Matrix V W (ZMod 2)) (col : W)
    (hones : ∀ u : T.verts, u ∉ L → M u.1 col = 1) (hzeros : ∀ v ∈ L, M v.1 col = 0) :
    ∀ u : T.verts, applyRowOpList (L.map fun v ↦ ((pred v).1, v.1)) M u.1 col = 1 := by
  induction L generalizing M with
  | nil => intro u; simpa using hones u (by simp)
  | cons v rest ih =>
    rw [List.nodup_cons] at hnd; rw [List.pairwise_cons] at hasc
    have hpv_notMem : pred v ∉ v :: rest := fun hmem ↦ by
      have hlt := hpred_lt v List.mem_cons_self hmem
      rcases List.mem_cons.mp hmem with heq | hrest
      · exact lt_irrefl _ (heq ▸ hlt)
      · have := hasc.1 (pred v) hrest; omega
    rw [List.map_cons, applyRowOpList_cons]
    refine ih hnd.2
      (fun x hx hpx ↦ hpred_lt x (List.mem_cons_of_mem v hx) (List.mem_cons_of_mem v hpx))
      hasc.2 _ (fun u hu_not_rest ↦ ?_) fun x hx ↦ ?_
    · rw [rowOpMatrix_mul_apply]; by_cases huv : u.1 = v.1
      · simp [huv, hzeros v List.mem_cons_self, hones (pred v) hpv_notMem]
      · simp only [huv, ↓reduceIte]
        exact hones u fun hc ↦ (List.mem_cons.mp hc).elim (fun h ↦ huv (congrArg _ h)) hu_not_rest
    · simp [rowOpMatrix_mul_apply, show x.1 ≠ v.1 from fun h ↦ hnd.1 (Subtype.ext h ▸ hx),
        hzeros x (List.mem_cons_of_mem v hx)]

/-- Correctness of `naColumnWalkPass1`: sets column `col` to the indicator of `T.verts`. -/
theorem naColumnWalkPass1_correct [Fintype V] [DecidableEq V] {w : V → V → ℝ} {n : ℕ}
    {G : SimpleGraph V} {S₀ : Finset V} (T : G.Subgraph) [DecidablePred (· ∈ T.verts)]
    (hT : T.coe.IsTree) (hS_ne : S₀.Nonempty) (hsub : (S₀ : Set V) ⊆ T.verts)
    (hw : ∀ x y, T.Adj x y → 0 < w x y ∧ w x y < 1 / alphaFactor n) (M : Matrix V W (ZMod 2))
    (col : W) (hcol : ∀ u : V, M u col = if u ∈ S₀ then 1 else 0) (u : V) :
    applyRowOpList (naColumnWalkPass1 w n S₀ T hT) M u col = if u ∈ T.verts then 1 else 0 := by
  by_cases hu : u ∈ T.verts
  · simp only [hu, ↓reduceIte]
    obtain ⟨hnd, hasc, _, hpred_lt⟩ := forest_asc_props hT (optColTerminal w n S₀ T hT)
      (fun v ↦ (optColTerminal_spec w n hT hS_ne hsub v).1)
      (fun v y hy ↦ optColTerminal_eq_of_mem_uniquePath hT hS_ne hsub hw hy)
    exact applyRowOpList_forest_to_steiner T _ _ _ hnd hpred_lt hasc M col
      (fun x hx ↦ by
        have hxS : x.1 ∈ S₀ := by by_contra h; exact hx (mem_forestAscList.mpr h)
        simp [hcol x.1, hxS])
      (fun v hv ↦ by simp [hcol v.1, mem_forestAscList.mp hv]) ⟨u, hu⟩
  · simp only [hu, ↓reduceIte]
    rw [applyRowOpList_row_eq_of_forall_snd_ne _ M
      (fun p hp hpu ↦ hu (by
        rw [← hpu]; exact (naColumnWalkPass1_endpoints_mem w n S₀ T hT p hp).2.1)) col, hcol u]
    simp [show u ∉ S₀ from fun h ↦ hu (hsub h)]

/-- Combined noise-aware column-reduction walk `naColumnWalkOps`. -/
noncomputable def naColumnWalkOps [Fintype V] (w : V → V → ℝ) (n : ℕ) {G : SimpleGraph V}
    (S₀ : Finset V) (T : G.Subgraph) (hT : T.coe.IsTree) (r : T.verts) : List (V × V) :=
  if S₀.card ≤ 1 then [] else naColumnWalkPass1 w n S₀ T hT ++ columnWalkPass2 T hT r

lemma naColumnWalkOps_def [Fintype V] (w : V → V → ℝ) (n : ℕ) {G : SimpleGraph V} (S₀ : Finset V)
    (T : G.Subgraph) (hT : T.coe.IsTree) (r : T.verts) : naColumnWalkOps w n S₀ T hT r =
      if S₀.card ≤ 1 then [] else naColumnWalkPass1 w n S₀ T hT ++ columnWalkPass2 T hT r := by
  rfl

/-- Every row operation in `naColumnWalkOps` is allowed on hardware graph `G`. -/
theorem naColumnWalkOps_allowed [Fintype V] (w : V → V → ℝ) (n : ℕ) {G : SimpleGraph V}
    {S₀ : Finset V} {T : G.Subgraph} (hT : T.coe.IsTree) (r : T.verts) (hrS : r.1 ∈ S₀)
    (hsub : (S₀ : Set V) ⊆ T.verts) : IsAllowedRowOps G (naColumnWalkOps w n S₀ T hT r) := by
  rw [naColumnWalkOps_def]; split_ifs
  · exact isAllowedRowOps_nil G
  · exact isAllowedRowOps_append.mpr
      ⟨naColumnWalkPass1_allowed w n hT ⟨r.1, hrS⟩ hsub, columnWalkPass2_allowed T hT r⟩

lemma naColumnWalkOps_endpoints_mem [Fintype V] (w : V → V → ℝ) (n : ℕ) {G : SimpleGraph V}
    (S₀ : Finset V) (T : G.Subgraph) (hT : T.coe.IsTree) (r : T.verts) :
    ∀ p ∈ naColumnWalkOps w n S₀ T hT r, p.1 ∈ T.verts ∧ p.2 ∈ T.verts := by
  rw [naColumnWalkOps_def]; split_ifs
  · simp
  · intro p hp; rcases List.mem_append.mp hp with h1 | h2
    · exact ⟨(naColumnWalkPass1_endpoints_mem w n S₀ T hT p h1).1,
        (naColumnWalkPass1_endpoints_mem w n S₀ T hT p h1).2.1⟩
    · exact ⟨(columnWalkPass2_endpoints_mem T hT r p h2).1,
        (columnWalkPass2_endpoints_mem T hT r p h2).2.1⟩

/-- Correctness of `naColumnWalkOps`: reduces column `col` (indicator of `S₀`) to `e_r`. -/
theorem naColumnWalkOps_correct [Fintype V] [DecidableEq V] {w : V → V → ℝ} {n : ℕ}
    {G : SimpleGraph V} {S₀ : Finset V} {T : G.Subgraph} (hT : T.coe.IsTree) (r : T.verts)
    (hrS : r.1 ∈ S₀) (hsub : (S₀ : Set V) ⊆ T.verts)
    (hw : ∀ x y, T.Adj x y → 0 < w x y ∧ w x y < 1 / alphaFactor n)
    (M : Matrix V W (ZMod 2)) (col : W) (hcol : ∀ u : V, M u col = if u ∈ S₀ then 1 else 0)
    (u : V) :
    applyRowOpList (naColumnWalkOps w n S₀ T hT r) M u col = if u = r.1 then 1 else 0 := by
  classical
  rw [naColumnWalkOps_def]; by_cases hcard : S₀.card ≤ 1
  · simp only [hcard, ↓reduceIte, applyRowOpList_nil, hcol u]
    have hS : S₀ = {r.1} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hrS, fun x hx ↦ Finset.card_le_one.mp hcard x hx r.1 hrS⟩
    simp [hS]
  · simp only [hcard, ↓reduceIte, applyRowOpList_append]
    exact columnWalkPass2_correct T hT r (applyRowOpList (naColumnWalkPass1 w n S₀ T hT) M) col
      (naColumnWalkPass1_correct T hT ⟨r.1, hrS⟩ hsub hw M col hcol) u

end ColumnFirstTraversal

/-! ### 3. First Traversal of Row Reduction and No-Crossover Lemma -/

section RowFirstTraversal
variable {V W : Type*}

/-- `t ∈ S₁` achieves the minimum `rowOpsCost` from `v` to `S₁` in tree `T`. -/
def IsCheapestRowPath (w : V → V → ℝ) (n : ℕ) {G : SimpleGraph V} (S₁ : Finset V)
    (T : G.Subgraph) (hT : T.coe.IsTree) (v t : T.verts) : Prop :=
  t.1 ∈ S₁ ∧ ∀ u : T.verts, u.1 ∈ S₁ →
    rowOpsCost w n (treePathOps T hT v t) ≤ rowOpsCost w n (treePathOps T hT v u)

lemma isCheapestRowPath_def (w : V → V → ℝ) (n : ℕ) {G : SimpleGraph V} (S₁ : Finset V)
    (T : G.Subgraph) (hT : T.coe.IsTree) (v t : T.verts) :
    IsCheapestRowPath w n S₁ T hT v t = (t.1 ∈ S₁ ∧ ∀ u : T.verts, u.1 ∈ S₁ →
      rowOpsCost w n (treePathOps T hT v t) ≤ rowOpsCost w n (treePathOps T hT v u)) := by rfl

@[simp, grind =] lemma isCheapestRowPath_iff {w : V → V → ℝ} {n : ℕ} {G : SimpleGraph V}
    {S₁ : Finset V} {T : G.Subgraph} {hT : T.coe.IsTree} {v t : T.verts} :
    IsCheapestRowPath w n S₁ T hT v t ↔ t.1 ∈ S₁ ∧ ∀ u : T.verts, u.1 ∈ S₁ →
      rowOpsCost w n (treePathOps T hT v t) ≤ rowOpsCost w n (treePathOps T hT v u) := by rfl

private lemma mem_treePathOps_symm {G : SimpleGraph V} (T : G.Subgraph) (hT : T.coe.IsTree)
    (p q : T.verts) (x y : V) : (x, y) ∈ treePathOps T hT p q ↔ (y, x) ∈ treePathOps T hT q p := by
  have h1 : ∀ u v : T.verts, ∀ a b : V,
      (a, b) ∈ treePathOps T hT u v → (b, a) ∈ treePathOps T hT v u := fun u v a b h ↦ by
    rw [← treePathOps_reverse_swap T hT u v, List.mem_map]
    exact ⟨(a, b), List.mem_reverse.mpr h, rfl⟩
  exact ⟨h1 p q x y, h1 q p y x⟩

/-- General graph-walk no-crossover lemma for first traversal of row reduction
(`lem: first traverse row reduc`, `fig:row reduction first traversal`):
for any weighted graph `G` (without requiring `T₁` to be a tree) with symmetric edge weights
satisfying `0 < w(e) < 1 / α(n)` on `T₁`, two walks `w₀` from `a` to `t₀` and `w₁` from `b` to
`t₁` cannot be extended across `(b, a)` and `(a, b)` into mutually optimal paths
`ℓ₀ = (b, a) :: w₀` and `ℓ₁ = (a, b) :: w₁`. -/
theorem no_crossover_walk_row {G : HardwareGraph V} {n : ℕ}
    (hsymm : ∀ x y, G.weight x y = G.weight y x)
    (hw : ∀ x y, G.graph.Adj x y → 0 < G.weight x y ∧ G.weight x y < 1 / alphaFactor n)
    {T₁ : G.graph.Subgraph} {t₀ t₁ a b : T₁.verts}
    (w₀ : T₁.coe.Walk a t₀) (w₁ : T₁.coe.Walk b t₁) (hab : T₁.Adj a.1 b.1)
    (h₀ : rowOpsCost G.weight n ((b.1, a.1) :: walkRowOps T₁ w₀) ≤
      rowOpsCost G.weight n (walkRowOps T₁ w₁))
    (h₁ : rowOpsCost G.weight n ((a.1, b.1) :: walkRowOps T₁ w₁) ≤
      rowOpsCost G.weight n (walkRowOps T₁ w₀)) : False := by
  have hrev : ∀ {u v : T₁.verts} (W : T₁.coe.Walk u v),
      (walkRowOps T₁ W).reverse.map Prod.swap = walkRowOps T₁ W.reverse := fun W ↦ by
    rw [walkRowOps_def, walkRowOps_def, walkDirEdges_reverse, ← List.map_reverse,
      List.map_map, List.map_map]; rfl
  have h0' : rowOpsCost G.weight n (walkRowOps T₁ w₀.reverse ++ [(a.1, b.1)]) ≤
      rowOpsCost G.weight n (walkRowOps T₁ w₁.reverse) := by
    rw [← hrev w₀, ← hrev w₁]
    have hsw : (walkRowOps T₁ w₀).reverse.map Prod.swap ++ [(a.1, b.1)] =
        ((b.1, a.1) :: walkRowOps T₁ w₀).reverse.map Prod.swap := by simp
    rw [hsw, rowOpsCost_reverse_swap hsymm, rowOpsCost_reverse_swap hsymm]; exact h₀
  have h1' : rowOpsCost G.weight n (walkRowOps T₁ w₁.reverse ++ [(b.1, a.1)]) ≤
      rowOpsCost G.weight n (walkRowOps T₁ w₀.reverse) := by
    rw [← hrev w₀, ← hrev w₁]
    have hsw : (walkRowOps T₁ w₁).reverse.map Prod.swap ++ [(b.1, a.1)] =
        ((a.1, b.1) :: walkRowOps T₁ w₁).reverse.map Prod.swap := by simp
    rw [hsw, rowOpsCost_reverse_swap hsymm, rowOpsCost_reverse_swap hsymm]; exact h₁
  exact no_crossover_walk_col hsymm hw w₀.reverse w₁.reverse hab h0' h1'

/-- No-crossover lemma for first traversal of row reduction on a Steiner tree
(`lem: first traverse row reduc`). -/
theorem no_crossover_first_traverse_row {G : HardwareGraph V} {n : ℕ}
    (hsymm : ∀ x y, G.weight x y = G.weight y x)
    (hw : ∀ x y, G.graph.Adj x y → 0 < G.weight x y ∧ G.weight x y < 1 / alphaFactor n)
    {S₁ : Finset V} {T₁ : G.graph.Subgraph} (hT₁ : IsSteinerTreeSolution G.graph (S₁ : Set V) T₁)
    {v₀ t₀ v₁ t₁ : T₁.verts} (ht₀ : IsCheapestRowPath G.weight n S₁ T₁ hT₁.isTree v₀ t₀)
    (ht₁ : IsCheapestRowPath G.weight n S₁ T₁ hT₁.isTree v₁ t₁) (a b : V) :
    ¬ PathsCrossOverOn (treePathOps T₁ hT₁.isTree v₀ t₀)
        (treePathOps T₁ hT₁.isTree v₁ t₁) a b := by
  rintro ⟨h1, h2⟩
  have hcol : ∀ {v t}, IsCheapestRowPath G.weight n S₁ T₁ hT₁.isTree v t →
      IsCheapestColPath G.weight n S₁ T₁ hT₁.isTree t v := fun {v t} h ↦ ⟨h.1, fun u hu ↦ by
    simpa only [treePathOps_symm_cost hsymm] using h.2 u hu⟩
  exact no_crossover_first_traverse_col hsymm hw hT₁ (hcol ht₀) (hcol ht₁) b a
    ⟨(mem_treePathOps_symm T₁ hT₁.isTree _ _ _ _).mp h1,
      (mem_treePathOps_symm T₁ hT₁.isTree _ _ _ _).mp h2⟩

/-- Deterministic optimal terminal in `S₁` achieving minimum `rowOpsCost` from `v` to `S₁`
(`proc: first traverse row reduc`). -/
noncomputable def optRowTerminal [Fintype V] (w : V → V → ℝ) (n : ℕ) {G : SimpleGraph V}
    (S₁ : Finset V) (T : G.Subgraph) (hT : T.coe.IsTree) (v : T.verts) : T.verts :=
  lexMinTerminal S₁ T (fun u ↦ rowOpsCost w n (treePathOps T hT v u)) v

private lemma optRowTerminal_spec [Fintype V] (w : V → V → ℝ) (n : ℕ) {G : SimpleGraph V}
    {S₁ : Finset V} {T : G.Subgraph} (hT : T.coe.IsTree) (hS_ne : S₁.Nonempty)
    (hsub : (S₁ : Set V) ⊆ T.verts) (v : T.verts) :
    let t := optRowTerminal w n S₁ T hT v
    t.1 ∈ S₁ ∧ (∀ u : T.verts, u.1 ∈ S₁ →
      rowOpsCost w n (treePathOps T hT v t) ≤ rowOpsCost w n (treePathOps T hT v u)) ∧
      (∀ u : T.verts, u.1 ∈ S₁ →
        rowOpsCost w n (treePathOps T hT v u) ≤ rowOpsCost w n (treePathOps T hT v t) →
          vertexRank t.1 ≤ vertexRank u.1) := lexMinTerminal_spec hS_ne hsub _ v

/-- `optRowTerminal` achieves `IsCheapestRowPath`. -/
theorem optRowTerminal_isCheapestRowPath [Fintype V] (w : V → V → ℝ) (n : ℕ) {G : SimpleGraph V}
    {S₁ : Finset V} {T : G.Subgraph} (hT : T.coe.IsTree) (hS_ne : S₁.Nonempty)
    (hsub : (S₁ : Set V) ⊆ T.verts) (v : T.verts) :
    IsCheapestRowPath w n S₁ T hT v (optRowTerminal w n S₁ T hT v) :=
  let h := optRowTerminal_spec w n hT hS_ne hsub v; ⟨h.1, h.2.1⟩

private lemma optRowTerminal_eq_col [Fintype V] {w : V → V → ℝ} (hsymm : ∀ x y, w x y = w y x)
    {n : ℕ} {G : SimpleGraph V} {S₁ : Finset V} {T : G.Subgraph} (hT : T.coe.IsTree)
    (hS_ne : S₁.Nonempty) (hsub : (S₁ : Set V) ⊆ T.verts) (z : T.verts) :
    optRowTerminal w n S₁ T hT z = optColTerminal w n S₁ T hT z := by
  have hc := optColTerminal_spec w n hT hS_ne hsub z
  have hr := optRowTerminal_spec w n hT hS_ne hsub z
  exact (existsUnique_lex_min hS_ne hsub fun u ↦ rowOpsCost w n (treePathOps T hT z u)).unique
    ⟨hr.1, hr.2.1, hr.2.2⟩
    ⟨hc.1, fun u hu ↦ by simpa only [treePathOps_symm_cost hsymm] using hc.2.1 u hu,
      fun u hu hle ↦ hc.2.2 u hu (by simpa only [treePathOps_symm_cost hsymm] using hle)⟩

/-- Combined noise-aware first traversal `naRowWalkPass1` (`proc: first traverse row reduc`). -/
noncomputable def naRowWalkPass1 [Fintype V] (w : V → V → ℝ) (n : ℕ) {G : SimpleGraph V}
    (S₁ : Finset V) (T : G.Subgraph) (hT : T.coe.IsTree) : List (V × V) :=
  (forestAscList T S₁ (optRowTerminal w n S₁ T hT)).map fun v ↦
    (v.1, (hT.treeParent (optRowTerminal w n S₁ T hT v) v).1)

/-- The directed edges emitted by `naRowWalkPass1` equal the union across cheapest paths. -/
theorem mem_naRowWalkPass1_iff_exists_steiner_path [Fintype V] {w : V → V → ℝ}
    (hsymm : ∀ x y, w x y = w y x) {n : ℕ} {G : SimpleGraph V} {S₁ : Finset V} {T : G.Subgraph}
    (hT : T.coe.IsTree) (hS_ne : S₁.Nonempty) (hsub : (S₁ : Set V) ⊆ T.verts)
    (hw : ∀ x y, T.Adj x y → 0 < w x y ∧ w x y < 1 / alphaFactor n) (e : V × V) :
    e ∈ naRowWalkPass1 w n S₁ T hT ↔
      ∃ v : T.verts, v.1 ∉ S₁ ∧ e ∈ treePathOps T hT v (optRowTerminal w n S₁ T hT v) := by
  rcases e with ⟨a, b⟩
  have hopt : optRowTerminal w n S₁ T hT = optColTerminal w n S₁ T hT :=
    funext (optRowTerminal_eq_col hsymm hT hS_ne hsub)
  have heq : naRowWalkPass1 w n S₁ T hT = (naColumnWalkPass1 w n S₁ T hT).map Prod.swap := by
    simp [naRowWalkPass1, naColumnWalkPass1, hopt, List.map_map, Function.comp_def]
  have hmem : (b, a) ∈ naColumnWalkPass1 w n S₁ T hT ↔
      ∃ v : T.verts, v.1 ∉ S₁ ∧ (a, b) ∈ treePathOps T hT v (optRowTerminal w n S₁ T hT v) := by
    rw [mem_naColumnWalkPass1_iff_exists_steiner_path hT hS_ne hsub hw]
    exact exists_congr fun v ↦ and_congr_right fun _ ↦ by rw [hopt, mem_treePathOps_symm]
  rw [heq, List.mem_map]
  exact ⟨fun ⟨⟨x, y⟩, hxy, eq⟩ ↦ hmem.mp (by rcases Prod.mk.inj eq with ⟨rfl, rfl⟩; exact hxy),
    fun h ↦ ⟨(b, a), hmem.mpr h, rfl⟩⟩

/-- Every row operation in `naRowWalkPass1` acts along an edge of `T` (hence of `G`). -/
theorem naRowWalkPass1_allowed [Fintype V] (w : V → V → ℝ) (n : ℕ) {G : SimpleGraph V}
    {S₁ : Finset V} {T : G.Subgraph} (hT : T.coe.IsTree) (hS_ne : S₁.Nonempty)
    (hsub : (S₁ : Set V) ⊆ T.verts) : IsAllowedRowOps G (naRowWalkPass1 w n S₁ T hT) := by
  rw [isAllowedRowOps_iff]; rintro p hp
  simp only [naRowWalkPass1, List.mem_map, mem_forestAscList] at hp
  rcases hp with ⟨v, hvS, rfl⟩
  exact T.adj_sub (hT.adj_treeParent fun h ↦
    hvS (by rw [h]; exact (optRowTerminal_spec w n hT hS_ne hsub v).1)).symm

lemma naRowWalkPass1_endpoints_mem [Fintype V] (w : V → V → ℝ) (n : ℕ) {G : SimpleGraph V}
    (S₁ : Finset V) (T : G.Subgraph) (hT : T.coe.IsTree) :
    ∀ p ∈ naRowWalkPass1 w n S₁ T hT, p.1 ∈ T.verts ∧ p.2 ∈ T.verts ∧ p.1 ∉ S₁ := by
  rintro p hp; simp only [naRowWalkPass1, List.mem_map, mem_forestAscList] at hp
  rcases hp with ⟨v, hvS, rfl⟩; exact ⟨v.2, (hT.treeParent _ v).2, hvS⟩

private lemma sum_verts_naRowWalkPass1_aux [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (T : G.Subgraph) [DecidablePred (· ∈ T.verts)] (L : List T.verts) (pred : T.verts → T.verts)
    (d : T.verts → ℕ)
    (hpred_lt : ∀ v ∈ L, pred v ∈ L → d (pred v) < d v) (hasc : L.Pairwise fun u v ↦ d u ≤ d v)
    (N : Matrix V W (ZMod 2)) (j : W) :
    (∑ u ∈ Finset.univ.filter (· ∈ T.verts),
      applyRowOpList (L.map fun v ↦ (v.1, (pred v).1)) N u j) =
      (∑ u ∈ Finset.univ.filter (· ∈ T.verts), N u j) + (L.map fun v ↦ N v.1 j).sum := by
  induction L generalizing N with
  | nil => simp
  | cons v rest ih =>
    rw [List.pairwise_cons] at hasc
    have hrest_eq : (rest.map fun x ↦ (rowOpMatrix v.1 (pred v).1 * N) x.1 j) =
        rest.map fun x ↦ N x.1 j := List.map_congr_left fun x hx ↦ by
      have hne : x.1 ≠ (pred v).1 := fun hxp ↦ by
        have hlt := hpred_lt v List.mem_cons_self (List.mem_cons_of_mem v (Subtype.ext hxp ▸ hx))
        have hle := hasc.1 x hx; rw [Subtype.ext hxp] at hle; omega
      simp [rowOpMatrix_mul_apply, hne]
    have hsum_add : (∑ i ∈ Finset.univ.filter (· ∈ T.verts),
        (rowOpMatrix v.1 (pred v).1 * N) i j) =
        (∑ i ∈ Finset.univ.filter (· ∈ T.verts), N i j) + N v.1 j := by
      have hpt : ∀ i : V, (rowOpMatrix v.1 (pred v).1 * N) i j =
          N i j + if i = (pred v).1 then N v.1 j else 0 := fun i ↦ by
        rw [rowOpMatrix_mul_apply]; split_ifs with h <;> simp [h]
      simp [hpt, Finset.sum_add_distrib, (pred v).2]
    rw [List.map_cons, applyRowOpList_cons,
      ih (fun x hx hpx ↦ hpred_lt x (List.mem_cons_of_mem v hx) (List.mem_cons_of_mem v hpx))
        hasc.2, hrest_eq, hsum_add, List.map_cons, List.sum_cons, add_assoc]

/-- Combined noise-aware row-reduction walk `naRowWalkOps`. -/
noncomputable def naRowWalkOps [Fintype V] (w : V → V → ℝ) (n : ℕ) {G : SimpleGraph V}
    (S₁ : Finset V) (T : G.Subgraph) (hT : T.coe.IsTree) (r : T.verts) : List (V × V) :=
  if S₁.card ≤ 1 then [] else naRowWalkPass1 w n S₁ T hT ++ rowWalkPass2 T hT r

lemma naRowWalkOps_def [Fintype V] (w : V → V → ℝ) (n : ℕ) {G : SimpleGraph V} (S₁ : Finset V)
    (T : G.Subgraph) (hT : T.coe.IsTree) (r : T.verts) : naRowWalkOps w n S₁ T hT r =
      if S₁.card ≤ 1 then [] else naRowWalkPass1 w n S₁ T hT ++ rowWalkPass2 T hT r := by rfl

/-- Every row operation in `naRowWalkOps` is allowed on hardware graph `G`. -/
theorem naRowWalkOps_allowed [Fintype V] (w : V → V → ℝ) (n : ℕ) {G : SimpleGraph V}
    {S₁ : Finset V} {T : G.Subgraph} (hT : T.coe.IsTree) (r : T.verts) (hrS : r.1 ∈ S₁)
    (hsub : (S₁ : Set V) ⊆ T.verts) : IsAllowedRowOps G (naRowWalkOps w n S₁ T hT r) := by
  rw [naRowWalkOps_def]; split_ifs
  · exact isAllowedRowOps_nil G
  · exact isAllowedRowOps_append.mpr
      ⟨naRowWalkPass1_allowed w n hT ⟨r.1, hrS⟩ hsub, rowWalkPass2_allowed T hT r⟩

lemma naRowWalkOps_endpoints_mem [Fintype V] (w : V → V → ℝ) (n : ℕ) {G : SimpleGraph V}
    (S₁ : Finset V) (T : G.Subgraph) (hT : T.coe.IsTree) (r : T.verts) (hrS : r.1 ∈ S₁) :
    ∀ p ∈ naRowWalkOps w n S₁ T hT r, p.1 ∈ T.verts ∧ p.2 ∈ T.verts ∧ p.1 ≠ r.1 := by
  rw [naRowWalkOps_def]; split_ifs
  · simp
  · intro p hp; rcases List.mem_append.mp hp with h1 | h2
    · have he := naRowWalkPass1_endpoints_mem w n S₁ T hT p h1
      exact ⟨he.1, he.2.1, fun h ↦ he.2.2 (h ▸ hrS)⟩
    · exact rowWalkPass2_endpoints_mem T hT r p h2

/-- Cancellation correctness of `naRowWalkOps`: reduces row `r.1` to `e_colᵀ`. -/
theorem naRowWalkOps_cancellation [Fintype V] [DecidableEq V] [DecidableEq W]
    {w : V → V → ℝ} (hsymm : ∀ x y, w x y = w y x) {n : ℕ} {G : SimpleGraph V}
    (S₁ : Finset V) (T : G.Subgraph) (hT : T.coe.IsTree) (r : T.verts) (hrS : r.1 ∈ S₁)
    (hsub : (S₁ : Set V) ⊆ T.verts) (hw : ∀ x y, T.Adj x y → 0 < w x y ∧ w x y < 1 / alphaFactor n)
    (M : Matrix V W (ZMod 2)) (col : W)
    (hsum : ∀ j : W, ∑ k ∈ S₁, M k j = if j = col then 1 else 0) (j : W) :
    applyRowOpList (naRowWalkOps w n S₁ T hT r) M r.1 j = if j = col then 1 else 0 := by
  classical
  rw [naRowWalkOps_def]; by_cases hcard : S₁.card ≤ 1
  · simp only [hcard, ↓reduceIte, applyRowOpList_nil]
    have hS : S₁ = {r.1} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hrS, fun x hx ↦ Finset.card_le_one.mp hcard x hx r.1 hrS⟩
    simpa [hS] using hsum j
  · simp only [hcard, ↓reduceIte, applyRowOpList_append]
    rw [applyRowOpList_rowWalkPass2_root, ← hsum j]
    have hopt : optRowTerminal w n S₁ T hT = optColTerminal w n S₁ T hT :=
      funext (optRowTerminal_eq_col hsymm hT ⟨r.1, hrS⟩ hsub)
    obtain ⟨hnd, hasc, _, hpred_lt⟩ := forest_asc_props hT (optColTerminal w n S₁ T hT)
      (fun v ↦ (optColTerminal_spec w n hT ⟨r.1, hrS⟩ hsub v).1)
      (fun v y hy ↦ optColTerminal_eq_of_mem_uniquePath hT ⟨r.1, hrS⟩ hsub hw hy)
    rw [naRowWalkPass1, hopt,
      sum_verts_naRowWalkPass1_aux T _ _ _ hpred_lt hasc M j]
    set L := forestAscList T S₁ (optColTerminal w n S₁ T hT)
    have hLsum : (L.map fun v ↦ M v.1 j).sum =
        ∑ u ∈ Finset.univ.filter (fun u : V ↦ u ∈ T.verts ∧ u ∉ S₁), M u j := by
      rw [show L.map (fun v ↦ M v.1 j) = (L.map Subtype.val).map (fun u ↦ M u j) by
        rw [List.map_map]; rfl, ← List.sum_toFinset _ (hnd.map Subtype.val_injective)]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext u
      simp only [L, List.mem_toFinset, List.mem_map, mem_forestAscList,
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨v, hv, e⟩ ↦ e ▸ ⟨v.2, hv⟩, fun ⟨huT, huS⟩ ↦ ⟨⟨u, huT⟩, huS, rfl⟩⟩
    have hsplit : Finset.univ.filter (· ∈ T.verts) =
        S₁ ∪ Finset.univ.filter (fun u : V ↦ u ∈ T.verts ∧ u ∉ S₁) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ⟨fun hu ↦ if h : u ∈ S₁ then Or.inl h else Or.inr ⟨hu, h⟩,
        fun h ↦ h.elim (fun hs ↦ hsub hs) And.left⟩
    rw [hLsum, hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun _ hs hf ↦
      (Finset.mem_filter.mp hf).2.2 hs), add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- Column-preservation of `naRowWalkOps`: leaves already-reduced pivot column `col` fixed. -/
theorem naRowWalkOps_preserves_col [Fintype V] [DecidableEq V] (w : V → V → ℝ) (n : ℕ)
    {G : SimpleGraph V} (S₁ : Finset V) (T : G.Subgraph) (hT : T.coe.IsTree) (r : T.verts)
    (hrS : r.1 ∈ S₁) (M : Matrix V W (ZMod 2)) (col : W)
    (hcol : ∀ u : V, M u col = if u = r.1 then 1 else 0) (u : V) :
    applyRowOpList (naRowWalkOps w n S₁ T hT r) M u col = if u = r.1 then 1 else 0 := by
  rw [applyRowOpList_col_eq_of_forall_fst_ne _ M
    (fun p hp ↦ (naRowWalkOps_endpoints_mem w n S₁ T hT r hrS p hp).2.2)
    (fun x hx ↦ by simp [hcol x, hx]), hcol u]

end RowFirstTraversal

end
end Papers.arxiv_2405_19891
