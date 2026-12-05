module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir I. Benediktovich, "Spectral
   conditions of pancyclicity for t-tough graphs", arXiv:2406.17089,
   https://arxiv.org/abs/2406.17089. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Closure
public import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
public import PaperLib.Combinatorics.SimpleGraph.Toughness.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Foundational Propositions for arXiv:2406.17089

This module introduces the definitions and basic toughness propositions from Sections 1–2 of
Vladimir I. Benediktovich, *"Spectral conditions of pancyclicity for `t`-tough graphs"*
(`arXiv:2406.17089`), reusing canonical `Mathlib`, `TauCeti`, and `PaperLib` graph carriers under
standard Lean axioms.

## Main definitions

* `Papers.arxiv_2406_17089.IsPancyclic`: pancyclicity of a finite simple graph (cycles of every
  length `3 ≤ l ≤ |V|`).
* `Papers.arxiv_2406_17089.IsTough`, `Papers.arxiv_2406_17089.toughness`: transparent aliases
  for `SimpleGraph.IsTough` (Definition 2.1) and `SimpleGraph.toughness` (Definition 2.2).
* `Papers.arxiv_2406_17089.IsKClosed`, `Papers.arxiv_2406_17089.kClosureStep`,
  `Papers.arxiv_2406_17089.kClosure`: the `k`-closure operator `𝒞_k(G)` (Definition 2.3).
* `Papers.arxiv_2406_17089.sortedDegree`, `Papers.arxiv_2406_17089.SatisfiesHoangCond`:
  nondecreasing degree sequence and Hoàng's degree-sequence predicate `P(t)`.
* `Papers.arxiv_2406_17089.exceptionalGraphS`: the exceptional graph `S_{4k}` from
  Proposition 2.10 (Figure 1).

## Main results

* `Papers.arxiv_2406_17089.proposition_2_1`: spanning-subgraph monotonicity of toughness
  (Proposition 2.1).
* `Papers.arxiv_2406_17089.proposition_2_2`: `τ(G) ≤ κ(G) / 2` for non-complete graphs
  (Proposition 2.2).
* `Papers.arxiv_2406_17089.proposition_2_3`: `2 * t ≤ δ(G)` for non-complete `t`-tough graphs
  (Proposition 2.3).
* `Papers.arxiv_2406_17089.lemma_2_3`: `τ(K_{m,n}) = m / n` for `m ≤ n` with `2 ≤ n`
  (Lemma 2.3), together with `toughness_completeBipartiteGraph_one_one` recording `τ(K_{1,1}) = ⊤`.
-/

public section

open Finset Function SimpleGraph

namespace Papers.arxiv_2406_17089

/-! ### 1. Canonical Re-exports of Upstream Graph Invariants -/

/-- Definition 2.1 (`arXiv:2406.17089`): a simple graph `G` is `t`-tough if every vertex cutset
`S` satisfies `t * c(G - S) ≤ |S|`. Reuses `SimpleGraph.IsTough`. -/
abbrev IsTough {V : Type*} (G : SimpleGraph V) (t : ℝ) : Prop :=
  SimpleGraph.IsTough G t

/-- Definition 2.2 (`arXiv:2406.17089`): the toughness `τ(G) ∈ EReal` of a simple graph `G`,
equal to `⊤` on complete graphs and `min {|S| / c(G - S)}` otherwise. Reuses
`SimpleGraph.toughness`. -/
noncomputable abbrev toughness {V : Type*} (G : SimpleGraph V) : EReal :=
  SimpleGraph.toughness G

/-! ### 2. Pancyclicity -/

/-- A finite simple graph `G` of order `n = Fintype.card V` is *pancyclic* if it contains a simple
cycle of every length `l` with `3 ≤ l ≤ n` (Section 1, `arXiv:2406.17089`). -/
def IsPancyclic {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧
    ∀ l : ℕ, 3 ≤ l → l ≤ Fintype.card V →
      ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = l

/-- Characterization of `IsPancyclic`. -/
theorem isPancyclic_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsPancyclic G ↔
      3 ≤ Fintype.card V ∧
        ∀ l : ℕ, 3 ≤ l → l ≤ Fintype.card V →
          ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = l :=
  Iff.rfl

/-- A pancyclic graph has at least three vertices. -/
theorem IsPancyclic.three_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsPancyclic G) : 3 ≤ Fintype.card V :=
  hG.1

/-- Extract a cycle of any length `3 ≤ l ≤ Fintype.card V` from a pancyclic graph. -/
theorem IsPancyclic.exists_cycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsPancyclic G) {l : ℕ} (hl3 : 3 ≤ l) (hln : l ≤ Fintype.card V) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = l :=
  hG.2 l hl3 hln

/-- Every pancyclic graph is Hamiltonian. -/
theorem IsPancyclic.isHamiltonian {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : IsPancyclic G) : G.IsHamiltonian := by
  obtain ⟨u, c, hc, hlen⟩ := hG.exists_cycle hG.three_le_card le_rfl
  exact (Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hc, hlen⟩).isHamiltonian

/-- Pancyclicity is monotone under adding edges. -/
theorem IsPancyclic.mono {V : Type*} [Fintype V] {G H : SimpleGraph V}
    (hG : IsPancyclic G) (hGH : G ≤ H) : IsPancyclic H := by
  refine ⟨hG.1, fun l hl3 hln ↦ ?_⟩
  obtain ⟨u, c, hc, hlen⟩ := hG.2 l hl3 hln
  refine ⟨u, c.map (Hom.ofLE hGH), hc.map Function.injective_id, ?_⟩
  simpa using hlen

/-- Graph isomorphisms preserve pancyclicity. -/
theorem Iso.isPancyclic_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsPancyclic G ↔ IsPancyclic H := by
  have hcard : Fintype.card V = Fintype.card W := e.card_eq
  refine ⟨fun hG ↦ ⟨hcard ▸ hG.1, fun l hl3 hln ↦ ?_⟩,
    fun hH ↦ ⟨hcard.symm ▸ hH.1, fun l hl3 hln ↦ ?_⟩⟩
  · obtain ⟨u, c, hc, hlen⟩ := hG.2 l hl3 (hcard ▸ hln)
    exact ⟨e u, c.map e.toHom, hc.map e.injective, by simpa using hlen⟩
  · obtain ⟨u, c, hc, hlen⟩ := hH.2 l hl3 (hcard.symm ▸ hln)
    exact ⟨e.symm u, c.map e.symm.toHom, hc.map e.symm.injective, by simpa using hlen⟩

/-- Every pancyclic graph contains a triangle and is therefore not bipartite. -/
theorem IsPancyclic.not_isBipartite {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsPancyclic G) : ¬ G.IsBipartite := by
  rintro ⟨col⟩
  obtain ⟨u, c, hc, hlen⟩ := hG.exists_cycle le_rfl hG.three_le_card
  have h01 : col (c.getVert 0) ≠ col (c.getVert 1) :=
    col.valid (c.adj_getVert_succ (by omega))
  have h12 : col (c.getVert 1) ≠ col (c.getVert 2) :=
    col.valid (c.adj_getVert_succ (by omega))
  have h23 : col (c.getVert 2) ≠ col (c.getVert 3) :=
    col.valid (c.adj_getVert_succ (by omega))
  have h30 : c.getVert 3 = c.getVert 0 := by
    rw [← hlen, Walk.getVert_length, Walk.getVert_zero]
  rw [h30] at h23
  have ha := (col (c.getVert 0)).isLt
  have hb := (col (c.getVert 1)).isLt
  have hc' := (col (c.getVert 2)).isLt
  have hne01 : (col (c.getVert 0)).val ≠ (col (c.getVert 1)).val := Fin.val_ne_of_ne h01
  have hne12 : (col (c.getVert 1)).val ≠ (col (c.getVert 2)).val := Fin.val_ne_of_ne h12
  have hne20 : (col (c.getVert 2)).val ≠ (col (c.getVert 0)).val := Fin.val_ne_of_ne h23
  omega

/-- Every complete graph on `3 ≤ Fintype.card V` vertices is pancyclic. -/
theorem isPancyclic_top {V : Type*} [Fintype V] (hn : 3 ≤ Fintype.card V) :
    IsPancyclic (⊤ : SimpleGraph V) := by
  classical
  refine ⟨hn, fun l hl3 hln ↦ ?_⟩
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let f : Fin l ↪ V := ⟨fun i ↦ e ⟨i.val, lt_of_lt_of_le i.isLt hln⟩, fun i j hij ↦ by
    have := e.injective hij
    exact Fin.ext (by simpa using congrArg Fin.val this)⟩
  let hom : (cycleGraph l) →g (⊤ : SimpleGraph V) :=
    ⟨f, fun {a b} hab ↦ (top_adj _ _).mpr (f.injective.ne ((cycleGraph l).ne_of_adj hab))⟩
  obtain ⟨u, c, hc, hlen⟩ :
      ∃ (u : Fin l) (c : (cycleGraph l).Walk u u), c.IsCycle ∧ c.length = l := by
    have hham : (cycleGraph l).IsHamiltonian := SimpleGraph.isHamiltonian_cycleGraph hl3
    obtain ⟨u, c, hc⟩ := hham (by simp; omega)
    exact ⟨u, c, hc.isCycle, by simpa using hc.length_eq⟩
  exact ⟨hom u, c.map hom, hc.map f.injective, by simpa using hlen⟩

/-! ### 3. Propositions 2.1, 2.2, and 2.3 -/

/-- **Proposition 2.1** (`arXiv:2406.17089`, Chvátal): if `G` is a spanning subgraph of `H`, then
`τ(G) ≤ τ(H)`. -/
theorem proposition_2_1 {V : Type*} [Finite V] {G H : SimpleGraph V} (hGH : G ≤ H) :
    G.toughness ≤ H.toughness :=
  SimpleGraph.toughness_mono hGH

/-- **Proposition 2.2** (`arXiv:2406.17089`, Chvátal): if `G` is a non-complete finite simple graph,
then `τ(G) ≤ κ(G) / 2`, expressed in `EReal` using the finite vertex connectivity
`G.vertexConnectivity.toNat`. -/
theorem proposition_2_2 {V : Type*} [Finite V] {G : SimpleGraph V} (hne : G ≠ ⊤) :
    G.toughness ≤ (((G.vertexConnectivity.toNat : ℝ) / 2 : ℝ) : EReal) := by
  classical
  obtain ⟨S, hS_card, hS_eq⟩ := SimpleGraph.exists_cut_toughness_eq_div hne
  have hnot_pre : ¬ (G.induce Sᶜ).Preconnected := fun hpre ↦ by
    have hle1 := Finite.card_le_one_iff_subsingleton.mpr hpre.subsingleton_connectedComponent
    omega
  have hvc_le : G.vertexConnectivity ≤ S.encard := by
    have : G.vertexConnectivity ≤ (S.ncard : ℕ∞) := by
      by_contra! hlt
      have hconn : G.IsVertexConnected (S.ncard + 1) := by
        have hvc_ge : ((S.ncard + 1 : ℕ) : ℕ∞) ≤ G.vertexConnectivity :=
          Order.add_one_le_of_lt hlt
        have hneV : Nonempty V := by
          by_contra hempty
          rw [not_nonempty_iff] at hempty
          exact hne (Subsingleton.elim G ⊤)
        exact (SimpleGraph.isVertexConnected_iff_le_vertexConnectivity (S.ncard + 1)).mpr hvc_ge
      rw [SimpleGraph.isVertexConnected_iff] at hconn
      exact hnot_pre (hconn.2 (by
        rw [← Set.coe_ncard_eq_encard]; exact_mod_cast Nat.lt_succ_self S.ncard))
    rwa [Set.coe_ncard_eq_encard] at this
  have hvc_ne_top : G.vertexConnectivity ≠ ⊤ :=
    ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr (Set.toFinite S)) hvc_le
  have hS_ge_vc : G.vertexConnectivity.toNat ≤ S.ncard := by
    have h1 : (G.vertexConnectivity.toNat : ℕ∞) = G.vertexConnectivity :=
      ENat.natCast_toNat hvc_ne_top
    rw [← Set.coe_ncard_eq_encard, ← h1] at hvc_le
    exact_mod_cast hvc_le
  have htau_isTough : G.IsTough ((S.ncard : ℝ) /
      (Nat.card (G.induce Sᶜ).ConnectedComponent : ℝ)) := by
    rw [← SimpleGraph.coe_le_toughness_iff, hS_eq]
  have hceil := htau_isTough.ceil_two_mul_le_vertexConnectivity hne
  have hceil_nat : ⌈2 * ((S.ncard : ℝ) /
      (Nat.card (G.induce Sᶜ).ConnectedComponent : ℝ))⌉₊ ≤ G.vertexConnectivity.toNat := by
    rw [← ENat.natCast_toNat hvc_ne_top] at hceil
    exact_mod_cast hceil
  rw [hS_eq]
  have hreal : (S.ncard : ℝ) / (Nat.card (G.induce Sᶜ).ConnectedComponent : ℝ) ≤
      (G.vertexConnectivity.toNat : ℝ) / 2 := by
    have h1 : 2 * ((S.ncard : ℝ) / (Nat.card (G.induce Sᶜ).ConnectedComponent : ℝ)) ≤
        (⌈2 * ((S.ncard : ℝ) / (Nat.card (G.induce Sᶜ).ConnectedComponent : ℝ))⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h2 : (⌈2 * ((S.ncard : ℝ) / (Nat.card (G.induce Sᶜ).ConnectedComponent : ℝ))⌉₊ : ℝ) ≤
        (G.vertexConnectivity.toNat : ℝ) := by exact_mod_cast hceil_nat
    linarith
  exact_mod_cast hreal

/-- **Proposition 2.3** (`arXiv:2406.17089`, Hoàng 1995): if `G` is a non-complete `t`-tough finite
simple graph, then `2 * t ≤ δ(G)`. -/
theorem proposition_2_3 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : ℝ} (hne : G ≠ ⊤) (ht : G.IsTough t) :
    2 * t ≤ (G.minDegree : ℝ) := by
  classical
  have hcard : 2 ≤ Fintype.card V := by
    by_contra! hlt
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact hne (Subsingleton.elim G ⊤)
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  rw [hv]
  have hdeg_lt : G.degree v < Fintype.card V - 1 := by
    by_contra! hge
    apply hne
    rw [eq_top_iff_forall_ne_adj]
    intro x y hxy
    have hdx : G.degree x = Fintype.card V - 1 :=
      le_antisymm (Nat.le_sub_one_of_lt (G.degree_lt_card_verts x))
        (hge.trans (hv.symm ▸ G.minDegree_le_degree x))
    exact ((G.degree_eq_card_sub_one x).mp hdx) hxy
  let S : Set V := G.neighborSet v
  have hS_ncard : S.ncard = G.degree v := G.ncard_neighborSet v
  have hv_mem : v ∈ Sᶜ := G.notMem_neighborSet_self
  have hex_w : ∃ w : V, w ≠ v ∧ w ∈ Sᶜ := by
    have hsub : (insert v (G.neighborFinset v)).card < (univ : Finset V).card := by
      rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
        G.card_neighborFinset_eq_degree, Finset.card_univ]
      omega
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hsub
    rw [Finset.mem_insert, mem_neighborFinset, not_or] at hw
    exact ⟨w, hw.1, hw.2⟩
  obtain ⟨w, hwv, hw_mem⟩ := hex_w
  have hnot_reach : ¬ (G.induce Sᶜ).Reachable ⟨v, hv_mem⟩ ⟨w, hw_mem⟩ := by
    rintro ⟨p⟩
    cases p with
    | nil => exact hwv rfl
    | @cons _ b _ hadj _ =>
      exact b.2 hadj
  have hc2 : 2 ≤ Nat.card (G.induce Sᶜ).ConnectedComponent := by
    have hne_cc :
        (G.induce Sᶜ).connectedComponentMk ⟨v, hv_mem⟩ ≠
          (G.induce Sᶜ).connectedComponentMk ⟨w, hw_mem⟩ :=
      fun h ↦ hnot_reach (ConnectedComponent.exact h)
    have hnt : Nontrivial (G.induce Sᶜ).ConnectedComponent := ⟨_, _, hne_cc⟩
    exact Finite.one_lt_card_iff_nontrivial.mpr hnt
  have hle := (SimpleGraph.isTough_iff.mp ht) S hc2
  rw [hS_ncard] at hle
  have hc2R : (2 : ℝ) ≤ (Nat.card (G.induce Sᶜ).ConnectedComponent : ℝ) := by exact_mod_cast hc2
  rcases le_or_gt t 0 with ht0 | ht0
  · linarith [Nat.cast_nonneg (α := ℝ) (G.degree v)]
  · nlinarith

/-- Natural-number form of Proposition 2.3: every non-complete `k`-tough finite simple graph
(`k : ℕ`) satisfies `2 * k ≤ δ(G)`. -/
theorem two_mul_le_minDegree_of_isTough_nat {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hne : G ≠ ⊤) (ht : G.IsTough (k : ℝ)) :
    2 * k ≤ G.minDegree := by
  have h := proposition_2_3 hne ht
  exact_mod_cast h

/-! ### 4. Definition 2.3: The `k`-Closure `𝒞_k(G)` -/

section KClosure

variable {V : Type*}

/-- A simple graph `G` is *`k`-closed* if every pair of distinct vertices whose neighborhood
sizes sum to at least `k` are adjacent in `G`. -/
def IsKClosed (k : ℕ) (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → k ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard → G.Adj u v

/-- Logical characterization of `IsKClosed`. -/
theorem isKClosed_iff (k : ℕ) (G : SimpleGraph V) :
    IsKClosed k G ↔
      ∀ ⦃u v : V⦄, u ≠ v → k ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard → G.Adj u v :=
  Iff.rfl

/-- Characterization of `IsKClosed` in terms of `SimpleGraph.degree`. -/
theorem isKClosed_iff_degree [Fintype V] (k : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsKClosed k G ↔ ∀ ⦃u v : V⦄, u ≠ v → k ≤ G.degree u + G.degree v → G.Adj u v := by
  simp_rw [isKClosed_iff, ncard_neighborSet]

/-- The complete graph `⊤` is `k`-closed for every `k`. -/
@[simp]
theorem isKClosed_top (k : ℕ) : IsKClosed k (⊤ : SimpleGraph V) :=
  fun _ _ huv _ ↦ (top_adj _ _).mpr huv

/-- Arbitrary infima of `k`-closed graphs are `k`-closed. -/
theorem isKClosed_sInf [Finite V] {k : ℕ} {S : Set (SimpleGraph V)}
    (hS : ∀ H ∈ S, IsKClosed k H) :
    IsKClosed k (sInf S) := fun u v huv hdeg ↦
  sInf_adj.mpr ⟨fun H hHS ↦ hS H hHS huv (hdeg.trans (Nat.add_le_add
    (Set.ncard_le_ncard (neighborSet_mono (sInf_le hHS) u))
    (Set.ncard_le_ncard (neighborSet_mono (sInf_le hHS) v)))), huv⟩

/-- One step of `k`-closure augmentation: adjoins all non-adjacent pairs with degree sum at least
`k`. -/
def kClosureStep (k : ℕ) (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (G.Adj u v ∨ k ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard)
  symm.symm _ _ h := ⟨h.1.symm, h.2.imp Adj.symm (by rw [add_comm]; exact id)⟩
  loopless.irrefl _ h := h.1 rfl

/-- Adjacency characterization of `kClosureStep`. -/
theorem kClosureStep_adj (k : ℕ) (G : SimpleGraph V) (u v : V) :
    (kClosureStep k G).Adj u v ↔
      u ≠ v ∧ (G.Adj u v ∨ k ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard) :=
  Iff.rfl

/-- Every graph is a spanning subgraph of its one-step `k`-closure augmentation. -/
theorem le_kClosureStep (k : ℕ) (G : SimpleGraph V) : G ≤ kClosureStep k G :=
  fun _ _ hadj ↦ ⟨G.ne_of_adj hadj, .inl hadj⟩

/-- Monotonicity of `kClosureStep`. -/
@[gcongr, mono]
theorem kClosureStep_mono [Finite V] (k : ℕ) {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    kClosureStep k G₁ ≤ kClosureStep k G₂ := fun u v huv ↦ by
  rw [kClosureStep_adj] at huv ⊢
  exact ⟨huv.1, huv.2.imp (fun hadj ↦ h hadj) fun hdeg ↦ hdeg.trans (Nat.add_le_add
    (Set.ncard_le_ncard (neighborSet_mono h u)) (Set.ncard_le_ncard (neighborSet_mono h v)))⟩

/-- Fixed points of `kClosureStep k` are precisely the `k`-closed graphs. -/
@[simp]
theorem kClosureStep_eq_self_iff (k : ℕ) (G : SimpleGraph V) :
    kClosureStep k G = G ↔ IsKClosed k G :=
  ⟨fun heq _ _ huv hdeg ↦ heq ▸ (kClosureStep_adj k G _ _).mpr ⟨huv, .inr hdeg⟩,
    fun hcl ↦ le_antisymm (fun _ _ h ↦ h.2.elim id (hcl h.1)) (le_kClosureStep k G)⟩

/-- **Definition 2.3** (`arXiv:2406.17089`, Bondy–Chvátal): the `k`-closure operator `𝒞_k(G)` on
`SimpleGraph V`, uniquely defined as the smallest `k`-closed spanning supergraph of `G`. -/
noncomputable def kClosure [Finite V] (k : ℕ) : ClosureOperator (SimpleGraph V) :=
  ClosureOperator.ofCompletePred (IsKClosed k) fun _ hS ↦ isKClosed_sInf hS

/-- `kClosure k G` equals the infimum of all `k`-closed spanning supergraphs of `G`. -/
theorem kClosure_apply_eq_sInf [Finite V] (k : ℕ) (G : SimpleGraph V) :
    kClosure k G = sInf {H : SimpleGraph V | G ≤ H ∧ IsKClosed k H} :=
  le_antisymm (le_sInf fun _ ⟨hGH, hH⟩ ↦ (kClosure k).closure_min hGH hH)
    (sInf_le ⟨(kClosure k).le_closure G, (kClosure k).isClosed_closure G⟩)

/-- `kClosure k G` is `k`-closed. -/
@[simp]
theorem isKClosed_kClosure [Finite V] (k : ℕ) (G : SimpleGraph V) : IsKClosed k (kClosure k G) :=
  (kClosure k).isClosed_closure G

/-- Extensivity: `G ≤ kClosure k G`. -/
theorem le_kClosure [Finite V] (k : ℕ) (G : SimpleGraph V) : G ≤ kClosure k G :=
  (kClosure k).le_closure G

/-- Minimality of `kClosure k G` among `k`-closed spanning supergraphs of `G`. -/
theorem kClosure_le_of_isKClosed [Finite V] {k : ℕ} {G H : SimpleGraph V} (hGH : G ≤ H)
    (hH : IsKClosed k H) : kClosure k G ≤ H :=
  (kClosure k).closure_min hGH hH

/-- Monotonicity of `kClosure k`. -/
@[gcongr, mono]
theorem kClosure_mono [Finite V] (k : ℕ) {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    kClosure k G₁ ≤ kClosure k G₂ :=
  (kClosure k).monotone h

/-- Idempotence of `kClosure k`. -/
theorem kClosure_idem [Finite V] (k : ℕ) (G : SimpleGraph V) :
    kClosure k (kClosure k G) = kClosure k G :=
  (kClosure k).idempotent G

/-- `kClosure k G = G` iff `G` is `k`-closed. -/
@[simp]
theorem kClosure_eq_self_iff [Finite V] (k : ℕ) (G : SimpleGraph V) :
    kClosure k G = G ↔ IsKClosed k G :=
  ((kClosure k).isClosed_iff (x := G)).symm

/-- One-step augmentation stays below `kClosure k G`. -/
theorem kClosureStep_le_kClosure [Finite V] (k : ℕ) (G : SimpleGraph V) :
    kClosureStep k G ≤ kClosure k G :=
  (kClosureStep_mono k (le_kClosure k G)).trans_eq
    ((kClosureStep_eq_self_iff k _).mpr (isKClosed_kClosure k G))

/-- Applying `kClosure k` after `kClosureStep k` leaves the closure unchanged. -/
@[simp]
theorem kClosure_kClosureStep [Finite V] (k : ℕ) (G : SimpleGraph V) :
    kClosure k (kClosureStep k G) = kClosure k G :=
  le_antisymm
    (kClosure_le_of_isKClosed (kClosureStep_le_kClosure k G) (isKClosed_kClosure k G))
    (kClosure_mono k (le_kClosureStep k G))

/-- At `k = Fintype.card V`, `kClosure` coincides with `SimpleGraph.bondyChvatalClosure`. -/
theorem kClosure_card_eq_bondyChvatalClosure [Fintype V] (G : SimpleGraph V) :
    kClosure (Fintype.card V) G = SimpleGraph.bondyChvatalClosure G := by
  rw [kClosure_apply_eq_sInf, SimpleGraph.bondyChvatalClosure_apply_eq_sInf]
  rfl

/-- Taking the `k`-closure preserves `t`-toughness for `0 ≤ t`. -/
theorem IsTough.kClosure [Finite V] {G : SimpleGraph V} {t : ℝ} (ht0 : 0 ≤ t)
    (ht : G.IsTough t) (k : ℕ) : (kClosure k G).IsTough t :=
  ht.mono ht0 (le_kClosure k G)

end KClosure

/-! ### 5. Degree-Sequence Predicate `P(t)` and Exceptional Graph `S_n` -/

/-- The nondecreasing degree sequence `d_1 ≤ d_2 ≤ ⋯ ≤ d_n` of a finite simple graph `G`, indexed
by `Fin (Fintype.card V)`. -/
noncomputable def sortedDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Fin (Fintype.card V) → ℕ :=
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  fun i ↦ G.degree (e (Tuple.sort (fun j ↦ G.degree (e j)) i))

/-- `sortedDegree G` is monotone nondecreasing. -/
theorem monotone_sortedDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Monotone (sortedDegree G) :=
  Tuple.monotone_sort (fun j ↦ G.degree ((Fintype.equivFin V).symm j))

/-- Hoàng's degree-sequence predicate `P(t)` (`arXiv:2406.17089`, Section 2): for every integer `i`
with `t ≤ i < n / 2`, `d_i ≤ i` implies `d_{n - i + t} ≥ n - i` (in 1-based indexing). -/
def SatisfiesHoangCond {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) : Prop :=
  ∀ (i : Fin (Fintype.card V)) (ht : t ≤ i.val + 1) (_hlt : 2 * (i.val + 1) < Fintype.card V),
    sortedDegree G i ≤ i.val + 1 →
      Fintype.card V - (i.val + 1) ≤
        sortedDegree G ⟨Fintype.card V - (i.val + 1) + t - 1, by omega⟩

/-- The exceptional graph `S_{4k}` of Proposition 2.10 (Figure 1, `arXiv:2406.17089`) on
`Fin (2 * k) ⊕ Fin (2 * k)` (`n = 4 * k` vertices): a clique `K_{2k}` on `Sum.inl`, a perfect
matching pairing `2j` with `2j + 1` on `Sum.inr`, and a perfect matching joining `Sum.inl i` to
`Sum.inr i`. -/
def exceptionalGraphS (k : ℕ) : SimpleGraph (Fin (2 * k) ⊕ Fin (2 * k)) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inl j => i ≠ j
    | Sum.inr i, Sum.inr j =>
        (i.val % 2 = 0 ∧ j.val = i.val + 1) ∨ (j.val % 2 = 0 ∧ i.val = j.val + 1)
    | Sum.inl i, Sum.inr j => i = j
    | Sum.inr i, Sum.inl j => i = j
  symm.symm u v h := by
    cases u <;> cases v <;> simp only at h ⊢
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · exact h.symm
  loopless.irrefl u h := by
    cases u <;> simp only at h
    · exact h rfl
    · omega

/-- Decidable adjacency instance for `exceptionalGraphS`. -/
instance instDecidableRelExceptionalGraphS (k : ℕ) : DecidableRel (exceptionalGraphS k).Adj := by
  intro u v
  cases u with
  | inl i =>
    cases v with
    | inl j => exact inferInstanceAs (Decidable (i ≠ j))
    | inr j => exact inferInstanceAs (Decidable (i = j))
  | inr i =>
    cases v with
    | inl j => exact inferInstanceAs (Decidable (i = j))
    | inr j =>
      exact inferInstanceAs (Decidable ((i.val % 2 = 0 ∧ j.val = i.val + 1) ∨
        (j.val % 2 = 0 ∧ i.val = j.val + 1)))

/-! ### 6. Lemma 2.3: Toughness of Complete Bipartite Graphs -/

private lemma natCard_connectedComponent_induce_le_ncard {V : Type*} [Finite V]
    (G : SimpleGraph V) (S : Set V) :
    Nat.card (G.induce S).ConnectedComponent ≤ S.ncard := by
  rw [← Nat.card_coe_set_eq S]
  exact Nat.card_le_card_of_surjective (G.induce S).connectedComponentMk Quot.mk_surjective

/-- For `m ≤ n` and `1 ≤ n`, `K_{m,n}` is `(m / n)`-tough. -/
theorem isTough_completeBipartiteGraph {m n : ℕ} (hmn : m ≤ n) (hn : 1 ≤ n) :
    (completeBipartiteGraph (Fin m) (Fin n)).IsTough ((m : ℝ) / (n : ℝ)) := by
  rw [SimpleGraph.isTough_iff]
  intro S hc
  by_cases hL : ((Sum.inl ⁻¹' S)ᶜ : Set (Fin m)).Nonempty
  · by_cases hR : ((Sum.inr ⁻¹' S)ᶜ : Set (Fin n)).Nonempty
    · obtain ⟨a₀, ha₀⟩ := hL
      obtain ⟨b₀, hb₀⟩ := hR
      have hadj₀ : ((completeBipartiteGraph (Fin m) (Fin n)).induce Sᶜ).Adj
          ⟨Sum.inl a₀, ha₀⟩ ⟨Sum.inr b₀, hb₀⟩ := by simp
      have hreach₀ : ∀ x : ↑Sᶜ,
          ((completeBipartiteGraph (Fin m) (Fin n)).induce Sᶜ).Reachable
            ⟨Sum.inl a₀, ha₀⟩ x := by
        rintro ⟨x | y, _⟩
        · exact hadj₀.reachable.trans (Adj.reachable (by simp))
        · exact Adj.reachable (by simp)
      have hpre : ((completeBipartiteGraph (Fin m) (Fin n)).induce Sᶜ).Preconnected :=
        fun x y ↦ (hreach₀ x).symm.trans (hreach₀ y)
      have hle1 := Finite.card_le_one_iff_subsingleton.mpr hpre.subsingleton_connectedComponent
      omega
    · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hR
      have hR_sub : Set.range (Sum.inr : Fin n → Fin m ⊕ Fin n) ⊆ S := by
        rintro _ ⟨j, rfl⟩; exact Set.eq_univ_iff_forall.mp hR j
      have hS_ge : n ≤ S.ncard := by
        have hcard : (Set.range (Sum.inr : Fin n → Fin m ⊕ Fin n)).ncard = n := by
          rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card,
            Fintype.card_fin]
        exact hcard.symm.le.trans (Set.ncard_le_ncard hR_sub (Set.toFinite S))
      have hSc_sub : Sᶜ ⊆ Set.range (Sum.inl : Fin m → Fin m ⊕ Fin n) := by
        rintro (i | j) hx
        · exact ⟨i, rfl⟩
        · exact (hx (Set.eq_univ_iff_forall.mp hR j)).elim
      have hc_le :
          Nat.card ((completeBipartiteGraph (Fin m) (Fin n)).induce Sᶜ).ConnectedComponent ≤ m := by
        have hcard : (Set.range (Sum.inl : Fin m → Fin m ⊕ Fin n)).ncard = m := by
          rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card,
            Fintype.card_fin]
        exact (natCard_connectedComponent_induce_le_ncard _ Sᶜ).trans
          ((Set.ncard_le_ncard hSc_sub (Set.toFinite _)).trans hcard.le)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hn_pos]
      have hc_real :
          (Nat.card ((completeBipartiteGraph (Fin m) (Fin n)).induce Sᶜ).ConnectedComponent : ℝ) ≤
            (m : ℝ) := by exact_mod_cast hc_le
      have hS_real : (n : ℝ) ≤ (S.ncard : ℝ) := by exact_mod_cast hS_ge
      have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      nlinarith
  · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hL
    have hL_sub : Set.range (Sum.inl : Fin m → Fin m ⊕ Fin n) ⊆ S := by
      rintro _ ⟨i, rfl⟩; exact Set.eq_univ_iff_forall.mp hL i
    have hS_ge : m ≤ S.ncard := by
      have hcard : (Set.range (Sum.inl : Fin m → Fin m ⊕ Fin n)).ncard = m := by
        rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card,
          Fintype.card_fin]
      exact hcard.symm.le.trans (Set.ncard_le_ncard hL_sub (Set.toFinite S))
    have hSc_sub : Sᶜ ⊆ Set.range (Sum.inr : Fin n → Fin m ⊕ Fin n) := by
      rintro (i | j) hx
      · exact (hx (Set.eq_univ_iff_forall.mp hL i)).elim
      · exact ⟨j, rfl⟩
    have hc_le :
        Nat.card ((completeBipartiteGraph (Fin m) (Fin n)).induce Sᶜ).ConnectedComponent ≤ n := by
      have hcard : (Set.range (Sum.inr : Fin n → Fin m ⊕ Fin n)).ncard = n := by
        rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card,
          Fintype.card_fin]
      exact (natCard_connectedComponent_induce_le_ncard _ Sᶜ).trans
        ((Set.ncard_le_ncard hSc_sub (Set.toFinite _)).trans hcard.le)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hn_pos]
    have hc_real :
        (Nat.card ((completeBipartiteGraph (Fin m) (Fin n)).induce Sᶜ).ConnectedComponent : ℝ) ≤
          (n : ℝ) := by exact_mod_cast hc_le
    have hS_real : (m : ℝ) ≤ (S.ncard : ℝ) := by exact_mod_cast hS_ge
    nlinarith

/-- **Lemma 2.3** (`arXiv:2406.17089`, Chvátal): for `m ≤ n` with `2 ≤ n` (the non-complete
complete bipartite graphs `K_{m,n}`), `τ(K_{m,n}) = m / n`. -/
theorem lemma_2_3 {m n : ℕ} (hmn : m ≤ n) (hn : 2 ≤ n) :
    (completeBipartiteGraph (Fin m) (Fin n)).toughness =
      (((m : ℝ) / (n : ℝ) : ℝ) : EReal) := by
  refine le_antisymm ?_
    (SimpleGraph.coe_le_toughness_iff.mpr (isTough_completeBipartiteGraph hmn (by omega)))
  let I : Set (Fin m ⊕ Fin n) := Set.range Sum.inr
  have hI : (completeBipartiteGraph (Fin m) (Fin n)).IsIndepSet I := by
    rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ _; simp
  have hI_card : I.ncard = n := by
    rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hc :
      Nat.card ((completeBipartiteGraph (Fin m) (Fin n)).induce Iᶜᶜ).ConnectedComponent = n := by
    rw [compl_compl, SimpleGraph.natCard_connectedComponent_induce_of_isIndepSet hI, hI_card]
  have hIc_card : Iᶜ.ncard = m := by
    have hsum := Set.ncard_add_ncard_compl I
    rw [hI_card, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin] at hsum
    omega
  refine SimpleGraph.toughness_le_of_cut (S := Iᶜ) (by omega) ?_
  rw [hc, hIc_card]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  linarith [div_mul_cancel₀ (m : ℝ) hn_ne]

/-- Boundary note for Lemma 2.3: when `m = n = 1`, `K_{1,1} ≅ K_2` is complete, so
`τ(K_{1,1}) = ⊤` rather than `1`. -/
theorem toughness_completeBipartiteGraph_one_one :
    (completeBipartiteGraph (Fin 1) (Fin 1)).toughness = ⊤ := by
  rw [SimpleGraph.toughness_eq_top_iff]
  ext u v
  cases u with
  | inl a =>
    cases v with
    | inl b => simp [Subsingleton.elim a b]
    | inr b => simp
  | inr a =>
    cases v with
    | inl b => simp
    | inr b => simp [Subsingleton.elim a b]

/-- A star `K_{1, n - 1}` with `3 ≤ n` is not `1`-tough (its toughness is `1 / (n - 1) < 1`). -/
theorem not_isTough_one_star {n : ℕ} (hn : 3 ≤ n) :
    ¬ (completeBipartiteGraph (Fin 1) (Fin (n - 1))).IsTough 1 := by
  intro ht
  have hle : ((1 : ℝ) : EReal) ≤ (completeBipartiteGraph (Fin 1) (Fin (n - 1))).toughness :=
    SimpleGraph.coe_le_toughness_iff.mpr ht
  rw [lemma_2_3 (by omega) (by omega)] at hle
  have hreal : (1 : ℝ) ≤ (1 : ℝ) / ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hle
  have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    have : 2 ≤ n - 1 := by omega
    positivity
  have h2 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n - 1 by omega)
  rw [le_div_iff₀ hpos] at hreal
  linarith

end Papers.arxiv_2406_17089
