module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Zhao, Xiao-Dong Zhang, "Localized
   version of hypergraph Erdős-Gallai Theorem", arXiv:2404.00873,
   https://arxiv.org/abs/2404.00873v1, DOI: https://doi.org/10.1016/j.disc.2024.114293. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosGallaiCliques
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Operations

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Classical and Localized Graph Extremal Theorems (Section 1)

This module formalizes the classical Erdős–Gallai path theorem, the Bradač /
Malec–Tompkins localized Turán theorem, and the Malec–Tompkins localized
Erdős–Gallai theorem with sharp equality characterization from Section 1 of
Kai Zhao and Xiao-Dong Zhang, *Localized version of hypergraph Erdős-Gallai Theorem*
(`arXiv:2404.00873v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_00873.two_mul_extremalNumber_pathGraph_le`,
  `Papers.arxiv_2404_00873.erdos_gallai_graph`: Theorem 1.1, bounding the
  extremal number $\mathrm{ex}(n, P_k) \le \frac{n}{2}(k - 1)$ for all $k \ge 1$ and
  $n \in \mathbb{N}$ (generalizing $n \ge k \ge 1$).
- `Papers.arxiv_2404_00873.graphEdgeCliqueWeight`,
  `Papers.arxiv_2404_00873.graphEdgeCliqueWeight_eq_sSup_copy`,
  `Papers.arxiv_2404_00873.graphEdgeCliqueWeight_eq_sSup_subgraph_iso`,
  `localized_turan`: edge clique weight $w(e)$ and Theorem 1.6, $\sum_{e \in E(G)}
  \frac{w(e)}{w(e) - 1} \le \frac{n^2}{2}$.
- `Papers.arxiv_2404_00873.graphEdgePathWeight`,
  `Papers.arxiv_2404_00873.graphEdgePathWeight_eq_sSup_copy`,
  `Papers.arxiv_2404_00873.graphEdgePathWeight_eq_sSup_subgraph_iso`,
  `Papers.arxiv_2404_00873.malec_tompkins_ineq`,
  `malec_tompkins_eq_iff`: edge path weight $p(e)$ and Theorem 1.7, $\sum_{e \in E(G)}
  \frac{2}{p(e)} \le n$ with equality if and only if every
  connected component of $G$ is a clique of order at least $2$.
- `Papers.arxiv_2404_00873.malec_tompkins_verbatim_equality_counterexample`: concrete `Fin 3`
  counterexample (`SimpleGraph.edge 0 1`) showing why isolated vertices must be excluded in the
  equality condition of Theorem 1.7.

## Source correspondence

- `main.tex`, Section 1, Theorem 1.1 (`\label{theg}`, L80–83):
  `two_mul_extremalNumber_pathGraph_le`, `erdos_gallai_graph`.
- `main.tex`, Section 1, Theorem 1.6 (`\label{turan}`, L118–124):
  `graphEdgeCliqueWeight`, `localized_turan`.
- `main.tex`, Section 1, Theorem 1.7 (`\label{thdm}`, L127–135):
  `graphEdgePathWeight`, `malec_tompkins_ineq`, `malec_tompkins_eq_iff`.

## Formalization Notes

- In `main.tex`, Theorem 1.7 (`\label{thdm}`, L134), the equality
  condition is stated as "if and only if each component is a clique" (as in Malec and Tompkins
  2023 when isolated vertices are implicitly excluded or noted separately). An isolated vertex is
  a connected component whose vertex set of cardinality $1$ is vacuously a clique ($K_1$) while
  contributing $0 < 1$ to $\sum_{e \in E(G)} 2 / p(e)$. Thus on `Fin 3`, the single-edge graph
  `SimpleGraph.edge 0 1` has components $\{0, 1\} \cong K_2$ and $\{2\} \cong K_1$ (both cliques),
  yet $\sum_{e \in E(G)} 2 / p(e) = 2 \ne 3$ (`malec_tompkins_verbatim_equality_counterexample`).
  The sharp necessary and sufficient condition requires each connected component to be a clique of
  size at least $2$ (`malec_tompkins_eq_iff`).
-/

public section

namespace Papers.arxiv_2404_00873

open Finset SimpleGraph

/-! ### Theorem 1.1: Classical Erdős–Gallai path theorem -/

section ErdosGallaiGraph

private def walkOfFinChain {V : Type*} {G : SimpleGraph V} :
    ∀ (k : ℕ) (f : Fin (k + 1) → V) (_ : ∀ i : Fin k, G.Adj (f i.castSucc) (f i.succ)),
      G.Walk (f 0) (f (Fin.last k))
  | 0, _, _ => .nil
  | k + 1, f, hadj =>
    Walk.cons (by simpa [Fin.castSucc_zero] using hadj 0)
      (walkOfFinChain k (fun i ↦ f i.succ) fun i ↦ by rw [Fin.succ_castSucc]; exact hadj i.succ)

private lemma walkOfFinChain_spec {V : Type*} {G : SimpleGraph V} :
    ∀ (k : ℕ) (f : Fin (k + 1) → V) (hadj : ∀ i : Fin k, G.Adj (f i.castSucc) (f i.succ)),
      (walkOfFinChain k f hadj).support = List.ofFn f ∧
      (walkOfFinChain k f hadj).edges =
        List.ofFn (fun i : Fin k ↦ s(f i.castSucc, f i.succ)) ∧
      (walkOfFinChain k f hadj).length = k
  | 0, f, _ => by simp [walkOfFinChain]
  | k + 1, f, hadj => by
    obtain ⟨hs, he, hl⟩ := walkOfFinChain_spec k (fun i ↦ f i.succ) fun i ↦ by
      rw [Fin.succ_castSucc]; exact hadj i.succ
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [walkOfFinChain]; rw [Walk.support_cons, hs, List.ofFn_succ (f := f)]
    · dsimp only [walkOfFinChain]
      rw [Walk.edges_cons, he, List.ofFn_succ, Fin.castSucc_zero]; rfl
    · dsimp only [walkOfFinChain]; rw [Walk.length_cons, hl]

private def walkOfPathGraphCopy {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (f : SimpleGraph.Copy (SimpleGraph.pathGraph (k + 1)) G) : G.Walk (f 0) (f (Fin.last k)) :=
  walkOfFinChain k f fun _ ↦ f.toHom.map_adj (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))

private lemma walkOfPathGraphCopy_spec {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (f : SimpleGraph.Copy (SimpleGraph.pathGraph (k + 1)) G) :
    (walkOfPathGraphCopy f).support = List.ofFn f ∧
    (walkOfPathGraphCopy f).edges = List.ofFn (fun i : Fin k ↦ s(f i.castSucc, f i.succ)) ∧
    (walkOfPathGraphCopy f).length = k :=
  walkOfFinChain_spec k f _

private lemma walkOfPathGraphCopy_isPath {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (f : SimpleGraph.Copy (SimpleGraph.pathGraph (k + 1)) G) :
    (walkOfPathGraphCopy f).IsPath := by
  rw [Walk.isPath_def, (walkOfPathGraphCopy_spec f).1, List.nodup_ofFn]; exact f.injective

/-- A simple graph `G` is `SimpleGraph.pathGraph (k + 1)`-free if and only if
`G.IsPathGraphFree k` (it contains no path walk of length `k`). -/
theorem pathGraph_free_iff_isPathGraphFree {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    (SimpleGraph.pathGraph (k + 1)).Free G ↔ G.IsPathGraphFree k := by
  rw [SimpleGraph.isPathGraphFree_iff_not_exists_isPath_length_eq]
  exact ⟨fun hfree ⟨_, _, p, hp, hlen⟩ ↦ hfree (hlen ▸ hp.isContained_pathGraph),
    fun hn ⟨f⟩ ↦ hn ⟨f 0, f (Fin.last k), walkOfPathGraphCopy f, walkOfPathGraphCopy_isPath f,
      (walkOfPathGraphCopy_spec f).2.2⟩⟩

/-- Natural-number form of the classical Erdős–Gallai path theorem: for every `1 ≤ k` and `n`,
`2 * ex(n, P_k) ≤ n * (k - 1)`. -/
theorem two_mul_extremalNumber_pathGraph_le {n k : ℕ} (hk : 1 ≤ k) :
    2 * SimpleGraph.extremalNumber n (SimpleGraph.pathGraph (k + 1)) ≤ n * (k - 1) := by
  rcases Nat.eq_zero_or_pos (SimpleGraph.extremalNumber n (SimpleGraph.pathGraph (k + 1))) with
    h0 | hpos
  · simp [h0]
  · have hlt : SimpleGraph.extremalNumber n (SimpleGraph.pathGraph (k + 1)) - 1 <
        SimpleGraph.extremalNumber (Fintype.card (Fin n)) (SimpleGraph.pathGraph (k + 1)) := by
      rw [Fintype.card_fin]; omega
    obtain ⟨G, _, hfree, hcard⟩ := (SimpleGraph.lt_extremalNumber_iff _ _).mp hlt
    have hcard' := Nat.le_of_pred_lt hcard
    have hle := (pathGraph_free_iff_isPathGraphFree.mp hfree).two_mul_card_edgeFinset_le hk
    rw [Fintype.card_fin, Nat.mul_comm (k - 1) n] at hle
    omega

/-- Classical Erdős–Gallai path theorem: for every `1 ≤ k` and `n : ℕ` (generalizing `k ≤ n`),
`ex(n, P_k) ≤ (n / 2) * (k - 1)`. -/
theorem erdos_gallai_graph {n k : ℕ} (hk : 1 ≤ k) :
    (SimpleGraph.extremalNumber n (SimpleGraph.pathGraph (k + 1)) : ℝ) ≤
      (n : ℝ) / 2 * ((k : ℝ) - 1) := by
  have h : (2 * SimpleGraph.extremalNumber n (SimpleGraph.pathGraph (k + 1)) : ℝ) ≤
      (n : ℝ) * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast two_mul_extremalNumber_pathGraph_le hk
  rw [Nat.cast_sub hk, Nat.cast_one] at h; linarith

end ErdosGallaiGraph

/-! ### Theorem 1.6: Localized Turán theorem -/

section LocalizedTuran

/-- The localized edge clique weight `w(e)` of `e : Sym2 V` in `G`: the supremum of `r` such that
`e` is contained in an `r`-clique of `G`. -/
noncomputable def graphEdgeCliqueWeight {V : Type*} (G : SimpleGraph V) (e : Sym2 V) : ℕ :=
  sSup {r : ℕ | ∃ s : Finset V, G.IsNClique r s ∧ ∀ x ∈ e, x ∈ s}

lemma graphEdgeCliqueWeight_def {V : Type*} (G : SimpleGraph V) (e : Sym2 V) :
    graphEdgeCliqueWeight G e =
      sSup {r : ℕ | ∃ s : Finset V, G.IsNClique r s ∧ ∀ x ∈ e, x ∈ s} := by rfl

private lemma edgeCliqueSizes_eq_copy_set {V : Type*} {G : SimpleGraph V} {e : Sym2 V} :
    {r : ℕ | ∃ s : Finset V, G.IsNClique r s ∧ ∀ x ∈ e, x ∈ s} =
      {r : ℕ | ∃ f : SimpleGraph.Copy (⊤ : SimpleGraph (Fin r)) G, ∀ x ∈ e, x ∈ Set.range f} := by
  classical
  ext r; constructor
  · rintro ⟨s, hs, habs⟩
    let eqv : Fin r ≃ s := (s.equivFinOfCardEq hs.card_eq).symm
    let f : SimpleGraph.Copy (⊤ : SimpleGraph (Fin r)) G :=
      { toHom :=
          { toFun := fun i ↦ (eqv i).1
            map_rel' := fun hij ↦
              hs.isClique (eqv _).2 (eqv _).2 fun hEq ↦ hij (eqv.injective (Subtype.ext hEq)) }
        injective' := fun _ _ hEq ↦ eqv.injective (Subtype.ext hEq) }
    refine ⟨f, fun x hx ↦ ⟨eqv.symm ⟨x, habs x hx⟩, ?_⟩⟩
    change (eqv (eqv.symm ⟨x, habs x hx⟩)).1 = x; simp
  · rintro ⟨f, habf⟩
    refine ⟨Finset.univ.map f.toEmbedding, ⟨?_, by simp⟩, fun x hx ↦ ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_univ, true_and] at hx hy
      rcases hx with ⟨i, rfl⟩; rcases hy with ⟨j, rfl⟩
      exact f.toHom.map_adj (show (⊤ : SimpleGraph (Fin r)).Adj i j from
        fun h ↦ hxy (congrArg f h))
    · rcases habf x hx with ⟨i, rfl⟩; exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩

/-- Equivalence of `graphEdgeCliqueWeight` with the supremum of `r` such that a copy of `K_r`
(`⊤ : SimpleGraph (Fin r)`) in `G` covers the endpoints of `e`. -/
theorem graphEdgeCliqueWeight_eq_sSup_copy {V : Type*} (G : SimpleGraph V) (e : Sym2 V) :
    graphEdgeCliqueWeight G e =
      sSup {r : ℕ | ∃ f : SimpleGraph.Copy (⊤ : SimpleGraph (Fin r)) G,
        ∀ x ∈ e, x ∈ Set.range f} := by
  rw [graphEdgeCliqueWeight_def, edgeCliqueSizes_eq_copy_set]

/-- Equivalence of `graphEdgeCliqueWeight` for `e ∈ G.edgeSet` with the maximum `r` such that `e`
lies in the edge set of a subgraph of `G` isomorphic to `K_r`. -/
theorem graphEdgeCliqueWeight_eq_sSup_subgraph_iso {V : Type*} {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) :
    graphEdgeCliqueWeight G e =
      sSup {r : ℕ | ∃ H : G.Subgraph,
        Nonempty ((⊤ : SimpleGraph (Fin r)) ≃g H.coe) ∧ e ∈ H.edgeSet} := by
  induction e using Sym2.ind with
  | _ a b =>
    have hadj : G.Adj a b := he
    rw [graphEdgeCliqueWeight_def, edgeCliqueSizes_eq_copy_set]
    congr 1; ext r; constructor
    · rintro ⟨f, habf⟩
      rcases habf a (Sym2.mem_mk_left a b) with ⟨i, hi⟩
      rcases habf b (Sym2.mem_mk_right a b) with ⟨j, hj⟩
      refine ⟨f.toSubgraph, ⟨f.isoToSubgraph⟩, ?_⟩
      rw [Subgraph.mem_edgeSet]
      exact ⟨i, j, show (⊤ : SimpleGraph (Fin r)).Adj i j from
        fun h ↦ hadj.ne (hi ▸ hj ▸ congrArg f h), hi, hj⟩
    · rintro ⟨H, ⟨iso⟩, heH⟩
      refine ⟨H.coeCopy.comp iso.toCopy, fun x hx ↦ ?_⟩
      rw [Subgraph.mem_edgeSet] at heH
      have hxH : x ∈ H.verts := (Sym2.mem_iff.mp hx).elim
        (fun h ↦ h ▸ H.edge_vert heH) (fun h ↦ h ▸ H.edge_vert heH.symm)
      refine ⟨iso.symm ⟨x, hxH⟩, ?_⟩
      change (iso (iso.symm ⟨x, hxH⟩)).1 = x; simp

private lemma bddAbove_edgeCliqueSizes {V : Type*} [Finite V] (G : SimpleGraph V) (e : Sym2 V) :
    BddAbove {r : ℕ | ∃ s : Finset V, G.IsNClique r s ∧ ∀ x ∈ e, x ∈ s} := by
  cases nonempty_fintype V
  exact ⟨Fintype.card V, fun _ ⟨s, hs, _⟩ ↦ hs.card_eq ▸ s.card_le_univ⟩

private lemma pair_mem_edgeCliqueSizes {V : Type*} {G : SimpleGraph V}
    {a b : V} (hab : G.Adj a b) :
    2 ∈ {r : ℕ | ∃ s : Finset V, G.IsNClique r s ∧ ∀ x ∈ s(a, b), x ∈ s} := by
  classical
  refine ⟨{a, b}, ⟨?_, Finset.card_pair hab.ne⟩, fun x hx ↦ ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hab
    · exact hab.symm
    · exact absurd rfl hxy
  · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp

/-- Every edge `e ∈ G.edgeSet` in a finite graph has `2 ≤ graphEdgeCliqueWeight G e`. -/
theorem two_le_graphEdgeCliqueWeight {V : Type*} [Finite V] {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) : 2 ≤ graphEdgeCliqueWeight G e := by
  induction e using Sym2.ind with
  | _ a b => exact le_csSup (bddAbove_edgeCliqueSizes G s(a, b)) (pair_mem_edgeCliqueSizes he)

private noncomputable def turanEdgeWt {V : Type*} (G : SimpleGraph V) (e : Sym2 V) : ℝ :=
  (graphEdgeCliqueWeight G e : ℝ) / ((graphEdgeCliqueWeight G e : ℝ) - 1)

private noncomputable def turanAdjWt {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) : ℝ :=
  if G.Adj x y then turanEdgeWt G s(x, y) else 0

private lemma turanAdjWt_comm {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    turanAdjWt G x y = turanAdjWt G y x := by
  simp [turanAdjWt, G.adj_comm, Sym2.eq_swap]

private lemma turanEdgeWt_antitone {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (b : ℝ) / ((b : ℝ) - 1) ≤ (a : ℝ) / ((a : ℝ) - 1) := by
  have ha1 : (0 : ℝ) < (a : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (a : ℝ) := Nat.ofNat_le_cast.mpr ha; linarith
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by
    have : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab; linarith
  rw [div_le_div_iff₀ hb1 ha1]
  have : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab; nlinarith

private lemma sum_ordered_turanEdgeWt {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (∑ x : V, ∑ y : V, turanAdjWt G x y) = 2 * ∑ e ∈ G.edgeFinset, turanEdgeWt G e := by
  classical
  have hpair : ∀ e ∈ G.edgeFinset,
      (∑ x : V, ∑ y : V, if G.Adj x y ∧ s(x, y) = e then turanEdgeWt G e else 0) =
        2 * turanEdgeWt G e := by
    intro e he
    have he' : e ∈ G.edgeSet := G.mem_edgeFinset.mp he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := he'
      have hset : (Finset.univ ×ˢ Finset.univ).filter
          (fun p : V × V ↦ G.Adj p.1 p.2 ∧ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [mem_filter, mem_product, mem_univ, true_and, Sym2.eq_iff, mem_insert,
          mem_singleton, Prod.mk.injEq]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦
          h.elim (fun ⟨hx, hy⟩ ↦ ⟨hx ▸ hy ▸ hab, Or.inl ⟨hx, hy⟩⟩)
            (fun ⟨hx, hy⟩ ↦ ⟨hx ▸ hy ▸ hab.symm, Or.inr ⟨hx, hy⟩⟩)⟩
      rw [← Finset.sum_product', ← Finset.sum_filter, hset,
        Finset.sum_pair (fun h ↦ hab.ne (Prod.mk.inj h).1)]; ring
  rw [Finset.mul_sum, ← Finset.sum_congr rfl hpair,
    Finset.sum_comm (s := G.edgeFinset) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm (s := G.edgeFinset) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hxy : G.Adj x y
  · have he : s(x, y) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hxy
    simp [turanAdjWt, hxy, he]
  · simp [turanAdjWt, hxy]

private lemma isNClique_map_iso {V : Type*} {G : SimpleGraph V} {m : ℕ} {s : Finset V}
    (hs : G.IsNClique m s) (φ : G ≃g G) : G.IsNClique m (s.map φ.toEquiv.toEmbedding) := by
  refine ⟨?_, by simp [hs.card_eq]⟩
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding] at hx hy
  rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
  exact φ.map_rel_iff.mpr (hs.isClique ha hb fun h ↦ hxy (congrArg φ h))

private lemma graphEdgeCliqueWeight_iso_map {V : Type*} (G : SimpleGraph V) (φ : G ≃g G)
    (e : Sym2 V) : graphEdgeCliqueWeight G (e.map φ) = graphEdgeCliqueWeight G e := by
  have hle : ∀ (ψ : G ≃g G) (e' : Sym2 V),
      {r : ℕ | ∃ s : Finset V, G.IsNClique r s ∧ ∀ x ∈ e', x ∈ s} ⊆
        {r : ℕ | ∃ s : Finset V, G.IsNClique r s ∧ ∀ y ∈ e'.map ψ, y ∈ s} := by
    rintro ψ e' r ⟨s, hs, hes⟩
    refine ⟨s.map ψ.toEquiv.toEmbedding, isNClique_map_iso hs ψ, fun y hy ↦ ?_⟩
    rcases Sym2.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact Finset.mem_map.mpr ⟨x, hes x hx, rfl⟩
  rw [graphEdgeCliqueWeight_def, graphEdgeCliqueWeight_def]
  refine congrArg sSup (Set.Subset.antisymm ?_ (hle φ e))
  intro r hr
  have hcomp : (⇑φ.symm ∘ ⇑φ : V → V) = id := by ext; simp
  simpa [Sym2.map_map, hcomp] using hle φ.symm (e.map φ) hr

private def twinSwapIso {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a u : V} (htwin : G.neighborFinset a = G.neighborFinset u) :
    G ≃g G where
  toEquiv := Equiv.swap a u
  map_rel_iff' := by
    have hnb : ∀ z : V, G.neighborFinset (Equiv.swap a u z) = G.neighborFinset z := fun z ↦ by
      by_cases hza : z = a
      · rw [hza, Equiv.swap_apply_left, htwin]
      · by_cases hzu : z = u
        · rw [hzu, Equiv.swap_apply_right, htwin]
        · rw [Equiv.swap_apply_of_ne_of_ne hza hzu]
    have hadj : ∀ p q : V, G.Adj (Equiv.swap a u p) q ↔ G.Adj p q := fun p q ↦ by
      rw [← mem_neighborFinset, hnb p, mem_neighborFinset]
    intro x y
    exact (hadj x (Equiv.swap a u y)).trans
      ((G.adj_comm _ _).trans ((hadj y x).trans (G.adj_comm _ _)))

private lemma incWt_eq_of_neighborFinset_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a u : V}
    (htwin : G.neighborFinset a = G.neighborFinset u) :
    (∑ y : V, turanAdjWt G a y) = ∑ y : V, turanAdjWt G u y := by
  classical
  let φ : G ≃g G := twinSwapIso htwin
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hadj : G.Adj a y ↔ G.Adj u y := by rw [← mem_neighborFinset, htwin, mem_neighborFinset]
  by_cases hay : G.Adj a y
  · have huy : G.Adj u y := hadj.mp hay
    have hmap : Sym2.map φ s(a, y) = s(u, y) := by
      simp [φ, twinSwapIso, Equiv.swap_apply_of_ne_of_ne hay.ne.symm huy.ne.symm]
    simp only [turanAdjWt, hay, huy, ↓reduceIte, turanEdgeWt, ← hmap,
      graphEdgeCliqueWeight_iso_map G φ]
  · simp [turanAdjWt, hay, mt hadj.mpr hay]

private lemma localized_turan_complete_multipartite {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hbase : ∀ u v : V, ¬ G.Adj u v → G.neighborFinset u = G.neighborFinset v) :
    ∑ e ∈ G.edgeFinset, turanEdgeWt G e ≤ (Fintype.card V : ℝ) ^ 2 / 2 := by
  classical
  by_cases hE : G.edgeFinset = ∅
  · rw [hE, Finset.sum_empty]; positivity
  · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hE
    let Mset : Set ℕ := {r : ℕ | ∃ s : Finset V, G.IsNClique r s}
    have hMbdd : BddAbove Mset := ⟨Fintype.card V, fun _ ⟨s, hs⟩ ↦ hs.card_eq ▸ s.card_le_univ⟩
    obtain ⟨s₀, hs₀⟩ := (Nat.sSup_mem ⟨0, ∅, SimpleGraph.isNClique_zero.mpr rfl⟩ hMbdd :
      sSup Mset ∈ Mset)
    set m : ℕ := sSup Mset
    have hm_max : ∀ {r : ℕ} {t : Finset V}, G.IsNClique r t → r ≤ m :=
      fun ht ↦ le_csSup hMbdd ⟨_, ht⟩
    have hm2 : 2 ≤ m := by
      have he₀' : e₀ ∈ G.edgeSet := G.mem_edgeFinset.mp he₀
      induction e₀ using Sym2.ind with
      | _ a₀ b₀ => obtain ⟨t, ht, _⟩ := pair_mem_edgeCliqueSizes he₀'; exact hm_max ht
    have hcf : G.CliqueFree (m + 1) := fun t ht ↦ Nat.not_succ_le_self m (hm_max ht)
    have hex_nonadj : ∀ {t : Finset V}, G.IsNClique m t → ∀ w : V, ∃ x ∈ t, ¬ G.Adj w x := by
      intro t ht w; by_contra hall; push Not at hall
      have hwt : w ∉ t := fun hw ↦ G.loopless.irrefl w (hall w hw)
      refine hcf (insert w t) ⟨?_, by rw [Finset.card_insert_of_notMem hwt, ht.card_eq]⟩
      intro a ha b hb hab
      simp only [Finset.coe_insert, Set.mem_insert_iff] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact hall b hb
      · exact (hall a ha).symm
      · exact ht.isClique ha hb hab
    have hwt_le : ∀ e ∈ G.edgeFinset, turanEdgeWt G e ≤ (m : ℝ) / ((m : ℝ) - 1) := by
      intro e he
      have he' : e ∈ G.edgeSet := G.mem_edgeFinset.mp he
      refine turanEdgeWt_antitone hm2 ?_
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := he'
        obtain ⟨x, hx, hux⟩ := hex_nonadj hs₀ u
        let φ₁ := twinSwapIso (hbase u x hux)
        let s₁ := s₀.map φ₁.toEquiv.toEmbedding
        have hs₁ : G.IsNClique m s₁ := isNClique_map_iso hs₀ φ₁
        have hu₁ : u ∈ s₁ := Finset.mem_map.mpr ⟨x, hx, by simp [φ₁, twinSwapIso]⟩
        obtain ⟨y, hy, hvy⟩ := hex_nonadj hs₁ v
        let φ₂ := twinSwapIso (hbase v y hvy)
        let s₂ := s₁.map φ₂.toEquiv.toEmbedding
        have hs₂ : G.IsNClique m s₂ := isNClique_map_iso hs₁ φ₂
        have hv₂ : v ∈ s₂ := Finset.mem_map.mpr ⟨y, hy, by simp [φ₂, twinSwapIso]⟩
        have huy : u ≠ y := fun h ↦ hvy (h ▸ huv.symm)
        have hu₂ : u ∈ s₂ := Finset.mem_map.mpr
          ⟨u, hu₁, by simp [φ₂, twinSwapIso, Equiv.swap_apply_of_ne_of_ne huv.ne huy]⟩
        exact le_csSup (bddAbove_edgeCliqueSizes G s(u, v))
          ⟨s₂, hs₂, fun z hz ↦ (Sym2.mem_iff.mp hz).elim (· ▸ hu₂) (· ▸ hv₂)⟩
    have hnat : 2 * m * G.edgeFinset.card ≤ (m - 1) * Fintype.card V ^ 2 :=
      (Nat.mul_le_mul_left (2 * m) hcf.card_edgeFinset_le).trans SimpleGraph.mul_turanNumber_le
    have hreal : (2 : ℝ) * (m : ℝ) * (G.edgeFinset.card : ℝ) ≤
        ((m : ℝ) - 1) * (Fintype.card V : ℝ) ^ 2 := by
      have hc : ((2 * m * G.edgeFinset.card : ℕ) : ℝ) ≤
          (((m - 1) * Fintype.card V ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, Nat.cast_pow] at hc
      exact hc
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm2; linarith
    calc ∑ e ∈ G.edgeFinset, turanEdgeWt G e
        ≤ ∑ _e ∈ G.edgeFinset, (m : ℝ) / ((m : ℝ) - 1) := Finset.sum_le_sum hwt_le
      _ = (G.edgeFinset.card : ℝ) * ((m : ℝ) / ((m : ℝ) - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card V : ℝ) ^ 2 / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ hm1_pos (by norm_num : (0 : ℝ) < 2)]
          linarith

private lemma localized_turan_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : ¬ G.Adj u v)
    (hne_nb : G.neighborFinset u ≠ G.neighborFinset v)
    (hinc : (∑ y : V, turanAdjWt G u y) ≤ ∑ y : V, turanAdjWt G v y) :
    ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
      (Finset.univ.image (fun x ↦ G'.neighborFinset x)).card <
        (Finset.univ.image (fun x ↦ G.neighborFinset x)).card ∧
      ∑ e ∈ G.edgeFinset, turanEdgeWt G e ≤ ∑ e ∈ G'.edgeFinset, turanEdgeWt G' e := by
  let U : Finset V := Finset.univ.filter fun a ↦ G.neighborFinset a = G.neighborFinset u
  let φ : V → V := fun x ↦ if x ∈ U then v else x
  let G' : SimpleGraph V :=
    { Adj := fun x y ↦ G.Adj (φ x) (φ y)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun x ↦ G.loopless.irrefl (φ x)⟩ }
  let _ : DecidableRel G'.Adj := fun x y ↦ inferInstanceAs (Decidable (G.Adj (φ x) (φ y)))
  have hvU : v ∉ U := by simp [U, hne_nb.symm]
  have hφU : ∀ a ∈ U, φ a = v := fun a ha ↦ ite_eq_left_iff.mpr fun h ↦ absurd ha h
  have hφnU : ∀ x ∉ U, φ x = x := fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx
  have hU_indep : ∀ a ∈ U, ∀ b ∈ U, ¬ G.Adj a b := by
    intro a ha b hb hab; simp only [U, mem_filter, mem_univ, true_and] at ha hb
    have hb_in : b ∈ G.neighborFinset u := ha ▸ (mem_neighborFinset G a b).mpr hab
    have hu_in : u ∈ G.neighborFinset u :=
      hb ▸ (mem_neighborFinset G b u).mpr ((mem_neighborFinset G u b).mp hb_in).symm
    exact G.loopless.irrefl u ((mem_neighborFinset G u u).mp hu_in)
  have hv_nonadj_U : ∀ a ∈ U, ¬ G.Adj v a := by
    intro a ha hva; simp only [U, mem_filter, mem_univ, true_and] at ha
    exact huv ((mem_neighborFinset G u v).mp (ha ▸ (mem_neighborFinset G a v).mpr hva.symm))
  have hwt_le : ∀ x y : V, turanAdjWt G (φ x) (φ y) ≤ turanAdjWt G' x y := by
    intro x y
    by_cases hxy' : G'.Adj x y
    · have hxyG : G.Adj (φ x) (φ y) := hxy'
      simp only [turanAdjWt, hxyG, hxy', ↓reduceIte]
      refine turanEdgeWt_antitone (two_le_graphEdgeCliqueWeight hxy') ?_
      rw [graphEdgeCliqueWeight_def]
      refine csSup_le ⟨2, pair_mem_edgeCliqueSizes hxy'⟩ fun r ⟨s, hs, hxy_s⟩ ↦ ?_
      have hinj : Set.InjOn φ s := fun z₁ hz₁ z₂ hz₂ hEq ↦ by
        by_contra hne
        have hz : G.Adj (φ z₁) (φ z₂) := hs.isClique hz₁ hz₂ hne
        exact G.loopless.irrefl _ (hEq ▸ hz)
      refine le_csSup (bddAbove_edgeCliqueSizes G s(φ x, φ y)) ⟨s.image φ,
        ⟨fun w₁ hw₁ w₂ hw₂ hne ↦ ?_, by rw [Finset.card_image_of_injOn hinj, hs.card_eq]⟩,
        fun w hw ↦ ?_⟩
      · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hw₁ hw₂
        rcases hw₁ with ⟨z₁, hz₁, rfl⟩; rcases hw₂ with ⟨z₂, hz₂, rfl⟩
        exact hs.isClique hz₁ hz₂ fun h ↦ hne (congrArg φ h)
      · rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact Finset.mem_image_of_mem φ (hxy_s x (Sym2.mem_mk_left x y))
        · exact Finset.mem_image_of_mem φ (hxy_s y (Sym2.mem_mk_right x y))
    · have hxyG : ¬ G.Adj (φ x) (φ y) := hxy'
      simp [turanAdjWt, hxyG, hxy']
  refine ⟨G', inferInstance, ?_, ?_⟩
  · let ψ : Finset V → Finset V := fun S ↦ Finset.univ.filter fun z ↦ φ z ∈ S
    have hnbW : ∀ x ∈ Uᶜ, G'.neighborFinset x = ψ (G.neighborFinset x) := by
      intro x hx; ext z; simp only [ψ, mem_neighborFinset, mem_filter, mem_univ, true_and]
      change G.Adj (φ x) (φ z) ↔ G.Adj x (φ z); rw [hφnU x (mem_compl.mp hx)]
    have hnbU : ∀ a ∈ U, G'.neighborFinset a = G'.neighborFinset v := by
      intro a ha; ext z; simp only [mem_neighborFinset]
      change G.Adj (φ a) (φ z) ↔ G.Adj (φ v) (φ z); rw [hφU a ha, hφnU v hvU]
    have himg_sub : Finset.univ.image (fun x ↦ G'.neighborFinset x) ⊆
        (Uᶜ.image (fun x ↦ G.neighborFinset x)).image ψ := by
      intro S hS; rcases mem_image.mp hS with ⟨x, _, rfl⟩
      by_cases hxU : x ∈ U
      · rw [hnbU x hxU, hnbW v (mem_compl.mpr hvU)]
        exact mem_image_of_mem ψ (mem_image_of_mem _ (mem_compl.mpr hvU))
      · rw [hnbW x (mem_compl.mpr hxU)]
        exact mem_image_of_mem ψ (mem_image_of_mem _ (mem_compl.mpr hxU))
    have hssub : Uᶜ.image (fun x ↦ G.neighborFinset x) ⊂
        Finset.univ.image (fun x ↦ G.neighborFinset x) := by
      rw [Finset.ssubset_iff_of_subset (Finset.image_subset_image (Finset.subset_univ _))]
      refine ⟨G.neighborFinset u, mem_image_of_mem _ (mem_univ u), fun hmem ↦ ?_⟩
      rcases mem_image.mp hmem with ⟨x, hxW, hEq⟩
      exact (mem_compl.mp hxW) (by simp [U, hEq])
    exact (Finset.card_le_card himg_sub).trans_lt
      (Finset.card_image_le.trans_lt (Finset.card_lt_card hssub))
  · have hz_inv : ∀ z : V, (z ∈ U ∨ z = v) →
        ∀ y : V, turanAdjWt G z (φ y) = turanAdjWt G z y := by
      intro z hz y
      by_cases hy : y ∈ U
      · rw [hφU y hy]
        rcases hz with hzU | hzv
        · simp [turanAdjWt, mt Adj.symm (hv_nonadj_U z hzU), hU_indep z hzU y hy]
        · rw [hzv]; simp [turanAdjWt, hv_nonadj_U y hy]
      · rw [hφnU y hy]
    have hstep1 : (∑ x : V, ∑ y : V, turanAdjWt G x y) ≤
        ∑ x : V, ∑ y : V, turanAdjWt G x (φ y) := by
      rw [Finset.sum_comm, Finset.sum_comm (f := fun x y ↦ turanAdjWt G x (φ y))]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      by_cases hy : y ∈ U
      · simp_rw [hφU y hy, turanAdjWt_comm G _ y, turanAdjWt_comm G _ v]
        simp only [U, mem_filter, mem_univ, true_and] at hy
        exact (incWt_eq_of_neighborFinset_eq hy).le.trans hinc
      · simp [hφnU y hy]
    have hstep2 : (∑ x : V, ∑ y : V, turanAdjWt G x (φ y)) ≤
        ∑ x : V, ∑ y : V, turanAdjWt G (φ x) (φ y) := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      by_cases hx : x ∈ U
      · simp_rw [hφU x hx, hz_inv x (Or.inl hx), hz_inv v (Or.inr rfl)]
        simp only [U, mem_filter, mem_univ, true_and] at hx
        exact (incWt_eq_of_neighborFinset_eq hx).le.trans hinc
      · simp [hφnU x hx]
    have hstep3 : (∑ x : V, ∑ y : V, turanAdjWt G (φ x) (φ y)) ≤
        ∑ x : V, ∑ y : V, turanAdjWt G' x y :=
      Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hwt_le x y
    have hdouble := hstep1.trans (hstep2.trans hstep3)
    rw [sum_ordered_turanEdgeWt G, sum_ordered_turanEdgeWt G'] at hdouble; linarith

private lemma localized_turan_aux (t : ℕ) :
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (Finset.univ.image (fun x ↦ G.neighborFinset x)).card = t →
      ∑ e ∈ G.edgeFinset, turanEdgeWt G e ≤ (Fintype.card V : ℝ) ^ 2 / 2 := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro V _ _ G _ ht
    by_cases hbase : ∀ u v : V, ¬ G.Adj u v → G.neighborFinset u = G.neighborFinset v
    · exact localized_turan_complete_multipartite G hbase
    · push Not at hbase; rcases hbase with ⟨u, v, huv, hne_nb⟩
      by_cases hle : (∑ y : V, turanAdjWt G u y) ≤ ∑ y : V, turanAdjWt G v y
      · obtain ⟨G', _, hlt, hsum⟩ := localized_turan_step G huv hne_nb hle
        exact hsum.trans (ih _ (ht ▸ hlt) G' rfl)
      · push Not at hle
        obtain ⟨G', _, hlt, hsum⟩ :=
          localized_turan_step G (fun h ↦ huv h.symm) hne_nb.symm hle.le
        exact hsum.trans (ih _ (ht ▸ hlt) G' rfl)

/-- Localized Turán theorem (Bradač 2022; Malec and Tompkins 2023): for every finite simple graph
`G` on `V`, `∑_{e ∈ E(G)} w(e) / (w(e) - 1) ≤ |V|^2 / 2`. -/
theorem localized_turan {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ e ∈ G.edgeFinset,
      (graphEdgeCliqueWeight G e : ℝ) / ((graphEdgeCliqueWeight G e : ℝ) - 1) ≤
      (Fintype.card V : ℝ) ^ 2 / 2 := by
  classical
  exact localized_turan_aux _ G rfl

end LocalizedTuran

/-! ### Theorem 1.7: Malec–Tompkins localized Erdős–Gallai theorem and sharpness -/

section MalecTompkins

universe u

/-- The localized edge path weight `p(e)` of `e : Sym2 V` in `G`: the supremum of lengths `k` of
paths in `G` whose edge list contains `e`. -/
noncomputable def graphEdgePathWeight {V : Type*} (G : SimpleGraph V) (e : Sym2 V) : ℕ :=
  sSup {k : ℕ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ e ∈ p.edges ∧ p.length = k}

lemma graphEdgePathWeight_def {V : Type*} (G : SimpleGraph V) (e : Sym2 V) :
    graphEdgePathWeight G e =
      sSup {k : ℕ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ e ∈ p.edges ∧ p.length = k} := by
  rfl

private lemma exists_getVert_of_mem_edges {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) {e : Sym2 V}, e ∈ p.edges →
      ∃ m < p.length, e = s(p.getVert m, p.getVert (m + 1))
  | _, _, .nil, _, he => by simp at he
  | _, _, .cons _ q, _, he => by
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hq
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨m, hm, rfl⟩ := exists_getVert_of_mem_edges q hq
      exact ⟨m + 1, by simp [hm], rfl⟩

private lemma edgePathLengths_eq_copy_set {V : Type*} (G : SimpleGraph V) (e : Sym2 V) :
    {k : ℕ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ e ∈ p.edges ∧ p.length = k} =
      {k : ℕ | ∃ f : SimpleGraph.Copy (SimpleGraph.pathGraph (k + 1)) G,
        e ∈ f.toSubgraph.edgeSet} := by
  classical
  ext k; constructor
  · rintro ⟨u, v, p, hp, he, rfl⟩
    obtain ⟨m, hm, rfl⟩ := exists_getVert_of_mem_edges p he
    refine ⟨hp.pathGraphCopy, ?_⟩
    rw [Subgraph.mem_edgeSet]
    refine ⟨⟨m, by omega⟩, ⟨m + 1, by omega⟩, SimpleGraph.pathGraph_adj.mpr (Or.inl rfl), ?_, ?_⟩
    · change p.support[m]'(by rw [Walk.length_support]; omega) = p.getVert m
      exact Walk.support_getElem_eq_getVert p _
    · change p.support[m + 1]'(by rw [Walk.length_support]; omega) = p.getVert (m + 1)
      exact Walk.support_getElem_eq_getVert p _
  · rintro ⟨f, hef⟩
    obtain ⟨_, he, hl⟩ := walkOfPathGraphCopy_spec f
    refine ⟨f 0, f (Fin.last k), walkOfPathGraphCopy f, walkOfPathGraphCopy_isPath f, ?_, hl⟩
    induction e using Sym2.ind with
    | _ a b =>
      rw [Subgraph.mem_edgeSet] at hef
      rcases hef with ⟨i, j, hij, rfl, rfl⟩
      have hij' : (SimpleGraph.pathGraph (k + 1)).Adj i j := hij
      rw [SimpleGraph.pathGraph_adj] at hij'
      rw [he, List.mem_ofFn]
      rcases hij' with h1 | h2
      · refine ⟨⟨i.val, by omega⟩, ?_⟩
        have hc : (⟨i.val, by omega⟩ : Fin k).castSucc = i := Fin.ext rfl
        have hs' : (⟨i.val, by omega⟩ : Fin k).succ = j := Fin.ext h1
        simp [hc, hs']
      · refine ⟨⟨j.val, by omega⟩, ?_⟩
        have hc : (⟨j.val, by omega⟩ : Fin k).castSucc = j := Fin.ext rfl
        have hs' : (⟨j.val, by omega⟩ : Fin k).succ = i := Fin.ext h2
        simp [hc, hs', Sym2.eq_swap]

/-- Equivalence of `graphEdgePathWeight` with the maximum `k` such that `e` belongs to the
subgraph image of a copy of `P_k` (`SimpleGraph.pathGraph (k + 1)`) in `G`. -/
theorem graphEdgePathWeight_eq_sSup_copy {V : Type*} (G : SimpleGraph V) (e : Sym2 V) :
    graphEdgePathWeight G e =
      sSup {k : ℕ | ∃ f : SimpleGraph.Copy (SimpleGraph.pathGraph (k + 1)) G,
        e ∈ f.toSubgraph.edgeSet} := by
  rw [graphEdgePathWeight_def, edgePathLengths_eq_copy_set]

/-- Equivalence of `graphEdgePathWeight` with the maximum `k` such that `e` occurs in the edge set
of a subgraph of `G` isomorphic to `P_k` (`SimpleGraph.pathGraph (k + 1)`). -/
theorem graphEdgePathWeight_eq_sSup_subgraph_iso {V : Type*} (G : SimpleGraph V) (e : Sym2 V) :
    graphEdgePathWeight G e =
      sSup {k : ℕ | ∃ H : G.Subgraph,
        Nonempty (SimpleGraph.pathGraph (k + 1) ≃g H.coe) ∧ e ∈ H.edgeSet} := by
  rw [graphEdgePathWeight_eq_sSup_copy]; congr 1; ext k; constructor
  · rintro ⟨f, hef⟩; exact ⟨f.toSubgraph, ⟨f.isoToSubgraph⟩, hef⟩
  · rintro ⟨H, ⟨iso⟩, heH⟩
    refine ⟨H.coeCopy.comp iso.toCopy, ?_⟩
    induction e using Sym2.ind with
    | _ a b =>
      rw [Subgraph.mem_edgeSet] at heH ⊢
      have ha : a ∈ H.verts := H.edge_vert heH
      have hb : b ∈ H.verts := H.edge_vert heH.symm
      refine ⟨iso.symm ⟨a, ha⟩, iso.symm ⟨b, hb⟩, iso.symm.map_rel_iff.mpr heH, ?_, ?_⟩
      · change (iso (iso.symm ⟨a, ha⟩)).1 = a; simp
      · change (iso (iso.symm ⟨b, hb⟩)).1 = b; simp

private lemma isPath_length_le_card_sub_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) : p.length ≤ Fintype.card V - 1 := by
  classical
  have hcard : p.support.toFinset.card ≤ Fintype.card V := p.support.toFinset.card_le_univ
  rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support] at hcard; omega

private lemma bddAbove_edgePathLengths {V : Type*} [Finite V] (G : SimpleGraph V) (e : Sym2 V) :
    BddAbove {k : ℕ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ e ∈ p.edges ∧ p.length = k} := by
  cases nonempty_fintype V
  exact ⟨Fintype.card V - 1,
    fun _ ⟨_, _, _, hp, _, hlen⟩ ↦ hlen ▸ isPath_length_le_card_sub_one hp⟩

/-- Every edge `e ∈ G.edgeSet` in a finite graph satisfies `1 ≤ graphEdgePathWeight G e`. -/
theorem one_le_graphEdgePathWeight {V : Type*} [Finite V] {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) : 1 ≤ graphEdgePathWeight G e := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := he
    refine le_csSup (bddAbove_edgePathLengths G s(a, b)) ⟨a, b, hab.toWalk, ?_, by simp, rfl⟩
    exact Walk.IsPath.cons Walk.IsPath.nil (by simp [hab.ne])

private lemma graphEdgePathWeight_le_card_sub_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (e : Sym2 V) : graphEdgePathWeight G e ≤ Fintype.card V - 1 := by
  rw [graphEdgePathWeight_def]
  rcases Set.eq_empty_or_nonempty
      {k : ℕ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ e ∈ p.edges ∧ p.length = k}
      with h0 | hne
  · simp [h0]
  · exact csSup_le hne fun _ ⟨_, _, _, hp, _, hlen⟩ ↦ hlen ▸ isPath_length_le_card_sub_one hp

private noncomputable def pathEdgeWt {V : Type*} (G : SimpleGraph V) (e : Sym2 V) : ℝ :=
  (2 : ℝ) / (graphEdgePathWeight G e : ℝ)

private lemma exists_clique_path_from {V : Type*} {G : SimpleGraph V} :
    ∀ (k : ℕ) {S : Finset V} {y : V},
      S.card = k + 1 → G.IsClique (S : Set V) → y ∈ S →
      ∃ (w : V) (p : G.Walk y w), p.IsPath ∧ p.length = k ∧ ∀ z ∈ p.support, z ∈ S
  | 0, _, y, _, _, hy =>
    ⟨y, .nil, .nil, rfl, fun z hz ↦ by
      simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hy⟩
  | k + 1, S, y, hcard, hclq, hy => by
    classical
    have hcard_er : (S.erase y).card = k + 1 := by rw [card_erase_of_mem hy, hcard]; omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase y).card)
    have hadj : G.Adj y z := hclq hy (mem_of_mem_erase hz) (ne_of_mem_erase hz).symm
    have hclq_er : G.IsClique ((S.erase y : Finset V) : Set V) :=
      fun a ha b hb hab ↦ hclq (mem_of_mem_erase ha) (mem_of_mem_erase hb) hab
    obtain ⟨w, q, hq, hqlen, hqS⟩ := exists_clique_path_from k hcard_er hclq_er hz
    have hy_not : y ∉ q.support := fun h ↦ (mem_erase.mp (hqS y h)).1 rfl
    refine ⟨w, .cons hadj q, hq.cons hy_not, by simp [hqlen], fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp (Walk.support_cons .. ▸ hx) with rfl | hxq
    · exact hy
    · exact mem_of_mem_erase (hqS x hxq)

private lemma two_mul_choose_two : ∀ n : ℕ, 2 * n.choose 2 = n * (n - 1)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    have ih := two_mul_choose_two (n + 1)
    have hc : (n + 2).choose 2 = (n + 1).choose 2 + (n + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [hc, Nat.left_distrib, ih]
    change (n + 1) * n + 2 * (n + 1) = (n + 2) * (n + 1); ring

private lemma graphEdgePathWeight_top {V : Type*} [Fintype V]
    (hcard : 2 ≤ Fintype.card V) {e : Sym2 V} (he : e ∈ (⊤ : SimpleGraph V).edgeSet) :
    graphEdgePathWeight (⊤ : SimpleGraph V) e = Fintype.card V - 1 := by
  classical
  refine le_antisymm (graphEdgePathWeight_le_card_sub_one _ _) ?_
  induction e using Sym2.ind with
  | _ a b =>
    have hab : (⊤ : SimpleGraph V).Adj a b := he
    have hne : a ≠ b := hab
    have hcard_er : (Finset.univ.erase a).card = (Fintype.card V - 2) + 1 := by
      rw [card_erase_of_mem (mem_univ a), card_univ]; omega
    have hclq : (⊤ : SimpleGraph V).IsClique ((Finset.univ.erase a : Finset V) : Set V) :=
      fun _ _ _ _ h ↦ h
    obtain ⟨w, q, hq, hqlen, hqS⟩ :=
      exists_clique_path_from (Fintype.card V - 2) hcard_er hclq
        (mem_erase.mpr ⟨hne.symm, mem_univ b⟩)
    have ha_not : a ∉ q.support := fun h ↦ (mem_erase.mp (hqS a h)).1 rfl
    refine le_csSup (bddAbove_edgePathLengths _ s(a, b))
      ⟨a, w, Walk.cons hab q, hq.cons ha_not, by simp, ?_⟩
    rw [Walk.length_cons, hqlen]; omega

private lemma sum_pathEdgeWt_of_eq_top {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (htop : G = ⊤) (hcard : 2 ≤ Fintype.card V) :
    ∑ e ∈ G.edgeFinset, pathEdgeWt G e = (Fintype.card V : ℝ) := by
  classical
  have hE : G.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    ext e; simp [G.mem_edgeFinset, htop]
  have hcongr : ∀ e ∈ G.edgeFinset,
      pathEdgeWt G e = (2 : ℝ) / ((Fintype.card V - 1 : ℕ) : ℝ) := by
    intro e he
    have he' : e ∈ (⊤ : SimpleGraph V).edgeSet := htop ▸ G.mem_edgeFinset.mp he
    simp [pathEdgeWt, htop, graphEdgePathWeight_top hcard he']
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, hE,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  have h2R : (2 : ℝ) * ((Fintype.card V).choose 2 : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ) := by
    exact_mod_cast two_mul_choose_two (Fintype.card V)
  have hpos : (0 : ℝ) < ((Fintype.card V - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card V - 1)
  rw [mul_div_assoc', div_eq_iff hpos.ne']; linarith

private lemma graphEdgePathWeight_induce_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (S : Set V) {e : Sym2 S} (he : e ∈ (G.induce S).edgeSet) :
    graphEdgePathWeight (G.induce S) e ≤ graphEdgePathWeight G (e.map Subtype.val) := by
  have h1 := one_le_graphEdgePathWeight he
  rw [graphEdgePathWeight_def] at h1 ⊢
  have hne : {k : ℕ | ∃ (u v : S) (p : (G.induce S).Walk u v),
      p.IsPath ∧ e ∈ p.edges ∧ p.length = k}.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty.mp hemp] at h1; simp at h1
  refine csSup_le hne ?_
  rintro k ⟨u, v, p, hp, hep, rfl⟩
  let f : G.induce S ↪g G := SimpleGraph.Embedding.induce S
  have hp' : (p.map f.toHom).IsPath := by
    rw [Walk.isPath_def, Walk.support_map]; exact hp.support_nodup.map f.injective
  have hep' : e.map Subtype.val ∈ (p.map f.toHom).edges := by
    rw [Walk.edges_map]; exact List.mem_map_of_mem hep
  exact le_csSup (bddAbove_edgePathLengths G _)
    ⟨u.1, v.1, p.map f.toHom, hp', hep', Walk.length_map f.toHom p⟩

private lemma graphEdgePathWeight_induce_component {V : Type*} [Finite V] {G : SimpleGraph V}
    (C : G.ConnectedComponent) {e : Sym2 C.supp}
    (he : e ∈ (G.induce C.supp).edgeSet) :
    graphEdgePathWeight (G.induce C.supp) e = graphEdgePathWeight G (e.map Subtype.val) := by
  refine le_antisymm (graphEdgePathWeight_induce_le C.supp he) ?_
  induction e using Sym2.ind with
  | _ a b =>
    have heG : s(a.1, b.1) ∈ G.edgeSet := he
    have h1 := one_le_graphEdgePathWeight heG
    rw [graphEdgePathWeight_def] at h1 ⊢
    have hne : {k : ℕ | ∃ (u v : V) (q : G.Walk u v),
        q.IsPath ∧ s(a.1, b.1) ∈ q.edges ∧ q.length = k}.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty.mp hemp] at h1; simp at h1
    refine csSup_le hne ?_
    rintro k ⟨u, v, q, hq, heq, rfl⟩
    obtain ⟨m, _, hEq⟩ := exists_getVert_of_mem_edges q heq
    have ha_supp : a.1 ∈ q.support := by
      rcases Sym2.eq_iff.mp hEq with ⟨h1', _⟩ | ⟨h1', _⟩ <;>
      · rw [h1']; exact Walk.getVert_mem_support q _
    have hqC : ∀ w ∈ q.support, w ∈ C.supp := fun w hw ↦
      (ConnectedComponent.mem_supp_iff _ _).mpr
        ((ConnectedComponent.sound (Walk.reachable_of_mem_support ha_supp hw)).symm.trans a.2)
    let f : G.induce C.supp ↪g G := SimpleGraph.Embedding.induce C.supp
    let q' := q.induce C.supp hqC
    have hmap : q'.map f.toHom = q := Walk.map_induce q hqC
    have hsupp_eq := congrArg Walk.support hmap
    rw [Walk.support_map] at hsupp_eq
    have hedges_eq := congrArg Walk.edges hmap
    rw [Walk.edges_map] at hedges_eq
    have hlen_eq := congrArg Walk.length hmap
    rw [Walk.length_map] at hlen_eq
    have hq'_path : q'.IsPath := by
      rw [Walk.isPath_def]; exact List.Nodup.of_map _ (hsupp_eq.symm ▸ hq.support_nodup)
    have hq'_edges : s(a, b) ∈ q'.edges := by
      have hinj := Sym2.map.injective f.injective
      rcases List.mem_map.mp (hedges_eq.symm ▸ heq) with ⟨e', he', hEq'⟩
      exact hinj hEq' ▸ he'
    exact le_csSup (bddAbove_edgePathLengths (G.induce C.supp) s(a, b))
      ⟨_, _, q', hq'_path, hq'_edges, hlen_eq⟩

private lemma sum_pathEdgeWt_eq_sum_connectedComponent {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.ConnectedComponent]
    [∀ C : G.ConnectedComponent, Fintype C.supp] :
    (∑ e ∈ G.edgeFinset, pathEdgeWt G e) =
      ∑ C : G.ConnectedComponent,
        ∑ e ∈ (G.induce C.supp).edgeFinset, pathEdgeWt (G.induce C.supp) e := by
  classical
  rw [(Finset.sum_sigma (s := Finset.univ)
    (t := fun C : G.ConnectedComponent ↦ (G.induce C.supp).edgeFinset)
    (f := fun p ↦ pathEdgeWt (G.induce p.1.supp) p.2)).symm]
  refine (Finset.sum_bij (fun p _ ↦ p.2.map Subtype.val) ?_ ?_ ?_ ?_).symm
  · rintro ⟨C, e⟩ hCe
    have he := (G.induce C.supp).mem_edgeFinset.mp (mem_sigma.mp hCe).2
    induction e using Sym2.ind with | _ a b => exact G.mem_edgeFinset.mpr he
  · rintro ⟨C₁, e₁⟩ h₁ ⟨C₂, e₂⟩ h₂ hEq
    have he₁ := (G.induce C₁.supp).mem_edgeFinset.mp (mem_sigma.mp h₁).2
    have he₂ := (G.induce C₂.supp).mem_edgeFinset.mp (mem_sigma.mp h₂).2
    induction e₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
        have hC : C₁ = C₂ := (Sym2.eq_iff.mp hEq).elim
          (fun ⟨ha, _⟩ ↦ ConnectedComponent.eq_of_common_vertex a₁.2 (ha ▸ a₂.2))
          (fun ⟨ha, _⟩ ↦ ConnectedComponent.eq_of_common_vertex a₁.2 (ha ▸ b₂.2))
        subst hC
        exact Sigma.ext rfl (heq_of_eq (Sym2.map.injective Subtype.val_injective hEq))
  · intro e he
    have he' := G.mem_edgeFinset.mp he
    induction e using Sym2.ind with
    | _ u v =>
      let C : G.ConnectedComponent := G.connectedComponentMk u
      have hu : u ∈ C.supp := rfl
      have hv : v ∈ C.supp := (C.mem_supp_congr_adj he').mp hu
      exact ⟨⟨C, s(⟨u, hu⟩, ⟨v, hv⟩)⟩,
        mem_sigma.mpr ⟨mem_univ C, (G.induce C.supp).mem_edgeFinset.mpr he'⟩, rfl⟩
  · rintro ⟨C, e⟩ hCe
    simp [pathEdgeWt, graphEdgePathWeight_induce_component C
      ((G.induce C.supp).mem_edgeFinset.mp (mem_sigma.mp hCe).2)]

private lemma exists_longest_isPath {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧
      ∀ ⦃a b : V⦄ (q : G.Walk a b), q.IsPath → q.length ≤ p.length := by
  classical
  cases nonempty_fintype V
  let P : ℕ → Prop := fun l ↦ ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = l
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨u, v, p, hp, hlen⟩ :=
    Nat.findGreatest_spec (P := P) (m := 0) (Nat.zero_le _) ⟨v₀, v₀, .nil, .nil, rfl⟩
  exact ⟨u, v, p, hp, fun a b q hq ↦
    hlen ▸ Nat.le_findGreatest (isPath_length_le_card_sub_one hq) ⟨a, b, q, hq, rfl⟩⟩

private lemma posa_cycle_or_degree_sum_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} {p : G.Walk u v} (hp : p.IsPath) (hL : 2 ≤ p.length)
    (hmax : ∀ ⦃a b : V⦄ (q : G.Walk a b), q.IsPath → q.length ≤ p.length) :
    (∃ (a : V) (c : G.Walk a a), c.IsCycle ∧ c.length = p.length + 1 ∧
      ∀ z, z ∈ c.support ↔ z ∈ p.support) ∨
    G.degree u + G.degree v ≤ p.length := by
  classical
  let A : Finset ℕ := (range p.length).filter fun i ↦ G.Adj u (p.getVert (i + 1))
  let B : Finset ℕ := (range p.length).filter fun i ↦ G.Adj v (p.getVert i)
  have hstart : ∀ w, G.Adj u w → w ∈ p.support := fun w hw ↦ by
    by_contra hnot; have := hmax (Walk.cons hw.symm p) (hp.cons hnot); simp at this
  have hend : ∀ w, G.Adj v w → w ∈ p.support := fun w hw ↦ by
    by_contra hnot
    have hnot' : w ∉ p.reverse.support := by simpa using hnot
    have := hmax (Walk.cons hw.symm p.reverse) (hp.reverse.cons hnot'); simp at this
  have hdegU : G.degree u = A.card := by
    rw [← card_neighborFinset_eq_degree]
    refine (card_bij (fun i _ ↦ p.getVert (i + 1))
      (fun _ hi ↦ (mem_neighborFinset G u _).mpr (mem_filter.mp hi).2)
      (fun _ hi₁ _ hi₂ heq ↦ by
        simp only [mem_filter, mem_range] at hi₁ hi₂
        have := hp.getVert_injOn (by simp; omega) (by simp; omega) heq; omega) ?_).symm
    intro w hw; rw [mem_neighborFinset] at hw
    obtain ⟨j, rfl, _⟩ := Walk.mem_support_iff_exists_getVert.mp (hstart w hw)
    have hj0 : j ≠ 0 := fun h0 ↦ hw.ne (by simp [h0])
    exact ⟨j - 1, mem_filter.mpr ⟨mem_range.mpr (by omega), by rwa [show j - 1 + 1 = j by omega]⟩,
      by congr 1; omega⟩
  have hdegV : G.degree v = B.card := by
    rw [← card_neighborFinset_eq_degree]
    refine (card_bij (fun i _ ↦ p.getVert i)
      (fun _ hi ↦ (mem_neighborFinset G v _).mpr (mem_filter.mp hi).2)
      (fun _ hi₁ _ hi₂ heq ↦ by
        simp only [mem_filter, mem_range] at hi₁ hi₂
        exact hp.getVert_injOn (by simp; omega) (by simp; omega) heq) ?_).symm
    intro w hw; rw [mem_neighborFinset] at hw
    obtain ⟨i, rfl, _⟩ := Walk.mem_support_iff_exists_getVert.mp (hend w hw)
    have hiL : i ≠ p.length := fun h0 ↦ hw.ne (by simp [h0])
    exact ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega), hw⟩, rfl⟩
  by_cases hdisj : Disjoint A B
  · right
    rw [hdegU, hdegV, ← card_union_of_disjoint hdisj]
    exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans_eq
      (card_range p.length)
  · left
    obtain ⟨i, hiA, hiB⟩ := Finset.not_disjoint_iff.mp hdisj
    simp only [A, B, mem_filter, mem_range] at hiA hiB
    let P₁ : G.Walk u (p.getVert i) := p.take i
    let P₂ : G.Walk (p.getVert (i + 1)) v := p.drop (i + 1)
    have hP₁_len : P₁.length = i := by simp [P₁, Nat.min_eq_left hiA.1.le]
    have hP₁_mem : ∀ z, z ∈ P₁.support ↔ ∃ j ≤ i, p.getVert j = z := fun z ↦ by
      rw [Walk.mem_support_iff_exists_getVert]
      exact ⟨fun ⟨j, h, hj⟩ ↦
          ⟨j, hP₁_len ▸ hj, by rw [← h, Walk.take_getVert, min_eq_right (hP₁_len ▸ hj)]⟩,
        fun ⟨j, hji, h⟩ ↦ ⟨j, by rw [Walk.take_getVert, min_eq_right hji, h], hP₁_len.symm ▸ hji⟩⟩
    have hP₂_mem : ∀ z, z ∈ P₂.support ↔
        ∃ j, i + 1 ≤ j ∧ j ≤ p.length ∧ p.getVert j = z := fun z ↦ by
      rw [Walk.mem_support_iff_exists_getVert]
      exact ⟨fun ⟨j, h, hj⟩ ↦ ⟨i + 1 + j, by omega, by rw [Walk.drop_length] at hj; omega,
          by rw [← h, Walk.drop_getVert]⟩,
        fun ⟨j, _, hjL, h⟩ ↦ ⟨j - (i + 1),
          by rw [Walk.drop_getVert, show i + 1 + (j - (i + 1)) = j by omega, h],
          by rw [Walk.drop_length]; omega⟩⟩
    have hdisjP : P₁.support.Disjoint P₂.support := fun z hz₁ hz₂ ↦ by
      obtain ⟨j₁, hj₁, rfl⟩ := (hP₁_mem z).mp hz₁
      obtain ⟨j₂, hj₂, hj₂L, heq⟩ := (hP₂_mem _).mp hz₂
      have := hp.getVert_injOn (by simp; omega) (by simp; omega) heq; omega
    have hne_edge : s(u, p.getVert (i + 1)) ≠ s(v, p.getVert i) := fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨huv, _⟩ | ⟨hui, hvi⟩
      · have : (0 : ℕ) = p.length := hp.getVert_injOn (by simp) (by simp) (by simpa using huv)
        omega
      · have h1 : (0 : ℕ) = i := hp.getVert_injOn (by simp) (by simp; omega) (by simpa using hui)
        have h2 : i + 1 = p.length :=
          hp.getVert_injOn (by simp; omega) (by simp) (by simpa using hvi)
        omega
    let c : G.Walk u u := Walk.cons hiA.2 (P₂.append (Walk.cons hiB.2 P₁.reverse))
    refine ⟨u, c, (hp.take i).isCycle_cons_append_cons_reverse (hp.drop (i + 1)) hdisjP
        hiA.2 hiB.2 hne_edge, ?_, fun z ↦ ?_⟩
    · simp only [c, P₁, P₂, Walk.length_cons, Walk.length_append, Walk.length_reverse,
        Walk.take_length, Walk.drop_length, Nat.min_eq_left hiA.1.le]; omega
    · simp only [c, Walk.support_cons, List.mem_cons, Walk.mem_support_append_iff,
        Walk.support_reverse, List.mem_reverse]
      rw [hP₁_mem, hP₂_mem, Walk.mem_support_iff_exists_getVert]
      refine ⟨?_, fun ⟨j, hj, hjL⟩ ↦ if hji : j ≤ i then Or.inr (Or.inr (Or.inr ⟨j, hji, hj⟩))
        else Or.inr (Or.inl ⟨j, by omega, hjL, hj⟩)⟩
      rintro (rfl | ⟨j, _, hjL, rfl⟩ | rfl | ⟨j, hji, rfl⟩)
      · exact ⟨0, by simp, Nat.zero_le _⟩
      · exact ⟨j, rfl, hjL⟩
      · exact ⟨p.length, by simp, le_rfl⟩
      · exact ⟨j, rfl, by omega⟩

private lemma length_le_graphEdgePathWeight_of_adj_start {V : Type*} [Finite V]
    {G : SimpleGraph V} {u v y : V} {p : G.Walk u v} (hp : p.IsPath)
    (hmax : ∀ ⦃a b : V⦄ (q : G.Walk a b), q.IsPath → q.length ≤ p.length)
    (hadj : G.Adj u y) : p.length ≤ graphEdgePathWeight G s(u, y) := by
  have hy_supp : y ∈ p.support := by
    by_contra hnot; have := hmax (Walk.cons hadj.symm p) (hp.cons hnot); simp at this
  obtain ⟨j, rfl, hjL⟩ := Walk.mem_support_iff_exists_getVert.mp hy_supp
  have hj1 : 1 ≤ j := by by_contra h0; exact hadj.ne (by simp [show j = 0 by omega])
  let P₁ : G.Walk u (p.getVert (j - 1)) := p.take (j - 1)
  let P₂ : G.Walk (p.getVert j) v := p.drop j
  let q : G.Walk (p.getVert (j - 1)) v := P₁.reverse.append (Walk.cons hadj P₂)
  have hP₁_len : P₁.length = j - 1 := by simp [P₁, Nat.min_eq_left (by omega : j - 1 ≤ p.length)]
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def]
    have hsupp : q.support = P₁.support.reverse ++ P₂.support := by simp [q, Walk.support_append]
    rw [hsupp, List.nodup_append]
    refine ⟨List.nodup_reverse.mpr (hp.take (j - 1)).support_nodup, (hp.drop j).support_nodup, ?_⟩
    intro z₁ hz₁ z₂ hz₂ hEq; subst hEq
    rw [List.mem_reverse, Walk.mem_support_iff_exists_getVert] at hz₁
    rw [Walk.mem_support_iff_exists_getVert] at hz₂
    rcases hz₁ with ⟨m₁, rfl, hm₁⟩; rcases hz₂ with ⟨m₂, heq, hm₂⟩
    rw [Walk.take_getVert, min_eq_right (hP₁_len ▸ hm₁), Walk.drop_getVert] at heq
    rw [Walk.drop_length] at hm₂
    have := hp.getVert_injOn (by simp; omega) (by simp; omega) heq; omega
  have hq_len : q.length = p.length := by
    simp only [q, P₁, P₂, Walk.length_append, Walk.length_reverse, Walk.length_cons,
      Walk.take_length, Walk.drop_length, Nat.min_eq_left (by omega : j - 1 ≤ p.length)]; omega
  exact le_csSup (bddAbove_edgePathLengths G _) ⟨_, _, q, hq_path, by simp [q], hq_len⟩

private lemma spanning_cycle_edgePathWeight_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {u v a₀ : V} {p : G.Walk u v} {c₀ : G.Walk a₀ a₀}
    (hp : p.IsPath) (hc₀ : c₀.IsCycle) (hL : 2 ≤ p.length) (hclen : c₀.length = p.length + 1)
    (hcsupp : ∀ z, z ∈ c₀.support ↔ z ∈ p.support)
    (hmax : ∀ ⦃x y : V⦄ (q : G.Walk x y), q.IsPath → q.length ≤ p.length) :
    Fintype.card V = p.length + 1 ∧
      ∀ {e : Sym2 V}, e ∈ G.edgeSet → graphEdgePathWeight G e = p.length := by
  classical
  have hall : ∀ w : V, w ∈ c₀.support := by
    intro w; by_contra hwc
    obtain ⟨W⟩ := hconn.preconnected w a₀
    obtain ⟨b, B, _, _, hbF, hBF, _⟩ :=
      Walk.exists_eq_append_of_exists_mem_support c₀.support.toFinset W
        ⟨a₀, W.end_mem_support, List.mem_toFinset.mpr c₀.start_mem_support⟩
    have hbc : b ∈ c₀.support := List.mem_toFinset.mp hbF
    have hBne : ¬ B.Nil := fun hnil ↦ hwc (hnil.eq ▸ hbc)
    have hadj : G.Adj B.penultimate b := B.adj_penultimate hBne
    have hxc : B.penultimate ∉ c₀.support := fun h ↦
      hBF _ (List.mem_of_mem_dropLast (Walk.penultimate_mem_dropLast_support hBne))
        hadj.ne (List.mem_toFinset.mpr h)
    obtain ⟨z, q, hq, hqlen, hqsupp⟩ := hc₀.exists_isPath_from_mem_support hbc
    have hle := hmax (Walk.cons hadj q) (hq.cons fun h ↦ hxc ((hqsupp _).mp h))
    rw [Walk.length_cons, hqlen, hclen] at hle; omega
  have hcard : Fintype.card V = p.length + 1 := by
    have hfin : p.support.toFinset = Finset.univ := by ext w; simp [← hcsupp w, hall w]
    calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
      _ = p.support.toFinset.card := by rw [hfin]
      _ = p.support.length := List.toFinset_card_of_nodup hp.support_nodup
      _ = p.length + 1 := Walk.length_support p
  refine ⟨hcard, fun {e} he ↦
    le_antisymm (by have := graphEdgePathWeight_le_card_sub_one G e; omega) ?_⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := he
    let c : G.Walk a a := c₀.rotate a (hall a)
    have hc : c.IsCycle := hc₀.rotate (hall a)
    let p₀ : G.Walk a c.penultimate := c.dropLast
    have hp₀ : p₀.IsPath := (Walk.isCycle_iff_isPath_dropLast_and_le_length.mp hc).1
    have hp₀_len : p₀.length = p.length := by
      rw [Walk.length_dropLast, Walk.length_rotate, hclen]; omega
    have hadj_end : G.Adj c.penultimate a := c.adj_penultimate hc.not_nil
    have hb_supp : b ∈ p₀.support := by
      have hbc : b ∈ c.support := (Walk.mem_support_rotate_iff c₀ a (hall a)).mpr (hall b)
      have hcat : c.support = p₀.support ++ [a] := by
        rw [Walk.support_dropLast hc.not_nil, Walk.dropLast_support_concat]
      rw [hcat, List.mem_append, List.mem_singleton] at hbc
      exact hbc.elim id fun hba ↦ absurd hba.symm hab.ne
    obtain ⟨j, rfl, hjL⟩ := Walk.mem_support_iff_exists_getVert.mp hb_supp
    have hj1 : 1 ≤ j := by by_contra h0; exact hab.ne (by simp [show j = 0 by omega])
    by_cases hjk : j = p₀.length
    · subst hjk
      let Q : G.Walk a (p₀.getVert (p₀.length - 1)) := p₀.take (p₀.length - 1)
      have hQ_len : Q.length = p₀.length - 1 := by simp [Q]
      have hnot : p₀.getVert p₀.length ∉ Q.support := by
        intro hmem; obtain ⟨m, heq, hm⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
        rw [Walk.take_getVert, min_eq_right (hQ_len ▸ hm)] at heq
        have := hp₀.getVert_injOn (by simp; omega) (by simp) heq; omega
      let q := Walk.cons hab.symm Q
      refine le_csSup (bddAbove_edgePathLengths G _)
        ⟨_, _, q, (hp₀.take _).cons hnot, by simp [q, Sym2.eq_swap], ?_⟩
      simp only [q, Walk.length_cons, hQ_len, hp₀_len]; omega
    · have hjk_lt : j < p₀.length := Nat.lt_of_le_of_ne hjL hjk
      let Q₁ : G.Walk (p₀.getVert 1) (p₀.getVert j) :=
        ((p₀.drop 1).take (j - 1)).copy rfl (by rw [Walk.drop_getVert]; congr 1; omega)
      let Q₂ : G.Walk c.penultimate (p₀.getVert (j + 1)) := (p₀.drop (j + 1)).reverse
      have ha_not_Q₂ : a ∉ Q₂.support := by
        intro hmem
        have hmem' : a ∈ (p₀.drop (j + 1)).support := by simpa [Q₂] using hmem
        obtain ⟨m, heq, hm⟩ := Walk.mem_support_iff_exists_getVert.mp hmem'
        rw [Walk.drop_getVert] at heq; rw [Walk.drop_length] at hm
        have : j + 1 + m = 0 := hp₀.getVert_injOn (by simp; omega) (by simp) (by simpa using heq)
        omega
      let Q₃ : G.Walk a (p₀.getVert (j + 1)) := Walk.cons hadj_end.symm Q₂
      have hQ₃_path : Q₃.IsPath := (hp₀.drop (j + 1)).reverse.cons ha_not_Q₂
      have hQ₁_path : Q₁.IsPath := by simpa [Q₁] using ((hp₀.drop 1).take (j - 1))
      let q := Q₁.append (Walk.cons hab.symm Q₃)
      have hq_path : q.IsPath := by
        rw [Walk.isPath_def]
        have hsupp : q.support = Q₁.support ++ Q₃.support := by simp [q, Walk.support_append]
        rw [hsupp, List.nodup_append]
        refine ⟨hQ₁_path.support_nodup, hQ₃_path.support_nodup, ?_⟩
        intro z₁ hz₁ z₂ hz₂ hEq; subst hEq
        simp only [Q₁, Walk.support_copy] at hz₁
        obtain ⟨m₁, rfl, hm₁⟩ := Walk.mem_support_iff_exists_getVert.mp hz₁
        have hm₁_len : m₁ ≤ j - 1 := by
          rw [Walk.take_length, Walk.drop_length, Nat.min_eq_left (by omega)] at hm₁; exact hm₁
        have hz₁_eq : ((p₀.drop 1).take (j - 1)).getVert m₁ = p₀.getVert (1 + m₁) := by
          rw [Walk.take_getVert, min_eq_right hm₁_len, Walk.drop_getVert]
        rw [hz₁_eq] at hz₂
        simp only [Q₃, Q₂, Walk.support_cons, List.mem_cons, Walk.support_reverse,
          List.mem_reverse] at hz₂
        rcases hz₂ with hza | hz₂'
        · have : 1 + m₁ = 0 := hp₀.getVert_injOn (by simp; omega) (by simp) (by simpa using hza)
          omega
        · obtain ⟨m₂, heq, hm₂⟩ := Walk.mem_support_iff_exists_getVert.mp hz₂'
          rw [Walk.drop_getVert] at heq; rw [Walk.drop_length] at hm₂
          have := hp₀.getVert_injOn (by simp; omega) (by simp; omega) heq; omega
      have hq_len : q.length = p.length := by
        simp only [q, Q₁, Q₃, Q₂, Walk.length_append, Walk.length_copy, Walk.length_cons,
          Walk.length_reverse, Walk.take_length, Walk.drop_length]
        have : min (j - 1) (p₀.length - 1) = j - 1 := by omega
        omega
      exact le_csSup (bddAbove_edgePathLengths G _)
        ⟨_, _, q, hq_path, by simp [q, Sym2.eq_swap], hq_len⟩

private lemma sum_pathEdgeWt_induce_ne_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (∑ e ∈ G.edgeFinset, pathEdgeWt G e) =
      (∑ y ∈ G.neighborFinset x, pathEdgeWt G s(x, y)) +
        ∑ e' ∈ (G.induce {w : V | w ≠ x}).edgeFinset, pathEdgeWt G (e'.map Subtype.val) := by
  rw [← Finset.sum_filter_add_sum_filter_not G.edgeFinset (fun e ↦ x ∈ e)]
  congr 1
  · refine (Finset.sum_bij (fun y _ ↦ s(x, y))
      (fun y hy ↦ mem_filter.mpr
        ⟨G.mem_edgeFinset.mpr ((mem_neighborFinset G x y).mp hy), by simp⟩)
      (fun _ _ _ _ heq ↦ (Sym2.eq_iff.mp heq).elim And.right fun ⟨h₁, h₂⟩ ↦ h₂.trans h₁)
      (fun e he ↦ ?_) (fun _ _ ↦ rfl)).symm
    obtain ⟨heG, hxe⟩ := mem_filter.mp he
    have heG' := G.mem_edgeFinset.mp heG
    induction e using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.mp hxe with rfl | rfl
      · exact ⟨b, (mem_neighborFinset G _ b).mpr heG', rfl⟩
      · exact ⟨a, (mem_neighborFinset G _ a).mpr heG'.symm, Sym2.eq_swap⟩
  · refine (Finset.sum_bij (fun e' _ ↦ e'.map Subtype.val)
      (fun e' he' ↦ ?_) (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h)
      (fun e he ↦ ?_) (fun _ _ ↦ rfl)).symm
    · have he'' := (G.induce {w : V | w ≠ x}).mem_edgeFinset.mp he'
      induction e' using Sym2.ind with
      | _ a b =>
        exact mem_filter.mpr ⟨G.mem_edgeFinset.mpr he'', by
          simp only [Sym2.map_mk, Sym2.mem_iff, not_or]; exact ⟨a.2.symm, b.2.symm⟩⟩
    · obtain ⟨heG, hnot⟩ := mem_filter.mp he
      have heG' := G.mem_edgeFinset.mp heG
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.mem_iff, not_or] at hnot
        exact ⟨s(⟨a, Ne.symm hnot.1⟩, ⟨b, Ne.symm hnot.2⟩),
          (G.induce {w : V | w ≠ x}).mem_edgeFinset.mpr heG', rfl⟩

private lemma forall_connectedComponent_of_connected {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hconn : H.Connected) :
    (∀ C : H.ConnectedComponent, H.IsClique C.supp ∧ 2 ≤ C.supp.ncard) ↔
      H.IsClique (Set.univ : Set W) ∧ 2 ≤ Fintype.card W := by
  obtain ⟨v₀⟩ := hconn.nonempty
  let C₀ : H.ConnectedComponent := H.connectedComponentMk v₀
  have hsupp_univ : C₀.supp = Set.univ := by
    ext w
    simp [C₀, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, hconn.preconnected w v₀]
  have hallC : ∀ C : H.ConnectedComponent, C = C₀ :=
    ConnectedComponent.ind fun w ↦ ConnectedComponent.eq.mpr (hconn.preconnected w v₀)
  have hncard : (Set.univ : Set W).ncard = Fintype.card W := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ C ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := h C₀; rw [hsupp_univ] at h1 h2; rw [hncard] at h2; exact ⟨h1, h2⟩
  · rw [hallC C, hsupp_univ, hncard]; exact ⟨h1, h2⟩

private lemma connected_sum_pathEdgeWt_lt_of_ne_top {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hcard2 : 2 ≤ Fintype.card V)
    (hne_top : G ≠ ⊤)
    (ih : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V →
      (∑ e ∈ H.edgeFinset, pathEdgeWt H e ≤ (Fintype.card W : ℝ)) ∧
      (∑ e ∈ H.edgeFinset, pathEdgeWt H e = (Fintype.card W : ℝ) ↔
        ∀ C : H.ConnectedComponent, H.IsClique C.supp ∧ 2 ≤ C.supp.ncard)) :
    ∑ e ∈ G.edgeFinset, pathEdgeWt G e < (Fintype.card V : ℝ) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u, v, p, hp, hmax⟩ := exists_longest_isPath G
  have hL2 : 2 ≤ p.length := by
    obtain ⟨a, b, hab, hnadj⟩ : ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b := by
      by_contra hall; push Not at hall
      exact hne_top (by ext a b; exact ⟨Adj.ne, hall a b⟩)
    obtain ⟨q, hq⟩ := (hconn.preconnected a b).exists_isPath
    have hq2 : 2 ≤ q.length := by
      cases q with
      | nil => exact absurd rfl hab
      | cons h1 q' => cases q' with | nil => exact absurd h1 hnadj | cons _ _ => simp
    exact hq2.trans (hmax q hq)
  rcases posa_cycle_or_degree_sum_le hp hL2 hmax with ⟨a₀, c₀, hc₀, hclen, hcsupp⟩ | hdegsum
  · obtain ⟨hcard_eq, hwt_all⟩ :=
      spanning_cycle_edgePathWeight_eq hconn hp hc₀ hL2 hclen hcsupp hmax
    have hcard_lt : G.edgeFinset.card < (⊤ : SimpleGraph V).edgeFinset.card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun e he ↦ ?_, fun hEq ↦ ?_⟩)
      · have he' := G.mem_edgeFinset.mp he
        induction e using Sym2.ind with
        | _ a b => exact (⊤ : SimpleGraph V).mem_edgeFinset.mpr he'.ne
      · exact hne_top (by
          ext a b; simpa [SimpleGraph.mem_edgeFinset] using Finset.ext_iff.mp hEq s(a, b))
    have hsumG : (∑ e ∈ G.edgeFinset, pathEdgeWt G e) =
        (G.edgeFinset.card : ℝ) * ((2 : ℝ) / (p.length : ℝ)) := by
      have hcongr : ∀ e ∈ G.edgeFinset, pathEdgeWt G e = (2 : ℝ) / (p.length : ℝ) :=
        fun e he ↦ by simp [pathEdgeWt, hwt_all (G.mem_edgeFinset.mp he)]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    have hsumTop := sum_pathEdgeWt_of_eq_top (G := (⊤ : SimpleGraph V)) rfl hcard2
    have hTop_eq : (∑ e ∈ (⊤ : SimpleGraph V).edgeFinset, pathEdgeWt (⊤ : SimpleGraph V) e) =
        ((⊤ : SimpleGraph V).edgeFinset.card : ℝ) * ((2 : ℝ) / (p.length : ℝ)) := by
      have hcongr : ∀ e ∈ (⊤ : SimpleGraph V).edgeFinset,
          pathEdgeWt (⊤ : SimpleGraph V) e = (2 : ℝ) / (p.length : ℝ) := by
        intro e he
        have hw := graphEdgePathWeight_top hcard2 ((⊤ : SimpleGraph V).mem_edgeFinset.mp he)
        have : Fintype.card V - 1 = p.length := by omega
        simp [pathEdgeWt, hw, this]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    have hpos : (0 : ℝ) < (2 : ℝ) / (p.length : ℝ) := by
      have : (0 : ℝ) < (p.length : ℝ) := by exact_mod_cast (by omega : 0 < p.length)
      positivity
    rw [hsumG, ← hsumTop, hTop_eq]
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hcard_lt) hpos
  · obtain ⟨x, w, q, hq, hqlen, hdegx, hmaxq⟩ :
        ∃ (x w : V) (q : G.Walk x w), q.IsPath ∧ q.length = p.length ∧
          2 * G.degree x ≤ p.length ∧
          ∀ ⦃a b : V⦄ (r : G.Walk a b), r.IsPath → r.length ≤ q.length := by
      by_cases h : G.degree u ≤ G.degree v
      · exact ⟨u, v, p, hp, rfl, by omega, hmax⟩
      · exact ⟨v, u, p.reverse, hp.reverse, Walk.length_reverse p, by omega,
          fun a b r hr ↦ by rw [Walk.length_reverse]; exact hmax r hr⟩
    let G' : SimpleGraph {y : V | y ≠ x} := G.induce {y : V | y ≠ x}
    have hcard' : Fintype.card {y : V | y ≠ x} = Fintype.card V - 1 := by
      rw [Fintype.card_of_subtype (Finset.univ.erase x) (by simp),
        card_erase_of_mem (mem_univ x), card_univ]
    obtain ⟨hih_le, hih_eq⟩ := ih G' (by omega)
    have hinc_le : (∑ y ∈ G.neighborFinset x, pathEdgeWt G s(x, y)) ≤ 1 := by
      have hterm : ∀ y ∈ G.neighborFinset x, pathEdgeWt G s(x, y) ≤ (2 : ℝ) / (p.length : ℝ) := by
        intro y hy
        have hle := hqlen ▸ length_le_graphEdgePathWeight_of_adj_start hq hmaxq
          ((mem_neighborFinset G x y).mp hy)
        have hpos : (0 : ℝ) < (p.length : ℝ) := by exact_mod_cast (by omega : 0 < p.length)
        exact div_le_div_of_nonneg_left (by norm_num) hpos (Nat.cast_le.mpr hle)
      calc (∑ y ∈ G.neighborFinset x, pathEdgeWt G s(x, y))
          ≤ ∑ _y ∈ G.neighborFinset x, (2 : ℝ) / (p.length : ℝ) := Finset.sum_le_sum hterm
        _ = (G.degree x : ℝ) * ((2 : ℝ) / (p.length : ℝ)) := by
            rw [Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
        _ ≤ 1 := by
            have hp_pos : (0 : ℝ) < (p.length : ℝ) := by exact_mod_cast (by omega : 0 < p.length)
            rw [mul_div_assoc', div_le_one hp_pos]
            have : (2 * G.degree x : ℝ) ≤ (p.length : ℝ) := by exact_mod_cast hdegx
            linarith
    have hind_term : ∀ e' ∈ G'.edgeFinset,
        pathEdgeWt G (e'.map Subtype.val) ≤ pathEdgeWt G' e' := by
      intro e' he'
      have h1 := one_le_graphEdgePathWeight (G'.mem_edgeFinset.mp he')
      have hle := graphEdgePathWeight_induce_le {y : V | y ≠ x} (G'.mem_edgeFinset.mp he')
      have hpos : (0 : ℝ) < (graphEdgePathWeight G' e' : ℝ) := by
        exact_mod_cast (by omega : 0 < graphEdgePathWeight G' e')
      exact div_le_div_of_nonneg_left (by norm_num) hpos (Nat.cast_le.mpr hle)
    have hind_le := Finset.sum_le_sum hind_term
    have hcard'_R : (Fintype.card {y : V | y ≠ x} : ℝ) = (Fintype.card V : ℝ) - 1 := by
      rw [hcard', Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
    have hsplit := sum_pathEdgeWt_induce_ne_add G x
    refine lt_of_le_of_ne (by linarith) fun htotal_eq ↦ ?_
    have heq_G' : ∑ e' ∈ G'.edgeFinset, pathEdgeWt G' e' =
        (Fintype.card {y : V | y ≠ x} : ℝ) := by linarith
    have heq_ind : (∑ e' ∈ G'.edgeFinset, pathEdgeWt G (e'.map Subtype.val)) =
        ∑ e' ∈ G'.edgeFinset, pathEdgeWt G' e' := by linarith
    have hptwise := (Finset.sum_eq_sum_iff_of_le hind_term).mp heq_ind
    have hcomps := hih_eq.mp heq_G'
    obtain ⟨z₀, hz₀⟩ := Fintype.exists_ne_of_one_lt_card (by omega) x
    obtain ⟨r₀, _⟩ := (hconn.preconnected x z₀).exists_isPath
    cases r₀ with
    | nil => exact hz₀ rfl
    | @cons _ y₀ _ hxy₀ _ =>
      let y : {w : V | w ≠ x} := ⟨y₀, hxy₀.ne.symm⟩
      let C : G'.ConnectedComponent := G'.connectedComponentMk y
      obtain ⟨hclqC, hcardC⟩ := hcomps C
      have : Fintype C.supp := Fintype.ofFinite _
      let Ssub : Finset {w : V | w ≠ x} := C.supp.toFinset
      have hSsub_card : Ssub.card = C.supp.ncard := (Set.ncard_eq_toFinset_card' C.supp).symm
      have hyC : y ∈ C.supp := rfl
      have hcard_er : (Ssub.erase y).card = C.supp.ncard - 1 := by
        rw [card_erase_of_mem (Set.mem_toFinset.mpr hyC), hSsub_card]
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (Ssub.erase y).card)
      have hzC : z ∈ C.supp := Set.mem_toFinset.mp (mem_of_mem_erase hz)
      have hyz' : G'.Adj y z := hclqC hyC hzC (ne_of_mem_erase hz).symm
      have hyzG : G.Adj y.1 z.1 := hyz'
      have he'_mem : s(y, z) ∈ G'.edgeFinset := G'.mem_edgeFinset.mpr hyz'
      have hwt_G'_le : graphEdgePathWeight G' s(y, z) ≤ C.supp.ncard - 1 := by
        have heC : s(⟨y, hyC⟩, ⟨z, hzC⟩) ∈ (G'.induce C.supp).edgeSet := hyz'
        have hEqC := graphEdgePathWeight_induce_component C heC
        have hleC := graphEdgePathWeight_le_card_sub_one (G'.induce C.supp) s(⟨y, hyC⟩, ⟨z, hzC⟩)
        have hcardC_eq : Fintype.card C.supp = C.supp.ncard := by
          rw [← hSsub_card, Set.toFinset_card]
        simpa [hcardC_eq] using hEqC ▸ hleC
      let SV : Finset V := (Ssub.erase y).map ⟨Subtype.val, Subtype.val_injective⟩
      have hSV_card : SV.card = (C.supp.ncard - 2) + 1 := by rw [card_map, hcard_er]; omega
      have hSV_clq : G.IsClique (SV : Set V) := by
        intro a ha b hb hab
        simp only [SV, Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk] at ha hb
        rcases ha with ⟨a', ha', rfl⟩; rcases hb with ⟨b', hb', rfl⟩
        exact hclqC (Set.mem_toFinset.mp (mem_of_mem_erase ha'))
          (Set.mem_toFinset.mp (mem_of_mem_erase hb')) (fun h ↦ hab (congrArg Subtype.val h))
      obtain ⟨wEnd, rTail, hrTail, hrTail_len, hrTail_S⟩ :=
        exists_clique_path_from (G := G) (y := z.1) (C.supp.ncard - 2) hSV_card hSV_clq
          (Finset.mem_map.mpr ⟨z, hz, rfl⟩)
      have hy_not_tail : y.1 ∉ rTail.support := fun hmem ↦ by
        rcases Finset.mem_map.mp (hrTail_S y.1 hmem) with ⟨u', hu', hEq⟩
        exact (mem_erase.mp hu').1 (Subtype.ext hEq)
      have hx_not_tail : x ∉ (Walk.cons hyzG rTail).support := fun hmem ↦ by
        rcases List.mem_cons.mp (Walk.support_cons .. ▸ hmem) with hxy_eq | hxt
        · exact y.2 hxy_eq.symm
        · rcases Finset.mem_map.mp (hrTail_S x hxt) with ⟨u', _, hEq⟩; exact u'.2 hEq
      let rFull : G.Walk x wEnd := Walk.cons hxy₀ (Walk.cons hyzG rTail)
      have hrFull_len : rFull.length = C.supp.ncard := by
        simp only [rFull, Walk.length_cons, hrTail_len]; omega
      have hwt_G_ge : C.supp.ncard ≤ graphEdgePathWeight G (s(y, z).map Subtype.val) :=
        le_csSup (bddAbove_edgePathLengths G _) ⟨x, wEnd, rFull,
          (hrTail.cons hy_not_tail).cons hx_not_tail, by simp [rFull, y], hrFull_len⟩
      have hpt := hptwise s(y, z) he'_mem
      simp only [pathEdgeWt] at hpt
      have hpos1 : (0 : ℝ) < (graphEdgePathWeight G (s(y, z).map Subtype.val) : ℝ) := by
        exact_mod_cast (by omega : 0 < graphEdgePathWeight G (s(y, z).map Subtype.val))
      have hpos2 : (0 : ℝ) < (graphEdgePathWeight G' s(y, z) : ℝ) := by
        have := one_le_graphEdgePathWeight (G'.mem_edgeFinset.mp he'_mem)
        exact_mod_cast (by omega : 0 < graphEdgePathWeight G' s(y, z))
      rw [div_eq_div_iff hpos1.ne' hpos2.ne'] at hpt
      have hEq_wt : graphEdgePathWeight G (s(y, z).map Subtype.val) =
          graphEdgePathWeight G' s(y, z) := by
        exact_mod_cast (show (graphEdgePathWeight G (s(y, z).map Subtype.val) : ℝ) =
          (graphEdgePathWeight G' s(y, z) : ℝ) by linarith)
      omega

private lemma malec_tompkins_aux (n : ℕ) :
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n →
      (∑ e ∈ G.edgeFinset, pathEdgeWt G e ≤ (Fintype.card V : ℝ)) ∧
      (∑ e ∈ G.edgeFinset, pathEdgeWt G e = (Fintype.card V : ℝ) ↔
        ∀ C : G.ConnectedComponent, G.IsClique C.supp ∧ 2 ≤ C.supp.ncard) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ G _ hn
    by_cases hne : Nonempty V
    · by_cases hconn : G.Connected
      · have hclq_top : G.IsClique (Set.univ : Set V) ↔ G = ⊤ :=
          ⟨fun hclq ↦ by ext x y; exact ⟨Adj.ne, fun hxy ↦ hclq trivial trivial hxy⟩,
            fun htop _ _ _ _ hxy ↦ by rw [htop]; exact hxy⟩
        rw [forall_connectedComponent_of_connected hconn, hclq_top]
        by_cases hcard2 : 2 ≤ Fintype.card V
        · by_cases htop : G = ⊤
          · have heq := sum_pathEdgeWt_of_eq_top htop hcard2
            exact ⟨heq.le, by rw [heq]; simp [htop, hcard2]⟩
          · have hlt := connected_sum_pathEdgeWt_lt_of_ne_top hconn hcard2 htop
              fun H _ hlt_W ↦ ih _ (hn ▸ hlt_W) H rfl
            exact ⟨hlt.le, ⟨fun heq ↦ absurd heq hlt.ne, fun ⟨h, _⟩ ↦ absurd h htop⟩⟩
        · have hcard1 : Fintype.card V = 1 := by have := Fintype.card_pos (α := V); omega
          have hE : G.edgeFinset = ∅ := by
            ext e; simp only [mem_edgeFinset, Finset.notMem_empty, iff_false]
            intro he; induction e using Sym2.ind with
            | _ a b => exact (G.ne_of_adj he) (Fintype.card_le_one_iff.mp hcard1.le a b)
          rw [hE, Finset.sum_empty, hcard1]; norm_num
      · classical
        have hnotpre : ¬ G.Preconnected := fun hp ↦ hconn ⟨hp⟩
        obtain ⟨x, y, hxy⟩ : ∃ x y : V, ¬ G.Reachable x y := by
          by_contra hall; push Not at hall; exact hnotpre hall
        have : Fintype G.ConnectedComponent := Fintype.ofFinite _
        have : ∀ C : G.ConnectedComponent, Fintype C.supp := fun _ ↦ Fintype.ofFinite _
        have hcomp_lt : ∀ C : G.ConnectedComponent, Fintype.card C.supp < n := fun C ↦ by
          obtain ⟨z, hz⟩ : ∃ z : V, z ∉ C.supp :=
            if hxC : x ∈ C.supp then ⟨y, fun hyC ↦ hxy (C.reachable_of_mem_supp hxC hyC)⟩
            else ⟨x, hxC⟩
          exact hn ▸ Fintype.card_subtype_lt hz
        have hsum_card : (∑ C : G.ConnectedComponent, (Fintype.card C.supp : ℝ)) =
            (Fintype.card V : ℝ) := by
          have hnat : ∑ C : G.ConnectedComponent, Fintype.card C.supp = Fintype.card V := by
            simpa [Fintype.card_sigma] using
              (Fintype.card_congr G.verticesEquivSigmaConnectedComponent).symm
          exact_mod_cast hnat
        have hdecomp := sum_pathEdgeWt_eq_sum_connectedComponent G
        have hihC := fun C : G.ConnectedComponent ↦ ih _ (hcomp_lt C) (G.induce C.supp) rfl
        have hcomp_clq_iff : ∀ C : G.ConnectedComponent,
            (∀ D : (G.induce C.supp).ConnectedComponent,
              (G.induce C.supp).IsClique D.supp ∧ 2 ≤ D.supp.ncard) ↔
            (G.IsClique C.supp ∧ 2 ≤ C.supp.ncard) := by
          intro C
          have hconnC : (G.induce C.supp).Connected := C.connected_toSimpleGraph
          rw [forall_connectedComponent_of_connected hconnC]
          have hcardC : Fintype.card C.supp = C.supp.ncard := by
            rw [Set.ncard_eq_toFinset_card' C.supp]; simp
          have hclqD : (G.induce C.supp).IsClique (Set.univ : Set C.supp) ↔ G.IsClique C.supp :=
            ⟨fun h a ha b hb hab ↦ @h ⟨a, ha⟩ trivial ⟨b, hb⟩ trivial
                (fun hEq ↦ hab (congrArg Subtype.val hEq)),
              fun h a _ b _ hab ↦ h a.2 b.2 (fun hEq ↦ hab (Subtype.ext hEq))⟩
          rw [hclqD, hcardC]
        refine ⟨?_, ?_⟩
        · rw [hdecomp, ← hsum_card]; exact Finset.sum_le_sum fun C _ ↦ (hihC C).1
        · rw [hdecomp, ← hsum_card, Finset.sum_eq_sum_iff_of_le (fun C _ ↦ (hihC C).1)]
          simp only [mem_univ, forall_true_left]
          exact forall_congr' fun C ↦ (hihC C).2.trans (hcomp_clq_iff C)
    · have : IsEmpty V := not_nonempty_iff.mp hne
      have hE : G.edgeFinset = ∅ := by ext e; exact Sym2.ind (fun a _ ↦ isEmptyElim a) e
      refine ⟨by simp [hE], ?_⟩
      rw [hE, Finset.sum_empty, Fintype.card_eq_zero]
      exact ⟨fun _ C ↦ ConnectedComponent.ind (fun a ↦ isEmptyElim a) C, fun _ ↦ by norm_num⟩

/-- Malec–Tompkins localized Erdős–Gallai inequality: for every finite simple graph `G` on `V`,
`∑_{e ∈ E(G)} 2 / p(e) ≤ |V|`. -/
theorem malec_tompkins_ineq {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ e ∈ G.edgeFinset, (2 : ℝ) / (graphEdgePathWeight G e : ℝ) ≤ (Fintype.card V : ℝ) :=
  (malec_tompkins_aux (Fintype.card V) G rfl).1

/-- Sharp equality characterization in the Malec–Tompkins localized Erdős–Gallai theorem:
`∑_{e ∈ E(G)} 2 / p(e) = |V|` if and only if every connected component of `G` is a clique of
cardinality at least `2` (excluding isolated vertices). -/
theorem malec_tompkins_eq_iff {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ e ∈ G.edgeFinset, (2 : ℝ) / (graphEdgePathWeight G e : ℝ) = (Fintype.card V : ℝ) ↔
      ∀ C : G.ConnectedComponent, G.IsClique C.supp ∧ 2 ≤ C.supp.ncard :=
  (malec_tompkins_aux (Fintype.card V) G rfl).2

/-- Concrete counterexample on `Fin 3` (`SimpleGraph.edge 0 1`, consisting of `K_2` on `{0, 1}`
plus isolated vertex `2`) demonstrating that the verbatim equality condition "each component is a
clique" fails unless isolated-vertex components (`K_1`) are excluded. -/
theorem malec_tompkins_verbatim_equality_counterexample :
    let G : SimpleGraph (Fin 3) := SimpleGraph.edge 0 1
    (∀ C : G.ConnectedComponent, G.IsClique C.supp) ∧
      ∑ e ∈ G.edgeFinset, (2 : ℝ) / (graphEdgePathWeight G e : ℝ) = 2 ∧
      (2 : ℝ) ≠ (Fintype.card (Fin 3) : ℝ) := by
  dsimp only
  set G : SimpleGraph (Fin 3) := SimpleGraph.edge 0 1
  have h2_iso : ∀ z : Fin 3, ¬ G.Adj 2 z := by
    intro z; fin_cases z <;> simp [G, SimpleGraph.edge_adj]
  have hwalk2 : ∀ {u v : Fin 3}, G.Walk u v → u = 2 → v = 2 := by
    intro u v w hu
    cases w with
    | nil => exact hu
    | cons hadj _ => exact absurd (hu ▸ hadj) (h2_iso _)
  refine ⟨?_, ?_, by simp⟩
  · intro C x hx y hy hxy
    obtain ⟨w⟩ := C.reachable_of_mem_supp hx hy
    have hx2 : x ≠ 2 := fun h ↦ hxy (h.trans (hwalk2 w h).symm)
    have hy2 : y ≠ 2 := fun h ↦ hxy ((hwalk2 w.reverse h).trans h.symm)
    fin_cases x <;> fin_cases y <;> simp_all [G, SimpleGraph.edge_adj]
  · have hE : G.edgeFinset = {s((0 : Fin 3), 1)} := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_edgeFinset, mem_edgeSet]
        fin_cases a <;> fin_cases b <;> simp [G, SimpleGraph.edge_adj]
    have hadj01 : G.Adj 0 1 := by simp [G, SimpleGraph.edge_adj]
    have hwt1 : graphEdgePathWeight G s(0, 1) = 1 := by
      refine le_antisymm ?_ (one_le_graphEdgePathWeight hadj01)
      rw [graphEdgePathWeight_def]
      refine csSup_le ⟨1, 0, 1, hadj01.toWalk,
        Walk.IsPath.cons Walk.IsPath.nil (by decide), by simp, rfl⟩ ?_
      rintro k ⟨u, v, p, hp, _, rfl⟩
      have hsub : p.edges.toFinset ⊆ G.edgeFinset := fun e he ↦
        G.mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
      have hle := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hp.edges_nodup, Walk.length_edges, hE,
        Finset.card_singleton] at hle
      exact hle
    rw [hE, Finset.sum_singleton, hwt1]; norm_num

end MalecTompkins

end Papers.arxiv_2404_00873
