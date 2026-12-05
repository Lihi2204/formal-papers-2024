module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshimi Egawa, Michitaka Furuya, "Forbidden
   subgraphs generating a finite set of graphs with minimum degree three and large girth",
   arXiv:2404.10996, https://arxiv.org/abs/2404.10996v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2404_10996.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Moore-Type Order Bounds, Induced Path Sets $M_k^w(v)$, and Distance Spheres

This module develops the degree-diameter order bounds, induced path sequence infrastructure,
neighbor sets $M_k^w(v)$, distance spheres/balls, set neighborhoods, and avoiding 4-vertex path
sets $L(U)$ for Egawa and Furuya, *Forbidden subgraphs generating a finite set of graphs with
minimum degree three and large girth* (`arXiv:2404.10996`), proved under standard Lean axioms:

- **Moore-type degree-diameter order bounds**: the finite-diameter finite-maximum-degree vertex
  bound `card_le_of_diam_le_of_maxDegree_le`, the sharp bound `card_le_maxDegree_pow_diam`
  ($|V(G)| \le \Delta(G)^{\mathrm{diam}(G)}$ for connected graphs of diameter at least $3$), and
  the reduction `isG3TildeFinite_of_diam_lt_of_maxDegree_lt` reducing finiteness of
  $\tilde{\mathcal{G}}_3(\{C_3, C_4, H\})$ to separate diameter and maximum-degree bounds.
- **Induced paths and $M_k^w(v)$**: `IsInducedPathSeq`, shortest-walk induced path lemmas
  `dist_getVert_of_length_eq_dist` and `isInducedPathSeq_getVert_of_length_eq_dist`, explicit
  4-vertex and 5-vertex characterizations, and the neighbor set `mPathSet` ($M_k^w(v)$).
- **Distance spheres, set neighborhoods, and $L(U)$**: `distSphere` ($N_d(w)$), `distBallLE`
  ($N_{\le d}(w)$), `distExtGE` ($N_{\ge d}(w)$), `neighborSetUnion` ($N_G(U)$), `DisjointAdj`
  ($E_G(U, U') = \emptyset$), and `avoidingFourPathSet` ($L(U)$).

## Main declarations

- `card_le_of_diam_le_of_maxDegree_le`, `card_le_maxDegree_pow_diam`,
  `isG3TildeFinite_of_diam_lt_of_maxDegree_lt`.
- `IsInducedPathSeq`, `isInducedPathSeq_of_pathGraph_embedding`, `isInducedPathSeq_four_iff`,
  `isInducedPathSeq_five_iff`, `IsC3C4Free.isInducedPathSeq_four_iff`,
  `IsC3C4Free.isInducedPathSeq_five_iff`, `dist_getVert_of_length_eq_dist`,
  `isInducedPathSeq_getVert_of_length_eq_dist`, `mPathSet`, `mem_mPathSet_iff`,
  `mem_mPathSet_four_iff`, `mem_mPathSet_five_iff`.
- `distSphere`, `distBallLE`, `distExtGE`, `mem_distExtGE_two_iff`, `mem_distSphere_two_iff`,
  `mem_distSphere_iff_dist`, `mem_distBallLE_iff_dist`, `mem_distExtGE_iff_dist`,
  `neighborSetUnion`, `DisjointAdj`, `avoidingFourPathSet`, `mem_avoidingFourPathSet_iff_exists`.

## Source correspondence

- Section 1: graph notation $N_G(U)$, $E_G(U, U')$, and the degree-diameter bound
  $|V(G)| \le \Delta(G)^{\mathrm{diam}(G)}$ for $\mathrm{diam}(G) \ge 3$.
- Section 3: shortest-path induced structure.
- Section 4: $(v, w; k)$-paths and the neighbor set $M_k^w(v)$.
- Section 5: distance sets $N_d(u)$, $N_{\le d}(u)$, $N_{\ge d}(u)$, and the
  avoiding 4-vertex path set $L(U)$.
-/

@[expose] public section

namespace Papers.arxiv_2404_10996

open SimpleGraph

/-! ### Moore-type degree-diameter order bounds -/

section MooreBound

private lemma dist_pred_step {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {u₀ v : V} {k : ℕ} (hv : G.dist u₀ v = k + 1) :
    ∃ x : V, G.dist u₀ x = k ∧ G.Adj x v := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u₀ v
  rw [hv] at hp
  have hadj : G.Adj (p.getVert k) v := by
    have hstep : G.Adj (p.getVert k) (p.getVert (k + 1)) := p.adj_getVert_succ (i := k) (by omega)
    have hend : p.getVert (k + 1) = v := hp ▸ p.getVert_length
    rwa [hend] at hstep
  refine ⟨p.getVert k, le_antisymm ?_ ?_, hadj⟩
  · calc G.dist u₀ (p.getVert k)
      _ ≤ (p.take k).length := dist_le (p.take k)
      _ = min k p.length := p.take_length k
      _ = k := by omega
  · have htri : G.dist u₀ v ≤ G.dist u₀ (p.getVert k) + G.dist (p.getVert k) v :=
      hconn.dist_triangle
    have hd1 : G.dist (p.getVert k) v = 1 := dist_eq_one_iff_adj.mpr hadj
    omega

private lemma card_le_moore_sum {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) :
    Fintype.card V ≤ 1 + G.maxDegree * ∑ j ∈ Finset.range G.diam, (G.maxDegree - 1) ^ j := by
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨u₀⟩ := hconn.nonempty
  have hediam : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  set Δ := G.maxDegree
  set d := G.diam
  let S : ℕ → Finset V := fun k ↦ Finset.univ.filter (fun v ↦ G.dist u₀ v = k)
  have hS0 : (S 0).card = 1 := by
    have heq : S 0 = {u₀} := by
      ext v
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [hconn.dist_eq_zero_iff, eq_comm]
    simp [heq]
  have hS1 : (S 1).card ≤ Δ := by
    have heq : S 1 = G.neighborFinset u₀ := by ext v; simp [S]
    rw [heq, card_neighborFinset_eq_degree]
    exact G.degree_le_maxDegree u₀
  have hstep_pred : ∀ k : ℕ, 1 ≤ k → (S (k + 1)).card ≤ (S k).card * (Δ - 1) := by
    intro k hk
    let F : V → Finset V := fun x ↦ S (k + 1) ∩ G.neighborFinset x
    have hsub : S (k + 1) ⊆ (S k).biUnion F := by
      intro v hv
      obtain ⟨x, hx, hadj⟩ := dist_pred_step hconn (Finset.mem_filter.mp hv).2
      exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩,
        Finset.mem_inter.mpr ⟨hv, (G.mem_neighborFinset x v).mpr hadj⟩⟩
    have hF_le : ∀ x ∈ S k, (F x).card ≤ Δ - 1 := by
      intro x hx
      have hxd : G.dist u₀ x = (k - 1) + 1 := by
        have hx' := (Finset.mem_filter.mp hx).2
        omega
      obtain ⟨y, hy, hadj⟩ := dist_pred_step hconn hxd
      have hy_mem : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hadj.symm
      have hy_not : y ∉ S (k + 1) := by simp [S]; omega
      have hFsub : F x ⊆ (G.neighborFinset x).erase y := fun z hz ↦ by
        obtain ⟨hzS, hzN⟩ := Finset.mem_inter.mp hz
        exact Finset.mem_erase.mpr ⟨fun hzy ↦ hy_not (hzy ▸ hzS), hzN⟩
      calc (F x).card
        _ ≤ ((G.neighborFinset x).erase y).card := Finset.card_le_card hFsub
        _ = G.degree x - 1 := by rw [Finset.card_erase_of_mem hy_mem, card_neighborFinset_eq_degree]
        _ ≤ Δ - 1 := Nat.sub_le_sub_right (G.degree_le_maxDegree x) 1
    calc (S (k + 1)).card
      _ ≤ ((S k).biUnion F).card := Finset.card_le_card hsub
      _ ≤ ∑ x ∈ S k, (F x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ S k, (Δ - 1) := Finset.sum_le_sum hF_le
      _ = (S k).card * (Δ - 1) := by simp
  have hpow : ∀ j : ℕ, (S (j + 1)).card ≤ Δ * (Δ - 1) ^ j := by
    intro j
    induction j with
    | zero => simpa using hS1
    | succ j ih =>
      calc (S (j + 2)).card
        _ ≤ (S (j + 1)).card * (Δ - 1) := hstep_pred (j + 1) (by omega)
        _ ≤ (Δ * (Δ - 1) ^ j) * (Δ - 1) := Nat.mul_le_mul_right _ ih
        _ = Δ * (Δ - 1) ^ (j + 1) := by ring
  have hcover : (Finset.univ : Finset V) ⊆ (Finset.range (d + 1)).biUnion S := fun v _ ↦
    Finset.mem_biUnion.mpr ⟨G.dist u₀ v, Finset.mem_range.mpr (Nat.lt_succ_of_le
      (dist_le_diam hediam)), Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩
  calc Fintype.card V
    _ = (Finset.univ : Finset V).card := Finset.card_univ.symm
    _ ≤ ((Finset.range (d + 1)).biUnion S).card := Finset.card_le_card hcover
    _ ≤ ∑ k ∈ Finset.range (d + 1), (S k).card := Finset.card_biUnion_le
    _ = (S 0).card + ∑ j ∈ Finset.range d, (S (j + 1)).card := by
        rw [Finset.sum_range_succ']; omega
    _ ≤ 1 + ∑ j ∈ Finset.range d, (Δ * (Δ - 1) ^ j) := by
        rw [hS0]
        exact Nat.add_le_add_left (Finset.sum_le_sum fun j _ ↦ hpow j) 1
    _ = 1 + Δ * ∑ j ∈ Finset.range d, (Δ - 1) ^ j := by rw [Finset.mul_sum]

/-- Any finite connected graph of diameter at most `D` and maximum degree at most `Δ` has at most
`1 + Δ * ∑ i ∈ Finset.range D, Δ ^ i` vertices. -/
theorem card_le_of_diam_le_of_maxDegree_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {D Δ : ℕ}
    (hd : G.diam ≤ D) (hΔ : G.maxDegree ≤ Δ) :
    Fintype.card V ≤ 1 + Δ * ∑ i ∈ Finset.range D, Δ ^ i := by
  calc Fintype.card V
    _ ≤ 1 + G.maxDegree * ∑ i ∈ Finset.range G.diam, (G.maxDegree - 1) ^ i :=
        card_le_moore_sum hconn
    _ ≤ 1 + Δ * ∑ i ∈ Finset.range G.diam, Δ ^ i := by
        refine Nat.add_le_add_left (Nat.mul_le_mul hΔ ?_) 1
        exact Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_left (Nat.sub_le _ 1 |>.trans hΔ) i
    _ ≤ 1 + Δ * ∑ i ∈ Finset.range D, Δ ^ i :=
        Nat.add_le_add_left (Nat.mul_le_mul_left Δ
          (Finset.sum_le_sum_of_subset (Finset.range_mono hd))) 1

private lemma geom_sum_identity (k d : ℕ) :
    (k + 1) * (∑ j ∈ Finset.range d, (k + 2) ^ j) + 1 = (k + 2) ^ d := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ, mul_add, add_right_comm, ih]; ring

private lemma moore_arith_ineq (k : ℕ) {d : ℕ} (hd : 3 ≤ d) :
    1 + (k + 3) * ∑ j ∈ Finset.range d, (k + 2) ^ j ≤ (k + 3) ^ d := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 3 := ⟨d - 3, by omega⟩
  clear hd
  have hpow_le : (k + 2) ^ (m + 3) ≤ (k + 1) * (k + 3) ^ (m + 2) := by
    induction m with
    | zero =>
      calc (k + 2) ^ 3 ≤ (k + 2) ^ 3 + (k * (k + 3) + 1) := Nat.le_add_right _ _
        _ = (k + 1) * (k + 3) ^ 2 := by ring
    | succ m ih =>
      calc (k + 2) ^ (m + 4) = (k + 2) ^ (m + 3) * (k + 2) := by ring
        _ ≤ (k + 2) ^ (m + 3) * (k + 3) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ ((k + 1) * (k + 3) ^ (m + 2)) * (k + 3) := Nat.mul_le_mul_right _ ih
        _ = (k + 1) * (k + 3) ^ (m + 3) := by ring
  have hmul : (k + 1) * (1 + (k + 3) * ∑ j ∈ Finset.range (m + 3), (k + 2) ^ j) ≤
      (k + 1) * (k + 3) ^ (m + 3) := by
    calc (k + 1) * (1 + (k + 3) * ∑ j ∈ Finset.range (m + 3), (k + 2) ^ j)
      _ ≤ (k + 1) * (1 + (k + 3) * ∑ j ∈ Finset.range (m + 3), (k + 2) ^ j) + 2 :=
          Nat.le_add_right _ 2
      _ = (k + 3) * ((k + 1) * (∑ j ∈ Finset.range (m + 3), (k + 2) ^ j) + 1) := by ring
      _ = (k + 3) * (k + 2) ^ (m + 3) := by rw [geom_sum_identity]
      _ ≤ (k + 3) * ((k + 1) * (k + 3) ^ (m + 2)) := Nat.mul_le_mul_left _ hpow_le
      _ = (k + 1) * (k + 3) ^ (m + 3) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-- Any finite connected graph with diameter at least `3` has at most
`G.maxDegree ^ G.diam` vertices. -/
theorem card_le_maxDegree_pow_diam {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hdiam : 3 ≤ G.diam) :
    Fintype.card V ≤ G.maxDegree ^ G.diam := by
  have : Nonempty V := hconn.nonempty
  have hcard_ge : G.diam + 1 ≤ Fintype.card V := by
    obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
    obtain ⟨p, hp, hplen⟩ := hconn.exists_path_of_dist u v
    have hnodup := hp.support_nodup.length_le_card
    rwa [Walk.length_support, hplen, huv] at hnodup
  have hmoore := card_le_moore_sum hconn
  set Δ := G.maxDegree
  set d := G.diam
  rcases eq_or_ne Δ 0 with h0 | hne0
  · rw [h0] at hmoore; omega
  rcases eq_or_ne Δ 1 with h1 | hne1
  · have hsum0 : ∑ j ∈ Finset.range d, (0 : ℕ) ^ j = 1 := by
      rcases d with _ | d'
      · omega
      · rw [Finset.sum_range_succ']; simp
    rw [h1, show (1 : ℕ) - 1 = 0 from rfl, hsum0] at hmoore
    omega
  rcases eq_or_ne Δ 2 with h2 | hne2
  · rw [h2] at hmoore ⊢
    simp only [show (2 : ℕ) - 1 = 1 from rfl, one_pow, Finset.sum_const, Finset.card_range,
      smul_eq_mul, mul_one] at hmoore
    have h2pow : ∀ t : ℕ, 1 + 2 * (t + 3) ≤ 2 ^ (t + 3) := by
      intro t
      induction t with
      | zero => decide
      | succ t ih =>
        have hpos : 2 ≤ 2 ^ (t + 3) :=
          le_trans (by decide : 2 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
        calc 1 + 2 * (t + 4) = (1 + 2 * (t + 3)) + 2 := by ring
          _ ≤ 2 ^ (t + 3) + 2 ^ (t + 3) := Nat.add_le_add ih hpos
          _ = 2 ^ (t + 4) := by ring
    obtain ⟨t, ht⟩ : ∃ t : ℕ, d = t + 3 := ⟨d - 3, by omega⟩
    rw [ht] at hmoore ⊢
    exact hmoore.trans (h2pow t)
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, Δ = k + 3 := ⟨Δ - 3, by omega⟩
    rw [hk, show k + 3 - 1 = k + 2 by omega] at hmoore
    rw [hk]
    exact hmoore.trans (moore_arith_ineq k hdiam)

/-- If every finite connected $\{C_3, C_4\}$-free graph of minimum degree at least `3` and diameter
at least `D` inducingly contains `H`, and every such graph of maximum degree at least `Δ`
inducingly contains `H`, then $\tilde{\mathcal{G}}_3(\{C_3, C_4, H\})$ is finite up to
isomorphism. -/
theorem isG3TildeFinite_of_diam_lt_of_maxDegree_lt {W : Type*} {H : SimpleGraph W} {D Δ : ℕ}
    (hdiam : ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → IsC3C4Free G → 3 ≤ G.minDegree → D ≤ G.diam → H ⊴ G)
    (hdeg : ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → IsC3C4Free G → 3 ≤ G.minDegree → Δ ≤ G.maxDegree → H ⊴ G) :
    IsG3TildeFinite H := by
  rw [isG3TildeFinite_iff_exists_fin_bound]
  refine ⟨1 + Δ * ∑ i ∈ Finset.range D, Δ ^ i, fun n G hG ↦ ?_⟩
  classical
  obtain ⟨hconn, hc34, hfree, hmin⟩ := isInG3Tilde_iff_minDegree.mp hG
  have hd_le : G.diam ≤ D := by
    by_contra! hlt
    exact hfree (hdiam G hconn hc34 hmin hlt.le)
  have hΔ_le : G.maxDegree ≤ Δ := by
    by_contra! hlt
    exact hfree (hdeg G hconn hc34 hmin hlt.le)
  simpa using card_le_of_diam_le_of_maxDegree_le hconn hd_le hΔ_le

end MooreBound

/-! ### Induced paths and $M_k^w(v)$ -/

section InducedPaths

variable {V : Type*} {G : SimpleGraph V}

/-- Predicate asserting that `u : Fin k → V` enumerates the consecutive vertices of an induced
path of order `k` in `G`. -/
def IsInducedPathSeq (G : SimpleGraph V) {k : ℕ} (u : Fin k → V) : Prop :=
  Function.Injective u ∧ ∀ i j : Fin k, G.Adj (u i) (u j) ↔ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)

theorem isInducedPathSeq_def (G : SimpleGraph V) {k : ℕ} (u : Fin k → V) :
    IsInducedPathSeq G u ↔
      Function.Injective u ∧ ∀ i j : Fin k, G.Adj (u i) (u j) ↔ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) :=
  Iff.rfl

@[simp, grind =]
theorem isInducedPathSeq_iff {k : ℕ} {u : Fin k → V} :
    IsInducedPathSeq G u ↔
      Function.Injective u ∧ ∀ i j : Fin k, G.Adj (u i) (u j) ↔ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) :=
  Iff.rfl

theorem IsInducedPathSeq.injective {k : ℕ} {u : Fin k → V} (h : IsInducedPathSeq G u) :
    Function.Injective u := h.1

theorem IsInducedPathSeq.adj_iff {k : ℕ} {u : Fin k → V} (h : IsInducedPathSeq G u)
    (i j : Fin k) : G.Adj (u i) (u j) ↔ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := h.2 i j

theorem IsInducedPathSeq.adj_succ {k : ℕ} {u : Fin k → V} (h : IsInducedPathSeq G u)
    {i : ℕ} (hi : i + 1 < k) : G.Adj (u ⟨i, by omega⟩) (u ⟨i + 1, hi⟩) :=
  (h.adj_iff ⟨i, by omega⟩ ⟨i + 1, hi⟩).mpr (Or.inl rfl)

theorem IsInducedPathSeq.not_adj_of_add_two_le {k : ℕ} {u : Fin k → V} (h : IsInducedPathSeq G u)
    {i j : Fin k} (hij : i.1 + 2 ≤ j.1) : ¬ G.Adj (u i) (u j) := by
  rw [h.adj_iff]; omega

/-- An induced path sequence `u : Fin k → V` yields a graph embedding `pathGraph k ↪g G`. -/
def IsInducedPathSeq.toEmbedding {k : ℕ} {u : Fin k → V} (h : IsInducedPathSeq G u) :
    pathGraph k ↪g G where
  toFun := u
  inj' := h.injective
  map_rel_iff' := by
    intro i j; dsimp only [Function.Embedding.coeFn_mk]; rw [h.adj_iff, pathGraph_adj]

theorem IsInducedPathSeq.coe_toEmbedding {k : ℕ} {u : Fin k → V} (h : IsInducedPathSeq G u) :
    ⇑h.toEmbedding = u := rfl

@[simp, grind =]
theorem IsInducedPathSeq.toEmbedding_apply {k : ℕ} {u : Fin k → V} (h : IsInducedPathSeq G u)
    (i : Fin k) : h.toEmbedding i = u i := rfl

/-- Every graph embedding `f : pathGraph k ↪g G` defines an induced path sequence in `G`. -/
theorem isInducedPathSeq_of_pathGraph_embedding {k : ℕ} (f : pathGraph k ↪g G) :
    IsInducedPathSeq G f :=
  ⟨f.injective, fun i j ↦ (f.map_rel_iff (a := i) (b := j)).trans pathGraph_adj⟩

/-- A sequence `u : Fin k → V` is an induced path sequence if and only if it is the underlying map
of a graph embedding `pathGraph k ↪g G`. -/
theorem isInducedPathSeq_iff_exists_embedding {k : ℕ} {u : Fin k → V} :
    IsInducedPathSeq G u ↔ ∃ f : pathGraph k ↪g G, ⇑f = u :=
  ⟨fun h ↦ ⟨h.toEmbedding, rfl⟩, fun ⟨f, hf⟩ ↦ hf ▸ isInducedPathSeq_of_pathGraph_embedding f⟩

/-- Existence of an induced path sequence of length `k` is equivalent to `pathGraph k ⊴ G`. -/
theorem exists_isInducedPathSeq_iff_isIndContained {k : ℕ} :
    (∃ u : Fin k → V, IsInducedPathSeq G u) ↔ pathGraph k ⊴ G :=
  ⟨fun ⟨_, h⟩ ↦ ⟨h.toEmbedding⟩, fun ⟨f⟩ ↦ ⟨f, isInducedPathSeq_of_pathGraph_embedding f⟩⟩

/-- Reversing an induced path sequence produces an induced path sequence. -/
theorem IsInducedPathSeq.comp_rev {k : ℕ} {u : Fin k → V} (h : IsInducedPathSeq G u) :
    IsInducedPathSeq G (u ∘ Fin.rev) := by
  refine ⟨h.injective.comp Fin.rev_injective, fun i j ↦ ?_⟩
  simp only [Function.comp_apply, h.adj_iff, Fin.val_rev]; omega

theorem isInducedPathSeq_comp_rev_iff {k : ℕ} {u : Fin k → V} :
    IsInducedPathSeq G (u ∘ Fin.rev) ↔ IsInducedPathSeq G u :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_rev, IsInducedPathSeq.comp_rev⟩

/-- Any contiguous slice of an induced path sequence is an induced path sequence. -/
theorem IsInducedPathSeq.subseq {k : ℕ} {u : Fin k → V} (h : IsInducedPathSeq G u)
    {a m : ℕ} (ham : a + m ≤ k) :
    IsInducedPathSeq G (fun i : Fin m ↦ u ⟨a + i.1, by omega⟩) := by
  refine ⟨fun i j hij ↦ Fin.ext (by have := Fin.mk.inj (h.injective hij); omega), fun i j ↦ ?_⟩
  rw [h.adj_iff]; dsimp only; omega

private lemma exists_walk_getVert {u v : V} (p : G.Walk u v) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ p.length) :
    ∃ w : G.Walk (p.getVert i) (p.getVert j), w.length = j - i := by
  induction p generalizing i j with
  | nil =>
    obtain rfl : i = 0 := by simpa using hij.trans hj
    obtain rfl : j = 0 := by simpa using hj
    exact ⟨.nil, rfl⟩
  | @cons u u' v h q ih =>
    rcases i with _ | i'
    · rcases j with _ | j'
      · exact ⟨.nil, rfl⟩
      · change ∃ w : G.Walk u (q.getVert j'), w.length = j' + 1
        obtain ⟨w, hw⟩ := ih (Nat.zero_le j') (by simpa using hj)
        exact ⟨.cons h (w.copy q.getVert_zero rfl), by simp [hw]⟩
    · rcases j with _ | j'
      · omega
      · simp only [Walk.getVert_cons_succ]
        obtain ⟨w, hw⟩ := ih (by omega : i' ≤ j') (by simpa using hj)
        exact ⟨w, by simpa using hw⟩

/-- Along any shortest walk `p` in `G`, the graph distance between `p.getVert i` and `p.getVert j`
for `i ≤ j ≤ p.length` equals `j - i`. -/
theorem dist_getVert_of_length_eq_dist {u v : V} {p : G.Walk u v}
    (hp : p.length = G.dist u v) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j - i := by
  obtain ⟨w₁, hw₁⟩ := exists_walk_getVert p (Nat.zero_le i) (hij.trans hj)
  obtain ⟨w₂, hw₂⟩ := exists_walk_getVert p hij hj
  obtain ⟨w₃, hw₃⟩ := exists_walk_getVert p hj le_rfl
  apply le_antisymm (hw₂ ▸ dist_le w₂)
  obtain ⟨r, hr⟩ := w₂.reachable.exists_walk_length_eq_dist
  have htot : G.dist u v ≤ ((w₁.append r).append w₃).length := by
    simpa [p.getVert_zero, p.getVert_length] using dist_le ((w₁.append r).append w₃)
  simp only [Walk.length_append, hw₁, hr, hw₃] at htot
  omega

/-- The vertex sequence of any shortest walk in `G` is an induced path sequence. -/
theorem isInducedPathSeq_getVert_of_length_eq_dist {u v : V} {p : G.Walk u v}
    (hp : p.length = G.dist u v) :
    IsInducedPathSeq G (fun i : Fin (p.length + 1) ↦ p.getVert i.1) := by
  refine ⟨fun i j hij ↦ ?_, fun i j ↦ ?_⟩
  · change p.getVert i.1 = p.getVert j.1 at hij
    rcases le_total i.1 j.1 with hle | hle
    · have hd := dist_getVert_of_length_eq_dist hp hle (by omega)
      rw [hij, dist_self] at hd; exact Fin.ext (by omega)
    · have hd := dist_getVert_of_length_eq_dist hp hle (by omega)
      rw [hij, dist_self] at hd; exact Fin.ext (by omega)
  · dsimp only
    constructor
    · intro hadj
      have hd1 : G.dist (p.getVert i.1) (p.getVert j.1) = 1 := dist_eq_one_iff_adj.mpr hadj
      rcases le_total i.1 j.1 with hle | hle
      · have hd := dist_getVert_of_length_eq_dist hp hle (by omega)
        rw [hd1] at hd; omega
      · have hd := dist_getVert_of_length_eq_dist hp hle (by omega)
        rw [dist_comm, hd1] at hd; omega
    · rintro (h1 | h1)
      · rw [show j.1 = i.1 + 1 from h1.symm]; exact p.adj_getVert_succ (by omega)
      · rw [show i.1 = j.1 + 1 from h1.symm]; exact (p.adj_getVert_succ (by omega)).symm

/-- Explicit vertex-and-edge characterization of a 4-vertex induced path sequence
`![v, a, b, w]`. -/
theorem isInducedPathSeq_four_iff {v a b w : V} :
    IsInducedPathSeq G ![v, a, b, w] ↔
      List.Nodup [v, a, b, w] ∧ G.Adj v a ∧ G.Adj a b ∧ G.Adj b w ∧
        ¬ G.Adj v b ∧ ¬ G.Adj a w ∧ ¬ G.Adj v w := by
  constructor
  · rintro ⟨hinj, hadj⟩
    have h01 : v ≠ a := hinj.ne (by decide : (0 : Fin 4) ≠ 1)
    have h02 : v ≠ b := hinj.ne (by decide : (0 : Fin 4) ≠ 2)
    have h03 : v ≠ w := hinj.ne (by decide : (0 : Fin 4) ≠ 3)
    have h12 : a ≠ b := hinj.ne (by decide : (1 : Fin 4) ≠ 2)
    have h13 : a ≠ w := hinj.ne (by decide : (1 : Fin 4) ≠ 3)
    have h23 : b ≠ w := hinj.ne (by decide : (2 : Fin 4) ≠ 3)
    exact ⟨by simp [h01, h02, h03, h12, h13, h23],
      (hadj 0 1).mpr (Or.inl rfl), (hadj 1 2).mpr (Or.inl rfl), (hadj 2 3).mpr (Or.inl rfl),
      (hadj 0 2).not.mpr (by decide), (hadj 1 3).not.mpr (by decide),
      (hadj 0 3).not.mpr (by decide)⟩
  · rintro ⟨hnodup, hva, hab, hbw, hnvb, hnaw, hnvw⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true] at hnodup
    obtain ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23⟩ := hnodup
    refine ⟨fun i j hij ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
    · fin_cases i <;> fin_cases j <;> simp [adj_comm, hva, hab, hbw, hnvb, hnaw, hnvw]

/-- Explicit vertex-and-edge characterization of a 5-vertex induced path sequence
`![v, a, b, c, w]`. -/
theorem isInducedPathSeq_five_iff {v a b c w : V} :
    IsInducedPathSeq G ![v, a, b, c, w] ↔
      List.Nodup [v, a, b, c, w] ∧ G.Adj v a ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c w ∧
        ¬ G.Adj v b ∧ ¬ G.Adj v c ∧ ¬ G.Adj v w ∧ ¬ G.Adj a c ∧ ¬ G.Adj a w ∧ ¬ G.Adj b w := by
  constructor
  · rintro ⟨hinj, hadj⟩
    have h01 : v ≠ a := hinj.ne (by decide : (0 : Fin 5) ≠ 1)
    have h02 : v ≠ b := hinj.ne (by decide : (0 : Fin 5) ≠ 2)
    have h03 : v ≠ c := hinj.ne (by decide : (0 : Fin 5) ≠ 3)
    have h04 : v ≠ w := hinj.ne (by decide : (0 : Fin 5) ≠ 4)
    have h12 : a ≠ b := hinj.ne (by decide : (1 : Fin 5) ≠ 2)
    have h13 : a ≠ c := hinj.ne (by decide : (1 : Fin 5) ≠ 3)
    have h14 : a ≠ w := hinj.ne (by decide : (1 : Fin 5) ≠ 4)
    have h23 : b ≠ c := hinj.ne (by decide : (2 : Fin 5) ≠ 3)
    have h24 : b ≠ w := hinj.ne (by decide : (2 : Fin 5) ≠ 4)
    have h34 : c ≠ w := hinj.ne (by decide : (3 : Fin 5) ≠ 4)
    exact ⟨by simp [h01, h02, h03, h04, h12, h13, h14, h23, h24, h34],
      (hadj 0 1).mpr (Or.inl rfl), (hadj 1 2).mpr (Or.inl rfl),
      (hadj 2 3).mpr (Or.inl rfl), (hadj 3 4).mpr (Or.inl rfl),
      (hadj 0 2).not.mpr (by decide), (hadj 0 3).not.mpr (by decide),
      (hadj 0 4).not.mpr (by decide), (hadj 1 3).not.mpr (by decide),
      (hadj 1 4).not.mpr (by decide), (hadj 2 4).not.mpr (by decide)⟩
  · rintro ⟨hnodup, hva, hab, hbc, hcw, hnvb, hnvc, hnvw, hnac, hnaw, hnbw⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true] at hnodup
    obtain ⟨⟨h01, h02, h03, h04⟩, ⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩ := hnodup
    refine ⟨fun i j hij ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
    · fin_cases i <;> fin_cases j <;>
        simp [adj_comm, hva, hab, hbc, hcw, hnvb, hnvc, hnvw, hnac, hnaw, hnbw]

/-- In a $\{C_3, C_4\}$-free graph, `![v, a, b, w]` is an induced 4-path if and only if
`G.Adj v a`, `G.Adj a b`, `G.Adj b w`, `v ≠ b`, `a ≠ w`, and `¬ G.Adj v w`. -/
theorem IsC3C4Free.isInducedPathSeq_four_iff (hG : IsC3C4Free G) {v a b w : V} :
    IsInducedPathSeq G ![v, a, b, w] ↔
      G.Adj v a ∧ G.Adj a b ∧ G.Adj b w ∧ v ≠ b ∧ a ≠ w ∧ ¬ G.Adj v w := by
  rw [Papers.arxiv_2404_10996.isInducedPathSeq_four_iff]
  constructor
  · rintro ⟨hnodup, hva, hab, hbw, _, _, hnvw⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
    exact ⟨hva, hab, hbw, hnodup.1.2.1, hnodup.2.1.2, hnvw⟩
  · rintro ⟨hva, hab, hbw, hvb, haw, hnvw⟩
    have hnvb : ¬ G.Adj v b := hG.not_adj_of_adj_adj hva hab
    have hnaw : ¬ G.Adj a w := hG.not_adj_of_adj_adj hab hbw
    have hvw : v ≠ w := fun h ↦ by subst h; exact hnvb hbw.symm
    exact ⟨by simp [hva.ne, hvb, hvw, hab.ne, haw, hbw.ne], hva, hab, hbw, hnvb, hnaw, hnvw⟩

/-- In a $\{C_3, C_4\}$-free graph, `![v, a, b, c, w]` is an induced 5-path if and only if
`G.Adj v a`, `G.Adj a b`, `G.Adj b c`, `G.Adj c w`, `v ≠ b`, `a ≠ c`, `b ≠ w`, and
`¬ G.Adj v w`. -/
theorem IsC3C4Free.isInducedPathSeq_five_iff (hG : IsC3C4Free G) {v a b c w : V} :
    IsInducedPathSeq G ![v, a, b, c, w] ↔
      G.Adj v a ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c w ∧
        v ≠ b ∧ a ≠ c ∧ b ≠ w ∧ ¬ G.Adj v w := by
  rw [Papers.arxiv_2404_10996.isInducedPathSeq_five_iff]
  constructor
  · rintro ⟨hnodup, hva, hab, hbc, hcw, _, _, hnvw, _, _, _⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
    exact ⟨hva, hab, hbc, hcw, hnodup.1.2.1, hnodup.2.1.2.1, hnodup.2.2.1.2, hnvw⟩
  · rintro ⟨hva, hab, hbc, hcw, hvb, hac, hbw, hnvw⟩
    have hnvb : ¬ G.Adj v b := hG.not_adj_of_adj_adj hva hab
    have hnac : ¬ G.Adj a c := hG.not_adj_of_adj_adj hab hbc
    have hnbw : ¬ G.Adj b w := hG.not_adj_of_adj_adj hbc hcw
    have hnvc : ¬ G.Adj v c := hG.not_adj_of_common_neighbors hvb.symm hac hab.symm hbc hva
    have hnaw : ¬ G.Adj a w := hG.not_adj_of_common_neighbors hac.symm hbw hbc.symm hcw hab
    have hvc : v ≠ c := fun h ↦ by subst h; exact hnac hva.symm
    have haw : a ≠ w := fun h ↦ by subst h; exact hnbw hab.symm
    have hvw : v ≠ w := fun h ↦ by subst h; exact hnvc hcw.symm
    exact ⟨by simp [hva.ne, hvb, hvc, hvw, hab.ne, hac, haw, hbc.ne, hbw, hcw.ne],
      hva, hab, hbc, hcw, hnvb, hnvc, hnvw, hnac, hnaw, hnbw⟩

/-- The set $M_k^w(v)$ of neighbors `x` of `v` starting an induced `k`-vertex path from `v` to `w`
whose only neighbor of `v` is `x`. -/
def mPathSet (G : SimpleGraph V) (k : ℕ) (w v : V) : Set V :=
  {x : V | ∃ (hk : 2 ≤ k) (u : Fin k → V),
    IsInducedPathSeq G u ∧ u ⟨0, by omega⟩ = v ∧ u ⟨k - 1, by omega⟩ = w ∧
      G.neighborSet v ∩ Set.range u = {x}}

theorem mPathSet_def (G : SimpleGraph V) (k : ℕ) (w v : V) :
    mPathSet G k w v =
      {x : V | ∃ (hk : 2 ≤ k) (u : Fin k → V),
        IsInducedPathSeq G u ∧ u ⟨0, by omega⟩ = v ∧ u ⟨k - 1, by omega⟩ = w ∧
          G.neighborSet v ∩ Set.range u = {x}} :=
  rfl

private lemma neighborSet_inter_range_isInducedPathSeq {k : ℕ} (hk : 2 ≤ k) {u : Fin k → V}
    (hu : IsInducedPathSeq G u) :
    G.neighborSet (u ⟨0, by omega⟩) ∩ Set.range u = {u ⟨1, by omega⟩} := by
  ext y
  simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hadj, i, rfl⟩
    rw [hu.adj_iff] at hadj
    rcases hadj with h1 | h1
    · have hi : i = ⟨1, by omega⟩ := Fin.ext (by simpa using h1.symm)
      rw [hi]
    · simp at h1
  · rintro rfl
    exact ⟨(hu.adj_iff ⟨0, by omega⟩ ⟨1, by omega⟩).mpr (Or.inl rfl), ⟨1, by omega⟩, rfl⟩

/-- For `2 ≤ k`, a vertex `x` belongs to `mPathSet G k w v` if and only if there is an induced
`k`-vertex path sequence `u` from `v` to `w` with second vertex `u 1 = x`. -/
theorem mem_mPathSet_iff {k : ℕ} (hk : 2 ≤ k) {w v x : V} :
    x ∈ mPathSet G k w v ↔
      ∃ u : Fin k → V,
        IsInducedPathSeq G u ∧ u ⟨0, by omega⟩ = v ∧ u ⟨k - 1, by omega⟩ = w ∧
          u ⟨1, by omega⟩ = x := by
  rw [mPathSet_def]
  constructor
  · rintro ⟨_, u, hu, h0, hk1, hinter⟩
    refine ⟨u, hu, h0, hk1, ?_⟩
    rw [← h0, neighborSet_inter_range_isInducedPathSeq hk hu] at hinter
    exact Set.singleton_eq_singleton_iff.mp hinter
  · rintro ⟨u, hu, h0, hk1, h1⟩
    refine ⟨hk, u, hu, h0, hk1, ?_⟩
    rw [← h0, neighborSet_inter_range_isInducedPathSeq hk hu, h1]

/-- Every element of `mPathSet G k w v` is adjacent to `v`. -/
theorem mPathSet_subset_neighborSet {k : ℕ} {w v : V} :
    mPathSet G k w v ⊆ G.neighborSet v := by
  rintro x ⟨_, u, _, _, _, hinter⟩
  have hx : x ∈ G.neighborSet v ∩ Set.range u := hinter ▸ Set.mem_singleton x
  exact hx.1

/-- Characterization of `mPathSet G 4 w v` via 4-vertex induced path sequences `![v, x, b, w]`. -/
theorem mem_mPathSet_four_iff {w v x : V} :
    x ∈ mPathSet G 4 w v ↔ ∃ b : V, IsInducedPathSeq G ![v, x, b, w] := by
  rw [mem_mPathSet_iff (by decide : 2 ≤ 4)]
  constructor
  · rintro ⟨u, hu, h0, h3, h1⟩
    refine ⟨u 2, ?_⟩
    have heq : ![v, x, u 2, w] = u := by ext i; fin_cases i <;> simp [← h0, ← h1, ← h3]
    rwa [heq]
  · rintro ⟨b, hb⟩
    exact ⟨![v, x, b, w], hb, rfl, rfl, rfl⟩

/-- Characterization of `mPathSet G 5 w v` via 5-vertex induced path sequences
`![v, x, b, c, w]`. -/
theorem mem_mPathSet_five_iff {w v x : V} :
    x ∈ mPathSet G 5 w v ↔ ∃ b c : V, IsInducedPathSeq G ![v, x, b, c, w] := by
  rw [mem_mPathSet_iff (by decide : 2 ≤ 5)]
  constructor
  · rintro ⟨u, hu, h0, h4, h1⟩
    refine ⟨u 2, u 3, ?_⟩
    have heq : ![v, x, u 2, u 3, w] = u := by ext i; fin_cases i <;> simp [← h0, ← h1, ← h4]
    rwa [heq]
  · rintro ⟨b, c, hbc⟩
    exact ⟨![v, x, b, c, w], hbc, rfl, rfl, rfl⟩

end InducedPaths

/-! ### Distance spheres, balls, set neighborhoods, and avoiding 4-paths -/

section DistanceSets

variable {V : Type*} {G : SimpleGraph V}

/-- The distance sphere $N_d(w)$ consisting of vertices at extended graph distance `d` from `w`. -/
def distSphere (G : SimpleGraph V) (w : V) (d : ℕ) : Set V :=
  {v : V | G.edist w v = d}

/-- The closed distance ball $N_{\le d}(w)$ consisting of vertices at extended graph distance at
most `d` from `w`. -/
def distBallLE (G : SimpleGraph V) (w : V) (d : ℕ) : Set V :=
  {v : V | G.edist w v ≤ d}

/-- The exterior distance set $N_{\ge d}(w)$ consisting of vertices at extended graph distance at
least `d` from `w`. -/
def distExtGE (G : SimpleGraph V) (w : V) (d : ℕ) : Set V :=
  {v : V | (d : ℕ∞) ≤ G.edist w v}

theorem distSphere_def (G : SimpleGraph V) (w : V) (d : ℕ) :
    distSphere G w d = {v : V | G.edist w v = d} := rfl

theorem distBallLE_def (G : SimpleGraph V) (w : V) (d : ℕ) :
    distBallLE G w d = {v : V | G.edist w v ≤ d} := rfl

theorem distExtGE_def (G : SimpleGraph V) (w : V) (d : ℕ) :
    distExtGE G w d = {v : V | (d : ℕ∞) ≤ G.edist w v} := rfl

@[simp, grind =]
theorem mem_distSphere {w v : V} {d : ℕ} : v ∈ distSphere G w d ↔ G.edist w v = d := Iff.rfl

@[simp, grind =]
theorem mem_distBallLE {w v : V} {d : ℕ} : v ∈ distBallLE G w d ↔ G.edist w v ≤ d := Iff.rfl

@[simp, grind =]
theorem mem_distExtGE {w v : V} {d : ℕ} : v ∈ distExtGE G w d ↔ (d : ℕ∞) ≤ G.edist w v := Iff.rfl

/-- The distance-`0` sphere around `w` is `{w}`. -/
@[simp]
theorem distSphere_zero (w : V) : distSphere G w 0 = {w} := by
  ext v; rw [mem_distSphere, Nat.cast_zero, edist_eq_zero_iff, Set.mem_singleton_iff, eq_comm]

/-- The distance-`1` sphere around `w` is `G.neighborSet w`. -/
@[simp]
theorem distSphere_one (w : V) : distSphere G w 1 = G.neighborSet w := by ext v; simp

/-- The closed ball of radius `0` around `w` is `{w}`. -/
@[simp]
theorem distBallLE_zero (w : V) : distBallLE G w 0 = {w} := by
  ext v
  rw [mem_distBallLE, Nat.cast_zero, nonpos_iff_eq_zero, edist_eq_zero_iff,
    Set.mem_singleton_iff, eq_comm]

/-- The closed ball of radius `1` around `w` is `insert w (G.neighborSet w)`. -/
theorem distBallLE_one (w : V) : distBallLE G w 1 = insert w (G.neighborSet w) := by
  ext v; simp [edist_le_one_iff_adj_or_eq, or_comm, eq_comm]

/-- The closed ball of radius `d` is the union of spheres of radii `0 ≤ i ≤ d`. -/
theorem distBallLE_eq_biUnion (w : V) (d : ℕ) :
    distBallLE G w d = ⋃ (i : ℕ) (_ : i ≤ d), distSphere G w i := by
  ext v
  simp only [mem_distBallLE, Set.mem_iUnion, mem_distSphere]
  constructor
  · intro hle
    have hne : G.edist w v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top d) hle
    refine ⟨(G.edist w v).toNat, ?_, (ENat.natCast_toNat hne).symm⟩
    exact (ENat.toNat_le_toNat hle (ENat.natCast_ne_top d)).trans_eq (ENat.toNat_natCast d)
  · rintro ⟨i, hid, hi⟩
    rw [hi]
    exact_mod_cast hid

/-- The closed ball of radius `2` around `w` decomposes into `insert w (G.neighborSet w)` and
`distSphere G w 2`. -/
theorem distBallLE_two (w : V) :
    distBallLE G w 2 = insert w (G.neighborSet w) ∪ distSphere G w 2 := by
  ext v
  rw [distBallLE_eq_biUnion]
  simp only [Set.mem_iUnion, mem_distSphere, Set.mem_union, Set.mem_insert_iff, mem_neighborSet]
  constructor
  · rintro ⟨i, hi, hed⟩
    have h012 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h012 with rfl | rfl | rfl
    · have h0 : G.edist w v = 0 := by simpa using hed
      exact Or.inl (Or.inl (edist_eq_zero_iff.mp h0).symm)
    · have h1 : G.edist w v = 1 := by simpa using hed
      exact Or.inl (Or.inr (edist_eq_one_iff_adj.mp h1))
    · exact Or.inr hed
  · rintro ((rfl | hadj) | hed)
    · exact ⟨0, by omega, by simp⟩
    · exact ⟨1, by omega, by simpa using edist_eq_one_iff_adj.mpr hadj⟩
    · exact ⟨2, le_rfl, hed⟩

/-- Distance spheres of distinct radii around the same center are disjoint. -/
theorem disjoint_distSphere {w : V} {d₁ d₂ : ℕ} (hne : d₁ ≠ d₂) :
    Disjoint (distSphere G w d₁) (distSphere G w d₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (Nat.cast_injective (h₁.symm.trans h₂))

/-- Any distance sphere of radius `d₂ ≥ d₁` is contained in `distExtGE G w d₁`. -/
theorem distSphere_subset_distExtGE {w : V} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    distSphere G w d₂ ⊆ distExtGE G w d₁ := fun _ hv ↦ by
  rw [mem_distExtGE, mem_distSphere.mp hv]; exact_mod_cast hd

/-- A vertex `v` lies in `distExtGE G w 2` if and only if `v ≠ w` and `¬ G.Adj w v`. -/
theorem mem_distExtGE_two_iff {w v : V} :
    v ∈ distExtGE G w 2 ↔ v ≠ w ∧ ¬ G.Adj w v := by
  rw [mem_distExtGE]
  refine ⟨fun h ↦ ⟨by rintro rfl; simp at h,
    fun hadj ↦ absurd (edist_eq_one_iff_adj.mpr hadj ▸ h) (by decide)⟩, fun ⟨hne, hnadj⟩ ↦ ?_⟩
  have h0 : G.edist w v ≠ 0 := edist_eq_zero_iff.not.mpr hne.symm
  have h1 : G.edist w v ≠ 1 := edist_eq_one_iff_adj.not.mpr hnadj
  rcases eq_or_ne (G.edist w v) ⊤ with htop | hntop
  · simp [htop]
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hntop
    rw [← hn] at h0 h1 ⊢
    have hn0 : n ≠ 0 := by exact_mod_cast h0
    have hn1 : n ≠ 1 := by exact_mod_cast h1
    exact_mod_cast (by omega : 2 ≤ n)

/-- A vertex `v` lies in `distSphere G w 2` if and only if `v ≠ w`, `¬ G.Adj w v`, and `w` and `v`
share a common neighbor. -/
theorem mem_distSphere_two_iff {w v : V} :
    v ∈ distSphere G w 2 ↔ v ≠ w ∧ ¬ G.Adj w v ∧ ∃ a : V, G.Adj w a ∧ G.Adj a v := by
  rw [mem_distSphere, show ((2 : ℕ) : ℕ∞) = 2 from rfl, edist_eq_two_iff]
  refine ⟨fun ⟨hwv, hnadj, a, ha⟩ ↦ ?_, fun ⟨hvw, hnadj, a, hwa, hav⟩ ↦ ?_⟩
  · rw [mem_commonNeighbors] at ha; exact ⟨hwv.symm, hnadj, a, ha.1, ha.2.symm⟩
  · exact ⟨hvw.symm, hnadj, a, G.mem_commonNeighbors.mpr ⟨hwa, hav.symm⟩⟩

/-- For `v ∈ distExtGE G w 2`, `v ∈ distSphere G w 2` holds if and only if `v` and `w` have a
common neighbor. -/
theorem mem_distSphere_two_iff_of_mem_distExtGE_two {w v : V} (hv : v ∈ distExtGE G w 2) :
    v ∈ distSphere G w 2 ↔ (G.neighborSet v ∩ G.neighborSet w).Nonempty := by
  obtain ⟨hne, hnadj⟩ := mem_distExtGE_two_iff.mp hv
  rw [mem_distSphere_two_iff]
  exact ⟨fun ⟨_, _, a, hwa, hav⟩ ↦ ⟨a, hav.symm, hwa⟩,
    fun ⟨a, hva, hwa⟩ ↦ ⟨hne, hnadj, a, hwa, hva.symm⟩⟩

/-- In a connected graph, membership in `distSphere G w d` is equivalent to `G.dist w v = d`. -/
theorem mem_distSphere_iff_dist (hconn : G.Connected) {w v : V} {d : ℕ} :
    v ∈ distSphere G w d ↔ G.dist w v = d := by
  rw [mem_distSphere, ← (hconn w v).coe_dist_eq_edist]; exact_mod_cast Iff.rfl

/-- In a connected graph, membership in `distBallLE G w d` is equivalent to `G.dist w v ≤ d`. -/
theorem mem_distBallLE_iff_dist (hconn : G.Connected) {w v : V} {d : ℕ} :
    v ∈ distBallLE G w d ↔ G.dist w v ≤ d := by
  rw [mem_distBallLE, ← (hconn w v).coe_dist_eq_edist]; exact_mod_cast Iff.rfl

/-- In a connected graph, membership in `distExtGE G w d` is equivalent to `d ≤ G.dist w v`. -/
theorem mem_distExtGE_iff_dist (hconn : G.Connected) {w v : V} {d : ℕ} :
    v ∈ distExtGE G w d ↔ d ≤ G.dist w v := by
  rw [mem_distExtGE, ← (hconn w v).coe_dist_eq_edist]; exact_mod_cast Iff.rfl

/-- The union $N_G(U) = \bigcup_{u \in U} N_G(u)$ of neighborhoods of vertices in `U`. -/
def neighborSetUnion (G : SimpleGraph V) (U : Set V) : Set V :=
  ⋃ u ∈ U, G.neighborSet u

theorem neighborSetUnion_def (G : SimpleGraph V) (U : Set V) :
    neighborSetUnion G U = ⋃ u ∈ U, G.neighborSet u := rfl

@[simp, grind =]
theorem mem_neighborSetUnion {U : Set V} {v : V} :
    v ∈ neighborSetUnion G U ↔ ∃ u ∈ U, G.Adj u v := by simp [neighborSetUnion]

@[simp]
theorem neighborSetUnion_empty : neighborSetUnion G ∅ = ∅ := by simp [neighborSetUnion]

@[simp]
theorem neighborSetUnion_singleton (u : V) : neighborSetUnion G {u} = G.neighborSet u := by
  simp [neighborSetUnion]

@[simp]
theorem neighborSetUnion_union (U₁ U₂ : Set V) :
    neighborSetUnion G (U₁ ∪ U₂) = neighborSetUnion G U₁ ∪ neighborSetUnion G U₂ := by
  ext v; simp [or_and_right, exists_or]

theorem neighborSetUnion_mono {U₁ U₂ : Set V} (h : U₁ ⊆ U₂) :
    neighborSetUnion G U₁ ⊆ neighborSetUnion G U₂ := by
  intro v hv
  obtain ⟨u, hu, huv⟩ := mem_neighborSetUnion.mp hv
  exact mem_neighborSetUnion.mpr ⟨u, h hu, huv⟩

/-- Predicate $E_G(U, U') = \emptyset$ asserting that no vertex of `U` is adjacent in `G` to any
vertex of `U'`. -/
def DisjointAdj (G : SimpleGraph V) (U U' : Set V) : Prop :=
  ∀ u ∈ U, ∀ u' ∈ U', ¬ G.Adj u u'

theorem disjointAdj_def (G : SimpleGraph V) (U U' : Set V) :
    DisjointAdj G U U' ↔ ∀ u ∈ U, ∀ u' ∈ U', ¬ G.Adj u u' := Iff.rfl

@[simp, grind =]
theorem disjointAdj_iff {U U' : Set V} :
    DisjointAdj G U U' ↔ ∀ u ∈ U, ∀ u' ∈ U', ¬ G.Adj u u' := Iff.rfl

theorem DisjointAdj.symm {U U' : Set V} (h : DisjointAdj G U U') : DisjointAdj G U' U :=
  fun u' hu' u hu hadj ↦ h u hu u' hu' hadj.symm

theorem disjointAdj_comm {U U' : Set V} : DisjointAdj G U U' ↔ DisjointAdj G U' U :=
  ⟨DisjointAdj.symm, DisjointAdj.symm⟩

theorem DisjointAdj.mono {U₁ U₂ U₁' U₂' : Set V} (h₁ : U₁ ⊆ U₂) (h₂ : U₁' ⊆ U₂')
    (h : DisjointAdj G U₂ U₂') : DisjointAdj G U₁ U₁' :=
  fun u hu u' hu' ↦ h u (h₁ hu) u' (h₂ hu')

theorem disjointAdj_iff_disjoint_neighborSetUnion {U U' : Set V} :
    DisjointAdj G U U' ↔ Disjoint (neighborSetUnion G U) U' := by
  rw [Set.disjoint_left, disjointAdj_iff]
  exact ⟨fun h v hv hv' ↦ let ⟨u, hu, huv⟩ := mem_neighborSetUnion.mp hv; h u hu v hv' huv,
    fun h u hu v hv' huv ↦ h (mem_neighborSetUnion.mpr ⟨u, hu, huv⟩) hv'⟩

/-- The set $L(U)$ of vertices `v ∈ N_2(w) ∪ N_3(w)` admitting a 4-vertex path in `G` from `v` to
`w` whose vertex set is disjoint from `U`. -/
def avoidingFourPathSet (G : SimpleGraph V) (w : V) (U : Set V) : Set V :=
  {v : V | v ∈ distSphere G w 2 ∪ distSphere G w 3 ∧
    ∃ Q : G.Walk v w, Q.IsPath ∧ Q.support.length = 4 ∧ Disjoint {z | z ∈ Q.support} U}

theorem avoidingFourPathSet_def (G : SimpleGraph V) (w : V) (U : Set V) :
    avoidingFourPathSet G w U =
      {v : V | v ∈ distSphere G w 2 ∪ distSphere G w 3 ∧
        ∃ Q : G.Walk v w, Q.IsPath ∧ Q.support.length = 4 ∧ Disjoint {z | z ∈ Q.support} U} :=
  rfl

@[simp, grind =]
theorem mem_avoidingFourPathSet {w v : V} {U : Set V} :
    v ∈ avoidingFourPathSet G w U ↔
      v ∈ distSphere G w 2 ∪ distSphere G w 3 ∧
        ∃ Q : G.Walk v w, Q.IsPath ∧ Q.support.length = 4 ∧ Disjoint {z | z ∈ Q.support} U :=
  Iff.rfl

/-- Explicit vertex characterization of membership in `avoidingFourPathSet G w U` via intermediate
vertices `b` and `c` forming a 4-vertex path `[v, b, c, w]` avoiding `U`. -/
theorem mem_avoidingFourPathSet_iff_exists {w v : V} {U : Set V} :
    v ∈ avoidingFourPathSet G w U ↔
      v ∈ distSphere G w 2 ∪ distSphere G w 3 ∧
        ∃ b c : V, List.Nodup [v, b, c, w] ∧
          G.Adj v b ∧ G.Adj b c ∧ G.Adj c w ∧
          v ∉ U ∧ b ∉ U ∧ c ∉ U ∧ w ∉ U := by
  rw [mem_avoidingFourPathSet]
  refine and_congr_right' ⟨?_, ?_⟩
  · rintro ⟨Q, hQ, hlen, hdisj⟩
    rcases Q with _ | @⟨_, b, _, hvb, Q₁⟩
    · simp at hlen
    rcases Q₁ with _ | @⟨_, c, _, hbc, Q₂⟩
    · simp at hlen
    rcases Q₂ with _ | @⟨_, d, _, hcd, Q₃⟩
    · simp at hlen
    rcases Q₃ with _ | @⟨_, _, _, _, Q₄⟩
    · have hnodup : List.Nodup [v, b, c, w] := by simpa using hQ.support_nodup
      rw [Set.disjoint_left] at hdisj
      exact ⟨b, c, hnodup, hvb, hbc, hcd, hdisj (by simp), hdisj (by simp), hdisj (by simp),
        hdisj (by simp)⟩
    · simp at hlen
  · rintro ⟨b, c, hnodup, hvb, hbc, hcw, hvU, hbU, hcU, hwU⟩
    let Q : G.Walk v w := .cons hvb (.cons hbc (.cons hcw .nil))
    refine ⟨Q, Walk.IsPath.mk' (by simpa [Q] using hnodup), by simp [Q], ?_⟩
    rw [Set.disjoint_left]
    intro z hz
    change z ∈ Q.support at hz
    simp only [Q, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption

theorem avoidingFourPathSet_subset_union {w : V} {U : Set V} :
    avoidingFourPathSet G w U ⊆ distSphere G w 2 ∪ distSphere G w 3 := fun _ hv ↦ hv.1

theorem avoidingFourPathSet_subset_distExtGE_two {w : V} {U : Set V} :
    avoidingFourPathSet G w U ⊆ distExtGE G w 2 := by
  rintro v ⟨hv | hv, _⟩
  · exact distSphere_subset_distExtGE le_rfl hv
  · exact distSphere_subset_distExtGE (by omega : 2 ≤ 3) hv

theorem avoidingFourPathSet_anti {w : V} {U₁ U₂ : Set V} (h : U₁ ⊆ U₂) :
    avoidingFourPathSet G w U₂ ⊆ avoidingFourPathSet G w U₁ :=
  fun _ ⟨hv, Q, hQ, hlen, hdisj⟩ ↦ ⟨hv, Q, hQ, hlen, hdisj.mono_right h⟩

end DistanceSets

end Papers.arxiv_2404_10996
