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

public import PaperLib.Combinatorics.SimpleGraph.WienerIndex
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Degree-Distance-Based Graph Polynomials and Preliminaries

Formalizes the definitions and basic identities from Section 2 ("Preliminaries") of
Brezovnik, Dehmer, Tratnik, and Žigert Pleteršek,
*On the Wiener-like root-indices of graphs* (`arXiv:2411.05513`).

## Main declarations

* `unorderedDistinctPairs`: finset of unordered pairs `{a, b}` of distinct vertices.
* `distPairSet`, `edgeDistPairSet`, `distPairCount`, `edgeDistPairCount`, `schultzCoeff`,
  `gutmanCoeff`: distance-level pair sets $V_k(G), E_k(G)$ and counting coefficients
  $d_k(G), d_k^e(G), s_k(G), g_k(G)$.
* `hosoyaPoly`, `edgeHosoyaPoly`, `schultzPoly`, `gutmanPoly`: the Hosoya, edge-Hosoya,
  Schultz, and Gutman polynomials $H(G,x), H_e(G,x), Sc(G,x), Gut(G,x) \in \mathbb{R}[x]$.
* `edgeWienerIndex`, `schultzIndex`, `gutmanIndex`: the classical topological indices and
  their derivative-at-`1` identities (with `SimpleGraph.wienerIndex` for $W(G)$).
* `maxHosoyaCoeff`, `maxEdgeHosoyaCoeff`, `maxSchultzCoeff`, `maxGutmanCoeff`: maximum
  coefficients $MH(G), MH_e(G), MS(G), MG(G)$.
-/

public section

namespace Papers.arxiv_2411_05513

open SimpleGraph Polynomial

/-! ### Unordered distinct pairs -/

/-- The finset of unordered pairs `{a, b} ⊆ V` with `a ≠ b`. -/
noncomputable def unorderedDistinctPairs (V : Type*) [Fintype V] : Finset (Sym2 V) :=
  let _ := Classical.decEq V
  Finset.univ.filter fun p : Sym2 V ↦ ¬ p.IsDiag

/-- Definitional unfolding of `unorderedDistinctPairs`. -/
theorem unorderedDistinctPairs_def (V : Type*) [Fintype V] :
    unorderedDistinctPairs V =
      let _ := Classical.decEq V
      Finset.univ.filter fun p : Sym2 V ↦ ¬ p.IsDiag := by
  rfl

/-- Membership characterization for `unorderedDistinctPairs`. -/
@[simp] theorem mem_unorderedDistinctPairs {V : Type*} [Fintype V] {p : Sym2 V} :
    p ∈ unorderedDistinctPairs V ↔ ¬ p.IsDiag := by
  classical
  simp [unorderedDistinctPairs]

/-- Membership of `s(a, b)` in `unorderedDistinctPairs`. -/
theorem mk_mem_unorderedDistinctPairs {V : Type*} [Fintype V] {a b : V} :
    s(a, b) ∈ unorderedDistinctPairs V ↔ a ≠ b := by
  simp [Sym2.mk_isDiag_iff]

/-- Twice a sum of a symmetric function over unordered distinct pairs equals the ordered
double sum over distinct pairs. -/
theorem two_smul_sum_unorderedDistinctPairs {V M : Type*} [Fintype V] [AddCommMonoid M]
    (f : V → V → M) (hf : ∀ a b, f a b = f b a) :
    2 • ∑ p ∈ unorderedDistinctPairs V, Sym2.lift ⟨f, hf⟩ p =
      let _ := Classical.decEq V
      ∑ a : V, ∑ b : V, if a ≠ b then f a b else 0 := by
  classical
  have hcard : ∀ p ∈ unorderedDistinctPairs V,
      ((Finset.univ : Finset (V × V)).filter
        fun q : V × V ↦ q.1 ≠ q.2 ∧ s(q.1, q.2) = p).card = 2 := by
    intro p hp
    rw [mem_unorderedDistinctPairs] at hp
    induction p using Sym2.ind with
    | _ a b =>
      rw [Sym2.mk_isDiag_iff] at hp
      have hset :
          (Finset.univ.filter fun q : V × V ↦ q.1 ≠ q.2 ∧ s(q.1, q.2) = s(a, b)) =
            {(a, b), (b, a)} := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        constructor
        · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hp, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨Ne.symm hp, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.card_pair]
      intro h
      exact hp (Prod.mk.inj h).1
  have hfiber :
      ∑ q ∈ (Finset.univ : Finset (V × V)).filter (fun q ↦ q.1 ≠ q.2), f q.1 q.2 =
        ∑ p ∈ unorderedDistinctPairs V,
          ∑ q ∈ ((Finset.univ : Finset (V × V)).filter (fun q ↦ q.1 ≠ q.2)).filter
            (fun q ↦ s(q.1, q.2) = p), f q.1 q.2 := by
    refine (Finset.sum_fiberwise_of_maps_to (g := fun q : V × V ↦ s(q.1, q.2)) ?_ _).symm
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact mk_mem_unorderedDistinctPairs.mpr hq
  have hlhs :
      (∑ a : V, ∑ b : V, if a ≠ b then f a b else 0) =
        ∑ q ∈ (Finset.univ : Finset (V × V)).filter (fun q ↦ q.1 ≠ q.2), f q.1 q.2 := by
    rw [Finset.sum_filter, ← Fintype.sum_prod_type']
  rw [hlhs, hfiber, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hconst : ∀ q ∈ ((Finset.univ : Finset (V × V)).filter (fun q ↦ q.1 ≠ q.2)).filter
      (fun q ↦ s(q.1, q.2) = p), f q.1 q.2 = Sym2.lift ⟨f, hf⟩ p := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rw [← hq.2]
    rfl
  rw [Finset.sum_congr rfl hconst, Finset.sum_const]
  have hfilt :
      ((Finset.univ : Finset (V × V)).filter (fun q ↦ q.1 ≠ q.2)).filter
        (fun q ↦ s(q.1, q.2) = p) =
      (Finset.univ : Finset (V × V)).filter (fun q ↦ q.1 ≠ q.2 ∧ s(q.1, q.2) = p) := by
    ext q; simp
  rw [hfilt, hcard p hp]

/-- Real-valued version of `two_smul_sum_unorderedDistinctPairs`. -/
theorem two_mul_sum_unorderedDistinctPairs_real {V : Type*} [Fintype V]
    (f : V → V → ℝ) (hf : ∀ a b, f a b = f b a) :
    2 * ∑ p ∈ unorderedDistinctPairs V, Sym2.lift ⟨f, hf⟩ p =
      let _ := Classical.decEq V
      ∑ a : V, ∑ b : V, if a ≠ b then f a b else 0 := by
  simpa [two_smul, two_mul] using two_smul_sum_unorderedDistinctPairs f hf

/-- Polynomial-valued version of `two_smul_sum_unorderedDistinctPairs`. -/
theorem two_mul_sum_unorderedDistinctPairs_poly {V : Type*} [Fintype V]
    (f : V → V → Polynomial ℝ) (hf : ∀ a b, f a b = f b a) :
    2 * ∑ p ∈ unorderedDistinctPairs V, Sym2.lift ⟨f, hf⟩ p =
      let _ := Classical.decEq V
      ∑ a : V, ∑ b : V, if a ≠ b then f a b else 0 := by
  simpa [two_smul, two_mul] using two_smul_sum_unorderedDistinctPairs f hf

/-- Natural-number version of `two_smul_sum_unorderedDistinctPairs`. -/
theorem two_mul_sum_unorderedDistinctPairs_nat {V : Type*} [Fintype V]
    (f : V → V → ℕ) (hf : ∀ a b, f a b = f b a) :
    2 * ∑ p ∈ unorderedDistinctPairs V, Sym2.lift ⟨f, hf⟩ p =
      let _ := Classical.decEq V
      ∑ a : V, ∑ b : V, if a ≠ b then f a b else 0 := by
  simpa [two_smul, two_mul] using two_smul_sum_unorderedDistinctPairs f hf

/-- Cardinality of `unorderedDistinctPairs V` is `|V| * (|V| - 1) / 2`. -/
theorem card_unorderedDistinctPairs (V : Type*) [Fintype V] :
    (unorderedDistinctPairs V).card = Fintype.card V * (Fintype.card V - 1) / 2 := by
  classical
  have h := two_mul_sum_unorderedDistinctPairs_nat (V := V) (fun _ _ ↦ 1) (fun _ _ ↦ rfl)
  have hlhs : ∑ p ∈ unorderedDistinctPairs V,
      Sym2.lift ⟨fun _ _ : V ↦ (1 : ℕ), fun _ _ ↦ rfl⟩ p =
      (unorderedDistinctPairs V).card := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    induction p using Sym2.ind with
    | _ a b => rfl
  have hrhs : (∑ a : V, ∑ b : V, if a ≠ b then (1 : ℕ) else 0) =
      Fintype.card V * (Fintype.card V - 1) := by
    have hrow : ∀ a : V, (∑ b : V, if a ≠ b then (1 : ℕ) else 0) = Fintype.card V - 1 := by
      intro a
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have hset : (Finset.univ.filter fun b : V ↦ a ≠ b) = Finset.univ.erase a := by
        ext b; simp [ne_comm]
      rw [hset, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
    rw [Finset.sum_congr rfl fun a _ ↦ hrow a]
    simp
  rw [hlhs, hrhs] at h
  omega

private lemma sym2_map_isDiag_iff {V W : Type*} (e : V ≃ W) (p : Sym2 V) :
    (Sym2.map e p).IsDiag ↔ p.IsDiag := by
  induction p using Sym2.ind with
  | _ a b => simp [Sym2.mk_isDiag_iff]

/-- Reindexing a sum over `unorderedDistinctPairs` along a bijection `e : V ≃ W`. -/
theorem sum_unorderedDistinctPairs_equiv {V W M : Type*} [Fintype V] [Fintype W]
    [AddCommMonoid M] (e : V ≃ W) (f : Sym2 W → M) :
    ∑ p ∈ unorderedDistinctPairs V, f (Sym2.map e p) =
      ∑ q ∈ unorderedDistinctPairs W, f q := by
  classical
  refine Finset.sum_nbij (Sym2.map e) ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_unorderedDistinctPairs] at hp ⊢
    rwa [sym2_map_isDiag_iff e]
  · intro p₁ _ p₂ _ h
    exact Sym2.map.injective e.injective h
  · intro q hq
    refine ⟨Sym2.map e.symm q, ?_, ?_⟩
    · rw [Finset.mem_coe, mem_unorderedDistinctPairs] at hq ⊢
      rwa [sym2_map_isDiag_iff e.symm]
    · simp [Sym2.map_map]
  · intro _ _; rfl

/-! ### Line graph connectivity and distance bounds -/

private lemma lineGraph_reachable_of_walk {V : Type*} {G : SimpleGraph V}
    {u v : V} (w : G.Walk u v) {e₁ e₂ : G.edgeSet} (h₁ : u ∈ (e₁ : Sym2 V))
    (h₂ : v ∈ (e₂ : Sym2 V)) : G.lineGraph.Reachable e₁ e₂ := by
  induction w generalizing e₁ with
  | nil =>
    by_cases he : e₁ = e₂
    · subst he; exact Reachable.refl _
    · exact Adj.reachable (lineGraph_adj_iff_exists.mpr ⟨he, _, h₁, h₂⟩)
  | @cons a b c hab w' ih =>
    let eMid : G.edgeSet := ⟨s(a, b), hab⟩
    have hstep : G.lineGraph.Reachable e₁ eMid := by
      by_cases he : e₁ = eMid
      · subst he; exact Reachable.refl _
      · exact Adj.reachable (lineGraph_adj_iff_exists.mpr ⟨he, a, h₁, Sym2.mem_mk_left a b⟩)
    exact hstep.trans (ih (e₁ := eMid) (Sym2.mem_mk_right a b) h₂)

/-- The line graph of a connected graph is preconnected. -/
theorem preconnected_lineGraph {V : Type*} {G : SimpleGraph V} (hG : G.Connected) :
    G.lineGraph.Preconnected := by
  intro e₁ e₂
  obtain ⟨u, hu⟩ : ∃ u, u ∈ (e₁ : Sym2 V) := by
    rcases e₁ with ⟨p, _⟩
    induction p using Sym2.ind with
    | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
  obtain ⟨v, hv⟩ : ∃ v, v ∈ (e₂ : Sym2 V) := by
    rcases e₂ with ⟨p, _⟩
    induction p using Sym2.ind with
    | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
  exact lineGraph_reachable_of_walk (hG u v).some hu hv

/-- The line graph of a connected graph with at least one edge is connected. -/
theorem connected_lineGraph {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (he : G.edgeSet.Nonempty) : G.lineGraph.Connected :=
  have _ : Nonempty G.edgeSet := he.to_subtype
  ⟨preconnected_lineGraph hG⟩

/-- In a finite graph, the distance between any two vertices is strictly less than `|V|`
whenever `V` is nonempty. -/
theorem dist_lt_card {V : Type*} [Fintype V] {G : SimpleGraph V} (u v : V)
    [Nonempty V] : G.dist u v < Fintype.card V := by
  by_cases hr : G.Reachable u v
  · obtain ⟨p, hp, hlen⟩ := hr.exists_path_of_dist
    have hnodup : p.support.Nodup := hp.support_nodup
    have hle : p.support.length ≤ Fintype.card V := hnodup.length_le_card
    have hsupp : p.support.length = p.length + 1 := Walk.length_support p
    omega
  · rw [dist_eq_zero_of_not_reachable hr]
    exact Fintype.card_pos

/-- A connected finite graph with at least two vertices has at least one edge. -/
theorem Connected.edgeSet_nonempty_of_two_le_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hV : 2 ≤ Fintype.card V) :
    G.edgeSet.Nonempty := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hG u v
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ hadj _ => exact ⟨s(u, w), hadj⟩

/-! ### Distance-level pair sets and counting coefficients (Section 2) -/

/-- The set $V_k(G) = \{ \{a, b\} \subseteq V(G) \mid d_G(a, b) = k \}$ of unordered distinct
vertex pairs at distance `k`. -/
noncomputable def distPairSet {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Finset (Sym2 V) :=
  let _ := Classical.decEq V
  (unorderedDistinctPairs V).filter fun p ↦ Sym2.lift ⟨G.dist, fun _ _ ↦ G.dist_comm⟩ p = k

/-- Definitional unfolding of `distPairSet`. -/
theorem distPairSet_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    distPairSet G k =
      let _ := Classical.decEq V
      (unorderedDistinctPairs V).filter
        fun p ↦ Sym2.lift ⟨G.dist, fun _ _ ↦ G.dist_comm⟩ p = k := by
  rfl

/-- Membership characterization for `distPairSet`. -/
@[simp] theorem mem_distPairSet {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {p : Sym2 V} :
    p ∈ distPairSet G k ↔ ¬ p.IsDiag ∧ Sym2.lift ⟨G.dist, fun _ _ ↦ G.dist_comm⟩ p = k := by
  classical
  simp [distPairSet]

/-- Membership of `s(a, b)` in `distPairSet G k`. -/
theorem mk_mem_distPairSet {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {a b : V} : s(a, b) ∈ distPairSet G k ↔ a ≠ b ∧ G.dist a b = k := by
  simp [Sym2.mk_isDiag_iff]

/-- The set $E_k(G) = \{ \{e, f\} \subseteq E(G) \mid d_{L(G)}(e, f) = k \}$ of unordered
distinct edge pairs at distance `k` in the line graph $L(G)$. -/
noncomputable def edgeDistPairSet {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Finset (Sym2 G.edgeSet) :=
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  distPairSet G.lineGraph k

/-- The count $d_k(G) = |V_k(G)|$ of unordered distinct vertex pairs at distance `k`. -/
noncomputable def distPairCount {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  (distPairSet G k).card

/-- Definitional unfolding of `distPairCount`. -/
theorem distPairCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    distPairCount G k = (distPairSet G k).card := by
  rfl

/-- The count $d_k^e(G) = |E_k(G)|$ of unordered distinct edge pairs at distance `k`. -/
noncomputable def edgeDistPairCount {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  distPairCount G.lineGraph k

/-- Definitional unfolding of `edgeDistPairCount`. -/
theorem edgeDistPairCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    edgeDistPairCount G k = (edgeDistPairSet G k).card := by
  rfl

/-- `edgeDistPairCount G k` equals `distPairCount G.lineGraph k` for any `Fintype G.edgeSet`. -/
theorem edgeDistPairCount_eq_lineGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (k : ℕ) : edgeDistPairCount G k = distPairCount G.lineGraph k := by
  unfold edgeDistPairCount
  congr! 1

/-- The Schultz coefficient $s_k(G) = \sum_{\{a,b\} \in V_k(G)} (\deg(a) + \deg(b))$. -/
noncomputable def schultzCoeff {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  let _ := Classical.decRel G.Adj
  ∑ p ∈ distPairSet G k,
    Sym2.lift ⟨fun a b ↦ G.degree a + G.degree b, fun _ _ ↦ add_comm _ _⟩ p

/-- Definitional unfolding of `schultzCoeff`. -/
theorem schultzCoeff_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    schultzCoeff G k =
      let _ := Classical.decRel G.Adj
      ∑ p ∈ distPairSet G k,
        Sym2.lift ⟨fun a b ↦ G.degree a + G.degree b, fun _ _ ↦ add_comm _ _⟩ p := by
  rfl

/-- The Gutman coefficient $g_k(G) = \sum_{\{a,b\} \in V_k(G)} \deg(a)\deg(b)$. -/
noncomputable def gutmanCoeff {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  let _ := Classical.decRel G.Adj
  ∑ p ∈ distPairSet G k,
    Sym2.lift ⟨fun a b ↦ G.degree a * G.degree b, fun _ _ ↦ mul_comm _ _⟩ p

/-- Definitional unfolding of `gutmanCoeff`. -/
theorem gutmanCoeff_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    gutmanCoeff G k =
      let _ := Classical.decRel G.Adj
      ∑ p ∈ distPairSet G k,
        Sym2.lift ⟨fun a b ↦ G.degree a * G.degree b, fun _ _ ↦ mul_comm _ _⟩ p := by
  rfl

/-! ### Degree-distance-based graph polynomials (Section 2) -/

/-- The Hosoya polynomial $H(G, x) = \sum_{\{a,b\} \subseteq V(G),\, a \neq b} x^{d_G(a,b)}$. -/
noncomputable def hosoyaPoly {V : Type*} [Fintype V] (G : SimpleGraph V) : Polynomial ℝ :=
  ∑ p ∈ unorderedDistinctPairs V,
    Polynomial.X ^ (Sym2.lift ⟨G.dist, fun _ _ ↦ G.dist_comm⟩ p)

/-- Definitional unfolding of `hosoyaPoly`. -/
theorem hosoyaPoly_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    hosoyaPoly G =
      ∑ p ∈ unorderedDistinctPairs V,
        Polynomial.X ^ (Sym2.lift ⟨G.dist, fun _ _ ↦ G.dist_comm⟩ p) := by
  rfl

/-- The edge-Hosoya polynomial
$H_e(G, x) = \sum_{\{e,f\} \subseteq E(G),\, e \neq f} x^{d_{L(G)}(e,f)} = H(L(G), x)$. -/
noncomputable def edgeHosoyaPoly {V : Type*} [Fintype V] (G : SimpleGraph V) : Polynomial ℝ :=
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  hosoyaPoly G.lineGraph

/-- Definitional unfolding of `edgeHosoyaPoly`: $H_e(G, x) = H(L(G), x)$. -/
theorem edgeHosoyaPoly_eq_hosoyaPoly_lineGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] : edgeHosoyaPoly G = hosoyaPoly G.lineGraph := by
  unfold edgeHosoyaPoly
  congr! 1

/-- The Schultz polynomial
$Sc(G, x) = \sum_{\{a,b\} \subseteq V(G),\, a \neq b} (\deg(a) + \deg(b)) x^{d_G(a,b)}$. -/
noncomputable def schultzPoly {V : Type*} [Fintype V] (G : SimpleGraph V) : Polynomial ℝ :=
  let _ := Classical.decRel G.Adj
  ∑ p ∈ unorderedDistinctPairs V,
    ((Sym2.lift ⟨fun a b ↦ G.degree a + G.degree b, fun _ _ ↦ add_comm _ _⟩ p : ℕ) : ℝ) •
      Polynomial.X ^ (Sym2.lift ⟨G.dist, fun _ _ ↦ G.dist_comm⟩ p)

/-- Definitional unfolding of `schultzPoly`. -/
theorem schultzPoly_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    schultzPoly G =
      let _ := Classical.decRel G.Adj
      ∑ p ∈ unorderedDistinctPairs V,
        ((Sym2.lift ⟨fun a b ↦ G.degree a + G.degree b, fun _ _ ↦ add_comm _ _⟩ p : ℕ) : ℝ) •
          Polynomial.X ^ (Sym2.lift ⟨G.dist, fun _ _ ↦ G.dist_comm⟩ p) := by
  rfl

/-- The Gutman polynomial
$Gut(G, x) = \sum_{\{a,b\} \subseteq V(G),\, a \neq b} \deg(a)\deg(b) x^{d_G(a,b)}$. -/
noncomputable def gutmanPoly {V : Type*} [Fintype V] (G : SimpleGraph V) : Polynomial ℝ :=
  let _ := Classical.decRel G.Adj
  ∑ p ∈ unorderedDistinctPairs V,
    ((Sym2.lift ⟨fun a b ↦ G.degree a * G.degree b, fun _ _ ↦ mul_comm _ _⟩ p : ℕ) : ℝ) •
      Polynomial.X ^ (Sym2.lift ⟨G.dist, fun _ _ ↦ G.dist_comm⟩ p)

/-- Definitional unfolding of `gutmanPoly`. -/
theorem gutmanPoly_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    gutmanPoly G =
      let _ := Classical.decRel G.Adj
      ∑ p ∈ unorderedDistinctPairs V,
        ((Sym2.lift ⟨fun a b ↦ G.degree a * G.degree b, fun _ _ ↦ mul_comm _ _⟩ p : ℕ) : ℝ) •
          Polynomial.X ^ (Sym2.lift ⟨G.dist, fun _ _ ↦ G.dist_comm⟩ p) := by
  rfl

/-! ### Double-sum reduction lemmas for computing graph polynomials -/

/-- Twice `hosoyaPoly G` equals the ordered double sum over distinct vertex pairs. -/
theorem two_mul_hosoyaPoly {V : Type*} [Fintype V] (G : SimpleGraph V) :
    2 * hosoyaPoly G =
      let _ := Classical.decEq V
      ∑ a : V, ∑ b : V, if a ≠ b then (Polynomial.X : Polynomial ℝ) ^ G.dist a b else 0 := by
  classical
  have h := two_mul_sum_unorderedDistinctPairs_poly (V := V)
    (fun a b ↦ (Polynomial.X : Polynomial ℝ) ^ G.dist a b)
    (fun a b ↦ by rw [G.dist_comm])
  rw [← h, hosoyaPoly_def]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  induction p using Sym2.ind with
  | _ a b => rfl

/-- Twice `schultzPoly G` equals the ordered double sum over distinct vertex pairs. -/
theorem two_mul_schultzPoly {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    2 * schultzPoly G =
      let _ := Classical.decEq V
      ∑ a : V, ∑ b : V,
        if a ≠ b then
          ((G.degree a + G.degree b : ℕ) : ℝ) • (Polynomial.X : Polynomial ℝ) ^ G.dist a b
        else 0 := by
  classical
  have h := two_mul_sum_unorderedDistinctPairs_poly (V := V)
    (fun a b ↦ ((G.degree a + G.degree b : ℕ) : ℝ) • (Polynomial.X : Polynomial ℝ) ^ G.dist a b)
    (fun a b ↦ by rw [add_comm, G.dist_comm])
  rw [← h, schultzPoly_def]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  induction p using Sym2.ind with
  | _ a b =>
    simp only [Sym2.lift_mk]
    congr 2; convert rfl

/-- Twice `gutmanPoly G` equals the ordered double sum over distinct vertex pairs. -/
theorem two_mul_gutmanPoly {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    2 * gutmanPoly G =
      let _ := Classical.decEq V
      ∑ a : V, ∑ b : V,
        if a ≠ b then
          ((G.degree a * G.degree b : ℕ) : ℝ) • (Polynomial.X : Polynomial ℝ) ^ G.dist a b
        else 0 := by
  classical
  have h := two_mul_sum_unorderedDistinctPairs_poly (V := V)
    (fun a b ↦ ((G.degree a * G.degree b : ℕ) : ℝ) • (Polynomial.X : Polynomial ℝ) ^ G.dist a b)
    (fun a b ↦ by rw [mul_comm, G.dist_comm])
  rw [← h, gutmanPoly_def]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  induction p using Sym2.ind with
  | _ a b =>
    simp only [Sym2.lift_mk]
    congr 2; convert rfl

/-! ### Coefficient extraction and alternative representation (Section 2) -/

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff ℝ k) f s

private lemma eval_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

/-- The `k`-th coefficient of `hosoyaPoly G` is `distPairCount G k`. -/
@[simp] theorem hosoyaPoly_coeff {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    (hosoyaPoly G).coeff k = (distPairCount G k : ℝ) := by
  classical
  rw [hosoyaPoly_def, coeff_finset_sum, distPairCount_def, distPairSet_def, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [coeff_X_pow]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

/-- The `k`-th coefficient of `edgeHosoyaPoly G` is `edgeDistPairCount G k`. -/
@[simp] theorem edgeHosoyaPoly_coeff {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    (edgeHosoyaPoly G).coeff k = (edgeDistPairCount G k : ℝ) := by
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  rw [edgeHosoyaPoly_eq_hosoyaPoly_lineGraph, hosoyaPoly_coeff]
  rfl

/-- The `k`-th coefficient of `schultzPoly G` is `schultzCoeff G k`. -/
@[simp] theorem schultzPoly_coeff {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    (schultzPoly G).coeff k = (schultzCoeff G k : ℝ) := by
  classical
  rw [schultzPoly_def, coeff_finset_sum, schultzCoeff_def, distPairSet_def, Finset.sum_filter]
  push_cast
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_smul_apply, coeff_X_pow, smul_eq_mul]
  split_ifs with h1 h2 h2
  · ring
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · ring

/-- The `k`-th coefficient of `gutmanPoly G` is `gutmanCoeff G k`. -/
@[simp] theorem gutmanPoly_coeff {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    (gutmanPoly G).coeff k = (gutmanCoeff G k : ℝ) := by
  classical
  rw [gutmanPoly_def, coeff_finset_sum, gutmanCoeff_def, distPairSet_def, Finset.sum_filter]
  push_cast
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_smul_apply, coeff_X_pow, smul_eq_mul]
  split_ifs with h1 h2 h2
  · ring
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · ring

/-- For a connected graph, `distPairSet G 0` is empty. -/
theorem distPairSet_zero_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) : distPairSet G 0 = ∅ := by
  ext p
  simp only [mem_distPairSet, Finset.notMem_empty, iff_false, not_and]
  induction p using Sym2.ind with
  | _ a b =>
    intro hne h0
    rw [Sym2.mk_isDiag_iff] at hne
    exact hne (hG.dist_eq_zero_iff.mp h0)

/-- For a connected graph, `distPairCount G 0 = 0`. -/
theorem distPairCount_zero_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) : distPairCount G 0 = 0 := by
  rw [distPairCount_def, distPairSet_zero_of_connected hG, Finset.card_empty]

/-- For any finite graph and `k ≥ |V|`, `distPairSet G k` is empty. -/
theorem distPairSet_eq_empty_of_card_le {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : Fintype.card V ≤ k) : distPairSet G k = ∅ := by
  ext p
  simp only [mem_distPairSet, Finset.notMem_empty, iff_false, not_and]
  induction p using Sym2.ind with
  | _ a b =>
    have : Nonempty V := ⟨a⟩
    intro _ hd
    have hlt := dist_lt_card (G := G) a b
    simp only [Sym2.lift_mk] at hd
    omega

/-- For any finite graph and `k ≥ |V|`, `distPairCount G k = 0`. -/
theorem distPairCount_eq_zero_of_card_le {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : Fintype.card V ≤ k) : distPairCount G k = 0 := by
  rw [distPairCount_def, distPairSet_eq_empty_of_card_le G hk, Finset.card_empty]

/-- For any finite graph and `k ≥ |V|`, `schultzCoeff G k = 0`. -/
theorem schultzCoeff_eq_zero_of_card_le {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : Fintype.card V ≤ k) : schultzCoeff G k = 0 := by
  rw [schultzCoeff_def, distPairSet_eq_empty_of_card_le G hk, Finset.sum_empty]

/-- For any finite graph and `k ≥ |V|`, `gutmanCoeff G k = 0`. -/
theorem gutmanCoeff_eq_zero_of_card_le {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : Fintype.card V ≤ k) : gutmanCoeff G k = 0 := by
  rw [gutmanCoeff_def, distPairSet_eq_empty_of_card_le G hk, Finset.sum_empty]

/-- Constant term of `hosoyaPoly G` is zero for a connected graph. -/
theorem hosoyaPoly_coeff_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) : (hosoyaPoly G).coeff 0 = 0 := by
  simp [distPairCount_zero_of_connected hG]

/-- Constant term of `edgeHosoyaPoly G` is zero for a connected graph. -/
theorem edgeHosoyaPoly_coeff_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) : (edgeHosoyaPoly G).coeff 0 = 0 := by
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  by_cases he : G.edgeSet.Nonempty
  · rw [edgeHosoyaPoly_eq_hosoyaPoly_lineGraph]
    exact hosoyaPoly_coeff_zero (connected_lineGraph hG he)
  · have : IsEmpty G.edgeSet := ⟨fun e ↦ he ⟨e.1, e.2⟩⟩
    rw [edgeHosoyaPoly_eq_hosoyaPoly_lineGraph, hosoyaPoly_coeff, distPairCount_def,
      distPairSet_eq_empty_of_card_le _ (by simp)]
    simp

/-- Constant term of `schultzPoly G` is zero for a connected graph. -/
theorem schultzPoly_coeff_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) : (schultzPoly G).coeff 0 = 0 := by
  rw [schultzPoly_coeff, schultzCoeff_def, distPairSet_zero_of_connected hG]
  simp

/-- Constant term of `gutmanPoly G` is zero for a connected graph. -/
theorem gutmanPoly_coeff_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) : (gutmanPoly G).coeff 0 = 0 := by
  rw [gutmanPoly_coeff, gutmanCoeff_def, distPairSet_zero_of_connected hG]
  simp

private lemma poly_eq_sum_Icc_of_coeff {P : Polynomial ℝ} {c : ℕ → ℕ} {N : ℕ}
    (hc : ∀ m, P.coeff m = (c m : ℝ)) (h0 : c 0 = 0) (hhi : ∀ m, N < m → c m = 0) :
    P = ∑ k ∈ Finset.Icc 1 N, (c k : ℝ) • Polynomial.X ^ k := by
  ext m
  rw [hc m, coeff_finset_sum]
  by_cases hm0 : m = 0
  · subst hm0; simp [h0]
  · by_cases hle : m ≤ N
    · have hmem : m ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hle⟩
      rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hbm; simp [coeff_X_pow, Ne.symm hbm]
      · intro h; exact absurd hmem h
    · rw [hhi m (by omega)]
      simp only [Nat.cast_zero]
      symm
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hbm : b ≠ m := by have := (Finset.mem_Icc.mp hb).2; omega
      simp [coeff_X_pow, Ne.symm hbm]

/-- Alternative representation $H(G, x) = \sum_{k=1}^{|V|} d_k(G) x^k$ for connected `G`. -/
theorem hosoyaPoly_eq_sum_distPairCount {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    hosoyaPoly G =
      ∑ k ∈ Finset.Icc 1 (Fintype.card V), (distPairCount G k : ℝ) • Polynomial.X ^ k :=
  poly_eq_sum_Icc_of_coeff (hosoyaPoly_coeff G) (distPairCount_zero_of_connected hG)
    fun _ hm ↦ distPairCount_eq_zero_of_card_le G (by omega)

/-- Alternative representation $Sc(G, x) = \sum_{k=1}^{|V|} s_k(G) x^k$ for connected `G`. -/
theorem schultzPoly_eq_sum_schultzCoeff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    schultzPoly G =
      ∑ k ∈ Finset.Icc 1 (Fintype.card V), (schultzCoeff G k : ℝ) • Polynomial.X ^ k :=
  poly_eq_sum_Icc_of_coeff (schultzPoly_coeff G)
    (by rw [schultzCoeff_def, distPairSet_zero_of_connected hG, Finset.sum_empty])
    fun _ hm ↦ schultzCoeff_eq_zero_of_card_le G (by omega)

/-- Alternative representation $Gut(G, x) = \sum_{k=1}^{|V|} g_k(G) x^k$ for connected `G`. -/
theorem gutmanPoly_eq_sum_gutmanCoeff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    gutmanPoly G =
      ∑ k ∈ Finset.Icc 1 (Fintype.card V), (gutmanCoeff G k : ℝ) • Polynomial.X ^ k :=
  poly_eq_sum_Icc_of_coeff (gutmanPoly_coeff G)
    (by rw [gutmanCoeff_def, distPairSet_zero_of_connected hG, Finset.sum_empty])
    fun _ hm ↦ gutmanCoeff_eq_zero_of_card_le G (by omega)

/-- Alternative representation $H_e(G, x) = \sum_{k=1}^{|E|} d_k^e(G) x^k$ for connected `G`
with at least one edge. -/
theorem edgeHosoyaPoly_eq_sum_edgeDistPairCount {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) (he : G.edgeSet.Nonempty) :
    edgeHosoyaPoly G =
      ∑ k ∈ Finset.Icc 1 (Fintype.card G.edgeSet),
        (edgeDistPairCount G k : ℝ) • Polynomial.X ^ k := by
  rw [edgeHosoyaPoly_eq_hosoyaPoly_lineGraph,
    hosoyaPoly_eq_sum_distPairCount (connected_lineGraph hG he)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [edgeDistPairCount_eq_lineGraph]

/-! ### Evaluations at `x = 1` -/

/-- `H(G, 1)` equals the number of unordered distinct vertex pairs `|V| * (|V| - 1) / 2`. -/
theorem hosoyaPoly_eval_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (hosoyaPoly G).eval 1 = ((Fintype.card V * (Fintype.card V - 1) / 2 : ℕ) : ℝ) := by
  rw [hosoyaPoly_def, eval_finset_sum_real]
  simp [card_unorderedDistinctPairs]

/-- `H_e(G, 1)` equals the number of unordered distinct edge pairs `|E| * (|E| - 1) / 2`. -/
theorem edgeHosoyaPoly_eval_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    (edgeHosoyaPoly G).eval 1 =
      ((Fintype.card G.edgeSet * (Fintype.card G.edgeSet - 1) / 2 : ℕ) : ℝ) := by
  rw [edgeHosoyaPoly_eq_hosoyaPoly_lineGraph, hosoyaPoly_eval_one]

/-! ### Isomorphism invariance -/

/-- The Hosoya polynomial is invariant under graph isomorphism. -/
theorem Iso.hosoyaPoly_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    hosoyaPoly G = hosoyaPoly H := by
  rw [hosoyaPoly_def, hosoyaPoly_def,
    ← sum_unorderedDistinctPairs_equiv e.toEquiv
      (fun q ↦ (Polynomial.X : Polynomial ℝ) ^ Sym2.lift ⟨H.dist, fun _ _ ↦ H.dist_comm⟩ q)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  induction p using Sym2.ind with
  | _ a b => simp [e.dist_eq]

/-- The edge-Hosoya polynomial is invariant under graph isomorphism. -/
theorem Iso.edgeHosoyaPoly_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    edgeHosoyaPoly G = edgeHosoyaPoly H := by
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  let _ : Fintype H.edgeSet := Fintype.ofFinite _
  rw [edgeHosoyaPoly_eq_hosoyaPoly_lineGraph, edgeHosoyaPoly_eq_hosoyaPoly_lineGraph]
  exact Iso.hosoyaPoly_eq e.lineGraph

/-- The Schultz polynomial is invariant under graph isomorphism. -/
theorem Iso.schultzPoly_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    schultzPoly G = schultzPoly H := by
  classical
  rw [schultzPoly_def, schultzPoly_def,
    ← sum_unorderedDistinctPairs_equiv e.toEquiv
      (fun q ↦ ((Sym2.lift ⟨fun a b ↦ H.degree a + H.degree b, fun _ _ ↦ add_comm _ _⟩ q : ℕ) :
        ℝ) • (Polynomial.X : Polynomial ℝ) ^ Sym2.lift ⟨H.dist, fun _ _ ↦ H.dist_comm⟩ q)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  induction p using Sym2.ind with
  | _ a b => simp [e.dist_eq, e.degree_eq]

/-- The Gutman polynomial is invariant under graph isomorphism. -/
theorem Iso.gutmanPoly_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    gutmanPoly G = gutmanPoly H := by
  classical
  rw [gutmanPoly_def, gutmanPoly_def,
    ← sum_unorderedDistinctPairs_equiv e.toEquiv
      (fun q ↦ ((Sym2.lift ⟨fun a b ↦ H.degree a * H.degree b, fun _ _ ↦ mul_comm _ _⟩ q : ℕ) :
        ℝ) • (Polynomial.X : Polynomial ℝ) ^ Sym2.lift ⟨H.dist, fun _ _ ↦ H.dist_comm⟩ q)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  induction p using Sym2.ind with
  | _ a b => simp [e.dist_eq, e.degree_eq]

/-! ### Classical topological indices and derivatives at `x = 1` (Section 2) -/

/-- The edge-Wiener index $W_e(G) = W(L(G))$. -/
noncomputable def edgeWienerIndex {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  G.lineGraph.wienerIndex

/-- The Schultz index (degree distance)
$Sc(G) = \sum_{\{a,b\} \subseteq V(G),\, a \neq b} (\deg(a) + \deg(b)) d_G(a,b)$. -/
noncomputable def schultzIndex {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  let _ := Classical.decRel G.Adj
  ∑ p ∈ unorderedDistinctPairs V,
    Sym2.lift ⟨fun a b ↦ (G.degree a + G.degree b) * G.dist a b,
      fun a b ↦ by dsimp; rw [add_comm, G.dist_comm]⟩ p

/-- The Gutman index
$Gut(G) = \sum_{\{a,b\} \subseteq V(G),\, a \neq b} \deg(a)\deg(b) d_G(a,b)$. -/
noncomputable def gutmanIndex {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  let _ := Classical.decRel G.Adj
  ∑ p ∈ unorderedDistinctPairs V,
    Sym2.lift ⟨fun a b ↦ (G.degree a * G.degree b) * G.dist a b,
      fun a b ↦ by dsimp; rw [mul_comm (G.degree a), G.dist_comm]⟩ p

/-- `W(G) = H'(G, 1)`: the first derivative of the Hosoya polynomial at `1` equals the
canonical Wiener index `G.wienerIndex`. -/
theorem hosoyaPoly_derivative_eval_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (hosoyaPoly G).derivative.eval 1 = (G.wienerIndex : ℝ) := by
  classical
  have h1 : (hosoyaPoly G).derivative.eval 1 =
      ((∑ p ∈ unorderedDistinctPairs V, Sym2.lift ⟨G.dist, fun _ _ ↦ G.dist_comm⟩ p : ℕ) : ℝ) := by
    rw [hosoyaPoly_def, map_sum, eval_finset_sum_real]
    push_cast
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [derivative_X_pow]
  have h2 : 2 * (∑ p ∈ unorderedDistinctPairs V, Sym2.lift ⟨G.dist, fun _ _ ↦ G.dist_comm⟩ p) =
      2 * G.wienerIndex := by
    rw [two_mul_sum_unorderedDistinctPairs_nat G.dist (fun _ _ ↦ G.dist_comm),
      G.two_mul_wienerIndex]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [SimpleGraph.transmission_def]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs with h
    · rfl
    · rw [not_not.mp h]; simp
  have hnat : (∑ p ∈ unorderedDistinctPairs V, Sym2.lift ⟨G.dist, fun _ _ ↦ G.dist_comm⟩ p) =
      G.wienerIndex := by omega
  rw [h1, hnat]

/-- `W_e(G) = H_e'(G, 1)`: the first derivative of the edge-Hosoya polynomial at `1` equals
the edge-Wiener index. -/
theorem edgeHosoyaPoly_derivative_eval_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (edgeHosoyaPoly G).derivative.eval 1 = (edgeWienerIndex G : ℝ) := by
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  rw [edgeHosoyaPoly_eq_hosoyaPoly_lineGraph, hosoyaPoly_derivative_eval_one]
  rfl

/-- `Sc(G) = Sc'(G, 1)`: the first derivative of the Schultz polynomial at `1` equals
the Schultz index. -/
theorem schultzPoly_derivative_eval_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (schultzPoly G).derivative.eval 1 = (schultzIndex G : ℝ) := by
  classical
  rw [schultzPoly_def, schultzIndex, map_sum, eval_finset_sum_real]
  push_cast
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  induction p using Sym2.ind with
  | _ a b =>
    simp [derivative_X_pow]

/-- `Gut(G) = Gut'(G, 1)`: the first derivative of the Gutman polynomial at `1` equals
the Gutman index. -/
theorem gutmanPoly_derivative_eval_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (gutmanPoly G).derivative.eval 1 = (gutmanIndex G : ℝ) := by
  classical
  rw [gutmanPoly_def, gutmanIndex, map_sum, eval_finset_sum_real]
  push_cast
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  induction p using Sym2.ind with
  | _ a b =>
    simp [derivative_X_pow]

/-! ### Maximum coefficients $MH(G), MH_e(G), MS(G), MG(G)$ (Section 2) -/

/-- $MH(G) = \max \{ d_k(G) \mid k \ge 1 \}$. -/
noncomputable def maxHosoyaCoeff {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  (Finset.Icc 1 (Fintype.card V)).sup (distPairCount G)

/-- $MH_e(G) = \max \{ d_k^e(G) \mid k \ge 1 \}$. -/
noncomputable def maxEdgeHosoyaCoeff {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  maxHosoyaCoeff G.lineGraph

/-- $MS(G) = \max \{ s_k(G) \mid k \ge 1 \}$. -/
noncomputable def maxSchultzCoeff {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  (Finset.Icc 1 (Fintype.card V)).sup (schultzCoeff G)

/-- $MG(G) = \max \{ g_k(G) \mid k \ge 1 \}$. -/
noncomputable def maxGutmanCoeff {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  (Finset.Icc 1 (Fintype.card V)).sup (gutmanCoeff G)

/-- Definitional unfolding of `maxHosoyaCoeff`. -/
theorem maxHosoyaCoeff_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    maxHosoyaCoeff G = (Finset.Icc 1 (Fintype.card V)).sup (distPairCount G) := by
  rfl

/-- Definitional unfolding of `maxEdgeHosoyaCoeff`. -/
theorem maxEdgeHosoyaCoeff_eq_lineGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] : maxEdgeHosoyaCoeff G = maxHosoyaCoeff G.lineGraph := by
  unfold maxEdgeHosoyaCoeff
  congr! 1

/-- Definitional unfolding of `maxSchultzCoeff`. -/
theorem maxSchultzCoeff_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    maxSchultzCoeff G = (Finset.Icc 1 (Fintype.card V)).sup (schultzCoeff G) := by
  rfl

/-- Definitional unfolding of `maxGutmanCoeff`. -/
theorem maxGutmanCoeff_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    maxGutmanCoeff G = (Finset.Icc 1 (Fintype.card V)).sup (gutmanCoeff G) := by
  rfl

/-- Every `d_k(G)` with `k ≥ 1` is bounded above by `MH(G)`. -/
theorem distPairCount_le_maxHosoyaCoeff {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hk : 1 ≤ k) : distPairCount G k ≤ maxHosoyaCoeff G := by
  by_cases hle : k ≤ Fintype.card V
  · exact Finset.le_sup (f := distPairCount G) (Finset.mem_Icc.mpr ⟨hk, hle⟩)
  · rw [distPairCount_eq_zero_of_card_le G (by omega)]
    exact Nat.zero_le _

/-- Every `d_k^e(G)` with `k ≥ 1` is bounded above by `MH_e(G)`. -/
theorem edgeDistPairCount_le_maxEdgeHosoyaCoeff {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hk : 1 ≤ k) : edgeDistPairCount G k ≤ maxEdgeHosoyaCoeff G := by
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  rw [maxEdgeHosoyaCoeff_eq_lineGraph, edgeDistPairCount_eq_lineGraph]
  exact distPairCount_le_maxHosoyaCoeff G.lineGraph hk

/-- Every `s_k(G)` with `k ≥ 1` is bounded above by `MS(G)`. -/
theorem schultzCoeff_le_maxSchultzCoeff {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hk : 1 ≤ k) : schultzCoeff G k ≤ maxSchultzCoeff G := by
  by_cases hle : k ≤ Fintype.card V
  · exact Finset.le_sup (f := schultzCoeff G) (Finset.mem_Icc.mpr ⟨hk, hle⟩)
  · rw [schultzCoeff_eq_zero_of_card_le G (by omega)]
    exact Nat.zero_le _

/-- Every `g_k(G)` with `k ≥ 1` is bounded above by `MG(G)`. -/
theorem gutmanCoeff_le_maxGutmanCoeff {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hk : 1 ≤ k) : gutmanCoeff G k ≤ maxGutmanCoeff G := by
  by_cases hle : k ≤ Fintype.card V
  · exact Finset.le_sup (f := gutmanCoeff G) (Finset.mem_Icc.mpr ⟨hk, hle⟩)
  · rw [gutmanCoeff_eq_zero_of_card_le G (by omega)]
    exact Nat.zero_le _

/-- `maxHosoyaCoeff G` equals `sSup { d_k(G) | k ≥ 1 }`, confirming that the finite range
`1 ≤ k ≤ |V|` captures the full supremum over all `k ≥ 1`. -/
theorem maxHosoyaCoeff_eq_sSup {V : Type*} [Fintype V] (G : SimpleGraph V) :
    maxHosoyaCoeff G = sSup { n : ℕ | ∃ k : ℕ, 1 ≤ k ∧ distPairCount G k = n } := by
  have hne : { n : ℕ | ∃ k : ℕ, 1 ≤ k ∧ distPairCount G k = n }.Nonempty :=
    ⟨distPairCount G 1, 1, le_rfl, rfl⟩
  have hbdd : BddAbove { n : ℕ | ∃ k : ℕ, 1 ≤ k ∧ distPairCount G k = n } := by
    refine ⟨maxHosoyaCoeff G, ?_⟩
    rintro n ⟨k, hk, rfl⟩
    exact distPairCount_le_maxHosoyaCoeff G hk
  refine le_antisymm ?_ (csSup_le hne ?_)
  · rw [maxHosoyaCoeff_def]
    refine Finset.sup_le fun k hk ↦ ?_
    exact le_csSup hbdd ⟨k, (Finset.mem_Icc.mp hk).1, rfl⟩
  · rintro n ⟨k, hk, rfl⟩
    exact distPairCount_le_maxHosoyaCoeff G hk

/-- `maxSchultzCoeff G` equals `sSup { s_k(G) | k ≥ 1 }`. -/
theorem maxSchultzCoeff_eq_sSup {V : Type*} [Fintype V] (G : SimpleGraph V) :
    maxSchultzCoeff G = sSup { n : ℕ | ∃ k : ℕ, 1 ≤ k ∧ schultzCoeff G k = n } := by
  have hne : { n : ℕ | ∃ k : ℕ, 1 ≤ k ∧ schultzCoeff G k = n }.Nonempty :=
    ⟨schultzCoeff G 1, 1, le_rfl, rfl⟩
  have hbdd : BddAbove { n : ℕ | ∃ k : ℕ, 1 ≤ k ∧ schultzCoeff G k = n } := by
    refine ⟨maxSchultzCoeff G, ?_⟩
    rintro n ⟨k, hk, rfl⟩
    exact schultzCoeff_le_maxSchultzCoeff G hk
  refine le_antisymm ?_ (csSup_le hne ?_)
  · rw [maxSchultzCoeff_def]
    refine Finset.sup_le fun k hk ↦ ?_
    exact le_csSup hbdd ⟨k, (Finset.mem_Icc.mp hk).1, rfl⟩
  · rintro n ⟨k, hk, rfl⟩
    exact schultzCoeff_le_maxSchultzCoeff G hk

/-- `maxGutmanCoeff G` equals `sSup { g_k(G) | k ≥ 1 }`. -/
theorem maxGutmanCoeff_eq_sSup {V : Type*} [Fintype V] (G : SimpleGraph V) :
    maxGutmanCoeff G = sSup { n : ℕ | ∃ k : ℕ, 1 ≤ k ∧ gutmanCoeff G k = n } := by
  have hne : { n : ℕ | ∃ k : ℕ, 1 ≤ k ∧ gutmanCoeff G k = n }.Nonempty :=
    ⟨gutmanCoeff G 1, 1, le_rfl, rfl⟩
  have hbdd : BddAbove { n : ℕ | ∃ k : ℕ, 1 ≤ k ∧ gutmanCoeff G k = n } := by
    refine ⟨maxGutmanCoeff G, ?_⟩
    rintro n ⟨k, hk, rfl⟩
    exact gutmanCoeff_le_maxGutmanCoeff G hk
  refine le_antisymm ?_ (csSup_le hne ?_)
  · rw [maxGutmanCoeff_def]
    refine Finset.sup_le fun k hk ↦ ?_
    exact le_csSup hbdd ⟨k, (Finset.mem_Icc.mp hk).1, rfl⟩
  · rintro n ⟨k, hk, rfl⟩
    exact gutmanCoeff_le_maxGutmanCoeff G hk

/-- `maxEdgeHosoyaCoeff G` equals `sSup { d_k^e(G) | k ≥ 1 }`. -/
theorem maxEdgeHosoyaCoeff_eq_sSup {V : Type*} [Fintype V] (G : SimpleGraph V) :
    maxEdgeHosoyaCoeff G = sSup { n : ℕ | ∃ k : ℕ, 1 ≤ k ∧ edgeDistPairCount G k = n } := by
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  rw [maxEdgeHosoyaCoeff_eq_lineGraph]
  simpa [edgeDistPairCount_eq_lineGraph] using maxHosoyaCoeff_eq_sSup G.lineGraph

end Papers.arxiv_2411_05513

end
