module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Chen, Zihan Tan, "Lower Bounds on
   $0$-Extension with Steiner Nodes", arXiv:2401.09585, https://arxiv.org/abs/2401.09585.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2401_09585.Defs
public import Papers.arxiv_2401_09585.GraphContraction
public import Papers.arxiv_2401_09585.MulticommodityFlow
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A: Flow Sparsifiers from `0EwSN_AGK` and `0EwSN`

This module formalizes Appendix A (`sec: compare`, `main.tex` lines 845–902) of Yu Chen and Zihan
Tan, *Lower Bounds on $0$-Extension with Steiner Nodes* (`arXiv:2401.09585`), unconditionally under
standard Lean axioms.

## Main definitions

* `Papers.arxiv_2401_09585.AGKZeroExtSolution`: feasible solution to the Andoni–Gupta–Krauthgamer
  variant `0EwSN_AGK` (`main.tex` lines 858–864).
* `Papers.arxiv_2401_09585.FlowSparsifier`: quality-`q` flow sparsifier `H` for `(G, c)` w.r.t.
  terminal set `T`.

## Main results

* `Papers.arxiv_2401_09585.appendix_a_proposition_all_k` and
  `Papers.arxiv_2401_09585.appendix_a_proposition` (`main.tex` lines 868–872): existence of a
  quality-`(1 + ε) · q` flow sparsifier from `0EwSN_AGK` solutions.
* `Papers.arxiv_2401_09585.appendix_a_corollary_all_k` and
  `Papers.arxiv_2401_09585.appendix_a_corollary` (`main.tex` lines 893–897): same implication from
  `0EwSN` (`SteinerSolution`) solutions.
* `Papers.arxiv_2401_09585.appendix_a_nonvacuity_witness`: explicit non-degenerate witness
  instantiating all hypotheses of Appendix A.
-/

public section

namespace Papers.arxiv_2401_09585

open Finset SimpleGraph

/-! ### `0EwSN_AGK`, Flow Sparsifiers, and Appendix A Proposition & Corollary -/

section AppendixA

/-- A feasible solution `(ℱ, δ)` to the `0EwSN_AGK` problem (`main.tex` lines 858–864) for an
edge-capacitated graph `(G, c)`, edge lengths `ℓ`, terminal set `T`, and demand `D`. -/
structure AGKZeroExtSolution {V : Type*} [Fintype V]
    (G : SimpleGraph V) (c : Sym2 V → ℝ) (ℓ : Sym2 V → ℝ) (T : Finset V) (D : Demand T) where
  /-- The terminal-separating vertex partition `ℱ` of `V`. -/
  partition : TerminalPartition T
  /-- A semi-metric `δ` on the clusters `ℱ`. -/
  clusterMetric : SemiMetric partition.clusters
  /-- Average terminal-distance preservation:
  `∑_{t, t'} D(t, t') · dist_ℓ(t, t') ≤ ∑_{t, t'} D(t, t') · δ(F(t), F(t'))`. -/
  avg_dist_ge :
    ∑ t₁ : T, ∑ t₂ : T, D.val t₁ t₂ * vertexDist G ℓ t₁.1 t₂.1 ≤
      ∑ t₁ : T, ∑ t₂ : T,
        D.val t₁ t₂ * clusterMetric.dist (partition.clusterOf t₁.1) (partition.clusterOf t₂.1)

/-- The cost `∑_{(u, v) ∈ E(G)} c(u, v) · δ(F(u), F(v))` of a `0EwSN_AGK` solution. -/
noncomputable def AGKZeroExtSolution.cost {V : Type*} [Fintype V]
    {G : SimpleGraph V} {c ℓ : Sym2 V → ℝ} {T : Finset V} {D : Demand T}
    (s : AGKZeroExtSolution G c ℓ T D) : ℝ :=
  edgeCost G c (s.clusterMetric.pullback s.partition.clusterOf)

/-- The size `|ℱ|` of a `0EwSN_AGK` solution. -/
def AGKZeroExtSolution.size {V : Type*} [Fintype V]
    {G : SimpleGraph V} {c ℓ : Sym2 V → ℝ} {T : Finset V} {D : Demand T}
    (s : AGKZeroExtSolution G c ℓ T D) : ℕ :=
  s.partition.size

/-- Any `0EwSN` (`SteinerSolution`) solution on a weighted graph `W` induces a `0EwSN_AGK` solution
for every demand `D` with the exact same size and cost (`main.tex` lines 890–891). -/
noncomputable def SteinerSolution.toAGKZeroExtSolution {V : Type*} [Fintype V]
    {W : WeightedGraph V} {c : Sym2 V → ℝ} {hc : ∀ e, 0 ≤ c e} {T : Finset V}
    (s : SteinerSolution (ZeroExtInstance.ofWeightedGraph W c hc T)) (D : Demand T) :
    AGKZeroExtSolution W.graph c W.weight T D where
  partition :=
    { clusters := s.clusters
      nonempty_clusters := s.nonempty_clusters
      disjoint_clusters := s.disjoint_clusters
      cover := s.cover
      sep_terminals := s.sep_terminals }
  clusterMetric := s.clusterMetric
  avg_dist_ge := by
    refine le_of_eq (sum_congr rfl fun t₁ _ ↦ sum_congr rfl fun t₂ _ ↦ ?_)
    have hcl : ∀ v : V,
        (⟨s.clusters, s.nonempty_clusters, s.disjoint_clusters, s.cover,
          s.sep_terminals⟩ : TerminalPartition T).clusterOf v = s.clusterOf v :=
      fun v ↦ TerminalPartition.clusterOf_eq_of_mem _ (s.mem_clusterOf v)
    rw [hcl t₁.1, hcl t₂.1,
      s.agree_terminals t₁ t₂ _ _ (s.mem_clusterOf t₁.1) (s.mem_clusterOf t₂.1)]
    rfl

theorem SteinerSolution.toAGKZeroExtSolution_size {V : Type*} [Fintype V]
    {W : WeightedGraph V} {c : Sym2 V → ℝ} {hc : ∀ e, 0 ≤ c e} {T : Finset V}
    (s : SteinerSolution (ZeroExtInstance.ofWeightedGraph W c hc T)) (D : Demand T) :
    (s.toAGKZeroExtSolution D).size = s.size := by
  rw [AGKZeroExtSolution.size, TerminalPartition.size_eq_card, s.size_eq_card]
  rfl

theorem SteinerSolution.toAGKZeroExtSolution_cost {V : Type*} [Fintype V]
    {W : WeightedGraph V} {c : Sym2 V → ℝ} {hc : ∀ e, 0 ≤ c e} {T : Finset V}
    (s : SteinerSolution (ZeroExtInstance.ofWeightedGraph W c hc T)) (D : Demand T) :
    (s.toAGKZeroExtSolution D).cost = s.cost := by
  rw [AGKZeroExtSolution.cost, SteinerSolution.cost_eq_edgeCost]
  change edgeCost W.graph c _ = edgeCost W.graph c _
  congr 1
  ext u v
  rw [SemiMetric.pullback_dist, s.toLpMetricSolution_dist]
  have hcl : ∀ w : V, (s.toAGKZeroExtSolution D).partition.clusterOf w = s.clusterOf w :=
    fun w ↦ TerminalPartition.clusterOf_eq_of_mem _ (s.mem_clusterOf w)
  rw [hcl u, hcl v]
  rfl

/-- A quality-`q` flow sparsifier `H` for a capacitated graph `(G, c)` with respect to terminal set
`T`: a finite capacitated graph `(W, H, c_H)` containing an embedded copy of `T` whose minimum
routing congestion approximates `cong_G(D)` within factor `q` for every demand `D` on `T`. -/
structure FlowSparsifier {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : Sym2 V → ℝ) (T : Finset V) (q : ℝ) where
  /-- Vertex type of the flow sparsifier `H`. -/
  Vert : Type
  /-- Finiteness of `V(H)`. -/
  fintypeVert : Fintype Vert
  /-- Decidable equality on `V(H)`. -/
  decEqVert : DecidableEq Vert
  /-- Undirected graph structure of `H`. -/
  graph : SimpleGraph Vert
  /-- Nonnegative edge capacities `c_H`. -/
  cap : Sym2 Vert → ℝ
  /-- Edge capacities are nonnegative. -/
  cap_nonneg : ∀ e, 0 ≤ cap e
  /-- Terminal embedding `T ↪ V(H)`. -/
  embed : T → Vert
  /-- Distinct terminals map to distinct vertices of `H`. -/
  embed_injective : Function.Injective embed
  /-- Quality guarantee: `cong_G(D) ≤ cong_H(D) ≤ q · cong_G(D)` for every demand `D` on `T`. -/
  congestion_approx : ∀ D : Demand T,
    let _ := fintypeVert
    let _ := decEqVert
    congestion G c T D ≤
      congestion graph cap (Finset.univ.image embed) (D.pushforward embed) ∧
    congestion graph cap (Finset.univ.image embed) (D.pushforward embed) ≤
      q * congestion G c T D

/-- Number of vertices `|V(H)|` of a flow sparsifier. -/
def FlowSparsifier.numVerts {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {c : Sym2 V → ℝ} {T : Finset V} {q : ℝ}
    (H : FlowSparsifier G c T q) : ℕ :=
  @Fintype.card H.Vert H.fintypeVert

/-- Any AGK zero-extension solution of cost at most `B` on the contracted graph `G / ℱ`
satisfies `∑_{t,t'} D(t,t') · dist_ℓ(t,t') ≤ B · cong_{G/ℱ}(D)`. -/
private theorem congestion_contract_ge_of_agk {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {c : Sym2 V → ℝ}
    (hc : ∀ u v, G.Adj u v → 0 < c s(u, v)) {T : Finset V} {D : Demand T}
    {ℓ : Sym2 V → ℝ}
    (s : AGKZeroExtSolution G c ℓ T D) {B : ℝ}
    (hcost : s.cost ≤ B) :
    (∑ t₁ : T, ∑ t₂ : T, D.val t₁ t₂ * vertexDist G ℓ t₁.1 t₂.1) ≤
      B * congestion (contractGraph G s.partition.clusterOf)
        (contractCap G c s.partition.clusterOf)
        (Finset.univ.image (fun t : T ↦ s.partition.clusterOf t.1))
        (D.pushforward (fun t : T ↦ s.partition.clusterOf t.1)) := by
  classical
  let φ := s.partition.clusterOf
  let H := contractGraph G φ
  let cH := contractCap G c φ
  let φT : T → s.partition.clusters := fun t ↦ φ t.1
  let T' : Finset s.partition.clusters := Finset.univ.image φT
  have hsurj : Function.Surjective φ := fun F ↦ by
    obtain ⟨v, hv⟩ := s.partition.nonempty_clusters F.1 F.2
    exact ⟨v, s.partition.clusterOf_eq_of_mem hv⟩
  have hHconn : H.Connected := connected_contractGraph hconn hsurj
  have hcH : ∀ a b, H.Adj a b → 0 < cH s(a, b) := fun a b hab ↦ contractCap_pos_of_adj hc φ hab
  have hne : ({ lam : ℝ |
      Nonempty (MulticommodityFlow H cH T' (D.pushforward φT) lam) }).Nonempty :=
    exists_multicommodityFlow_of_connected hHconn hcH T' (D.pushforward φT)
  let ℓH : Sym2 s.partition.clusters → ℝ :=
    Sym2.lift ⟨s.clusterMetric.dist, s.clusterMetric.dist_comm⟩
  have hℓH_nn : ∀ a b, H.Adj a b → 0 ≤ ℓH s(a, b) := fun a b _ ↦ s.clusterMetric.dist_nonneg a b
  have hdist_le_H : ∀ F₁ F₂ : s.partition.clusters,
      s.clusterMetric.dist F₁ F₂ ≤ vertexDist H ℓH F₁ F₂ := by
    intro F₁ F₂
    obtain ⟨p, hp_path, hp⟩ := exists_isPath_walkLength_eq_vertexDist (G := H) (w := ℓH) hℓH_nn
      (hHconn F₁ F₂)
    rw [← hp]
    clear hp hp_path
    induction p with
    | nil => simp [walkLength_nil, s.clusterMetric.dist_self]
    | @cons a b x _ rest ih =>
      rw [walkLength_cons]
      change s.clusterMetric.dist a x ≤ s.clusterMetric.dist a b + walkLength ℓH rest
      linarith [s.clusterMetric.dist_triangle a b x]
  have hsum_cost : ∑ e' ∈ H.edgeFinset, cH e' * ℓH e' = s.cost := by
    rw [AGKZeroExtSolution.cost, edgeCost_eq_sum]
    have hsplit :
        ∑ e ∈ G.edgeFinset, c e * Sym2.lift ⟨(s.clusterMetric.pullback φ).dist,
          (s.clusterMetric.pullback φ).dist_comm⟩ e =
        ∑ e ∈ G.edgeFinset.filter (fun e ↦ e.map φ ∈ H.edgeFinset), c e * ℓH (e.map φ) := by
      symm
      refine Finset.sum_subset_zero_on_sdiff (filter_subset _ _) (fun e he ↦ ?_) (fun e _ ↦ ?_)
      · obtain ⟨heG, hnotH⟩ := mem_sdiff.mp he
        induction e using Sym2.ind with
        | _ u v =>
          have hEq : φ u = φ v := by
            by_contra hne'
            have hadjH : (contractGraph G φ).Adj (φ u) (φ v) :=
              (contractGraph_adj G φ (φ u) (φ v)).mpr
                ⟨hne', u, v, rfl, rfl, SimpleGraph.mem_edgeFinset.mp heG⟩
            exact hnotH (mem_filter.mpr ⟨heG, SimpleGraph.mem_edgeFinset.mpr hadjH⟩)
          simp [SemiMetric.pullback_dist, hEq, s.clusterMetric.dist_self]
      · induction e using Sym2.ind with
        | _ u v => simp [ℓH, SemiMetric.pullback_dist]
    rw [hsplit]
    symm
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := G.edgeFinset.filter (fun e ↦ e.map φ ∈ H.edgeFinset))
      (t := H.edgeFinset) (g := Sym2.map φ)
      (fun e he ↦ (mem_filter.mp he).2)
      (f := fun e ↦ c e * ℓH (e.map φ))
    rw [← hfib]
    refine sum_congr rfl fun e' he' ↦ ?_
    induction e' using Sym2.ind with
    | _ F₁ F₂ =>
      have hadj' : H.Adj F₁ F₂ := SimpleGraph.mem_edgeFinset.mp he'
      have hne' : F₁ ≠ F₂ := hadj'.ne
      dsimp only [cH]
      rw [contractCap_eq G c φ hne', Finset.sum_mul]
      symm
      refine Finset.sum_congr ?_ fun e he ↦ ?_
      · ext e
        simp only [mem_filter]
        constructor
        · rintro ⟨heG, u, v, hu, hv, rfl⟩
          exact ⟨⟨heG, by simpa [hu, hv] using he'⟩, by simp [hu, hv]⟩
        · rintro ⟨⟨heG, _⟩, hmap⟩
          induction e using Sym2.ind with
          | _ u v =>
            change s(φ u, φ v) = s(F₁, F₂) at hmap
            rw [Sym2.eq_iff] at hmap
            rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨heG, u, v, h1, h2, rfl⟩
            · exact ⟨heG, v, u, h2, h1, Sym2.eq_swap⟩
      · rw [(mem_filter.mp he).2]
  have hpush_sum :
      ∑ t₁ : T, ∑ t₂ : T, D.val t₁ t₂ * vertexDist H ℓH (φ t₁.1) (φ t₂.1) =
        ∑ a : T', ∑ b : T', (D.pushforward φT).val a b * vertexDist H ℓH a.1 b.1 := by
    have hinj : Function.Injective φT := s.partition.clusterOf_injective_on_terminals
    let eT' : T ≃ T' := Equiv.ofBijective (fun t ↦ ⟨φT t, mem_image_of_mem _ (mem_univ t)⟩)
      ⟨fun t₁ t₂ h ↦ hinj (congrArg Subtype.val h), fun ⟨a, ha⟩ ↦ by
        obtain ⟨t, _, rfl⟩ := mem_image.mp ha; exact ⟨t, rfl⟩⟩
    refine Fintype.sum_equiv eT' _ _ fun t₁ ↦ ?_
    refine Fintype.sum_equiv eT' _ _ fun t₂ ↦ ?_
    have hval := Demand.pushforward_val_of_injective hinj D t₁ t₂
    have he1 : eT' t₁ = ⟨φT t₁, mem_image_of_mem _ (mem_univ t₁)⟩ := rfl
    have he2 : eT' t₂ = ⟨φT t₂, mem_image_of_mem _ (mem_univ t₂)⟩ := rfl
    rw [he1, he2, hval]
  -- Actually compute `0 ≤ s.cost` cleanly from `hc`:
  have hcost_nn : 0 ≤ s.cost := by
    rw [← hsum_cost]
    refine sum_nonneg fun e' he' ↦ mul_nonneg ?_ ?_
    · induction e' using Sym2.ind with
      | _ F₁ F₂ => exact (hcH F₁ F₂ (SimpleGraph.mem_edgeFinset.mp he')).le
    · induction e' using Sym2.ind with
      | _ F₁ F₂ => exact s.clusterMetric.dist_nonneg F₁ F₂
  have hbound : ∀ lam, Nonempty (MulticommodityFlow H cH T' (D.pushforward φT) lam) →
      (∑ t₁ : T, ∑ t₂ : T, D.val t₁ t₂ * vertexDist G ℓ t₁.1 t₂.1) ≤ B * lam := by
    intro lam ⟨fH⟩
    have hweak := weak_duality_congestion hHconn fH ℓH hℓH_nn
    rw [hsum_cost, ← hpush_sum] at hweak
    calc ∑ t₁ : T, ∑ t₂ : T, D.val t₁ t₂ * vertexDist G ℓ t₁.1 t₂.1
        ≤ ∑ t₁ : T, ∑ t₂ : T, D.val t₁ t₂ * s.clusterMetric.dist (φ t₁.1) (φ t₂.1) :=
          s.avg_dist_ge
      _ ≤ ∑ t₁ : T, ∑ t₂ : T, D.val t₁ t₂ * vertexDist H ℓH (φ t₁.1) (φ t₂.1) :=
          sum_le_sum fun t₁ _ ↦ sum_le_sum fun t₂ _ ↦
            mul_le_mul_of_nonneg_left (hdist_le_H _ _) (D.nonneg t₁ t₂)
      _ ≤ lam * s.cost := hweak
      _ ≤ lam * B := mul_le_mul_of_nonneg_left hcost fH.lam_nonneg
      _ = B * lam := mul_comm _ _
  by_cases hB0 : B = 0
  · subst hB0
    obtain ⟨lam, hf⟩ := hne
    have hle0 := hbound lam hf
    simpa using hle0
  · have hBpos : 0 < B := lt_of_le_of_ne (hcost_nn.trans hcost) (Ne.symm hB0)
    rw [← div_le_iff₀' hBpos]
    exact le_congestion_of_forall hne fun lam hf ↦ (div_le_iff₀' hBpos).mpr (hbound lam hf)


/-- Core Appendix A Proposition construction: given a `0EwSN_AGK` oracle achieving size `≤ f k` and
cost `≤ q · ∑ c(e) · dist_ℓ(e)` for every strictly positive edge length `ℓ` and every demand `D`,
constructs a quality-`(1 + ε) · q` flow sparsifier `H` with explicit vertex-count bound
`|V(H)| ≤ (f k) ^ ((L + 2) ^ (k * (k - 1) / 2))` where
`L = ⌈ln (5 · (k * (k - 1) / 2) / ε) / ln (1 + ε / 5)⌉`. -/
private theorem appendix_a_proposition_core {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (hconn : G.Connected)
    (c : Sym2 V → ℝ) (hc : ∀ u v, G.Adj u v → 0 < c s(u, v))
    (T : Finset V) (hT2 : 2 ≤ T.card)
    (f : ℕ → ℕ) {q ε : ℝ} (hq : 0 < q) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hAGK : ∀ (ℓ : Sym2 V → ℝ), (∀ u v, G.Adj u v → 0 < ℓ s(u, v)) →
      ∀ D : Demand T, ∃ s : AGKZeroExtSolution G c ℓ T D,
        s.size ≤ f T.card ∧
        s.cost ≤ q * ∑ e ∈ G.edgeFinset, c e *
          Sym2.lift ⟨vertexDist G ℓ, vertexDist_comm⟩ e) :
    let m := T.card * (T.card - 1) / 2
    let L := Nat.ceil (Real.log (5 * (m : ℝ) / ε) / Real.log (1 + ε / 5))
    ∃ H : FlowSparsifier G c T ((1 + ε) * q),
      H.numVerts ≤ (f T.card) ^ ((L + 2) ^ m) := by
  classical
  intro m L
  let k := T.card
  let eT : T ≃ Fin k := Fintype.equivFinOfCardEq (Fintype.card_coe T)
  have hm_eq : (upperPairs k).card = m := by
    have h2 := card_upperPairs k
    dsimp only [m, k] at h2 ⊢
    omega
  have hm_pos : 0 < m := by
    dsimp only [m]
    have h2 : 2 ≤ T.card * (T.card - 1) := by
      have : 1 ≤ T.card - 1 := by omega
      nlinarith
    omega
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hCtot_pos : 0 < ∑ e ∈ G.edgeFinset, c e := by
    obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
    obtain ⟨w⟩ := hconn t₁ t₂
    cases w with
    | nil => exact absurd rfl hne
    | @cons _ v _ hadj _ =>
      exact Finset.sum_pos'
        (fun e he ↦ by
          induction e using Sym2.ind with
          | _ a b => exact (hc a b (SimpleGraph.mem_edgeFinset.mp he)).le)
        ⟨s(t₁, v), SimpleGraph.mem_edgeFinset.mpr hadj, hc t₁ v hadj⟩
  let unitD : upperPairs k → Demand T := fun p ↦
    Demand.single (eT.symm p.1.1) (eT.symm p.1.2) 1 zero_le_one
  let r : upperPairs k → ℝ := fun p ↦ congestion G c T (unitD p)
  have hr_pos : ∀ p : upperPairs k, 0 < r p := fun p ↦ by
    apply congestion_single_pos hconn hc
    intro hEq
    have h1 : p.1.1 = p.1.2 := by simpa using congrArg eT hEq
    exact ne_of_lt (mem_upperPairs.mp p.2) h1
  let α : ℝ := 1 + ε / 5
  have hα_gt1 : 1 < α := by dsimp only [α]; linarith
  have hα_pos : 0 < α := by linarith
  let δcut : ℝ := ε / (5 * (m : ℝ))
  have hδcut_pos : 0 < δcut := by positivity
  let GridVal : Fin (L + 2) → ℝ := fun idx ↦ if idx.1 = 0 then 0 else (α ^ (idx.1 - 1))⁻¹
  have hGrid_nn : ∀ idx : Fin (L + 2), 0 ≤ GridVal idx := fun idx ↦ by
    dsimp only [GridVal]; split_ifs
    · exact le_rfl
    · positivity
  let NetIdx := upperPairs k → Fin (L + 2)
  have hNet_ne : Nonempty NetIdx := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  let netDemand : NetIdx → Demand T := fun g ↦
    demandOfUpper eT (fun p ↦ GridVal (g p) / r p)
      (fun p ↦ div_nonneg (hGrid_nn (g p)) (hr_pos p).le)
  -- For each net demand `g`, obtain a `0EwSN_AGK` solution for a positive perturbation `ℓ_η` of the
  -- strong-duality edge lengths `ℓ*`:
  have hex_sol : ∀ g : NetIdx, ∃ P : TerminalPartition T, P.size ≤ f k ∧
      congestion G c T (netDemand g) ≤
        ((1 + ε / 6) * q) * congestion (contractGraph G P.clusterOf) (contractCap G c P.clusterOf)
          (Finset.univ.image (fun t : T ↦ P.clusterOf t.1))
          ((netDemand g).pushforward (fun t : T ↦ P.clusterOf t.1)) := by
    intro g
    obtain ⟨ℓ₀, hℓ₀_nn, hcap1, hdual⟩ := strong_duality_congestion hconn hc T (netDemand g)
    let η : ℝ := ε / (6 * ∑ e ∈ G.edgeFinset, c e)
    have hη_pos : 0 < η := by positivity
    let ℓη : Sym2 V → ℝ := fun e ↦ ℓ₀ e + η
    have hℓη_pos : ∀ u v, G.Adj u v → 0 < ℓη s(u, v) := fun u v _ ↦ by
      dsimp only [ℓη]; linarith [hℓ₀_nn s(u, v)]
    obtain ⟨s, hs_size, hs_cost⟩ := hAGK ℓη hℓη_pos (netDemand g)
    have hsum_ℓη : ∑ e ∈ G.edgeFinset, c e * ℓη e ≤ 1 + ε / 6 := by
      have hexp : ∑ e ∈ G.edgeFinset, c e * ℓη e =
          (∑ e ∈ G.edgeFinset, c e * ℓ₀ e) + η * ∑ e ∈ G.edgeFinset, c e := by
        simp_rw [ℓη, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; refine sum_congr rfl fun e _ ↦ mul_comm _ _
      rw [hexp]
      have hηC : η * ∑ e ∈ G.edgeFinset, c e = ε / 6 := by
        dsimp only [η]; field_simp [hCtot_pos.ne']
      linarith
    have hcost_le : s.cost ≤ (1 + ε / 6) * q := by
      have hdist_le : ∑ e ∈ G.edgeFinset, c e * Sym2.lift ⟨vertexDist G ℓη, vertexDist_comm⟩ e ≤
          ∑ e ∈ G.edgeFinset, c e * ℓη e := by
        refine sum_le_sum fun e he ↦ ?_
        induction e using Sym2.ind with
        | _ u v =>
          have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
          exact mul_le_mul_of_nonneg_left
            (vertexDist_adj_le (fun a b hab ↦ (hℓη_pos a b hab).le) huv) (hc u v huv).le
      calc s.cost ≤ q * ∑ e ∈ G.edgeFinset, c e *
              Sym2.lift ⟨vertexDist G ℓη, vertexDist_comm⟩ e := hs_cost
        _ ≤ q * ∑ e ∈ G.edgeFinset, c e * ℓη e := mul_le_mul_of_nonneg_left hdist_le hq.le
        _ ≤ q * (1 + ε / 6) := mul_le_mul_of_nonneg_left hsum_ℓη hq.le
        _ = (1 + ε / 6) * q := mul_comm _ _
    have hge := congestion_contract_ge_of_agk hconn hc s hcost_le
    have hmono : ∑ t₁ : T, ∑ t₂ : T, (netDemand g).val t₁ t₂ * vertexDist G ℓ₀ t₁.1 t₂.1 ≤
        ∑ t₁ : T, ∑ t₂ : T, (netDemand g).val t₁ t₂ * vertexDist G ℓη t₁.1 t₂.1 :=
      sum_le_sum fun t₁ _ ↦ sum_le_sum fun t₂ _ ↦
        mul_le_mul_of_nonneg_left
          (vertexDist_mono (fun a b _ ↦ hℓ₀_nn s(a, b))
            (fun a b _ ↦ by dsimp only [ℓη]; linarith) hconn t₁.1 t₂.1)
          ((netDemand g).nonneg t₁ t₂)
    exact ⟨s.partition, hs_size, (hdual.trans hmono).trans hge⟩
  choose Pfam hPsize hPcong using hex_sol
  let Pstar : TerminalPartition T := TerminalPartition.commonRefinement Pfam
  have hPstar_size : Pstar.size ≤ (f k) ^ ((L + 2) ^ m) := by
    calc Pstar.size ≤ ∏ g : NetIdx, (Pfam g).size :=
          TerminalPartition.size_commonRefinement_le Pfam
      _ ≤ ∏ _g : NetIdx, f k := Finset.prod_le_prod fun g _ ↦ hPsize g
      _ = (f k) ^ Fintype.card NetIdx := by rw [prod_const, card_univ]
      _ = (f k) ^ ((L + 2) ^ m) := by
          congr 1
          dsimp only [NetIdx]
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hm_eq]
  let φ := Pstar.clusterOf
  let φT : T → Pstar.clusters := fun t ↦ φ t.1
  let H0 := contractGraph G φ
  let cH0 := contractCap G c φ
  let T' : Finset Pstar.clusters := Finset.univ.image φT
  have hsurj : Function.Surjective φ := fun F ↦ by
    obtain ⟨v, hv⟩ := Pstar.nonempty_clusters F.1 F.2
    exact ⟨v, Pstar.clusterOf_eq_of_mem hv⟩
  have hH0_conn : H0.Connected := connected_contractGraph hconn hsurj
  have hcH0_pos : ∀ a b, H0.Adj a b → 0 < cH0 s(a, b) := fun a b hab ↦
    contractCap_pos_of_adj hc φ hab
  have hφT_inj : Function.Injective φT := Pstar.clusterOf_injective_on_terminals
  -- For every net index `g`, `Pstar` refines `Pfam g`, so
  -- `cong_{H0}(netDemand g) ≥ cong_{G/Pfam g}(netDemand g)`:
  have hnet_lb : ∀ g : NetIdx,
      congestion G c T (netDemand g) ≤
        ((1 + ε / 6) * q) * congestion H0 cH0 T' ((netDemand g).pushforward φT) := by
    intro g
    let ψ : Pstar.clusters → (Pfam g).clusters := TerminalPartition.refineProj Pfam g
    have hcomp : ψ ∘ φ = (Pfam g).clusterOf := funext fun v ↦
      TerminalPartition.refineProj_clusterOf Pfam g v
    have hψ_inj : Function.Injective (fun a : T' ↦ ψ a.1) := by
      rintro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ hEq
      obtain ⟨t₁, _, rfl⟩ := mem_image.mp ha₁
      obtain ⟨t₂, _, rfl⟩ := mem_image.mp ha₂
      have h1 : (Pfam g).clusterOf t₁.1 = (Pfam g).clusterOf t₂.1 := by
        simpa [φT, φ, ← congrFun hcomp] using hEq
      have ht : t₁ = t₂ := (Pfam g).clusterOf_injective_on_terminals h1
      subst ht; rfl
    have hfeas0 := exists_multicommodityFlow_of_connected hH0_conn hcH0_pos T'
      ((netDemand g).pushforward φT)
    have hle := congestion_contract_le (G := H0) (c := cH0) (T := T') ψ
      ((netDemand g).pushforward φT) hfeas0
    have hGeq : contractGraph H0 ψ = contractGraph G (Pfam g).clusterOf := by
      dsimp only [H0]; rw [contractGraph_comp, hcomp]
    have hCeq : contractCap H0 cH0 ψ = contractCap G c (Pfam g).clusterOf := by
      dsimp only [H0, cH0]; rw [contractCap_comp, hcomp]
    have hTeq : Finset.univ.image (fun a : T' ↦ ψ a.1) =
        Finset.univ.image (fun t : T ↦ (Pfam g).clusterOf t.1) := by
      ext F
      simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨⟨C, hC⟩, rfl⟩
        obtain ⟨t, _, rfl⟩ := mem_image.mp hC
        exact ⟨t, (congrFun hcomp t.1).symm⟩
      · rintro ⟨t, rfl⟩
        exact ⟨⟨φT t, mem_image_of_mem _ (mem_univ t)⟩, congrFun hcomp t.1⟩
    -- Clean rewrite without HEq: generalize `T'' := Finset.univ.image (fun a : T' ↦ ψ a.1)`!
    have hclean :
        congestion (contractGraph G (Pfam g).clusterOf) (contractCap G c (Pfam g).clusterOf)
          (Finset.univ.image (fun t : T ↦ (Pfam g).clusterOf t.1))
          ((netDemand g).pushforward (fun t : T ↦ (Pfam g).clusterOf t.1)) ≤
        congestion H0 cH0 T' ((netDemand g).pushforward φT) := by
      refine le_trans ?_ hle
      rw [hGeq, hCeq]
      let Tg : Finset (Pfam g).clusters := Finset.univ.image (fun t : T ↦ (Pfam g).clusterOf t.1)
      let T'' : Finset (Pfam g).clusters := Finset.univ.image (fun a : T' ↦ ψ a.1)
      -- Directly map any `MulticommodityFlow` on `T''` to `Tg` using `hTeq`!
      have hset : ∀ lam,
          Nonempty (MulticommodityFlow (contractGraph G (Pfam g).clusterOf)
            (contractCap G c (Pfam g).clusterOf) T''
            (((netDemand g).pushforward φT).pushforward (fun a : T' ↦ ψ a.1)) lam) →
          Nonempty (MulticommodityFlow (contractGraph G (Pfam g).clusterOf)
            (contractCap G c (Pfam g).clusterOf) Tg
            ((netDemand g).pushforward (fun t : T ↦ (Pfam g).clusterOf t.1)) lam) := by
        rintro lam ⟨fl⟩
        let castT : Tg → T'' := fun x ↦ ⟨x.1, (Finset.ext_iff.mp hTeq x.1).mpr x.2⟩
        have hcast_bij : Function.Bijective castT :=
          ⟨fun x y h ↦ Subtype.ext (congrArg (Subtype.val : T'' → (Pfam g).clusters) h),
           fun y ↦ ⟨⟨y.1, (Finset.ext_iff.mp hTeq y.1).mp y.2⟩, rfl⟩⟩
        have hval_eq : ∀ x₁ x₂ : Tg,
            (((netDemand g).pushforward φT).pushforward (fun a : T' ↦ ψ a.1)).val
              (castT x₁) (castT x₂) =
            ((netDemand g).pushforward (fun t : T ↦ (Pfam g).clusterOf t.1)).val x₁ x₂ := by
          intro ⟨F₁, hF₁⟩ ⟨F₂, hF₂⟩
          obtain ⟨t₁, _, rfl⟩ := mem_image.mp hF₁
          obtain ⟨t₂, _, rfl⟩ := mem_image.mp hF₂
          have hv1 := Demand.pushforward_val_of_injective
            ((Pfam g).clusterOf_injective_on_terminals) (netDemand g) t₁ t₂
          let a₁ : T' := ⟨φT t₁, mem_image_of_mem _ (mem_univ t₁)⟩
          let a₂ : T' := ⟨φT t₂, mem_image_of_mem _ (mem_univ t₂)⟩
          have h1 : castT ⟨(Pfam g).clusterOf t₁.1, mem_image_of_mem _ (mem_univ t₁)⟩ =
              ⟨ψ a₁.1, mem_image_of_mem _ (mem_univ a₁)⟩ :=
            Subtype.ext (congrFun hcomp t₁.1).symm
          have h2 : castT ⟨(Pfam g).clusterOf t₂.1, mem_image_of_mem _ (mem_univ t₂)⟩ =
              ⟨ψ a₂.1, mem_image_of_mem _ (mem_univ a₂)⟩ :=
            Subtype.ext (congrFun hcomp t₂.1).symm
          rw [h1, h2, Demand.pushforward_val_of_injective hψ_inj,
            Demand.pushforward_val_of_injective hφT_inj, hv1]
        refine ⟨⟨fun p u v ↦ fl.flow (castT p.1, castT p.2) u v,
          fun p u v ↦ fl.flow_nonneg _ u v,
          fun p u v hn ↦ fl.flow_zero_of_not_adj _ u v hn,
          fun p v ↦ by
            have hc' := fl.conservation (castT p.1, castT p.2) v
            rw [hval_eq p.1 p.2] at hc'
            exact hc',
          fun u v huv ↦ by
            have hsum : (∑ p : Tg × Tg, (fl.flow (castT p.1, castT p.2) u v +
                fl.flow (castT p.1, castT p.2) v u)) =
                ∑ p : T'' × T'', (fl.flow p u v + fl.flow p v u) :=
              Fintype.sum_equiv (Equiv.prodCongr (Equiv.ofBijective castT hcast_bij)
                (Equiv.ofBijective castT hcast_bij)) _ _ (fun _ ↦ rfl)
            rw [hsum]
            exact fl.capacity u v huv,
          fl.lam_nonneg⟩⟩
      refine le_congestion_of_forall ?_ fun lam hf ↦ congestion_le_of_flow (hset lam hf).some
      exact exists_multicommodityFlow_of_connected
        (connected_contractGraph hconn (fun F ↦ by
          obtain ⟨v, hv⟩ := (Pfam g).nonempty_clusters F.1 F.2
          exact ⟨v, (Pfam g).clusterOf_eq_of_mem hv⟩))
        (fun a b hab ↦ contractCap_pos_of_adj hc _ hab) _ _
    exact (hPcong g).trans (mul_le_mul_of_nonneg_left hclean (by positivity))
  -- Now prove the quality-`(1 + ε) * q` approximation on `H0` for EVERY demand `D : Demand T`!
  have hH0_approx : ∀ D : Demand T,
      congestion H0 cH0 T' (D.pushforward φT) ≤ congestion G c T D ∧
      congestion G c T D ≤ ((1 + ε) * q) * congestion H0 cH0 T' (D.pushforward φT) := by
    intro D
    have hupper_le : congestion H0 cH0 T' (D.pushforward φT) ≤ congestion G c T D :=
      congestion_contract_le φ D (exists_multicommodityFlow_of_connected hconn hc T D)
    refine ⟨hupper_le, ?_⟩
    -- Pass to upper-triangular symmetrization on both `G` and `H0`:
    let Dsym := demandOfUpper eT (upperWeights eT D) (upperWeights_nonneg eT D)
    have hG_sym : congestion G c T D = congestion G c T Dsym := congestion_eq_upperSymm G c eT D
    let eBij : T ≃ T' := Equiv.ofBijective
      (fun t : T ↦ (⟨φT t, mem_image_of_mem _ (mem_univ t)⟩ : T'))
      ⟨fun t₁ t₂ h ↦ hφT_inj (congrArg Subtype.val h), fun ⟨a, ha⟩ ↦ by
        obtain ⟨t, _, rfl⟩ := mem_image.mp ha; exact ⟨t, rfl⟩⟩
    let eT' : T' ≃ Fin k := eBij.symm.trans eT
    have hpush_sym : Dsym.pushforward φT =
        demandOfUpper eT' (upperWeights eT' (D.pushforward φT))
          (upperWeights_nonneg eT' (D.pushforward φT)) := by
      ext ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩
      obtain ⟨t₁, _, rfl⟩ := mem_image.mp ha₁
      obtain ⟨t₂, _, rfl⟩ := mem_image.mp ha₂
      have he1 : eT' ⟨φT t₁, mem_image_of_mem _ (mem_univ t₁)⟩ = eT t₁ := by
        dsimp only [eT', Equiv.trans_apply]
        congr 1
        exact eBij.symm_apply_apply t₁
      have he2 : eT' ⟨φT t₂, mem_image_of_mem _ (mem_univ t₂)⟩ = eT t₂ := by
        dsimp only [eT', Equiv.trans_apply]
        congr 1
        exact eBij.symm_apply_apply t₂
      rw [Demand.pushforward_val_of_injective hφT_inj]
      dsimp only [Dsym]
      rw [demandOfUpper_val, demandOfUpper_val, he1, he2]
      split_ifs with hmem
      · rw [upperWeights_apply, upperWeights_apply]
        have hs1 : eT'.symm (eT t₁) = ⟨φT t₁, mem_image_of_mem _ (mem_univ t₁)⟩ := by
          rw [← he1, Equiv.symm_apply_apply]
        have hs2 : eT'.symm (eT t₂) = ⟨φT t₂, mem_image_of_mem _ (mem_univ t₂)⟩ := by
          rw [← he2, Equiv.symm_apply_apply]
        rw [hs1, hs2, Demand.pushforward_val_of_injective hφT_inj,
          Demand.pushforward_val_of_injective hφT_inj, Equiv.symm_apply_apply,
          Equiv.symm_apply_apply]
      · rfl
    have hH_sym : congestion H0 cH0 T' (D.pushforward φT) =
        congestion H0 cH0 T' (Dsym.pushforward φT) := by
      rw [hpush_sym]; exact congestion_eq_upperSymm H0 cH0 eT' (D.pushforward φT)
    rw [hG_sym, hH_sym]
    by_cases hall0 : ∀ p : upperPairs k, upperWeights eT D p = 0
    · have hDsym0 : Dsym = Demand.zero T := by
        ext t₁ t₂; dsimp only [Dsym]
        rw [demandOfUpper_val, Demand.zero_val]
        split_ifs with h
        · exact hall0 ⟨_, h⟩
        · rfl
      rw [hDsym0, congestion_zero]
      exact mul_nonneg (by positivity) (congestion_nonneg _ _ _ _)
    · push Not at hall0
      obtain ⟨p_nz, hp_nz⟩ := hall0
      have hPairs_ne : (Finset.univ : Finset (upperPairs k)).Nonempty := ⟨p_nz, mem_univ _⟩
      let score : upperPairs k → ℝ := fun p ↦ upperWeights eT D p * r p
      obtain ⟨p₀, _, hp₀_max⟩ := Finset.exists_max_image Finset.univ score hPairs_ne
      let W : ℝ := score p₀
      have hW_pos : 0 < W := by
        have hpos_nz : 0 < score p_nz :=
          mul_pos (lt_of_le_of_ne (upperWeights_nonneg eT D p_nz) (Ne.symm hp_nz)) (hr_pos p_nz)
        exact lt_of_lt_of_le hpos_nz (hp₀_max p_nz (mem_univ _))
      let Dnorm : Demand T := Dsym.smul W⁻¹ (inv_nonneg.mpr hW_pos.le)
      let x : upperPairs k → ℝ := fun p ↦ score p / W
      have hx_nn : ∀ p, 0 ≤ x p := fun p ↦
        div_nonneg (mul_nonneg (upperWeights_nonneg eT D p) (hr_pos p).le) hW_pos.le
      have hx_le1 : ∀ p, x p ≤ 1 := fun p ↦ (div_le_one hW_pos).mpr (hp₀_max p (mem_univ _))
      have hx_p₀ : x p₀ = 1 := div_self hW_pos.ne'
      -- Round each coordinate `x p ∈ [0, 1]` down to the exponential grid `GridVal (g p)`:
      have hround_ex : ∀ p : upperPairs k, ∃ idx : Fin (L + 2),
          GridVal idx ≤ x p ∧ x p ≤ α * GridVal idx + δcut := by
        intro p
        by_cases hsmall : x p < δcut
        · exact ⟨⟨0, by omega⟩, by simp [GridVal, hx_nn p], by simp [GridVal]; linarith⟩
        · push Not at hsmall
          have hxp_pos : 0 < x p := lt_of_lt_of_le hδcut_pos hsmall
          let j : ℕ := Nat.ceil (Real.log (1 / x p) / Real.log α)
          have hlogα_pos : 0 < Real.log α := Real.log_pos hα_gt1
          have hj_le_L : j ≤ L := by
            refine Nat.ceil_mono (div_le_div_of_nonneg_right ?_ hlogα_pos.le)
            refine Real.log_le_log (by positivity) ?_
            have h1 : 1 / x p ≤ 1 / δcut := one_div_le_one_div_of_le hδcut_pos hsmall
            have h2 : 1 / δcut = 5 * (m : ℝ) / ε := by
              dsimp only [δcut]; field_simp [hε0.ne', hm_posR.ne']
            linarith
          refine ⟨⟨j + 1, by omega⟩, ?_, ?_⟩
          · dsimp only [GridVal]
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel]
            rw [inv_le_comm₀ (pow_pos hα_pos j) hxp_pos, ← one_div]
            have hceil : Real.log (1 / x p) / Real.log α ≤ (j : ℝ) := Nat.le_ceil _
            have hlog_le : Real.log (1 / x p) ≤ (j : ℝ) * Real.log α :=
              (div_le_iff₀ hlogα_pos).mp hceil
            rw [← Real.log_pow] at hlog_le
            exact (Real.log_le_log_iff (by positivity) (pow_pos hα_pos j)).mp hlog_le
          · dsimp only [GridVal]
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel]
            have hxp_le : x p ≤ α * (α ^ j)⁻¹ := by
              by_cases hj0 : j = 0
              · rw [hj0, pow_zero, inv_one, mul_one]
                exact (hx_le1 p).trans hα_gt1.le
              · have hj1 : ((j - 1 : ℕ) : ℝ) < Real.log (1 / x p) / Real.log α := by
                  by_contra hge; push Not at hge
                  have hle : j ≤ j - 1 := Nat.ceil_le.mpr hge
                  omega
                have hlt : ((j - 1 : ℕ) : ℝ) * Real.log α < Real.log (1 / x p) :=
                  (lt_div_iff₀ hlogα_pos).mp hj1
                rw [← Real.log_pow] at hlt
                have hpow_lt : α ^ (j - 1) < 1 / x p :=
                  (Real.log_lt_log_iff (pow_pos hα_pos _) (by positivity)).mp hlt
                have hmul : x p * α ^ (j - 1) < 1 := (lt_div_iff₀' hxp_pos).mp hpow_lt
                have hpow_eq : α ^ j = α * α ^ (j - 1) := by
                  conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ, mul_comm]
                rw [hpow_eq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul]
                rw [le_inv_comm₀ hxp_pos (pow_pos hα_pos _), ← one_div]
                exact hpow_lt.le
            linarith
      choose g hg_le hg_ub using hround_ex
      -- (1) Lower bound `1 ≤ cong_G(Dnorm)` from `p₀`:
      have hDnorm_ge1 : 1 ≤ congestion G c T Dnorm := by
        have hunit_le : ∀ t₁ t₂,
            ((unitD p₀).smul (r p₀)⁻¹ (inv_nonneg.mpr (hr_pos p₀).le)).val t₁ t₂ ≤
              Dnorm.val t₁ t₂ := by
          intro t₁ t₂
          dsimp only [unitD, Dnorm, Dsym]
          rw [Demand.smul_val, Demand.smul_val, demandOfUpper_val]
          by_cases h1 : t₁ = eT.symm p₀.1.1 ∧ t₂ = eT.symm p₀.1.2
          · rcases h1 with ⟨rfl, rfl⟩
            rw [Demand.single_val_self, mul_one]
            have hmem : (eT (eT.symm p₀.1.1), eT (eT.symm p₀.1.2)) ∈ upperPairs k := by
              simp [p₀.2]
            simp only [hmem, ↓reduceDIte]
            have hsc : upperWeights eT D p₀ = W / r p₀ := by
              dsimp only [W, score]; field_simp [(hr_pos p₀).ne']
            have heq : (⟨(eT (eT.symm p₀.1.1), eT (eT.symm p₀.1.2)), hmem⟩ : upperPairs k) =
                p₀ := by
              apply Subtype.ext; simp
            rw [heq, hsc]; field_simp [hW_pos.ne', (hr_pos p₀).ne']; rfl
          · rw [Demand.single_val_of_ne _ _ h1, mul_zero]
            split_ifs
            · exact mul_nonneg (inv_nonneg.mpr hW_pos.le) (upperWeights_nonneg eT D _)
            · simp
        have hmono := congestion_mono (exists_multicommodityFlow_of_connected hconn hc T Dnorm)
          hunit_le
        rw [congestion_smul G c T (inv_pos.mpr (hr_pos p₀))] at hmono
        have h1 : (r p₀)⁻¹ * congestion G c T (unitD p₀) = 1 := inv_mul_cancel₀ (hr_pos p₀).ne'
        linarith
      -- (2) Monotonicity `netDemand g ≤ Dnorm`:
      have hnet_le_Dnorm : ∀ t₁ t₂, (netDemand g).val t₁ t₂ ≤ Dnorm.val t₁ t₂ := by
        intro t₁ t₂
        dsimp only [netDemand, Dnorm, Dsym]
        rw [Demand.smul_val, demandOfUpper_val, demandOfUpper_val]
        split_ifs with hmem
        · let p : upperPairs k := ⟨(eT t₁, eT t₂), hmem⟩
          have h1 : GridVal (g p) / r p ≤ x p / r p :=
            div_le_div_of_nonneg_right (hg_le p) (hr_pos p).le
          have h2 : x p / r p = W⁻¹ * upperWeights eT D p := by
            dsimp only [x, score]; field_simp [hW_pos.ne', (hr_pos p).ne']
          exact h1.trans_eq h2
        · simp
      -- (3) Pushforward monotonicity on `H0`:
      have hpush_le : ∀ a b, ((netDemand g).pushforward φT).val a b ≤
          (Dnorm.pushforward φT).val a b := by
        intro a b
        rw [Demand.pushforward_val, Demand.pushforward_val]
        refine sum_le_sum fun t₁ _ ↦ sum_le_sum fun t₂ _ ↦ ?_
        split_ifs
        · exact hnet_le_Dnorm t₁ t₂
        · exact le_rfl
      have hH_net_le : congestion H0 cH0 T' ((netDemand g).pushforward φT) ≤
          congestion H0 cH0 T' (Dnorm.pushforward φT) :=
        congestion_mono (exists_multicommodityFlow_of_connected hH0_conn hcH0_pos T' _) hpush_le
      -- (4) Upper bound `Dnorm ≤ α • netDemand g + ∑_p (δcut / r p) • unitD p`:
      let Drem : Demand T :=
        demandOfUpper eT (fun p ↦ δcut / r p) (fun p ↦ div_nonneg hδcut_pos.le (hr_pos p).le)
      have hDnorm_le : ∀ t₁ t₂, Dnorm.val t₁ t₂ ≤
          (((netDemand g).smul α hα_pos.le).add Drem).val t₁ t₂ := by
        intro t₁ t₂
        dsimp only [Dnorm, Dsym, netDemand, Drem]
        rw [Demand.smul_val, Demand.add_val, Demand.smul_val, demandOfUpper_val,
          demandOfUpper_val, demandOfUpper_val]
        split_ifs with hmem
        · let p : upperPairs k := ⟨(eT t₁, eT t₂), hmem⟩
          have h1 : W⁻¹ * upperWeights eT D p = x p / r p := by
            dsimp only [x, score]; field_simp [hW_pos.ne', (hr_pos p).ne']
          have h2 : x p / r p ≤ (α * GridVal (g p) + δcut) / r p :=
            div_le_div_of_nonneg_right (hg_ub p) (hr_pos p).le
          rw [h1]
          exact h2.trans_eq (by ring)
        · linarith
      have hDrem_cong : congestion G c T Drem ≤ (m : ℝ) * δcut := by
        -- Write `Drem` as finite sum over `S ⊆ upperPairs k` via induction on `S`!
        have hsum_le : ∀ S : Finset (upperPairs k),
            congestion G c T (demandOfUpper eT
              (fun p ↦ if p ∈ S then δcut / r p else 0)
              (fun p ↦ by
                split_ifs
                · exact div_nonneg hδcut_pos.le (hr_pos p).le
                · exact le_rfl)) ≤
            (S.card : ℝ) * δcut := by
          intro S
          induction S using Finset.induction_on with
          | empty =>
            have h0 : demandOfUpper eT (fun p ↦ if p ∈ (∅ : Finset (upperPairs k)) then
                δcut / r p else 0) (fun _ ↦ by simp) = Demand.zero T := by
              ext t₁ t₂; rw [demandOfUpper_val, Demand.zero_val]; simp
            rw [h0, congestion_zero]; simp
          | @insert p S hp ih =>
            let D_S := demandOfUpper eT (fun q ↦ if q ∈ S then δcut / r q else 0)
              (fun q ↦ by
                split_ifs
                · exact div_nonneg hδcut_pos.le (hr_pos q).le
                · exact le_rfl)
            let D_p := (unitD p).smul (δcut / r p) (div_nonneg hδcut_pos.le (hr_pos p).le)
            have hle_add : ∀ t₁ t₂,
                (demandOfUpper eT (fun q ↦ if q ∈ insert p S then δcut / r q else 0)
                  (fun q ↦ by
                    split_ifs
                    · exact div_nonneg hδcut_pos.le (hr_pos q).le
                    · exact le_rfl)).val t₁ t₂ ≤
                (D_S.add D_p).val t₁ t₂ := by
              intro t₁ t₂
              rw [Demand.add_val]
              have hDS_nn : 0 ≤ D_S.val t₁ t₂ := D_S.nonneg t₁ t₂
              have hDp_nn : 0 ≤ D_p.val t₁ t₂ := D_p.nonneg t₁ t₂
              rw [demandOfUpper_val]
              by_cases h1 : (eT t₁, eT t₂) ∈ upperPairs k
              · simp only [h1, ↓reduceDIte]
                by_cases h2 : (⟨(eT t₁, eT t₂), h1⟩ : upperPairs k) ∈ insert p S
                · simp only [h2, ↓reduceIte]
                  rcases mem_insert.mp h2 with hEq | hmem
                  · have hpair : t₁ = eT.symm p.1.1 ∧ t₂ = eT.symm p.1.2 := by
                      have hval : (eT t₁, eT t₂) = p.1 := congrArg Subtype.val hEq
                      exact ⟨(eT.eq_symm_apply).mpr (congrArg Prod.fst hval),
                        (eT.eq_symm_apply).mpr (congrArg Prod.snd hval)⟩
                    have hDp_val : D_p.val t₁ t₂ = δcut / r p := by
                      dsimp only [D_p, unitD]
                      rw [Demand.smul_val, hpair.1, hpair.2, Demand.single_val_self, mul_one]
                    rw [hEq, hDp_val]; linarith
                  · have hDS_val : D_S.val t₁ t₂ = δcut / r ⟨(eT t₁, eT t₂), h1⟩ := by
                      dsimp only [D_S]; rw [demandOfUpper_val]
                      simp only [h1, ↓reduceDIte, hmem, ↓reduceIte]
                    rw [hDS_val]; linarith
                · simp only [h2, ↓reduceIte]; linarith
              · simp only [h1, ↓reduceDIte]; linarith
            have h1 := congestion_mono
              (exists_multicommodityFlow_of_connected hconn hc T (D_S.add D_p)) hle_add
            have h2 := congestion_add_le
              (exists_multicommodityFlow_of_connected hconn hc T D_S)
              (exists_multicommodityFlow_of_connected hconn hc T D_p)
            have h3 : congestion G c T D_p = δcut := by
              dsimp only [D_p]
              rw [congestion_smul G c T (div_pos hδcut_pos (hr_pos p))]
              exact div_mul_cancel₀ δcut (hr_pos p).ne'
            rw [Finset.card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one]
            linarith
        have hEq_rem : Drem = demandOfUpper eT
            (fun p ↦ if p ∈ (Finset.univ : Finset (upperPairs k)) then δcut / r p else 0)
            (fun p ↦ by
              split_ifs
              · exact div_nonneg hδcut_pos.le (hr_pos p).le
              · exact le_rfl) := by
          ext t₁ t₂; dsimp only [Drem]; rw [demandOfUpper_val, demandOfUpper_val]; simp
        rw [hEq_rem]
        have hfin := hsum_le Finset.univ
        have hcard : (Finset.univ : Finset (upperPairs k)).card = m := by
          rw [card_univ, Fintype.card_coe, hm_eq]
        rwa [hcard] at hfin
      have hcong_Dnorm_ub : congestion G c T Dnorm ≤
          α * congestion G c T (netDemand g) + (m : ℝ) * δcut := by
        have h1 := congestion_mono (exists_multicommodityFlow_of_connected hconn hc T _) hDnorm_le
        have h2 := congestion_add_le
          (exists_multicommodityFlow_of_connected hconn hc T ((netDemand g).smul α hα_pos.le))
          (exists_multicommodityFlow_of_connected hconn hc T Drem)
        rw [congestion_smul G c T hα_pos] at h2
        linarith
      have hmd : (m : ℝ) * δcut = ε / 5 := by
        dsimp only [δcut]; field_simp [hm_posR.ne']
      have hnet_comb : congestion G c T (netDemand g) ≤
          ((1 + ε / 6) * q) * congestion H0 cH0 T' (Dnorm.pushforward φT) :=
        (hnet_lb g).trans (mul_le_mul_of_nonneg_left hH_net_le (by positivity))
      have hDnorm_final : congestion G c T Dnorm ≤
          ((1 + ε) * q) * congestion H0 cH0 T' (Dnorm.pushforward φT) := by
        have h1 : (1 - ε / 5) * congestion G c T Dnorm ≤
            α * ((1 + ε / 6) * q) * congestion H0 cH0 T' (Dnorm.pushforward φT) := by
          have hmul : α * congestion G c T (netDemand g) ≤
              α * (((1 + ε / 6) * q) * congestion H0 cH0 T' (Dnorm.pushforward φT)) :=
            mul_le_mul_of_nonneg_left hnet_comb hα_pos.le
          nlinarith [hDnorm_ge1, hcong_Dnorm_ub, hmd, hmul]
        have hfactor : α * (1 + ε / 6) ≤ (1 - ε / 5) * (1 + ε) := by
          dsimp only [α]; nlinarith
        have h1me_pos : 0 < 1 - ε / 5 := by linarith
        have hH_nn : 0 ≤ congestion H0 cH0 T' (Dnorm.pushforward φT) :=
          congestion_nonneg _ _ _ _
        have h2 : α * ((1 + ε / 6) * q) * congestion H0 cH0 T' (Dnorm.pushforward φT) ≤
            (1 - ε / 5) * (((1 + ε) * q) * congestion H0 cH0 T' (Dnorm.pushforward φT)) := by
          have hqH : 0 ≤ q * congestion H0 cH0 T' (Dnorm.pushforward φT) := mul_nonneg hq.le hH_nn
          nlinarith
        nlinarith
      -- Scale back by `W > 0`!
      have hG_scale : congestion G c T Dnorm = W⁻¹ * congestion G c T Dsym :=
        congestion_smul G c T (inv_pos.mpr hW_pos) Dsym
      have hpush_smul : Dnorm.pushforward φT =
          (Dsym.pushforward φT).smul W⁻¹ (inv_nonneg.mpr hW_pos.le) := by
        ext a b
        rw [Demand.smul_val, Demand.pushforward_val, Demand.pushforward_val, Finset.mul_sum]
        refine sum_congr rfl fun t₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine sum_congr rfl fun t₂ _ ↦ by
          dsimp only [Dnorm]
          rw [Demand.smul_val]
          split_ifs <;> ring
      have hH_scale : congestion H0 cH0 T' (Dnorm.pushforward φT) =
          W⁻¹ * congestion H0 cH0 T' (Dsym.pushforward φT) := by
        rw [hpush_smul]
        exact congestion_smul H0 cH0 T' (inv_pos.mpr hW_pos) (Dsym.pushforward φT)
      rw [hG_scale, hH_scale] at hDnorm_final
      have hWinv_pos : 0 < W⁻¹ := inv_pos.mpr hW_pos
      nlinarith
  -- Scale capacities of `H0` by `((1 + ε) * q)⁻¹` so `cong_G ≤ cong_H ≤ (1 + ε) * q * cong_G`,
  -- indexing vertices by `Fin (Fintype.card Pstar.clusters) : Type`:
  let scale : ℝ := ((1 + ε) * q)⁻¹
  have hscale_pos : 0 < scale := by positivity
  let Nv : ℕ := Fintype.card Pstar.clusters
  let eV : Pstar.clusters ≃ Fin Nv := Fintype.equivFin Pstar.clusters
  refine ⟨⟨Fin Nv, inferInstance, inferInstance,
    H0.comap eV.symm, fun e ↦ scale * cH0 (e.map eV.symm),
    fun e ↦ mul_nonneg hscale_pos.le (contractCap_nonneg G (fun u v huv ↦ (hc u v huv).le) φ _),
    fun t ↦ eV (φT t),
    fun t₁ t₂ h ↦ hφT_inj (eV.injective h),
    ?_⟩, ?_⟩
  · intro D
    let T_u : Finset (Fin Nv) := Finset.univ.image fun t : T ↦ eV (φT t)
    have hcong_iso :
        congestion (H0.comap eV.symm) (fun e ↦ scale * cH0 (e.map eV.symm)) T_u
          (D.pushforward fun t : T ↦ eV (φT t)) =
        congestion H0 (fun e ↦ scale * cH0 e) T' (D.pushforward φT) := by
      let toT' : T_u → T' := fun x ↦ ⟨eV.symm x.1, by
        obtain ⟨t, _, ht⟩ := mem_image.mp x.2
        rw [← ht, Equiv.symm_apply_apply]; exact mem_image_of_mem _ (mem_univ t)⟩
      have htoT'_bij : Function.Bijective toT' :=
        ⟨fun x y h ↦ Subtype.ext (eV.symm.injective (congrArg Subtype.val h)),
         fun ⟨y, hy⟩ ↦ by
           obtain ⟨t, _, rfl⟩ := mem_image.mp hy
           refine ⟨⟨eV (φT t), mem_image_of_mem _ (mem_univ t)⟩, ?_⟩
           apply Subtype.ext
           exact Equiv.symm_apply_apply eV (φT t)⟩
      let eT_u : T_u ≃ T' := Equiv.ofBijective toT' htoT'_bij
      have hval_u : ∀ x₁ x₂ : T_u,
          (D.pushforward fun t : T ↦ eV (φT t)).val x₁ x₂ =
          (D.pushforward φT).val (eT_u x₁) (eT_u x₂) := by
        intro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
        obtain ⟨t₁, _, rfl⟩ := mem_image.mp hx₁
        obtain ⟨t₂, _, rfl⟩ := mem_image.mp hx₂
        rw [Demand.pushforward_val_of_injective (fun a b h ↦ hφT_inj (eV.injective h))]
        have h1 : eT_u ⟨eV (φT t₁), mem_image_of_mem _ (mem_univ t₁)⟩ =
            ⟨φT t₁, mem_image_of_mem _ (mem_univ t₁)⟩ :=
          Subtype.ext (Equiv.symm_apply_apply eV (φT t₁))
        have h2 : eT_u ⟨eV (φT t₂), mem_image_of_mem _ (mem_univ t₂)⟩ =
            ⟨φT t₂, mem_image_of_mem _ (mem_univ t₂)⟩ :=
          Subtype.ext (Equiv.symm_apply_apply eV (φT t₂))
        rw [h1, h2, Demand.pushforward_val_of_injective hφT_inj]
      refine congestion_eq_of_iff fun lam ↦ ⟨?_, ?_⟩
      · rintro ⟨fl⟩
        refine ⟨⟨fun p u v ↦ fl.flow (eT_u.symm p.1, eT_u.symm p.2) (eV u) (eV v),
          fun p u v ↦ fl.flow_nonneg _ _ _,
          fun p u v hn ↦ fl.flow_zero_of_not_adj _ _ _ (by
            simpa [SimpleGraph.comap_adj, Equiv.symm_apply_apply] using hn),
          fun p v ↦ by
            have hcons := fl.conservation (eT_u.symm p.1, eT_u.symm p.2) (eV v)
            have hs1 : (∑ u : Pstar.clusters,
                fl.flow (eT_u.symm p.1, eT_u.symm p.2) (eV v) (eV u)) =
                ∑ u : Fin Nv, fl.flow (eT_u.symm p.1, eT_u.symm p.2) (eV v) u :=
              Fintype.sum_equiv eV _ _ fun _ ↦ rfl
            have hs2 : (∑ u : Pstar.clusters,
                fl.flow (eT_u.symm p.1, eT_u.symm p.2) (eV u) (eV v)) =
                ∑ u : Fin Nv, fl.flow (eT_u.symm p.1, eT_u.symm p.2) u (eV v) :=
              Fintype.sum_equiv eV _ _ fun _ ↦ rfl
            rw [hs1, hs2, hcons, hval_u, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            have hv1 : (eV v = (eT_u.symm p.1).1) ↔ (v = p.1.1) := by
              have he : eV.symm (eT_u.symm p.1).1 = p.1.1 :=
                congrArg Subtype.val (Equiv.apply_symm_apply eT_u p.1)
              constructor
              · intro h
                exact (Equiv.symm_apply_apply eV v).symm.trans ((congrArg eV.symm h).trans he)
              · intro h
                exact (congrArg eV (h.trans he.symm)).trans (Equiv.apply_symm_apply eV _)
            have hv2 : (eV v = (eT_u.symm p.2).1) ↔ (v = p.2.1) := by
              have he : eV.symm (eT_u.symm p.2).1 = p.2.1 :=
                congrArg Subtype.val (Equiv.apply_symm_apply eT_u p.2)
              constructor
              · intro h
                exact (Equiv.symm_apply_apply eV v).symm.trans ((congrArg eV.symm h).trans he)
              · intro h
                exact (congrArg eV (h.trans he.symm)).trans (Equiv.apply_symm_apply eV _)
            simp only [hv1, hv2],
          fun u v huv ↦ by
            have hsum : (∑ p : T' × T',
                (fl.flow (eT_u.symm p.1, eT_u.symm p.2) (eV u) (eV v) +
                 fl.flow (eT_u.symm p.1, eT_u.symm p.2) (eV v) (eV u))) =
                ∑ p : T_u × T_u, (fl.flow p (eV u) (eV v) + fl.flow p (eV v) (eV u)) :=
              Fintype.sum_equiv (Equiv.prodCongr eT_u.symm eT_u.symm) _ _ fun _ ↦ rfl
            rw [hsum]
            have hadj : (H0.comap eV.symm).Adj (eV u) (eV v) := by
              simpa [SimpleGraph.comap_adj, Equiv.symm_apply_apply] using huv
            have hcap := fl.capacity (eV u) (eV v) hadj
            simpa [Equiv.symm_apply_apply] using hcap,
          fl.lam_nonneg⟩⟩
      · rintro ⟨fl⟩
        refine ⟨⟨fun p u v ↦ fl.flow (eT_u p.1, eT_u p.2) (eV.symm u) (eV.symm v),
          fun p u v ↦ fl.flow_nonneg _ _ _,
          fun p u v hn ↦ fl.flow_zero_of_not_adj _ _ _ hn,
          fun p v ↦ by
            have hcons := fl.conservation (eT_u p.1, eT_u p.2) (eV.symm v)
            have hs1 : (∑ u : Fin Nv,
                fl.flow (eT_u p.1, eT_u p.2) (eV.symm v) (eV.symm u)) =
                ∑ u : Pstar.clusters, fl.flow (eT_u p.1, eT_u p.2) (eV.symm v) u :=
              Fintype.sum_equiv eV.symm _ _ fun _ ↦ rfl
            have hs2 : (∑ u : Fin Nv,
                fl.flow (eT_u p.1, eT_u p.2) (eV.symm u) (eV.symm v)) =
                ∑ u : Pstar.clusters, fl.flow (eT_u p.1, eT_u p.2) u (eV.symm v) :=
              Fintype.sum_equiv eV.symm _ _ fun _ ↦ rfl
            rw [hs1, hs2, hcons, hval_u]
            have hv1 : (eV.symm v = (eT_u p.1).1) ↔ (v = p.1.1) := eV.symm.injective.eq_iff
            have hv2 : (eV.symm v = (eT_u p.2).1) ↔ (v = p.2.1) := eV.symm.injective.eq_iff
            simp only [hv1, hv2],
          fun u v huv ↦ by
            have hsum : (∑ p : T_u × T_u,
                (fl.flow (eT_u p.1, eT_u p.2) (eV.symm u) (eV.symm v) +
                 fl.flow (eT_u p.1, eT_u p.2) (eV.symm v) (eV.symm u))) =
                ∑ p : T' × T',
                  (fl.flow p (eV.symm u) (eV.symm v) + fl.flow p (eV.symm v) (eV.symm u)) :=
              Fintype.sum_equiv (Equiv.prodCongr eT_u eT_u) _ _ fun _ ↦ rfl
            rw [hsum]
            simpa using fl.capacity (eV.symm u) (eV.symm v) huv,
          fl.lam_nonneg⟩⟩
    dsimp only
    change congestion G c T D ≤ congestion (H0.comap eV.symm)
        (fun e ↦ scale * cH0 (e.map eV.symm)) T_u (D.pushforward fun t : T ↦ eV (φT t)) ∧
      congestion (H0.comap eV.symm) (fun e ↦ scale * cH0 (e.map eV.symm)) T_u
        (D.pushforward fun t : T ↦ eV (φT t)) ≤ ((1 + ε) * q) * congestion G c T D
    rw [hcong_iso, congestion_scale_cap H0 cH0 T' (D.pushforward φT) hscale_pos]
    dsimp only [scale]
    rw [div_inv_eq_mul, mul_comm]
    have ⟨h1, h2⟩ := hH0_approx D
    exact ⟨h2, mul_le_mul_of_nonneg_left h1 (by positivity)⟩
  · change Fintype.card (Fin Nv) ≤ (f T.card) ^ ((L + 2) ^ m)
    rw [Fintype.card_fin]
    dsimp only [Nv]
    rw [Fintype.card_coe, ← TerminalPartition.size_eq_card]
    exact hPstar_size

/-- Elementary upper bound on the per-coordinate grid size `L + 2`. -/
private theorem net_grid_size_le {k : ℕ} {ε : ℝ} (hk : 2 ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let m := k * (k - 1) / 2
    let L := Nat.ceil (Real.log (5 * (m : ℝ) / ε) / Real.log (1 + ε / 5))
    ((L + 2 : ℕ) : ℝ) ≤ (15 + 12 * Real.logb 2 (k : ℝ)) / ε ^ 2 := by
  intro m L
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hm_le : (m : ℝ) ≤ (k : ℝ) ^ 2 / 2 := by
    have hnat : 2 * m ≤ k * k := by
      have h1 : 2 * m ≤ k * (k - 1) := Nat.mul_div_le _ 2
      have h2 : k * (k - 1) ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le k 1)
      omega
    have hR : 2 * (m : ℝ) ≤ (k : ℝ) * (k : ℝ) := by exact_mod_cast hnat
    nlinarith
  have hm1 : 1 ≤ m := by
    dsimp only [m]
    have : 2 ≤ k * (k - 1) := by
      have : 1 ≤ k - 1 := by omega
      nlinarith
    omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlogα_ge : ε / 6 ≤ Real.log (1 + ε / 5) := by
    have hpos : (0 : ℝ) < (1 + ε / 5)⁻¹ := by positivity
    have h1 := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_inv] at h1
    have h2 : ε / 6 ≤ 1 - (1 + ε / 5)⁻¹ := by
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith
    linarith
  have hlog2_lt : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hlog_inv_eps : Real.log (1 / ε) ≤ 1 / (2 * ε) := by
    have h1 : Real.log (1 / (2 * ε)) ≤ 1 / (2 * ε) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h2 : Real.log (1 / ε) = Real.log (1 / (2 * ε)) + Real.log 2 := by
      have heq : 1 / ε = (1 / (2 * ε)) * 2 := by field_simp [hε0.ne']
      conv_lhs => rw [heq]
      rw [Real.log_mul (by positivity) (by norm_num)]
    linarith
  have hlog_num : Real.log (5 * (m : ℝ) / ε) ≤
      3 / 2 + 2 * Real.logb 2 (k : ℝ) + 1 / (2 * ε) := by
    have hle1 : Real.log (5 * (m : ℝ) / ε) ≤ Real.log ((5 / 2) * (k : ℝ) ^ 2 * (1 / ε)) := by
      refine Real.log_le_log (by positivity) ?_
      have heq : (5 / 2 : ℝ) * (k : ℝ) ^ 2 * (1 / ε) = 5 * ((k : ℝ) ^ 2 / 2) / ε := by ring
      rw [heq]; gcongr
    have hsplit : Real.log ((5 / 2 : ℝ) * (k : ℝ) ^ 2 * (1 / ε)) =
        Real.log (5 / 2) + 2 * Real.log (k : ℝ) + Real.log (1 / ε) := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast; ring
    have h52 : Real.log (5 / 2 : ℝ) ≤ 3 / 2 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 2)]
    have hlogk_le : Real.log (k : ℝ) ≤ Real.logb 2 (k : ℝ) := by
      have hlogk_nn : 0 ≤ Real.log (k : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
      rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
      nlinarith [hlog2_lt, hlogk_nn]
    linarith
  have hL_lt : (L : ℝ) < Real.log (5 * (m : ℝ) / ε) / Real.log (1 + ε / 5) + 1 := by
    refine Nat.ceil_lt_add_one ?_
    refine div_nonneg ?_ (by linarith)
    refine Real.log_nonneg ?_
    rw [one_le_div hε0]
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    linarith
  have hdiv_le : Real.log (5 * (m : ℝ) / ε) / Real.log (1 + ε / 5) ≤
      (3 / 2 + 2 * Real.logb 2 (k : ℝ) + 1 / (2 * ε)) / (ε / 6) := by
    have hnum_nn : 0 ≤ 3 / 2 + 2 * Real.logb 2 (k : ℝ) + 1 / (2 * ε) := by
      have : 0 ≤ Real.logb 2 (k : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ k))
      positivity
    calc Real.log (5 * (m : ℝ) / ε) / Real.log (1 + ε / 5)
        ≤ (3 / 2 + 2 * Real.logb 2 (k : ℝ) + 1 / (2 * ε)) / Real.log (1 + ε / 5) :=
          div_le_div_of_nonneg_right hlog_num (by linarith)
      _ ≤ (3 / 2 + 2 * Real.logb 2 (k : ℝ) + 1 / (2 * ε)) / (ε / 6) :=
          div_le_div_of_nonneg_left hnum_nn (by positivity) hlogα_ge
  have hbound : ((L + 2 : ℕ) : ℝ) ≤
      3 + (3 / 2 + 2 * Real.logb 2 (k : ℝ) + 1 / (2 * ε)) / (ε / 6) := by
    push_cast; linarith
  have hlogb_nn : 0 ≤ Real.logb 2 (k : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ k))
  have halg : 3 + (3 / 2 + 2 * Real.logb 2 (k : ℝ) + 1 / (2 * ε)) / (ε / 6) ≤
      (15 + 12 * Real.logb 2 (k : ℝ)) / ε ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have heq : (3 + (3 / 2 + 2 * Real.logb 2 (k : ℝ) + 1 / (2 * ε)) / (ε / 6)) * ε ^ 2 =
        3 * ε ^ 2 + 9 * ε + 12 * ε * Real.logb 2 (k : ℝ) + 3 := by
      field_simp [hε0.ne']; ring
    rw [heq]
    nlinarith
  exact hbound.trans halg

/-- **Appendix A Proposition (`main.tex` lines 868–872, all `k ≥ 2`)**: if for every positive edge
length `ℓ` and every demand `D`, the `0EwSN_AGK` instance `(G, T, ℓ, D)` has a solution of size
`≤ f k` and cost `≤ q · ∑ c(e) · dist_ℓ(e)`, then for all `k ≥ 2` and `0 < ε ≤ 1` there exists a
quality-`(1 + ε) · q` flow sparsifier `H` for `(G, c)` w.r.t. `T` with
`|V(H)| ≤ (f k) ^ ⌊(6 · log₂ k / ε) ^ (k ^ 2)⌋`. -/
theorem appendix_a_proposition_all_k {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (hconn : G.Connected)
    (c : Sym2 V → ℝ) (hc : ∀ u v, G.Adj u v → 0 < c s(u, v))
    (T : Finset V) (hT2 : 2 ≤ T.card)
    (f : ℕ → ℕ) (hf1 : 1 ≤ f T.card) {q ε : ℝ} (hq : 0 < q) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hAGK : ∀ (ℓ : Sym2 V → ℝ), (∀ u v, G.Adj u v → 0 < ℓ s(u, v)) →
      ∀ D : Demand T, ∃ s : AGKZeroExtSolution G c ℓ T D,
        s.size ≤ f T.card ∧
        s.cost ≤ q * ∑ e ∈ G.edgeFinset, c e *
          Sym2.lift ⟨vertexDist G ℓ, vertexDist_comm⟩ e) :
    ∃ H : FlowSparsifier G c T ((1 + ε) * q),
      (H.numVerts : ℝ) ≤ (f T.card : ℝ) ^ ((6 * Real.logb 2 (T.card : ℝ) / ε) ^ (T.card ^ 2)) := by
  obtain ⟨H, hHsize⟩ := appendix_a_proposition_core G hconn c hc T hT2 f hq hε0 hε1 hAGK
  refine ⟨H, ?_⟩
  let m := T.card * (T.card - 1) / 2
  let L := Nat.ceil (Real.log (5 * (m : ℝ) / ε) / Real.log (1 + ε / 5))
  have hgrid := net_grid_size_le hT2 hε0 hε1
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 (T.card : ℝ) := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hT2)
  have hgrid_sq : ((L + 2 : ℕ) : ℝ) ≤ (6 * Real.logb 2 (T.card : ℝ) / ε) ^ 2 := by
    have hnum : 15 + 12 * Real.logb 2 (T.card : ℝ) ≤ 36 * (Real.logb 2 (T.card : ℝ)) ^ 2 := by
      nlinarith
    calc ((L + 2 : ℕ) : ℝ) ≤ (15 + 12 * Real.logb 2 (T.card : ℝ)) / ε ^ 2 := hgrid
      _ ≤ (36 * (Real.logb 2 (T.card : ℝ)) ^ 2) / ε ^ 2 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = (6 * Real.logb 2 (T.card : ℝ) / ε) ^ 2 := by ring
  have hbase_ge1 : (1 : ℝ) ≤ 6 * Real.logb 2 (T.card : ℝ) / ε := by
    rw [one_le_div hε0]; linarith
  have h2m_le : 2 * m ≤ T.card ^ 2 := by
    have h1 : 2 * m ≤ T.card * (T.card - 1) := Nat.mul_div_le _ 2
    have h2 : T.card * (T.card - 1) ≤ T.card * T.card := Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
    rw [sq]; omega
  have hexp_le : (((L + 2) ^ m : ℕ) : ℝ) ≤ (6 * Real.logb 2 (T.card : ℝ) / ε) ^ (T.card ^ 2) := by
    calc (((L + 2) ^ m : ℕ) : ℝ) = ((L + 2 : ℕ) : ℝ) ^ m := by push_cast; rfl
      _ ≤ ((6 * Real.logb 2 (T.card : ℝ) / ε) ^ 2) ^ m :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hgrid_sq m
      _ = (6 * Real.logb 2 (T.card : ℝ) / ε) ^ (2 * m) := (pow_mul _ 2 m).symm
      _ ≤ (6 * Real.logb 2 (T.card : ℝ) / ε) ^ (T.card ^ 2) := pow_le_pow_right₀ hbase_ge1 h2m_le
  have hf1R : (1 : ℝ) ≤ (f T.card : ℝ) := by exact_mod_cast hf1
  have hHsize' : H.numVerts ≤ (f T.card) ^ ((L + 2) ^ m) := hHsize
  calc (H.numVerts : ℝ) ≤ (((f T.card) ^ ((L + 2) ^ m) : ℕ) : ℝ) := by exact_mod_cast hHsize'
    _ = (f T.card : ℝ) ^ ((((L + 2) ^ m : ℕ) : ℝ)) := by
        rw [Nat.cast_pow, Real.rpow_natCast]
    _ ≤ (f T.card : ℝ) ^ ((6 * Real.logb 2 (T.card : ℝ) / ε) ^ (T.card ^ 2)) :=
        Real.rpow_le_rpow_of_exponent_le hf1R hexp_le

/-- **Appendix A Proposition (`main.tex` lines 868–872, literal paper bound for `k ≥ 2^14`)**:
under the exact `0EwSN_AGK` hypothesis, for every `T` with `|T| ≥ 2^14` and every `0 < ε ≤ 1`,
there exists a quality-`(1 + ε) · q` flow sparsifier `H` with
`|V(H)| ≤ (f k) ^ ((log₂ k / ε) ^ (k ^ 2))`. -/
theorem appendix_a_proposition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (hconn : G.Connected)
    (c : Sym2 V → ℝ) (hc : ∀ u v, G.Adj u v → 0 < c s(u, v))
    (T : Finset V) (hTk : 2 ^ 14 ≤ T.card)
    (f : ℕ → ℕ) (hf1 : 1 ≤ f T.card) {q ε : ℝ} (hq : 0 < q) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hAGK : ∀ (ℓ : Sym2 V → ℝ), (∀ u v, G.Adj u v → 0 < ℓ s(u, v)) →
      ∀ D : Demand T, ∃ s : AGKZeroExtSolution G c ℓ T D,
        s.size ≤ f T.card ∧
        s.cost ≤ q * ∑ e ∈ G.edgeFinset, c e *
          Sym2.lift ⟨vertexDist G ℓ, vertexDist_comm⟩ e) :
    ∃ H : FlowSparsifier G c T ((1 + ε) * q),
      (H.numVerts : ℝ) ≤ (f T.card : ℝ) ^ ((Real.logb 2 (T.card : ℝ) / ε) ^ (T.card ^ 2)) := by
  obtain ⟨H, hHsize⟩ := appendix_a_proposition_core G hconn c hc T (by omega) f hq hε0 hε1 hAGK
  refine ⟨H, ?_⟩
  let m := T.card * (T.card - 1) / 2
  let L := Nat.ceil (Real.log (5 * (m : ℝ) / ε) / Real.log (1 + ε / 5))
  have hgrid := net_grid_size_le (by omega : 2 ≤ T.card) hε0 hε1
  have hlog14 : (14 : ℝ) ≤ Real.logb 2 (T.card : ℝ) := by
    have h14 : (2 : ℝ) ^ (14 : ℝ) ≤ (T.card : ℝ) := by norm_num; exact hTk
    calc (14 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (14 : ℝ)) := by
          rw [Real.logb_rpow (by norm_num) (by norm_num)]
      _ ≤ Real.logb 2 (T.card : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) h14
  have hgrid_sq : ((L + 2 : ℕ) : ℝ) ≤ (Real.logb 2 (T.card : ℝ) / ε) ^ 2 := by
    have hnum : 15 + 12 * Real.logb 2 (T.card : ℝ) ≤ (Real.logb 2 (T.card : ℝ)) ^ 2 := by
      nlinarith
    calc ((L + 2 : ℕ) : ℝ) ≤ (15 + 12 * Real.logb 2 (T.card : ℝ)) / ε ^ 2 := hgrid
      _ ≤ (Real.logb 2 (T.card : ℝ)) ^ 2 / ε ^ 2 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = (Real.logb 2 (T.card : ℝ) / ε) ^ 2 := by ring
  have hbase_ge1 : (1 : ℝ) ≤ Real.logb 2 (T.card : ℝ) / ε := by
    rw [one_le_div hε0]; linarith
  have h2m_le : 2 * m ≤ T.card ^ 2 := by
    have h1 : 2 * m ≤ T.card * (T.card - 1) := Nat.mul_div_le _ 2
    have h2 : T.card * (T.card - 1) ≤ T.card * T.card := Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
    rw [sq]; omega
  have hexp_le : (((L + 2) ^ m : ℕ) : ℝ) ≤ (Real.logb 2 (T.card : ℝ) / ε) ^ (T.card ^ 2) := by
    calc (((L + 2) ^ m : ℕ) : ℝ) = ((L + 2 : ℕ) : ℝ) ^ m := by push_cast; rfl
      _ ≤ ((Real.logb 2 (T.card : ℝ) / ε) ^ 2) ^ m :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hgrid_sq m
      _ = (Real.logb 2 (T.card : ℝ) / ε) ^ (2 * m) := (pow_mul _ 2 m).symm
      _ ≤ (Real.logb 2 (T.card : ℝ) / ε) ^ (T.card ^ 2) := pow_le_pow_right₀ hbase_ge1 h2m_le
  have hf1R : (1 : ℝ) ≤ (f T.card : ℝ) := by exact_mod_cast hf1
  have hHsize' : H.numVerts ≤ (f T.card) ^ ((L + 2) ^ m) := hHsize
  calc (H.numVerts : ℝ) ≤ (((f T.card) ^ ((L + 2) ^ m) : ℕ) : ℝ) := by exact_mod_cast hHsize'
    _ = (f T.card : ℝ) ^ ((((L + 2) ^ m : ℕ) : ℝ)) := by
        rw [Nat.cast_pow, Real.rpow_natCast]
    _ ≤ (f T.card : ℝ) ^ ((Real.logb 2 (T.card : ℝ) / ε) ^ (T.card ^ 2)) :=
        Real.rpow_le_rpow_of_exponent_le hf1R hexp_le

/-- **Appendix A Corollary (`main.tex` lines 893–897, all `k ≥ 2`)**: if for every positive edge
length `ℓ` the `0EwSN` instance `(G, T, ℓ)` has a `SteinerSolution` of size `≤ f k` and cost
`≤ q · ∑ c(e) · dist_ℓ(e)`, then for all `k ≥ 2` and `0 < ε ≤ 1` there exists a
quality-`(1 + ε) · q` flow sparsifier `H` with
`|V(H)| ≤ (f k) ^ ((6 · log₂ k / ε) ^ (k ^ 2))`. -/
theorem appendix_a_corollary_all_k {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (hconn : G.Connected)
    (c : Sym2 V → ℝ) (hc_nn : ∀ e, 0 ≤ c e) (hc : ∀ u v, G.Adj u v → 0 < c s(u, v))
    (T : Finset V) (hT2 : 2 ≤ T.card)
    (f : ℕ → ℕ) (hf1 : 1 ≤ f T.card) {q ε : ℝ} (hq : 0 < q) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hSteiner : ∀ (ℓ : Sym2 V → ℝ) (hℓ : ∀ u v, G.Adj u v → 0 < ℓ s(u, v)),
      ∃ s : SteinerSolution (ZeroExtInstance.ofWeightedGraph ⟨G, ℓ, hℓ, hconn⟩ c hc_nn T),
        s.size ≤ f T.card ∧
        s.cost ≤ q * ∑ e ∈ G.edgeFinset, c e *
          Sym2.lift ⟨vertexDist G ℓ, vertexDist_comm⟩ e) :
    ∃ H : FlowSparsifier G c T ((1 + ε) * q),
      (H.numVerts : ℝ) ≤ (f T.card : ℝ) ^ ((6 * Real.logb 2 (T.card : ℝ) / ε) ^ (T.card ^ 2)) := by
  refine appendix_a_proposition_all_k G hconn c hc T hT2 f hf1 hq hε0 hε1 fun ℓ hℓ D ↦ ?_
  obtain ⟨s, hs_size, hs_cost⟩ := hSteiner ℓ hℓ
  refine ⟨s.toAGKZeroExtSolution D, ?_, ?_⟩
  · rw [SteinerSolution.toAGKZeroExtSolution_size]; exact hs_size
  · rw [SteinerSolution.toAGKZeroExtSolution_cost]; exact hs_cost

/-- **Appendix A Corollary (`main.tex` lines 893–897, literal paper bound for `k ≥ 2^14`)**:
under the exact `0EwSN` (`SteinerSolution`) hypothesis, for every `T` with `|T| ≥ 2^14` and every
`0 < ε ≤ 1`, there exists a quality-`(1 + ε) · q` flow sparsifier `H` with
`|V(H)| ≤ (f k) ^ ((log₂ k / ε) ^ (k ^ 2))`. -/
theorem appendix_a_corollary {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (hconn : G.Connected)
    (c : Sym2 V → ℝ) (hc_nn : ∀ e, 0 ≤ c e) (hc : ∀ u v, G.Adj u v → 0 < c s(u, v))
    (T : Finset V) (hTk : 2 ^ 14 ≤ T.card)
    (f : ℕ → ℕ) (hf1 : 1 ≤ f T.card) {q ε : ℝ} (hq : 0 < q) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hSteiner : ∀ (ℓ : Sym2 V → ℝ) (hℓ : ∀ u v, G.Adj u v → 0 < ℓ s(u, v)),
      ∃ s : SteinerSolution (ZeroExtInstance.ofWeightedGraph ⟨G, ℓ, hℓ, hconn⟩ c hc_nn T),
        s.size ≤ f T.card ∧
        s.cost ≤ q * ∑ e ∈ G.edgeFinset, c e *
          Sym2.lift ⟨vertexDist G ℓ, vertexDist_comm⟩ e) :
    ∃ H : FlowSparsifier G c T ((1 + ε) * q),
      (H.numVerts : ℝ) ≤ (f T.card : ℝ) ^ ((Real.logb 2 (T.card : ℝ) / ε) ^ (T.card ^ 2)) := by
  refine appendix_a_proposition G hconn c hc T hTk f hf1 hq hε0 hε1 fun ℓ hℓ D ↦ ?_
  obtain ⟨s, hs_size, hs_cost⟩ := hSteiner ℓ hℓ
  refine ⟨s.toAGKZeroExtSolution D, ?_, ?_⟩
  · rw [SteinerSolution.toAGKZeroExtSolution_size]; exact hs_size
  · rw [SteinerSolution.toAGKZeroExtSolution_cost]; exact hs_cost

/-- Unconditional non-degenerate joint-hypothesis non-vacuity witness for Appendix A: the complete
graph `K_3` on `Fin 3` with unit capacities, `T = univ` (`k = 3`), `f k = k`, `q = 1`, and
`ε = 1 / 2` satisfies all hypotheses of `appendix_a_corollary_all_k` simultaneously. -/
theorem appendix_a_nonvacuity_witness :
    ∃ H : FlowSparsifier (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) Finset.univ
        ((1 + (1 / 2 : ℝ)) * 1),
      (H.numVerts : ℝ) ≤ (3 : ℝ) ^ ((6 * Real.logb 2 (3 : ℝ) / (1 / 2 : ℝ)) ^ (3 ^ 2)) := by
  classical
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := SimpleGraph.connected_top
  have hT2 : 2 ≤ (Finset.univ : Finset (Fin 3)).card := by simp
  have hSteiner : ∀ (ℓ : Sym2 (Fin 3) → ℝ)
      (hℓ : ∀ u v, (⊤ : SimpleGraph (Fin 3)).Adj u v → 0 < ℓ s(u, v)),
      ∃ s : SteinerSolution (ZeroExtInstance.ofWeightedGraph
        ⟨⊤, ℓ, hℓ, hconn⟩ (fun _ ↦ 1) (fun _ ↦ zero_le_one) Finset.univ),
        s.size ≤ (Finset.univ : Finset (Fin 3)).card ∧
        s.cost ≤ (1 : ℝ) * ∑ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset, (1 : ℝ) *
          Sym2.lift ⟨vertexDist (⊤ : SimpleGraph (Fin 3)) ℓ, vertexDist_comm⟩ e := by
    intro ℓ hℓ
    let W : WeightedGraph (Fin 3) := ⟨⊤, ℓ, hℓ, hconn⟩
    let I := ZeroExtInstance.ofWeightedGraph W (fun _ ↦ 1) (fun _ ↦ zero_le_one) Finset.univ
    have hagree : ∀ t₁ t₂ : I.terminals,
        (SemiMetric.ofVertexDist W).dist (id t₁.1) (id t₂.1) = I.termMetric.dist t₁ t₂ :=
      fun _ _ ↦ by rfl
    let s := SteinerSolution.ofAssignment (I := I)
      id (fun _ _ _ _ h ↦ h) (SemiMetric.ofVertexDist W) hagree
    refine ⟨s, ?_, ?_⟩
    · exact (SteinerSolution.size_ofAssignment_le _ _ _ _).trans (by simp)
    · have hcost : s.cost = edgeCost I.graph I.edgeWeight
          ((SemiMetric.ofVertexDist W).pullback id) :=
        SteinerSolution.cost_ofAssignment id (fun _ _ _ _ h ↦ h) (SemiMetric.ofVertexDist W) hagree
      rw [hcost, one_mul]
      change edgeCost (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1)
        ((SemiMetric.ofVertexDist W).pullback id) ≤ _
      rw [edgeCost_eq_sum]
      exact le_of_eq (sum_congr rfl fun e _ ↦ by
        induction e using Sym2.ind with
        | _ u v => rfl)
  simpa using appendix_a_corollary_all_k (⊤ : SimpleGraph (Fin 3)) hconn (fun _ ↦ 1)
    (fun _ ↦ zero_le_one) (fun _ _ _ ↦ zero_lt_one) Finset.univ hT2 id (by simp)
    (q := 1) (ε := 1 / 2) zero_lt_one (by norm_num) (by norm_num) hSteiner

end AppendixA

end Papers.arxiv_2401_09585

