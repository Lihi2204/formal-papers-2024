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

public import Papers.arxiv_2401_09585.MulticommodityFlow
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Terminal Partitions, Graph Contractions, and Symmetrized Demands (Appendix A)

This module formalizes terminal-separating vertex partitions, graph contractions and common
refinements, monotonicity and scaling of multicommodity flow congestion under contraction, and
upper-triangular symmetrization of terminal demands for Appendix A of Yu Chen and Zihan Tan,
*Lower Bounds on $0$-Extension with Steiner Nodes* (`arXiv:2401.09585`).

## Main definitions

* `Papers.arxiv_2401_09585.TerminalPartition`: terminal-separating vertex partition of `V`.
* `Papers.arxiv_2401_09585.contractGraph`, `Papers.arxiv_2401_09585.contractCap`: graph and
  capacity contraction along a vertex map.
* `Papers.arxiv_2401_09585.upperPairs`, `Papers.arxiv_2401_09585.demandOfUpper`,
  `Papers.arxiv_2401_09585.upperWeights`: upper-triangular symmetrization of demands.

## Main results

* `Papers.arxiv_2401_09585.congestion_contract_le`: contraction never increases congestion.
* `Papers.arxiv_2401_09585.contractGraph_comp`, `Papers.arxiv_2401_09585.contractCap_comp`:
  functoriality of contraction under composition.
* `Papers.arxiv_2401_09585.congestion_eq_upperSymm`: congestion invariance under upper-triangular
  symmetrization of demands.
-/

public section

namespace Papers.arxiv_2401_09585

open Finset SimpleGraph

/-! ### Terminal Partitions, Contractions, and Common Refinement -/

section Contractions

/-- A partition `ℱ` of `V` into nonempty pairwise disjoint clusters separating distinct terminals
of `T ⊆ V`. -/
@[ext]
structure TerminalPartition {V : Type*} [Fintype V] (T : Finset V) where
  /-- The set of clusters. -/
  clusters : Finset (Finset V)
  /-- Every cluster is nonempty. -/
  nonempty_clusters : ∀ F ∈ clusters, F.Nonempty
  /-- Distinct clusters are pairwise disjoint. -/
  disjoint_clusters : ∀ ⦃F₁⦄, F₁ ∈ clusters → ∀ ⦃F₂⦄, F₂ ∈ clusters → F₁ ≠ F₂ → Disjoint F₁ F₂
  /-- Every vertex belongs to some cluster. -/
  cover : ∀ v : V, ∃ F ∈ clusters, v ∈ F
  /-- Distinct terminals belong to distinct clusters. -/
  sep_terminals : ∀ ⦃t₁ t₂ : V⦄, t₁ ∈ T → t₂ ∈ T → t₁ ≠ t₂ →
    ∀ F ∈ clusters, t₁ ∈ F → t₂ ∉ F

namespace TerminalPartition

variable {V : Type*} [Fintype V] {T : Finset V}

/-- The number of clusters `|ℱ|`. -/
def size (P : TerminalPartition T) : ℕ := P.clusters.card

/-- The size of a terminal partition equals the cardinality of its cluster set. -/
theorem size_eq_card (P : TerminalPartition T) : P.size = P.clusters.card := by rfl

/-- The unique cluster containing vertex `v`. -/
noncomputable def clusterOf (P : TerminalPartition T) (v : V) : P.clusters :=
  ⟨Classical.choose (P.cover v), (Classical.choose_spec (P.cover v)).1⟩

theorem mem_clusterOf (P : TerminalPartition T) (v : V) : v ∈ (P.clusterOf v).1 :=
  (Classical.choose_spec (P.cover v)).2

theorem clusterOf_eq_of_mem (P : TerminalPartition T) {v : V} {F : P.clusters} (hv : v ∈ F.1) :
    P.clusterOf v = F := by
  apply Subtype.ext
  by_contra hne
  exact Finset.disjoint_left.mp (P.disjoint_clusters (P.clusterOf v).2 F.2 hne)
    (P.mem_clusterOf v) hv

theorem clusterOf_injective_on_terminals (P : TerminalPartition T) :
    Function.Injective (fun t : T ↦ P.clusterOf t.1) := by
  intro t₁ t₂ hEq
  dsimp only at hEq
  by_contra hne
  have hval : t₁.1 ≠ t₂.1 := fun h ↦ hne (Subtype.ext h)
  have ht₂ : t₂.1 ∈ (P.clusterOf t₁.1).1 := hEq ▸ P.mem_clusterOf t₂.1
  exact P.sep_terminals t₁.2 t₂.2 hval _ (P.clusterOf t₁.1).2 (P.mem_clusterOf t₁.1) ht₂

/-- Build a `TerminalPartition` from any assignment `φ : V → W` injective on `T`. -/
def ofMap {W : Type*} [DecidableEq V] [DecidableEq W] (φ : V → W)
    (hinj : ∀ ⦃t₁ t₂ : V⦄, t₁ ∈ T → t₂ ∈ T → φ t₁ = φ t₂ → t₁ = t₂) :
    TerminalPartition T where
  clusters := (Finset.univ.image φ).image fun w ↦ Finset.univ.filter fun v ↦ φ v = w
  nonempty_clusters := by
    intro F hF
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hF
    obtain ⟨v, _, rfl⟩ := mem_image.mp hw
    exact ⟨v, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  disjoint_clusters := by
    intro F₁ hF₁ F₂ hF₂ hne
    obtain ⟨w₁, _, rfl⟩ := mem_image.mp hF₁
    obtain ⟨w₂, _, rfl⟩ := mem_image.mp hF₂
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have hw : w₁ = w₂ := (mem_filter.mp hv₁).2.symm.trans (mem_filter.mp hv₂).2
    exact hne (hw ▸ rfl)
  cover := fun v ↦ ⟨Finset.univ.filter fun u ↦ φ u = φ v,
    mem_image.mpr ⟨φ v, mem_image_of_mem _ (mem_univ v), rfl⟩,
    mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  sep_terminals := by
    intro t₁ t₂ ht₁ ht₂ hne F hF h1 h2
    obtain ⟨w, _, rfl⟩ := mem_image.mp hF
    exact hne (hinj ht₁ ht₂ ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm))

theorem size_ofMap_le {W : Type*} [Fintype W] [DecidableEq V] [DecidableEq W] (φ : V → W)
    (hinj : ∀ ⦃t₁ t₂ : V⦄, t₁ ∈ T → t₂ ∈ T → φ t₁ = φ t₂ → t₁ = t₂) :
    (ofMap (T := T) φ hinj).size ≤ Fintype.card W := by
  dsimp only [size, ofMap]
  exact card_image_le.trans (Finset.card_le_univ _)

/-- Common refinement of a nonempty finite family of terminal partitions. -/
noncomputable def commonRefinement {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq V]
    (P : ι → TerminalPartition T) : TerminalPartition T := by
  classical
  refine ofMap (fun v (i : ι) ↦ (P i).clusterOf v) ?_
  intro t₁ t₂ ht₁ ht₂ hEq
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hi := congrFun hEq i₀
  exact congrArg Subtype.val ((P i₀).clusterOf_injective_on_terminals
    (a₁ := ⟨t₁, ht₁⟩) (a₂ := ⟨t₂, ht₂⟩) hi)

theorem size_commonRefinement_le {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq V]
    (P : ι → TerminalPartition T) :
    (commonRefinement P).size ≤ ∏ i : ι, (P i).size := by
  classical
  have h1 := size_ofMap_le (T := T) (fun v (i : ι) ↦ (P i).clusterOf v) (by
    intro t₁ t₂ ht₁ ht₂ hEq
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact congrArg Subtype.val ((P i₀).clusterOf_injective_on_terminals
      (a₁ := ⟨t₁, ht₁⟩) (a₂ := ⟨t₂, ht₂⟩) (congrFun hEq i₀)))
  calc (commonRefinement P).size
      ≤ Fintype.card (∀ i : ι, (P i).clusters) := h1
    _ = ∏ i : ι, Fintype.card (P i).clusters := Fintype.card_pi
    _ = ∏ i : ι, (P i).size := by
        refine prod_congr rfl fun i _ ↦ by rw [Fintype.card_coe, size]

/-- Natural coarsening projection from `commonRefinement P` to each component partition `P i`. -/
noncomputable def refineProj {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq V]
    (P : ι → TerminalPartition T) (i : ι) (C : (commonRefinement P).clusters) : (P i).clusters :=
  (P i).clusterOf ((commonRefinement P).nonempty_clusters C.1 C.2).choose

theorem refineProj_clusterOf {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq V]
    (P : ι → TerminalPartition T) (i : ι) (v : V) :
    refineProj P i ((commonRefinement P).clusterOf v) = (P i).clusterOf v := by
  classical
  dsimp only [refineProj]
  set C := (commonRefinement P).clusterOf v
  set u := ((commonRefinement P).nonempty_clusters C.1 C.2).choose
  have hu : u ∈ C.1 := ((commonRefinement P).nonempty_clusters C.1 C.2).choose_spec
  have hv : v ∈ C.1 := (commonRefinement P).mem_clusterOf v
  have hCmem : C.1 ∈ (commonRefinement P).clusters := C.2
  dsimp only [commonRefinement, ofMap] at hCmem
  obtain ⟨w, _, hCeq⟩ := mem_image.mp hCmem
  rw [← hCeq] at hu hv
  have hEq := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
  exact congrFun hEq i

end TerminalPartition

/-- Contraction of a simple graph `G` along a vertex map `φ : V → W`. -/
def contractGraph {V W : Type*} (G : SimpleGraph V) (φ : V → W) : SimpleGraph W where
  Adj a b := a ≠ b ∧ ∃ u v : V, φ u = a ∧ φ v = b ∧ G.Adj u v
  symm := ⟨fun _ _ ⟨hne, u, v, hu, hv, hadj⟩ ↦ ⟨hne.symm, v, u, hv, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `contractGraph G φ`. -/
theorem contractGraph_adj {V W : Type*} (G : SimpleGraph V) (φ : V → W) (a b : W) :
    (contractGraph G φ).Adj a b ↔ a ≠ b ∧ ∃ u v : V, φ u = a ∧ φ v = b ∧ G.Adj u v := by
  rfl

/-- Edge capacity on the contracted graph `contractGraph G φ`, summing capacities of all edges of
`G` crossing between the two fibers. -/
noncomputable def contractCap {V W : Type*} [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ)
    (φ : V → W) : Sym2 W → ℝ := by
  classical
  refine Sym2.lift ⟨fun a b ↦ if a = b then 0 else
    ∑ e ∈ G.edgeFinset.filter (fun e ↦ ∃ u v : V, φ u = a ∧ φ v = b ∧ e = s(u, v)), c e, ?_⟩
  intro a b
  by_cases hEq : a = b
  · subst hEq; simp
  · simp only [hEq, Ne.symm hEq, ↓reduceIte]
    congr 1
    ext e
    simp only [mem_filter]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨u, v, hu, hv, rfl⟩; exact ⟨v, u, hv, hu, Sym2.eq_swap⟩
    · rintro ⟨u, v, hu, hv, rfl⟩; exact ⟨v, u, hv, hu, Sym2.eq_swap⟩

/-- Explicit edge-capacity formula on `contractGraph G φ` for distinct fibers `a ≠ b`. -/
theorem contractCap_eq {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [Fintype G.edgeSet] (c : Sym2 V → ℝ) (φ : V → W) {a b : W} (hab : a ≠ b) :
    contractCap G c φ s(a, b) =
      ∑ e ∈ G.edgeFinset.filter (fun e ↦ ∃ u v : V, φ u = a ∧ φ v = b ∧ e = s(u, v)), c e := by
  classical
  dsimp only [contractCap]
  rw [Sym2.lift_mk]
  dsimp only
  rw [ite_eq_right (fun h ↦ absurd h hab)]
  congr 1; ext e; simp [SimpleGraph.mem_edgeFinset]

theorem contractCap_nonneg {V W : Type*} [Fintype V] (G : SimpleGraph V) {c : Sym2 V → ℝ}
    (hc : ∀ u v, G.Adj u v → 0 ≤ c s(u, v)) (φ : V → W) (e : Sym2 W) :
    0 ≤ contractCap G c φ e := by
  classical
  induction e using Sym2.ind with
  | _ a b =>
    dsimp only [contractCap]
    rw [Sym2.lift_mk]
    dsimp only
    split_ifs with hEq
    · exact le_rfl
    · refine sum_nonneg fun e' he' ↦ ?_
      obtain ⟨heG, u, v, _, _, rfl⟩ := mem_filter.mp he'
      exact hc u v (SimpleGraph.mem_edgeFinset.mp heG)

/-- Pushing forward a multicommodity flow along a contraction `φ : V → W`
never increases congestion: `cong_{G / φ}(D) ≤ cong_G(D)`. -/
theorem congestion_contract_le {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {c : Sym2 V → ℝ} {T : Finset V}
    (φ : V → W)
    (D : Demand T) (hfeas : ∃ lam, Nonempty (MulticommodityFlow G c T D lam)) :
    congestion (contractGraph G φ) (contractCap G c φ)
      (Finset.univ.image (fun t : T ↦ φ t.1)) (D.pushforward (fun t : T ↦ φ t.1)) ≤
      congestion G c T D := by
  classical
  let φT : T → W := fun t ↦ φ t.1
  let T' : Finset W := Finset.univ.image φT
  refine le_congestion_of_forall hfeas fun lam ⟨f⟩ ↦ ?_
  let f' : T' × T' → W → W → ℝ := fun q a b ↦
    if a = b then 0 else
      ∑ t₁ : T, ∑ t₂ : T, if φT t₁ = q.1.1 ∧ φT t₂ = q.2.1 then
        ∑ u ∈ Finset.univ.filter (fun u : V ↦ φ u = a),
          ∑ v ∈ Finset.univ.filter (fun v : V ↦ φ v = b), f.flow (t₁, t₂) u v
      else 0
  have hf'_nn : ∀ q a b, 0 ≤ f' q a b := fun q a b ↦ by
    dsimp only [f']
    split_ifs
    · exact le_rfl
    · refine sum_nonneg fun t₁ _ ↦ sum_nonneg fun t₂ _ ↦ ?_
      split_ifs
      · exact sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ f.flow_nonneg _ u v
      · exact le_rfl
  have hf'_zero : ∀ q a b, ¬ (contractGraph G φ).Adj a b → f' q a b = 0 := by
    intro q a b hna
    dsimp only [f']
    split_ifs with hab
    · rfl
    · refine sum_eq_zero fun t₁ _ ↦ sum_eq_zero fun t₂ _ ↦ ?_
      split_ifs
      · refine sum_eq_zero fun u hu ↦ sum_eq_zero fun v hv ↦ ?_
        have hnaG : ¬ G.Adj u v := fun hadj ↦
          hna ⟨hab, u, v, (mem_filter.mp hu).2, (mem_filter.mp hv).2, hadj⟩
        exact f.flow_zero_of_not_adj _ u v hnaG
      · rfl
  have hf'_cons : ∀ (q : T' × T') (a : W),
      (∑ b : W, f' q a b) - (∑ b : W, f' q b a) =
        (if a = q.1.1 then (D.pushforward φT).val q.1 q.2 else 0) -
        (if a = q.2.1 then (D.pushforward φT).val q.1 q.2 else 0) := by
    intro q a
    have hout : (∑ b : W, f' q a b) =
        ∑ t₁ : T, ∑ t₂ : T, if φT t₁ = q.1.1 ∧ φT t₂ = q.2.1 then
          ∑ u ∈ Finset.univ.filter (fun u : V ↦ φ u = a),
            ∑ v ∈ Finset.univ.filter (fun v : V ↦ φ v ≠ a), f.flow (t₁, t₂) u v
        else 0 := by
      dsimp only [f']
      have hdrop : (∑ b : W, if a = b then (0 : ℝ) else
          ∑ t₁ : T, ∑ t₂ : T, if φT t₁ = q.1.1 ∧ φT t₂ = q.2.1 then
            ∑ u ∈ Finset.univ.filter (fun u : V ↦ φ u = a),
              ∑ v ∈ Finset.univ.filter (fun v : V ↦ φ v = b), f.flow (t₁, t₂) u v
          else 0) =
        ∑ b ∈ Finset.univ.filter (fun b : W ↦ b ≠ a),
          ∑ t₁ : T, ∑ t₂ : T, if φT t₁ = q.1.1 ∧ φT t₂ = q.2.1 then
            ∑ u ∈ Finset.univ.filter (fun u : V ↦ φ u = a),
              ∑ v ∈ Finset.univ.filter (fun v : V ↦ φ v = b), f.flow (t₁, t₂) u v
          else 0 := by
        rw [Finset.sum_filter]
        refine sum_congr rfl fun b _ ↦ ?_
        by_cases h : b = a
        · simp [h]
        · have h' : a ≠ b := Ne.symm h
          simp [h, h']
      rw [hdrop, Finset.sum_comm]
      refine sum_congr rfl fun t₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun t₂ _ ↦ ?_
      split_ifs with hEq
      · rw [Finset.sum_comm]
        refine sum_congr rfl fun u _ ↦ ?_
        have hfib : (∑ b ∈ Finset.univ.filter (fun b : W ↦ b ≠ a),
            ∑ v ∈ Finset.univ.filter (fun v : V ↦ φ v = b), f.flow (t₁, t₂) u v) =
            ∑ v ∈ Finset.univ.filter (fun v : V ↦ φ v ≠ a), f.flow (t₁, t₂) u v := by
          rw [← Finset.sum_biUnion]
          · congr 1; ext v; simp
          · intro b₁ _ b₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro v hv₁ hv₂
            exact hne ((mem_filter.mp hv₁).2.symm.trans (mem_filter.mp hv₂).2)
        exact hfib
      · simp
    have hin : (∑ b : W, f' q b a) =
        ∑ t₁ : T, ∑ t₂ : T, if φT t₁ = q.1.1 ∧ φT t₂ = q.2.1 then
          ∑ u ∈ Finset.univ.filter (fun u : V ↦ φ u = a),
            ∑ v ∈ Finset.univ.filter (fun v : V ↦ φ v ≠ a), f.flow (t₁, t₂) v u
        else 0 := by
      dsimp only [f']
      have hdrop : (∑ b : W, if b = a then (0 : ℝ) else
          ∑ t₁ : T, ∑ t₂ : T, if φT t₁ = q.1.1 ∧ φT t₂ = q.2.1 then
            ∑ v ∈ Finset.univ.filter (fun v : V ↦ φ v = b),
              ∑ u ∈ Finset.univ.filter (fun u : V ↦ φ u = a), f.flow (t₁, t₂) v u
          else 0) =
        ∑ b ∈ Finset.univ.filter (fun b : W ↦ b ≠ a),
          ∑ t₁ : T, ∑ t₂ : T, if φT t₁ = q.1.1 ∧ φT t₂ = q.2.1 then
            ∑ u ∈ Finset.univ.filter (fun u : V ↦ φ u = a),
              ∑ v ∈ Finset.univ.filter (fun v : V ↦ φ v = b), f.flow (t₁, t₂) v u
          else 0 := by
        rw [Finset.sum_filter]
        refine sum_congr rfl fun b _ ↦ ?_
        by_cases h : b = a
        · simp [h]
        · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]
          refine sum_congr rfl fun t₁ _ ↦ sum_congr rfl fun t₂ _ ↦ ?_
          split_ifs
          · exact Finset.sum_comm
          · rfl
      rw [hdrop, Finset.sum_comm]
      refine sum_congr rfl fun t₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun t₂ _ ↦ ?_
      split_ifs with hEq
      · rw [Finset.sum_comm]
        refine sum_congr rfl fun u _ ↦ ?_
        have hfib : (∑ b ∈ Finset.univ.filter (fun b : W ↦ b ≠ a),
            ∑ v ∈ Finset.univ.filter (fun v : V ↦ φ v = b), f.flow (t₁, t₂) v u) =
            ∑ v ∈ Finset.univ.filter (fun v : V ↦ φ v ≠ a), f.flow (t₁, t₂) v u := by
          rw [← Finset.sum_biUnion]
          · congr 1; ext v; simp
          · intro b₁ _ b₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro v hv₁ hv₂
            exact hne ((mem_filter.mp hv₁).2.symm.trans (mem_filter.mp hv₂).2)
        exact hfib
      · simp
    rw [hout, hin, ← Finset.sum_sub_distrib]
    have hdiff_comm : ∀ t₁ t₂ : T,
        (∑ u ∈ Finset.univ.filter (fun u : V ↦ φ u = a),
          ∑ v ∈ Finset.univ.filter (fun v : V ↦ φ v ≠ a), f.flow (t₁, t₂) u v) -
        (∑ u ∈ Finset.univ.filter (fun u : V ↦ φ u = a),
          ∑ v ∈ Finset.univ.filter (fun v : V ↦ φ v ≠ a), f.flow (t₁, t₂) v u) =
        (if φT t₁ = a then D.val t₁ t₂ else 0) - (if φT t₂ = a then D.val t₁ t₂ else 0) := by
      intro t₁ t₂
      -- Add back the internal `(φ u = a, φ v = a)` flow which cancels between out and in!
      have hint :
          (∑ u ∈ Finset.univ.filter (fun u : V ↦ φ u = a),
            ∑ v ∈ Finset.univ.filter (fun v : V ↦ φ v = a), f.flow (t₁, t₂) u v) =
          (∑ u ∈ Finset.univ.filter (fun u : V ↦ φ u = a),
            ∑ v ∈ Finset.univ.filter (fun v : V ↦ φ v = a), f.flow (t₁, t₂) v u) :=
        Finset.sum_comm
      have hsplit_out :
          ∑ u ∈ Finset.univ.filter (fun u : V ↦ φ u = a), ∑ v : V, f.flow (t₁, t₂) u v =
            (∑ u ∈ Finset.univ.filter (fun u : V ↦ φ u = a),
              ∑ v ∈ Finset.univ.filter (fun v : V ↦ φ v = a), f.flow (t₁, t₂) u v) +
            (∑ u ∈ Finset.univ.filter (fun u : V ↦ φ u = a),
              ∑ v ∈ Finset.univ.filter (fun v : V ↦ φ v ≠ a), f.flow (t₁, t₂) u v) := by
        rw [← Finset.sum_add_distrib]
        refine sum_congr rfl fun u _ ↦ (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      have hsplit_in :
          ∑ u ∈ Finset.univ.filter (fun u : V ↦ φ u = a), ∑ v : V, f.flow (t₁, t₂) v u =
            (∑ u ∈ Finset.univ.filter (fun u : V ↦ φ u = a),
              ∑ v ∈ Finset.univ.filter (fun v : V ↦ φ v = a), f.flow (t₁, t₂) v u) +
            (∑ u ∈ Finset.univ.filter (fun u : V ↦ φ u = a),
              ∑ v ∈ Finset.univ.filter (fun v : V ↦ φ v ≠ a), f.flow (t₁, t₂) v u) := by
        rw [← Finset.sum_add_distrib]
        refine sum_congr rfl fun u _ ↦ (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      have hcons_sum :
          (∑ u ∈ Finset.univ.filter (fun u : V ↦ φ u = a), ∑ v : V, f.flow (t₁, t₂) u v) -
          (∑ u ∈ Finset.univ.filter (fun u : V ↦ φ u = a), ∑ v : V, f.flow (t₁, t₂) v u) =
          (if φT t₁ = a then D.val t₁ t₂ else 0) - (if φT t₂ = a then D.val t₁ t₂ else 0) := by
        rw [← Finset.sum_sub_distrib]
        simp_rw [f.conservation (t₁, t₂), Finset.sum_sub_distrib]
        have hs1 : (∑ u ∈ Finset.univ.filter (fun u : V ↦ φ u = a),
            if u = t₁.1 then D.val t₁ t₂ else 0) = if φT t₁ = a then D.val t₁ t₂ else 0 := by
          rw [Finset.sum_ite_eq']
          simp [φT]
        have hs2 : (∑ u ∈ Finset.univ.filter (fun u : V ↦ φ u = a),
            if u = t₂.1 then D.val t₁ t₂ else 0) = if φT t₂ = a then D.val t₁ t₂ else 0 := by
          rw [Finset.sum_ite_eq']
          simp [φT]
        rw [hs1, hs2]
      linarith
    have hstep :
        ∑ t₁ : T, ((∑ t₂ : T, if φT t₁ = q.1.1 ∧ φT t₂ = q.2.1 then
            ∑ u ∈ Finset.univ.filter (fun u : V ↦ φ u = a),
              ∑ v ∈ Finset.univ.filter (fun v : V ↦ φ v ≠ a), f.flow (t₁, t₂) u v
          else 0) -
          (∑ t₂ : T, if φT t₁ = q.1.1 ∧ φT t₂ = q.2.1 then
            ∑ u ∈ Finset.univ.filter (fun u : V ↦ φ u = a),
              ∑ v ∈ Finset.univ.filter (fun v : V ↦ φ v ≠ a), f.flow (t₁, t₂) v u
          else 0)) =
        ∑ t₁ : T, ∑ t₂ : T, if φT t₁ = q.1.1 ∧ φT t₂ = q.2.1 then
          (if a = q.1.1 then D.val t₁ t₂ else 0) - (if a = q.2.1 then D.val t₁ t₂ else 0)
        else 0 := by
      refine sum_congr rfl fun t₁ _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine sum_congr rfl fun t₂ _ ↦ ?_
      by_cases hEq : φT t₁ = q.1.1 ∧ φT t₂ = q.2.1
      · simp only [hEq, and_self, ↓reduceIte]
        rw [hdiff_comm t₁ t₂, hEq.1, hEq.2]
        simp only [eq_comm (a := q.1.1), eq_comm (a := q.2.1)]
      · simp [hEq]
    rw [hstep, Demand.pushforward_val]
    have hsplit : (∑ t₁ : T, ∑ t₂ : T, if φT t₁ = q.1.1 ∧ φT t₂ = q.2.1 then
        (if a = q.1.1 then D.val t₁ t₂ else 0) - (if a = q.2.1 then D.val t₁ t₂ else 0) else 0) =
      (∑ t₁ : T, ∑ t₂ : T, if φT t₁ = q.1.1 ∧ φT t₂ = q.2.1 then
        (if a = q.1.1 then D.val t₁ t₂ else 0) else 0) -
      (∑ t₁ : T, ∑ t₂ : T, if φT t₁ = q.1.1 ∧ φT t₂ = q.2.1 then
        (if a = q.2.1 then D.val t₁ t₂ else 0) else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine sum_congr rfl fun t₁ _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine sum_congr rfl fun t₂ _ ↦ by split_ifs <;> ring
    rw [hsplit]
    congr 1
    · by_cases h1 : a = q.1.1 <;> simp [h1]
    · by_cases h2 : a = q.2.1 <;> simp [h2]
  have hf'_cap : ∀ a b : W, (contractGraph G φ).Adj a b →
      ∑ q : T' × T', (f' q a b + f' q b a) ≤ lam * contractCap G c φ s(a, b) := by
    intro a b hab
    have hne : a ≠ b := hab.1
    rw [contractCap_eq G c φ hne]
    -- Collapse the sum over `q : T' × T'` to a single sum over `(t₁, t₂) : T × T`:
    have hsum_q :
        ∑ q : T' × T', (f' q a b + f' q b a) =
          ∑ u ∈ Finset.univ.filter (fun u : V ↦ φ u = a),
            ∑ v ∈ Finset.univ.filter (fun v : V ↦ φ v = b),
              ∑ p : T × T, (f.flow p u v + f.flow p v u) := by
      have h1 : ∀ q : T' × T', f' q a b =
          ∑ p : T × T, if φT p.1 = q.1.1 ∧ φT p.2 = q.2.1 then
            ∑ u ∈ Finset.univ.filter (fun u : V ↦ φ u = a),
              ∑ v ∈ Finset.univ.filter (fun v : V ↦ φ v = b), f.flow p u v
          else 0 := by
        intro q; dsimp only [f']
        rw [ite_eq_right (fun h ↦ absurd h hne), Fintype.sum_prod_type]
      have h2 : ∀ q : T' × T', f' q b a =
          ∑ p : T × T, if φT p.1 = q.1.1 ∧ φT p.2 = q.2.1 then
            ∑ u ∈ Finset.univ.filter (fun u : V ↦ φ u = a),
              ∑ v ∈ Finset.univ.filter (fun v : V ↦ φ v = b), f.flow p v u
          else 0 := by
        intro q; dsimp only [f']
        rw [ite_eq_right (fun h ↦ absurd h hne.symm), Fintype.sum_prod_type]
        refine sum_congr rfl fun t₁ _ ↦ sum_congr rfl fun t₂ _ ↦ ?_
        split_ifs
        · exact Finset.sum_comm
        · rfl
      simp_rw [h1, h2, ← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      have hinner : ∀ p : T × T,
          (∑ q : T' × T',
            ((if φT p.1 = q.1.1 ∧ φT p.2 = q.2.1 then
                ∑ u ∈ Finset.univ.filter (fun u : V ↦ φ u = a),
                  ∑ v ∈ Finset.univ.filter (fun v : V ↦ φ v = b), f.flow p u v
              else 0) +
             (if φT p.1 = q.1.1 ∧ φT p.2 = q.2.1 then
                ∑ u ∈ Finset.univ.filter (fun u : V ↦ φ u = a),
                  ∑ v ∈ Finset.univ.filter (fun v : V ↦ φ v = b), f.flow p v u
              else 0))) =
          ∑ u ∈ Finset.univ.filter (fun u : V ↦ φ u = a),
            ∑ v ∈ Finset.univ.filter (fun v : V ↦ φ v = b),
              (f.flow p u v + f.flow p v u) := by
        intro p
        let q₀ : T' × T' := (⟨φT p.1, mem_image_of_mem _ (mem_univ p.1)⟩,
          ⟨φT p.2, mem_image_of_mem _ (mem_univ p.2)⟩)
        rw [Finset.sum_eq_single q₀]
        · simp only [q₀, and_self, ↓reduceIte, ← Finset.sum_add_distrib]
        · intro q _ hq
          have hnot : ¬ (φT p.1 = q.1.1 ∧ φT p.2 = q.2.1) := fun h ↦
            hq (Prod.ext (Subtype.ext h.1.symm) (Subtype.ext h.2.symm))
          simp [hnot]
        · intro h; exact absurd (mem_univ q₀) h
      simp_rw [hinner]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun u _ ↦ Finset.sum_comm
    rw [hsum_q, Finset.mul_sum]
    have hfilt_uv :
        ∑ u ∈ Finset.univ.filter (fun u : V ↦ φ u = a),
          ∑ v ∈ Finset.univ.filter (fun v : V ↦ φ v = b),
            ∑ p : T × T, (f.flow p u v + f.flow p v u) =
        ∑ q ∈ (Finset.univ : Finset (V × V)).filter (fun q ↦ φ q.1 = a ∧ φ q.2 = b ∧ G.Adj q.1 q.2),
          ∑ p : T × T, (f.flow p q.1 q.2 + f.flow p q.2 q.1) := by
      have h1 : (∑ u ∈ Finset.univ.filter (fun u : V ↦ φ u = a),
          ∑ v ∈ Finset.univ.filter (fun v : V ↦ φ v = b),
            ∑ p : T × T, (f.flow p u v + f.flow p v u)) =
          ∑ q ∈ (Finset.univ : Finset (V × V)).filter (fun q ↦ φ q.1 = a ∧ φ q.2 = b),
            ∑ p : T × T, (f.flow p q.1 q.2 + f.flow p q.2 q.1) := by
        rw [Finset.sum_filter (s := (Finset.univ : Finset (V × V)))
          (p := fun q : V × V ↦ φ q.1 = a ∧ φ q.2 = b), Fintype.sum_prod_type]
        simp_rw [Finset.sum_filter]
        refine sum_congr rfl fun u _ ↦ ?_
        by_cases hu : φ u = a <;> simp [hu]
      rw [h1]
      symm
      refine Finset.sum_subset (fun q hq ↦ by
        obtain ⟨_, ha', hb', _⟩ := mem_filter.mp hq
        exact mem_filter.mpr ⟨mem_univ _, ha', hb'⟩) fun q hq hnot ↦ ?_
      have hna : ¬ G.Adj q.1 q.2 := by
        obtain ⟨_, ha', hb'⟩ := mem_filter.mp hq
        intro hadj; exact hnot (mem_filter.mpr ⟨mem_univ _, ha', hb', hadj⟩)
      refine sum_eq_zero fun p _ ↦ ?_
      rw [f.flow_zero_of_not_adj p q.1 q.2 hna,
        f.flow_zero_of_not_adj p q.2 q.1 (fun h ↦ hna h.symm), add_zero]
    rw [hfilt_uv]
    calc ∑ q ∈ (Finset.univ : Finset (V × V)).filter
            (fun q ↦ φ q.1 = a ∧ φ q.2 = b ∧ G.Adj q.1 q.2),
            ∑ p : T × T, (f.flow p q.1 q.2 + f.flow p q.2 q.1)
        ≤ ∑ q ∈ (Finset.univ : Finset (V × V)).filter
            (fun q ↦ φ q.1 = a ∧ φ q.2 = b ∧ G.Adj q.1 q.2),
            lam * c s(q.1, q.2) :=
          sum_le_sum fun q hq ↦ f.capacity q.1 q.2 (mem_filter.mp hq).2.2.2
      _ = ∑ e ∈ G.edgeFinset.filter (fun e ↦ ∃ u v : V, φ u = a ∧ φ v = b ∧ e = s(u, v)),
            lam * c e := by
          refine Finset.sum_bij (fun q _ ↦ s(q.1, q.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
          · intro q hq
            obtain ⟨_, ha', hb', hadj⟩ := mem_filter.mp hq
            exact mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, q.1, q.2, ha', hb', rfl⟩
          · intro q₁ hq₁ q₂ hq₂ hEq
            obtain ⟨_, ha1, hb1, _⟩ := mem_filter.mp hq₁
            obtain ⟨_, ha2, hb2, _⟩ := mem_filter.mp hq₂
            rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Prod.ext h1 h2
            · exact absurd (ha1.symm.trans (h1 ▸ hb2)) hne
          · intro e he
            obtain ⟨heG, u, v, hu, hv, rfl⟩ := mem_filter.mp he
            exact ⟨(u, v), mem_filter.mpr ⟨mem_univ _, hu, hv, SimpleGraph.mem_edgeFinset.mp heG⟩,
              rfl⟩
      _ = _ := Finset.sum_congr (by ext e; simp) fun _ _ ↦ rfl
  exact congestion_le_of_flow ⟨f', hf'_nn, hf'_zero, hf'_cons, hf'_cap, f.lam_nonneg⟩

/-- If `φ : V → W` and `ψ : W → Z` satisfy `ψ ∘ φ = χ`, then contracting `G` along `φ` and then
along `ψ` gives the exact same contracted graph and capacities as contracting along `χ` directly
(provided `G` edges inside a `φ`-fiber map to self-loops under `χ`, which is automatic!). -/
theorem contractGraph_comp {V W Z : Type*} (G : SimpleGraph V) (φ : V → W) (ψ : W → Z) :
    contractGraph (contractGraph G φ) ψ = contractGraph G (ψ ∘ φ) := by
  ext z₁ z₂
  constructor
  · rintro ⟨hne, w₁, w₂, hw₁, hw₂, _, u, v, hu, hv, hadj⟩
    exact ⟨hne, u, v, by simp [hu, hw₁], by simp [hv, hw₂], hadj⟩
  · rintro ⟨hne, u, v, hu, hv, hadj⟩
    have hφne : φ u ≠ φ v := fun h ↦ hne (hu.symm.trans ((congrArg ψ h).trans hv))
    exact ⟨hne, φ u, φ v, hu, hv, hφne, u, v, rfl, rfl, hadj⟩

theorem contractCap_comp {V W Z : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V)
    (c : Sym2 V → ℝ) (φ : V → W) (ψ : W → Z) :
    contractCap (contractGraph G φ) (contractCap G c φ) ψ = contractCap G c (ψ ∘ φ) := by
  classical
  ext e
  induction e using Sym2.ind with
  | _ z₁ z₂ =>
    by_cases hEq : z₁ = z₂
    · subst hEq; simp [contractCap]
    · rw [contractCap_eq (contractGraph G φ) _ ψ hEq, contractCap_eq G c (ψ ∘ φ) hEq]
      -- Each edge `e' = s(w₁, w₂)` of `contractGraph G φ` with `ψ w₁ = z₁, ψ w₂ = z₂` sums
      -- over edges of `G` between the `φ`-fibers of `w₁` and `w₂`; these fiber-sets partition
      -- the edges of `G` between `(ψ ∘ φ)⁻¹(z₁)` and `(ψ ∘ φ)⁻¹(z₂)`.
      let S_W : Finset (Sym2 W) := (contractGraph G φ).edgeFinset.filter
        fun e' ↦ ∃ w₁ w₂ : W, ψ w₁ = z₁ ∧ ψ w₂ = z₂ ∧ e' = s(w₁, w₂)
      let S_V : Finset (Sym2 V) := G.edgeFinset.filter
        fun e₀ ↦ ∃ u v : V, ψ (φ u) = z₁ ∧ ψ (φ v) = z₂ ∧ e₀ = s(u, v)
      have hterm : ∀ e' ∈ S_W, contractCap G c φ e' =
          ∑ e₀ ∈ S_V.filter (fun e₀ ↦ e₀.map φ = e'), c e₀ := by
        intro e' he'
        obtain ⟨he'G, w₁, w₂, hw₁, hw₂, rfl⟩ := mem_filter.mp he'
        have hwne : w₁ ≠ w₂ := (SimpleGraph.mem_edgeFinset.mp he'G).1
        rw [contractCap_eq G c φ hwne]
        congr 1; ext e₀
        simp only [S_V, mem_filter]
        constructor
        · rintro ⟨he₀G, u, v, hu, hv, rfl⟩
          exact ⟨⟨he₀G, u, v, hu ▸ hw₁, hv ▸ hw₂, rfl⟩, by simp [hu, hv]⟩
        · rintro ⟨⟨he₀G, u, v, hu, hv, rfl⟩, hmap⟩
          refine ⟨he₀G, ?_⟩
          change s(φ u, φ v) = s(w₁, w₂) at hmap
          rw [Sym2.eq_iff] at hmap
          rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨u, v, h1, h2, rfl⟩
          · exact absurd (hu.symm.trans ((congrArg ψ h1).trans hw₂)) hEq
      have hLHS : (∑ e' ∈ (contractGraph G φ).edgeFinset.filter
            (fun e' ↦ ∃ w₁ w₂ : W, ψ w₁ = z₁ ∧ ψ w₂ = z₂ ∧ e' = s(w₁, w₂)),
            contractCap G c φ e') = ∑ e' ∈ S_W, contractCap G c φ e' :=
        Finset.sum_congr (by ext e'; simp [S_W]) fun _ _ ↦ rfl
      have hRHS : (∑ e₀ ∈ G.edgeFinset.filter
            (fun e₀ ↦ ∃ u v : V, (ψ ∘ φ) u = z₁ ∧ (ψ ∘ φ) v = z₂ ∧ e₀ = s(u, v)), c e₀) =
          ∑ e₀ ∈ S_V, c e₀ :=
        Finset.sum_congr (by ext e₀; simp [S_V]) fun _ _ ↦ rfl
      rw [hLHS, hRHS, Finset.sum_congr rfl hterm]
      exact Finset.sum_fiberwise_of_maps_to (s := S_V) (t := S_W) (g := Sym2.map φ) (fun e₀ he₀ ↦ by
        dsimp only [S_V] at he₀
        dsimp only [S_W]
        obtain ⟨he₀G, u, v, hu, hv, rfl⟩ := mem_filter.mp he₀
        have hφne : φ u ≠ φ v := fun h ↦ hEq (hu.symm.trans ((congrArg ψ h).trans hv))
        exact mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ⟨hφne, u, v, rfl, rfl,
          SimpleGraph.mem_edgeFinset.mp he₀G⟩, φ u, φ v, hu, hv, rfl⟩) c

end Contractions

/-- Scaling all edge capacities by `a > 0` divides congestion by `a`. -/
theorem congestion_scale_cap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : Sym2 V → ℝ) (T : Finset V) (D : Demand T)
    {a : ℝ} (ha : 0 < a) :
    congestion G (fun e ↦ a * c e) T D = congestion G c T D / a := by
  by_cases hne : ∃ lam : ℝ, Nonempty (MulticommodityFlow G c T D lam)
  · apply le_antisymm
    · rw [le_div_iff₀ ha]
      refine le_congestion_of_forall hne fun lam ⟨f⟩ ↦ ?_
      rw [← le_div_iff₀ ha]
      refine congestion_le_of_flow ⟨f.flow, f.flow_nonneg, f.flow_zero_of_not_adj,
        f.conservation, fun u v huv ↦ ?_, div_nonneg f.lam_nonneg ha.le⟩
      calc ∑ p : T × T, (f.flow p u v + f.flow p v u)
          ≤ lam * c s(u, v) := f.capacity u v huv
        _ = (lam / a) * (a * c s(u, v)) := by field_simp [ha.ne']
    · have hne' : ∃ lam : ℝ, Nonempty (MulticommodityFlow G (fun e ↦ a * c e) T D lam) := by
        obtain ⟨lam, ⟨f⟩⟩ := hne
        exact ⟨lam / a, ⟨⟨f.flow, f.flow_nonneg, f.flow_zero_of_not_adj, f.conservation,
          fun u v huv ↦ (f.capacity u v huv).trans_eq (by field_simp [ha.ne']),
          div_nonneg f.lam_nonneg ha.le⟩⟩⟩
      refine le_congestion_of_forall hne' fun lam ⟨f⟩ ↦ ?_
      rw [div_le_iff₀ ha]
      refine congestion_le_of_flow ⟨f.flow, f.flow_nonneg, f.flow_zero_of_not_adj,
        f.conservation, fun u v huv ↦ ?_, mul_nonneg f.lam_nonneg ha.le⟩
      calc ∑ p : T × T, (f.flow p u v + f.flow p v u)
          ≤ lam * (a * c s(u, v)) := f.capacity u v huv
        _ = (lam * a) * c s(u, v) := by ring
  · have hne' : ¬ ∃ lam : ℝ, Nonempty (MulticommodityFlow G (fun e ↦ a * c e) T D lam) := by
      rintro ⟨lam, ⟨f⟩⟩
      refine hne ⟨lam * a, ⟨⟨f.flow, f.flow_nonneg, f.flow_zero_of_not_adj, f.conservation,
        fun u v huv ↦ (f.capacity u v huv).trans_eq (by ring),
        mul_nonneg f.lam_nonneg ha.le⟩⟩⟩
    rw [congestion_eq_zero_of_not_exists hne, congestion_eq_zero_of_not_exists hne', zero_div]

/-- Contraction of a connected graph along a surjective map is connected. -/
theorem connected_contractGraph {V W : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {φ : V → W} (hsurj : Function.Surjective φ) : (contractGraph G φ).Connected := by
  have hne : Nonempty W := ⟨φ hconn.nonempty.some⟩
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨u, rfl⟩ := hsurj a
  obtain ⟨v, rfl⟩ := hsurj b
  obtain ⟨w⟩ := hconn u v
  clear hne
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hadj _ ih =>
    by_cases hEq : φ x = φ y
    · rwa [hEq]
    · exact (SimpleGraph.Adj.reachable
        (show (contractGraph G φ).Adj (φ x) (φ y) from ⟨hEq, x, y, rfl, rfl, hadj⟩)).trans ih

/-- Positive edge capacities are preserved under contraction. -/
theorem contractCap_pos_of_adj {V W : Type*} [Fintype V]
    {G : SimpleGraph V} {c : Sym2 V → ℝ}
    (hc : ∀ u v, G.Adj u v → 0 < c s(u, v)) (φ : V → W) {a b : W}
    (hab : (contractGraph G φ).Adj a b) : 0 < contractCap G c φ s(a, b) := by
  classical
  obtain ⟨hne, u, v, hu, hv, hadj⟩ := hab
  rw [contractCap_eq G c φ hne]
  refine Finset.sum_pos' (fun e he ↦ ?_) ⟨s(u, v),
    mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, u, v, hu, hv, rfl⟩, hc u v hadj⟩
  obtain ⟨heG, x, y, _, _, heq⟩ := mem_filter.mp he
  rw [heq] at heG ⊢
  exact (hc x y (SimpleGraph.mem_edgeFinset.mp heG)).le

/-- `vertexDist` is monotone in edge weights on finite connected graphs. -/
theorem vertexDist_mono {V : Type*} [Finite V] {G : SimpleGraph V} {w₁ w₂ : Sym2 V → ℝ}
    (hw₁ : ∀ u v, G.Adj u v → 0 ≤ w₁ s(u, v))
    (hle : ∀ u v, G.Adj u v → w₁ s(u, v) ≤ w₂ s(u, v))
    (hconn : G.Connected) (u v : V) :
    vertexDist G w₁ u v ≤ vertexDist G w₂ u v := by
  have hw₂ : ∀ a b, G.Adj a b → 0 ≤ w₂ s(a, b) := fun a b h ↦ (hw₁ a b h).trans (hle a b h)
  have hwalk : ∀ {a b : V} (p : G.Walk a b), walkLength w₁ p ≤ walkLength w₂ p := by
    intro a b p
    induction p with
    | nil => simp [walkLength_nil]
    | cons hadj rest ih =>
      rw [walkLength_cons, walkLength_cons]
      linarith [hle _ _ hadj]
  obtain ⟨p, _, hp⟩ := exists_isPath_walkLength_eq_vertexDist (G := G) (w := w₂) hw₂ (hconn u v)
  rw [← hp]
  exact (vertexDist_le hw₁ p).trans (hwalk p)

/-! ### Symmetrized Upper-Triangular Demands and Exponential `(1 + ε)`-Net -/

/-- Strictly ordered pairs `(i, j)` in `Fin k × Fin k` with `i < j`. -/
def upperPairs (k : ℕ) : Finset (Fin k × Fin k) :=
  Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2

theorem card_upperPairs (k : ℕ) : 2 * (upperPairs k).card = k * (k - 1) := by
  let L := Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2
  let U := Finset.univ.filter fun p : Fin k × Fin k ↦ p.2 < p.1
  let D := Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 = p.2
  have hLU : U.card = L.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩)
      (fun p₁ _ p₂ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun p hp ↦ ⟨(p.2, p.1), mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩, rfl⟩)
  have hD : D.card = k := by
    refine (Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ h ↦ Prod.ext h
        ((mem_filter.mp hp₁).2.symm.trans (h.trans (mem_filter.mp hp₂).2)))
      (fun i _ ↦ ⟨(i, i), mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)).trans (by simp)
  have hdisj1 : Disjoint L U := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    exact lt_asymm (mem_filter.mp hp1).2 (mem_filter.mp hp2).2
  have hdisj2 : Disjoint (L ∪ U) D := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    have hEq := (mem_filter.mp hp2).2
    rcases mem_union.mp hp1 with h | h
    · exact ne_of_lt (mem_filter.mp h).2 hEq
    · exact ne_of_gt (mem_filter.mp h).2 hEq
  have hun : L ∪ U ∪ D = Finset.univ := by
    ext p
    simp only [L, U, D, mem_union, mem_filter, mem_univ, true_and, iff_true]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hsum : L.card + U.card + D.card = k * k := by
    rw [← card_union_of_disjoint hdisj1, ← card_union_of_disjoint hdisj2, hun, card_univ,
      Fintype.card_prod, Fintype.card_fin]
  have hkk : k * (k - 1) + k = k * k := by
    cases k with
    | zero => simp
    | succ m => simp [Nat.mul_succ]
  change 2 * L.card = k * (k - 1)
  omega

/-- Membership characterization for `upperPairs k`. -/
theorem mem_upperPairs {k : ℕ} {p : Fin k × Fin k} : p ∈ upperPairs k ↔ p.1 < p.2 := by
  simp [upperPairs]

/-- Demand supported on upper-triangular pairs `p ∈ upperPairs k` via `eT : T ≃ Fin k`. -/
noncomputable def demandOfUpper {V : Type*} {T : Finset V} {k : ℕ} (eT : T ≃ Fin k)
    (w : upperPairs k → ℝ) (hw : ∀ p, 0 ≤ w p) : Demand T where
  val t₁ t₂ :=
    if h : (eT t₁, eT t₂) ∈ upperPairs k then w ⟨(eT t₁, eT t₂), h⟩ else 0
  nonneg t₁ t₂ := by
    split_ifs with h
    · exact hw _
    · exact le_rfl

/-- Explicit entry formula for `demandOfUpper`. -/
theorem demandOfUpper_val {V : Type*} {T : Finset V} {k : ℕ} (eT : T ≃ Fin k)
    (w : upperPairs k → ℝ) (hw : ∀ p, 0 ≤ w p) (t₁ t₂ : T) :
    (demandOfUpper eT w hw).val t₁ t₂ =
      if h : (eT t₁, eT t₂) ∈ upperPairs k then w ⟨(eT t₁, eT t₂), h⟩ else 0 := by
  rfl

/-- Symmetrized upper-triangular weights `D(t_i, t_j) + D(t_j, t_i)` for `i < j`. -/
def upperWeights {V : Type*} {T : Finset V} {k : ℕ} (eT : T ≃ Fin k) (D : Demand T) :
    upperPairs k → ℝ :=
  fun p ↦ D.val (eT.symm p.1.1) (eT.symm p.1.2) + D.val (eT.symm p.1.2) (eT.symm p.1.1)

/-- Explicit entry formula for `upperWeights`. -/
theorem upperWeights_apply {V : Type*} {T : Finset V} {k : ℕ} (eT : T ≃ Fin k) (D : Demand T)
    (p : upperPairs k) :
    upperWeights eT D p =
      D.val (eT.symm p.1.1) (eT.symm p.1.2) + D.val (eT.symm p.1.2) (eT.symm p.1.1) := by
  rfl

theorem upperWeights_nonneg {V : Type*} {T : Finset V} {k : ℕ} (eT : T ≃ Fin k)
    (D : Demand T) (p : upperPairs k) : 0 ≤ upperWeights eT D p :=
  add_nonneg (D.nonneg _ _) (D.nonneg _ _)

/-- In any undirected capacitated graph, routing a demand `D` has the exact same minimum
congestion as routing its symmetrized upper-triangular collapse `demandOfUpper`. -/
theorem congestion_eq_upperSymm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : Sym2 V → ℝ) {T : Finset V} {k : ℕ} (eT : T ≃ Fin k) (D : Demand T) :
    congestion G c T D =
      congestion G c T (demandOfUpper eT (upperWeights eT D) (upperWeights_nonneg eT D)) := by
  classical
  let D' := demandOfUpper eT (upperWeights eT D) (upperWeights_nonneg eT D)
  have h1 : ∀ lam, Nonempty (MulticommodityFlow G c T D lam) →
      Nonempty (MulticommodityFlow G c T D' lam) := by
    rintro lam ⟨f⟩
    let g : T × T → V → V → ℝ := fun p u v ↦
      if eT p.1 < eT p.2 then f.flow (p.1, p.2) u v + f.flow (p.2, p.1) v u else 0
    refine ⟨⟨g,
      fun p u v ↦ by
        dsimp only [g]; split_ifs
        · exact add_nonneg (f.flow_nonneg _ u v) (f.flow_nonneg _ v u)
        · exact le_rfl,
      fun p u v hn ↦ by
        dsimp only [g]; split_ifs
        · rw [f.flow_zero_of_not_adj _ u v hn, f.flow_zero_of_not_adj _ v u (fun h ↦ hn h.symm),
            add_zero]
        · rfl,
      fun p v ↦ ?_,
      fun u v huv ↦ ?_,
      f.lam_nonneg⟩⟩
    · dsimp only [g, D', demandOfUpper, upperWeights, upperPairs]
      by_cases hlt : eT p.1 < eT p.2
      · simp only [hlt, ↓reduceIte, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
        simp only [Finset.sum_add_distrib]
        have hc1 := f.conservation (p.1, p.2) v
        have hc2 := f.conservation (p.2, p.1) v
        split_ifs at hc1 hc2 ⊢ <;> linarith
      · simp [hlt]
    · calc ∑ p : T × T, (g p u v + g p v u)
          = ∑ p ∈ Finset.univ.filter (fun p : T × T ↦ eT p.1 < eT p.2),
              ((f.flow (p.1, p.2) u v + f.flow (p.1, p.2) v u) +
               (f.flow (p.2, p.1) u v + f.flow (p.2, p.1) v u)) := by
            rw [Finset.sum_filter]
            refine sum_congr rfl fun p _ ↦ by dsimp only [g]; split_ifs <;> ring
        _ = (∑ p ∈ Finset.univ.filter (fun p : T × T ↦ eT p.1 < eT p.2),
              (f.flow p u v + f.flow p v u)) +
            (∑ p ∈ Finset.univ.filter (fun p : T × T ↦ eT p.2 < eT p.1),
              (f.flow p u v + f.flow p v u)) := by
            rw [Finset.sum_add_distrib]
            congr 1
            refine Finset.sum_bij (fun p _ ↦ (p.2, p.1))
              (fun p hp ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩)
              (fun p₁ _ p₂ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
              (fun p hp ↦ ⟨(p.2, p.1), mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩, rfl⟩)
              (fun _ _ ↦ rfl)
        _ = ∑ p ∈ Finset.univ.filter (fun p : T × T ↦ eT p.1 < eT p.2) ∪
              Finset.univ.filter (fun p : T × T ↦ eT p.2 < eT p.1),
              (f.flow p u v + f.flow p v u) := by
            rw [Finset.sum_union]
            rw [Finset.disjoint_left]; intro p h1 h2
            exact lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2
        _ ≤ ∑ p : T × T, (f.flow p u v + f.flow p v u) :=
            Finset.sum_le_univ_sum_of_nonneg fun p ↦
              add_nonneg (f.flow_nonneg p u v) (f.flow_nonneg p v u)
        _ ≤ lam * c s(u, v) := f.capacity u v huv
  have h2 : ∀ lam, Nonempty (MulticommodityFlow G c T D' lam) →
      Nonempty (MulticommodityFlow G c T D lam) := by
    rintro lam ⟨f⟩
    let w : T → T → ℝ := fun t₁ t₂ ↦ D.val t₁ t₂ + D.val t₂ t₁
    let g : T × T → V → V → ℝ := fun p u v ↦
      if eT p.1 < eT p.2 then
        if w p.1 p.2 = 0 then 0 else (D.val p.1 p.2 / w p.1 p.2) * f.flow (p.1, p.2) u v
      else if eT p.2 < eT p.1 then
        if w p.2 p.1 = 0 then 0 else (D.val p.1 p.2 / w p.2 p.1) * f.flow (p.2, p.1) v u
      else 0
    have hcoeff_nn : ∀ t₁ t₂ : T, 0 ≤ D.val t₁ t₂ / w t₁ t₂ := fun t₁ t₂ ↦
      div_nonneg (D.nonneg t₁ t₂) (add_nonneg (D.nonneg t₁ t₂) (D.nonneg t₂ t₁))
    refine ⟨⟨g,
      fun p u v ↦ by
        dsimp only [g]; split_ifs
        · exact le_rfl
        · exact mul_nonneg (hcoeff_nn p.1 p.2) (f.flow_nonneg _ u v)
        · exact le_rfl
        · exact mul_nonneg (div_nonneg (D.nonneg p.1 p.2)
            (add_nonneg (D.nonneg p.2 p.1) (D.nonneg p.1 p.2))) (f.flow_nonneg _ v u)
        · exact le_rfl,
      fun p u v hn ↦ by
        dsimp only [g]; split_ifs
        · rfl
        · rw [f.flow_zero_of_not_adj _ u v hn, mul_zero]
        · rfl
        · rw [f.flow_zero_of_not_adj _ v u (fun h ↦ hn h.symm), mul_zero]
        · rfl,
      fun p v ↦ ?_,
      fun u v huv ↦ ?_,
      f.lam_nonneg⟩⟩
    · dsimp only [g]
      rcases lt_trichotomy (eT p.1) (eT p.2) with hlt | hEq | hgt
      · simp only [hlt, ↓reduceIte]
        by_cases hw0 : w p.1 p.2 = 0
        · have hd0 : D.val p.1 p.2 = 0 := by
            have := D.nonneg p.1 p.2; have := D.nonneg p.2 p.1; dsimp only [w] at hw0; linarith
          simp [hw0, hd0]
        · simp only [hw0, ↓reduceIte, ← Finset.mul_sum, ← mul_sub, f.conservation (p.1, p.2) v]
          have hD' : D'.val p.1 p.2 = w p.1 p.2 := by
            simp [D', demandOfUpper, upperWeights, upperPairs, hlt, w]
          rw [hD']
          split_ifs <;> field_simp [hw0] <;> ring
      · have hpEq : p.1 = p.2 := eT.injective hEq
        simp [hpEq]
      · have hnotlt : ¬ eT p.1 < eT p.2 := not_lt.mpr hgt.le
        simp only [hnotlt, hgt, ↓reduceIte]
        by_cases hw0 : w p.2 p.1 = 0
        · have hd0 : D.val p.1 p.2 = 0 := by
            have := D.nonneg p.1 p.2; have := D.nonneg p.2 p.1; dsimp only [w] at hw0; linarith
          simp [hw0, hd0]
        · simp only [hw0, ↓reduceIte, ← Finset.mul_sum, ← mul_sub]
          have hcons := f.conservation (p.2, p.1) v
          have hD' : D'.val p.2 p.1 = w p.2 p.1 := by
            simp [D', demandOfUpper, upperWeights, upperPairs, hgt, w]
          rw [hD'] at hcons
          have hrev : (∑ u : V, f.flow (p.2, p.1) u v) - (∑ u : V, f.flow (p.2, p.1) v u) =
              -((if v = p.2.1 then w p.2 p.1 else 0) - (if v = p.1.1 then w p.2 p.1 else 0)) := by
            linarith
          rw [hrev]
          split_ifs <;> field_simp [hw0] <;> ring
    · have hsum_split :
          ∑ p : T × T, (g p u v + g p v u) =
            ∑ p ∈ Finset.univ.filter (fun p : T × T ↦ eT p.1 < eT p.2),
              ((g (p.1, p.2) u v + g (p.1, p.2) v u) + (g (p.2, p.1) u v + g (p.2, p.1) v u)) := by
        let L := Finset.univ.filter fun p : T × T ↦ eT p.1 < eT p.2
        let U := Finset.univ.filter fun p : T × T ↦ eT p.2 < eT p.1
        have hzero_diag : ∀ p : T × T, ¬ eT p.1 < eT p.2 → ¬ eT p.2 < eT p.1 →
            g p u v + g p v u = 0 := fun p h1 h2 ↦ by simp [g, h1, h2]
        have hsub : ∑ p : T × T, (g p u v + g p v u) =
            ∑ p ∈ L ∪ U, (g p u v + g p v u) := by
          symm
          refine Finset.sum_subset (subset_univ _) fun p _ hp ↦ ?_
          simp only [L, U, mem_union, mem_filter, mem_univ, true_and, not_or] at hp
          exact hzero_diag p hp.1 hp.2
        have hU_eq : ∑ p ∈ U, (g p u v + g p v u) =
            ∑ p ∈ L, (g (p.2, p.1) u v + g (p.2, p.1) v u) := by
          refine Finset.sum_bij (fun p _ ↦ (p.2, p.1))
            (fun p hp ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩)
            (fun p₁ _ p₂ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
            (fun p hp ↦ ⟨(p.2, p.1), mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hsub, Finset.sum_union (by
          rw [Finset.disjoint_left]; intro p h1 h2
          exact lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2), hU_eq,
          ← Finset.sum_add_distrib]
      rw [hsum_split]
      calc ∑ p ∈ Finset.univ.filter (fun p : T × T ↦ eT p.1 < eT p.2),
              ((g (p.1, p.2) u v + g (p.1, p.2) v u) + (g (p.2, p.1) u v + g (p.2, p.1) v u))
          ≤ ∑ p ∈ Finset.univ.filter (fun p : T × T ↦ eT p.1 < eT p.2),
              (f.flow p u v + f.flow p v u) := by
            refine sum_le_sum fun p hp ↦ ?_
            have hlt : eT p.1 < eT p.2 := (mem_filter.mp hp).2
            have hnot : ¬ eT p.2 < eT p.1 := not_lt.mpr hlt.le
            dsimp only [g]
            simp only [hlt, hnot, ↓reduceIte]
            by_cases hw0 : w p.1 p.2 = 0
            · simp only [hw0, ↓reduceIte, add_zero]
              exact add_nonneg (f.flow_nonneg p u v) (f.flow_nonneg p v u)
            · simp only [hw0, ↓reduceIte]
              have hsum1 : D.val p.1 p.2 / w p.1 p.2 + D.val p.2 p.1 / w p.1 p.2 = 1 := by
                dsimp only [w] at hw0 ⊢; field_simp [hw0]
              have heq : (D.val p.1 p.2 / w p.1 p.2 * f.flow p u v +
                  D.val p.1 p.2 / w p.1 p.2 * f.flow p v u) +
                  (D.val p.2 p.1 / w p.1 p.2 * f.flow p v u +
                  D.val p.2 p.1 / w p.1 p.2 * f.flow p u v) =
                  (D.val p.1 p.2 / w p.1 p.2 + D.val p.2 p.1 / w p.1 p.2) *
                  (f.flow p u v + f.flow p v u) := by ring
              rw [heq, hsum1, one_mul]
        _ ≤ ∑ p : T × T, (f.flow p u v + f.flow p v u) :=
            Finset.sum_le_univ_sum_of_nonneg fun p ↦
              add_nonneg (f.flow_nonneg p u v) (f.flow_nonneg p v u)
        _ ≤ lam * c s(u, v) := f.capacity u v huv
  exact congestion_eq_of_iff fun lam ↦ ⟨h1 lam, h2 lam⟩

/-- Every distinct pair of terminals in a connected positively capacitated graph has strictly
positive single-pair routing congestion. -/
theorem congestion_single_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {c : Sym2 V → ℝ}
    (hc : ∀ u v, G.Adj u v → 0 < c s(u, v)) {T : Finset V} {t₁ t₂ : T} (hne : t₁ ≠ t₂) :
    0 < congestion G c T (Demand.single t₁ t₂ 1 zero_le_one) := by
  classical
  have hval_ne : t₁.1 ≠ t₂.1 := fun h ↦ hne (Subtype.ext h)
  have hCtot_pos : 0 < ∑ e ∈ G.edgeFinset, c e := by
    have haux : ∀ {a b : V} (w : G.Walk a b), a ≠ b → ∃ v : V, G.Adj a v := by
      intro a b w hab
      cases w with
      | nil => exact absurd rfl hab
      | cons hadj _ => exact ⟨_, hadj⟩
    obtain ⟨w⟩ := hconn t₁.1 t₂.1
    obtain ⟨v, hadj⟩ := haux w hval_ne
    exact Finset.sum_pos'
      (fun e he ↦ by
        induction e using Sym2.ind with
        | _ a b => exact (hc a b (SimpleGraph.mem_edgeFinset.mp he)).le)
      ⟨s(t₁.1, v), SimpleGraph.mem_edgeFinset.mpr hadj, hc t₁.1 v hadj⟩
  have hdist1 : (1 : ℝ) ≤ vertexDist G (fun _ ↦ 1) t₁.1 t₂.1 := by
    rw [vertexDist_unit_eq_dist hconn]
    have hne0 : G.dist t₁.1 t₂.1 ≠ 0 := fun h0 ↦
      hval_ne ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
        (not_not.mpr (hconn t₁.1 t₂.1)))
    exact_mod_cast Nat.pos_of_ne_zero hne0
  have hfeas := exists_multicommodityFlow_of_connected hconn hc T
    (Demand.single t₁ t₂ 1 zero_le_one)
  have hlb : 1 / (∑ e ∈ G.edgeFinset, c e) ≤
      congestion G c T (Demand.single t₁ t₂ 1 zero_le_one) := by
    refine le_congestion_of_forall hfeas fun lam ⟨f⟩ ↦ ?_
    have hweak := weak_duality_congestion hconn f (fun _ ↦ 1) (fun _ _ _ ↦ zero_le_one)
    have hlhs : ∑ a : T, ∑ b : T, (Demand.single t₁ t₂ 1 zero_le_one).val a b *
        vertexDist G (fun _ ↦ 1) a.1 b.1 = vertexDist G (fun _ ↦ 1) t₁.1 t₂.1 := by
      rw [Finset.sum_eq_single t₁]
      · rw [Finset.sum_eq_single t₂]
        · rw [Demand.single_val_self, one_mul]
        · intro b _ hb
          rw [Demand.single_val_of_ne _ _ (fun h ↦ hb h.2), zero_mul]
        · intro h; exact absurd (mem_univ t₂) h
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [Demand.single_val_of_ne _ _ (fun h ↦ ha h.1), zero_mul]
      · intro h; exact absurd (mem_univ t₁) h
    rw [hlhs] at hweak
    simp only [mul_one] at hweak
    rw [div_le_iff₀ hCtot_pos]
    linarith
  exact lt_of_lt_of_le (div_pos zero_lt_one hCtot_pos) hlb

end Papers.arxiv_2401_09585
