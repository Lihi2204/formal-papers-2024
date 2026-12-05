module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidan Hennessey,
   "Tree and Tripod Nim", arXiv:2401.07943 (v1),
   https://arxiv.org/abs/2401.07943v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   Papers/arxiv_2401_07943/README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Papers.arxiv_2401_07943.NimDefs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Rays, Leaf Sums, and the P-Completion Lemma

This module formalizes Section 2 of Aidan Hennessey, *Tree and Tripod Nim* (`arXiv:2401.07943v1`),
together with its Section 5 generalization from Tree Nim to Forest Nim:

1. **Rays (`ForestRay V` and `TreeRay V`)**:
   - `ForestRay V` adjoins a variable leaf `varLeaf ∉ base.verts` of size `n > 0` to `base` via an
     optional attachment vertex `attach : Option V` in `base.verts` (`seq 0 = base`), and
     `TreeRay V` specializes to rays whose positions are all `TreeNimPos V` (matching `r_0 #_v l`
     when `r_0` is nonempty and allowing the single-stack ray over `r_0 = 0`).
   - Remark 2.1: `R.seq n` sees `R.seq m` iff `m < n`, `(R.seq n).verts.card =
     R.base.verts.card + 1` for `n > 0`, and `Set.range R₁.seq = Set.range R₂.seq ↔ R₁ = R₂`.
2. **Incidence & seen-ray propositions (Propositions 2.1, 2.2, 2.3)**:
   - Proposition 2.1 (`ForestRay.existsUnique_of_adj`, `TreeRay.existsUnique_of_adj`): for any
     legal move `p → q`, there is a unique ray containing `p` and `q`.
   - Proposition 2.2 (`ForestRay.existsUnique_sees_of_adj`, `TreeRay.existsUnique_sees_of_adj`):
     if `n > 0`, `p ∉ R`, and `R.seq n → p`, there is a unique ray `R'` with `R → R'` and `p ∈ R'`,
     and moreover `R'.seq n = p`.
   - Definition 2.3 & Proposition 2.3 (`leafSum`, `seenRays`, `card_seenRays`): any ray `R` sees
     finitely many rays, and `R.seenRays.card = R.leafSum`.
3. **P-Completion Lemma (Lemma 1)**:
   - Every ray `R` has a unique P-completion `R.pCompletion : ℕ` (`(R.seq n).IsP ↔
     n = R.pCompletion`), satisfying `R.pCompletion ≤ R.leafSum + 1`.

## Main declarations

- `ForestRay`, `ForestRay.seq`, `ForestRay.Sees`, `ForestRay.leafSum`, `ForestRay.seenRays`,
  `ForestRay.pCompletion`
- `ForestRay.existsUnique_of_adj`, `ForestRay.existsUnique_sees_of_adj`,
  `ForestRay.card_seenRays`, `ForestRay.existsUnique_isP_seq`,
  `ForestRay.pCompletion_le_leafSum_add_one`
- `TreeRay`, `TreeRay.mkAttach`, `TreeRay.seq`, `TreeRay.Sees`, `TreeRay.leafSum`,
  `TreeRay.seenRays`, `TreeRay.pCompletion`
- `TreeRay.existsUnique_of_adj`, `TreeRay.existsUnique_sees_of_adj`, `TreeRay.card_seenRays`,
  `TreeRay.existsUnique_isP_seq`, `TreeRay.pCompletion_le_leafSum_add_one`

## Source correspondence

- Section 2 (`main.tex`, lines 221–360, `arXiv:2401.07943v1`): Definitions 2.1–2.4, Remark 2.1,
  Propositions 2.1–2.3, and Lemma 1 ($\mathcal{P}$-Completion Lemma).
- Section 5 (`main.tex`, line 662): extension of rays and the $\mathcal{P}$-Completion Lemma to
  Forest Nim.

## Formalization Notes

None.
-/

public section

open Function Set SimpleGraph

namespace Papers.arxiv_2401_07943

private lemma adj_mem_verts {V : Type*} {p : ForestNimPos V} {u w : V} (h : p.graph.Adj u w) :
    u ∈ p.verts ∧ w ∈ p.verts := by
  rw [ForestNimPos.verts_def]; exact p.adj_mem h

private lemma toForestNimPos_inj {V : Type*} {p q : TreeNimPos V}
    (h : p.toForestNimPos = q.toForestNimPos) : p = q :=
  TreeNimPos.ext (congrArg ForestNimPos.size h) (congrArg ForestNimPos.graph h)

/-! ### 1. Forest Nim Rays and Remark 2.1 -/

/-- A **ray** in Forest Nim over vertex label type `V`: a base position `base : ForestNimPos V`, a
variable leaf vertex `varLeaf ∉ base.verts`, and an optional attachment vertex `attach : Option V`
in `base.verts` (`some v` adjoins an edge `v — varLeaf` for `n > 0`; `none` adjoins `varLeaf` as an
isolated stack). -/
@[ext]
structure ForestRay (V : Type*) where
  /-- Base position `r_0` when the variable leaf is absent (`n = 0`). -/
  base : ForestNimPos V
  /-- Variable leaf vertex `l`. -/
  varLeaf : V
  /-- `varLeaf` is not active in `base`. -/
  varLeaf_notMem : varLeaf ∉ base.verts
  /-- Optional attachment vertex in `base.verts`. -/
  attach : Option V
  /-- Any attachment vertex belongs to `base.verts`. -/
  attach_mem : ∀ v : V, attach = some v → v ∈ base.verts

namespace ForestRay

section Basic

variable {V : Type*}

/-- Graph of `R` at positive leaf sizes `n > 0`. -/
def posGraph (R : ForestRay V) : SimpleGraph V :=
  match R.attach with
  | none => R.base.graph
  | some v => R.base.graph ⊔ SimpleGraph.edge v R.varLeaf

theorem posGraph_none {R : ForestRay V} (h : R.attach = none) :
    R.posGraph = R.base.graph := by simp [posGraph, h]

theorem posGraph_some {R : ForestRay V} {v : V} (h : R.attach = some v) :
    R.posGraph = R.base.graph ⊔ SimpleGraph.edge v R.varLeaf := by simp [posGraph, h]

theorem base_le_posGraph (R : ForestRay V) : R.base.graph ≤ R.posGraph := by
  cases h : R.attach <;> simp [posGraph, h]

theorem posGraph_acyclic (R : ForestRay V) : R.posGraph.IsAcyclic := by
  cases h : R.attach with
  | none => simpa [posGraph, h] using R.base.acyclic
  | some v =>
    rw [posGraph_some h, SimpleGraph.isAcyclic_sup_fromEdgeSet_iff]
    have hv : v ∈ R.base.verts := R.attach_mem v h
    have hv_ne : v ≠ R.varLeaf := fun heq ↦ R.varLeaf_notMem (heq ▸ hv)
    exact ⟨R.base.acyclic,
      fun hreach ↦ (R.base.not_reachable_of_notMem R.varLeaf_notMem hv_ne hreach).elim⟩

/-- Deleting edges incident to `R.varLeaf` in `R.posGraph` recovers `R.base.graph`. -/
theorem posGraph_deleteIncidenceSet_varLeaf (R : ForestRay V) :
    R.posGraph.deleteIncidenceSet R.varLeaf = R.base.graph := by
  ext a b
  simp only [deleteIncidenceSet_adj]
  cases ha : R.attach with
  | none =>
    rw [posGraph_none ha]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h,
      fun hu ↦ R.varLeaf_notMem (hu ▸ (adj_mem_verts h).1),
      fun hw ↦ R.varLeaf_notMem (hw ▸ (adj_mem_verts h).2)⟩⟩
  | some v =>
    rw [posGraph_some ha, sup_adj, SimpleGraph.edge_adj]
    refine ⟨?_, fun h ↦ ⟨Or.inl h,
      fun hu ↦ R.varLeaf_notMem (hu ▸ (adj_mem_verts h).1),
      fun hw ↦ R.varLeaf_notMem (hw ▸ (adj_mem_verts h).2)⟩⟩
    rintro ⟨h | ⟨⟨_, rfl⟩ | ⟨rfl, _⟩, _⟩, hav, hbv⟩
    · exact h
    · exact (hbv rfl).elim
    · exact (hav rfl).elim

/-- The `n`-th Forest Nim position `r_n` along `R`. -/
noncomputable def seq (R : ForestRay V) (n : ℕ) : ForestNimPos V :=
  if hn : n = 0 then R.base
  else
    { size := R.base.size.update R.varLeaf n
      graph := R.posGraph
      adj_mem := by
        classical
        intro u w hadj
        rw [Finsupp.support_update_ne_zero _ _ hn]
        cases ha : R.attach with
        | none =>
          rw [posGraph_none ha] at hadj
          obtain ⟨hu, hw⟩ := R.base.adj_mem hadj
          exact ⟨Finset.mem_insert_of_mem hu, Finset.mem_insert_of_mem hw⟩
        | some v =>
          rw [posGraph_some ha] at hadj
          have hv : v ∈ R.base.size.support := by
            rw [← ForestNimPos.verts_def]; exact R.attach_mem v ha
          rcases hadj with hadj | hadj
          · obtain ⟨hu, hw⟩ := R.base.adj_mem hadj
            exact ⟨Finset.mem_insert_of_mem hu, Finset.mem_insert_of_mem hw⟩
          · rw [SimpleGraph.edge_adj] at hadj
            rcases hadj.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨Finset.mem_insert_of_mem hv, Finset.mem_insert_self _ _⟩
            · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hv⟩
      acyclic := R.posGraph_acyclic }

@[simp] theorem seq_zero (R : ForestRay V) : R.seq 0 = R.base := by simp [seq]

theorem seq_size_of_pos (R : ForestRay V) {n : ℕ} (hn : 0 < n) :
    (R.seq n).size = R.base.size.update R.varLeaf n := by simp [seq, Nat.ne_of_gt hn]

theorem seq_graph_of_pos (R : ForestRay V) {n : ℕ} (hn : 0 < n) :
    (R.seq n).graph = R.posGraph := by simp [seq, Nat.ne_of_gt hn]

/-- Membership of a position `p` in a ray `R` (`p ∈ Set.range R.seq`). -/
instance instMembership : Membership (ForestNimPos V) (ForestRay V) :=
  ⟨fun R p ↦ p ∈ Set.range R.seq⟩

@[simp] theorem mem_iff {R : ForestRay V} {p : ForestNimPos V} :
    p ∈ R ↔ ∃ n : ℕ, R.seq n = p := by rfl

theorem seq_mem (R : ForestRay V) (n : ℕ) : R.seq n ∈ R := ⟨n, rfl⟩

@[simp] theorem size_base_varLeaf (R : ForestRay V) : R.base.size R.varLeaf = 0 := by
  by_contra hne
  exact R.varLeaf_notMem (ForestNimPos.mem_verts_iff.mpr (Nat.pos_of_ne_zero hne))

@[simp] theorem size_seq_varLeaf (R : ForestRay V) (n : ℕ) : (R.seq n).size R.varLeaf = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · classical simp [seq_size_of_pos R hn]

theorem size_seq_of_ne (R : ForestRay V) {u : V} (hu : u ≠ R.varLeaf) (n : ℕ) :
    (R.seq n).size u = R.base.size u := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  · classical simp [seq_size_of_pos R hn, Finsupp.update_apply, hu]

theorem verts_seq_of_pos [DecidableEq V] (R : ForestRay V) {n : ℕ} (hn : 0 < n) :
    (R.seq n).verts = insert R.varLeaf R.base.verts := by
  rw [ForestNimPos.verts_def, seq_size_of_pos R hn,
    Finsupp.support_update_ne_zero _ _ (Nat.ne_of_gt hn), ForestNimPos.verts_def]

/-- For all `n > 0`, `R.seq n` has one more active vertex than `R.seq 0`. -/
theorem card_verts_seq_of_pos (R : ForestRay V) {n : ℕ} (hn : 0 < n) :
    (R.seq n).verts.card = R.base.verts.card + 1 := by
  classical
  rw [verts_seq_of_pos R hn, Finset.card_insert_of_notMem R.varLeaf_notMem]

theorem totalCoins_seq (R : ForestRay V) (n : ℕ) :
    (R.seq n).totalCoins = R.base.totalCoins + n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ForestNimPos.totalCoins_eq_sum_verts, verts_seq_of_pos R hn,
      Finset.sum_insert R.varLeaf_notMem, size_seq_varLeaf, ForestNimPos.totalCoins_eq_sum_verts]
    have hsum : ∑ u ∈ R.base.verts, (R.seq n).size u = ∑ u ∈ R.base.verts, R.base.size u :=
      Finset.sum_congr rfl fun u hu ↦
        size_seq_of_ne R (fun heq ↦ R.varLeaf_notMem (heq ▸ hu)) n
    rw [hsum, add_comm]

theorem seq_injective (R : ForestRay V) : Injective R.seq := by
  intro m n hmn
  have := congrArg ForestNimPos.totalCoins hmn
  rw [totalCoins_seq, totalCoins_seq] at this
  omega

/-- Neighbor set of `R.varLeaf` in `R.posGraph`: empty if `attach = none`, `{v}` if `attach =
some v`. -/
theorem neighborSet_posGraph_varLeaf (R : ForestRay V) :
    R.posGraph.neighborSet R.varLeaf = {v : V | R.attach = some v} := by
  ext w
  change R.posGraph.Adj R.varLeaf w ↔ R.attach = some w
  cases ha : R.attach with
  | none =>
    rw [posGraph_none ha]
    exact ⟨fun h ↦ (R.varLeaf_notMem (adj_mem_verts h).1).elim, fun h ↦ by cases h⟩
  | some v =>
    have hv : v ∈ R.base.verts := R.attach_mem v ha
    have hv_ne : R.varLeaf ≠ v := fun heq ↦ R.varLeaf_notMem (heq ▸ hv)
    rw [posGraph_some ha, sup_adj, SimpleGraph.edge_adj, Option.some.injEq]
    constructor
    · rintro (h | ⟨⟨rfl, _⟩ | ⟨_, rfl⟩, _⟩)
      · exact (R.varLeaf_notMem (adj_mem_verts h).1).elim
      · exact (hv_ne rfl).elim
      · rfl
    · rintro rfl
      exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hv_ne⟩

/-- For `n > 0`, `R.varLeaf` is always playable in `R.seq n`. -/
theorem isPlayable_varLeaf_of_pos (R : ForestRay V) {n : ℕ} (hn : 0 < n) :
    (R.seq n).IsPlayable R.varLeaf := by
  rw [ForestNimPos.isPlayable_iff]
  refine ⟨ForestNimPos.mem_verts_iff.mpr (by simpa using hn), ?_⟩
  rw [seq_graph_of_pos R hn, neighborSet_posGraph_varLeaf]
  intro a ha b hb
  exact Option.some.inj (ha.symm.trans hb)

/-- Moving on `R.varLeaf` from `R.seq n` (`n > 0`) to any stack size `m` yields `R.seq m`. -/
theorem move_seq_varLeaf (R : ForestRay V) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    (R.seq n).move R.varLeaf m = R.seq m := by
  classical
  ext x y
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [ForestNimPos.move_size, seq_size_of_pos R hn, Finsupp.update_idem, seq_zero]
      by_cases hx : x = R.varLeaf
      · subst hx; simp
      · simp [Finsupp.update_apply, hx]
    · simp [ForestNimPos.move_size, seq_size_of_pos R hn, seq_size_of_pos R hm]
  · simp only [ForestNimPos.move_graph, seq_graph_of_pos R hn]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [posGraph_deleteIncidenceSet_varLeaf]
    · simp [Nat.ne_of_gt hm, seq_graph_of_pos R hm]

/-- If `R.seq n = R'.seq n` for some `n > 0` and `R.varLeaf = R'.varLeaf`, then `R = R'`. -/
theorem eq_of_seq_eq_of_pos {R R' : ForestRay V} {n : ℕ} (hn : 0 < n)
    (hseq : R.seq n = R'.seq n) (hleaf : R.varLeaf = R'.varLeaf) : R = R' := by
  have hbase : R.base = R'.base := by
    rw [← R.seq_zero, ← R.move_seq_varLeaf hn 0, hseq, hleaf, R'.move_seq_varLeaf hn 0, R'.seq_zero]
  have hgraph : R.posGraph = R'.posGraph := by
    have hg := congrArg ForestNimPos.graph hseq
    rwa [R.seq_graph_of_pos hn, R'.seq_graph_of_pos hn] at hg
  have hatt : R.attach = R'.attach := by
    have hns := congrArg (fun G : SimpleGraph V ↦ G.neighborSet R.varLeaf) hgraph
    rw [R.neighborSet_posGraph_varLeaf, hleaf, R'.neighborSet_posGraph_varLeaf] at hns
    have hiff : ∀ v : V, R.attach = some v ↔ R'.attach = some v := fun v ↦
      Set.ext_iff.mp hns v
    cases ha₁ : R.attach with
    | none =>
      cases ha₂ : R'.attach with
      | none => rfl
      | some v₂ =>
        have h := (hiff v₂).mpr ha₂
        rw [ha₁] at h
        cases h
    | some v₁ => exact ((hiff v₁).mp ha₁).symm
  ext : 1
  · exact hbase
  · exact hleaf
  · exact hatt

/-- Two `ForestRay`s have the same underlying set of positions if and only if they are equal. -/
theorem range_seq_eq_iff {R₁ R₂ : ForestRay V} :
    Set.range R₁.seq = Set.range R₂.seq ↔ R₁ = R₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h0₁ : R₁.seq 0 ∈ Set.range R₂.seq := h ▸ ⟨0, rfl⟩
  have h0₂ : R₂.seq 0 ∈ Set.range R₁.seq := h.symm ▸ ⟨0, rfl⟩
  obtain ⟨k, hk⟩ := h0₁
  obtain ⟨m, hm⟩ := h0₂
  have hk0 : k = 0 := by
    by_contra hk_ne
    have c1 := congrArg (fun p ↦ p.verts.card) hk
    have c2 := congrArg (fun p ↦ p.verts.card) hm
    rw [seq_zero, card_verts_seq_of_pos R₂ (Nat.pos_of_ne_zero hk_ne)] at c1
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rw [seq_zero, seq_zero] at c2; omega
    · rw [seq_zero, card_verts_seq_of_pos R₁ hm_pos] at c2; omega
  subst hk0
  have hbase : R₁.base = R₂.base := by simpa using hk.symm
  obtain ⟨n, hn⟩ : R₁.seq 1 ∈ Set.range R₂.seq := h ▸ ⟨1, rfl⟩
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn0' : n = 0 := by omega
    subst hn0'
    have c := congrArg (fun p ↦ p.verts.card) hn
    rw [seq_zero, card_verts_seq_of_pos R₁ Nat.one_pos, hbase] at c
    omega
  have hleaf : R₁.varLeaf = R₂.varLeaf := by
    classical
    have hv := congrArg ForestNimPos.verts hn
    rw [verts_seq_of_pos R₁ Nat.one_pos, verts_seq_of_pos R₂ hn_pos, hbase] at hv
    have hmem : R₁.varLeaf ∈ insert R₂.varLeaf R₂.base.verts :=
      hv ▸ Finset.mem_insert_self R₁.varLeaf R₂.base.verts
    rcases Finset.mem_insert.mp hmem with h_eq | h_in
    · exact h_eq
    · exact (R₁.varLeaf_notMem (hbase ▸ h_in)).elim
  have hn1 : n = 1 := by
    have hsz := congrArg (fun p : ForestNimPos V ↦ p.size R₁.varLeaf) hn
    rw [R₁.size_seq_varLeaf, hleaf, R₂.size_seq_varLeaf] at hsz
    exact hsz
  subst hn1
  exact eq_of_seq_eq_of_pos Nat.one_pos hn.symm hleaf

/-- Within any ray `R`, `R.seq n` sees `R.seq m` if and only if `m < n`. -/
theorem adj_seq_iff (R : ForestRay V) {n m : ℕ} :
    (forestNimDigraph V).Adj (R.seq n) (R.seq m) ↔ m < n := by
  rw [forestNimDigraph_adj]
  constructor
  · rintro ⟨v, _, k, hk, hq⟩
    have hlt : (R.seq m).totalCoins < (R.seq n).totalCoins :=
      hq ▸ ForestNimPos.totalCoins_move_lt hk
    rw [totalCoins_seq, totalCoins_seq] at hlt
    omega
  · intro hmn
    have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le m) hmn
    exact ⟨R.varLeaf, R.isPlayable_varLeaf_of_pos hn, m, by simpa using hmn,
      (R.move_seq_varLeaf hn m).symm⟩

end Basic

/-! ### 2. Propositions 2.1, 2.2, 2.3 and P-Completion on `ForestRay` -/

section Propositions

variable {V : Type*}

/-- Ray `R` **sees** ray `R'` (`R → R'`) if `R.seq n` sees `R'.seq n` for all `n : ℕ`. -/
def Sees (R R' : ForestRay V) : Prop :=
  ∀ n : ℕ, (forestNimDigraph V).Adj (R.seq n) (R'.seq n)

theorem sees_def (R R' : ForestRay V) :
    R.Sees R' = ∀ n : ℕ, (forestNimDigraph V).Adj (R.seq n) (R'.seq n) := by rfl

@[simp, grind =]
theorem sees_iff {R R' : ForestRay V} :
    R.Sees R' ↔ ∀ n : ℕ, (forestNimDigraph V).Adj (R.seq n) (R'.seq n) := by rfl

/-- Any ray seen by `R` shares the same variable leaf `R.varLeaf`. -/
theorem Sees.varLeaf_eq {R R' : ForestRay V} (h : R.Sees R') : R'.varLeaf = R.varLeaf := by
  let K : ℕ := R.base.totalCoins + 1
  obtain ⟨u, _, m, hm, hm_eq⟩ := forestNimDigraph_adj.mp (h K)
  by_contra hne
  have h1 : (R'.seq K).size R'.varLeaf = K := R'.size_seq_varLeaf K
  have hle_move : ((R.seq K).move u m).size R'.varLeaf ≤ (R.seq K).size R'.varLeaf := by
    by_cases hu : R'.varLeaf = u
    · subst hu; rw [ForestNimPos.move_size_self]; omega
    · rw [ForestNimPos.move_size_of_ne _ hu]
  have h2 : (R.seq K).size R'.varLeaf = R.base.size R'.varLeaf := R.size_seq_of_ne hne K
  have h3 : R.base.size R'.varLeaf ≤ R.base.totalCoins := by
    by_cases hmem : R'.varLeaf ∈ R.base.verts
    · rw [ForestNimPos.totalCoins_eq_sum_verts]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
    · have : R.base.size R'.varLeaf = 0 := by
        by_contra hnz
        exact hmem (ForestNimPos.mem_verts_iff.mpr (Nat.pos_of_ne_zero hnz))
      omega
  rw [hm_eq] at h1
  omega

/-- Construct the ray through `p` and `p.move l m` by varying playable vertex `l`. -/
noncomputable def ofPlayable (p : ForestNimPos V) (l : V) : ForestRay V := by
  classical
  let N : Finset V := p.verts.filter fun v ↦ p.graph.Adj l v
  exact
    { base := p.move l 0
      varLeaf := l
      varLeaf_notMem := by simp [ForestNimPos.move_verts_zero]
      attach := if hN : N.Nonempty then some hN.choose else none
      attach_mem := by
        intro v hv
        split_ifs at hv with hN
        cases Option.some.inj hv
        obtain ⟨hv_verts, hadj⟩ := Finset.mem_filter.mp hN.choose_spec
        rw [ForestNimPos.move_verts_zero]
        exact Finset.mem_erase.mpr ⟨(p.graph.ne_of_adj hadj).symm, hv_verts⟩ }

private lemma ofPlayable_posGraph {p : ForestNimPos V} {l : V} (hl : p.IsPlayable l) :
    (ofPlayable p l).posGraph = p.graph := by
  classical
  obtain ⟨_, hl_sub⟩ := ForestNimPos.isPlayable_iff.mp hl
  dsimp [ofPlayable, posGraph]
  set N : Finset V := p.verts.filter fun v ↦ p.graph.Adj l v
  split_ifs with hN
  · simp only [ForestNimPos.move_graph, ↓reduceIte]
    obtain ⟨_, hadj₀⟩ := Finset.mem_filter.mp hN.choose_spec
    ext x y
    simp only [sup_adj, deleteIncidenceSet_adj, SimpleGraph.edge_adj]
    constructor
    · rintro (⟨hxy, _, _⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩)
      · exact hxy
      · exact hadj₀.symm
      · exact hadj₀
    · intro hxy
      by_cases hxl : x = l
      · subst hxl
        have hy : y = hN.choose := hl_sub hxy hadj₀
        subst hy
        exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, p.graph.ne_of_adj hadj₀⟩
      · by_cases hyl : y = l
        · subst hyl
          have hx : x = hN.choose := hl_sub hxy.symm hadj₀
          subst hx
          exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, p.graph.ne_of_adj hadj₀.symm⟩
        · exact Or.inl ⟨hxy, hxl, hyl⟩
  · simp only [ForestNimPos.move_graph, ↓reduceIte]
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hN
    ext x y
    simp only [deleteIncidenceSet_adj]
    refine ⟨fun h ↦ h.1, fun hxy ↦ ⟨hxy, ?_, ?_⟩⟩
    · intro hxl; subst hxl; exact hN (adj_mem_verts hxy).2 hxy
    · intro hyl; subst hyl; exact hN (adj_mem_verts hxy).1 hxy.symm

theorem ofPlayable_seq {p : ForestNimPos V} {l : V} (hl : p.IsPlayable l) (k : ℕ) :
    (ofPlayable p l).seq k = p.move l k := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [ofPlayable]
  · ext x y
    · rw [seq_size_of_pos _ hk]; simp [ofPlayable]
    · rw [seq_graph_of_pos _ hk, ofPlayable_posGraph hl, ForestNimPos.move_graph]
      simp [Nat.ne_of_gt hk]

theorem ofPlayable_seq_self {p : ForestNimPos V} {l : V} (hl : p.IsPlayable l) :
    (ofPlayable p l).seq (p.size l) = p := by
  rw [ofPlayable_seq hl]
  have hpos : 0 < p.size l := ForestNimPos.mem_verts_iff.mp (ForestNimPos.isPlayable_iff.mp hl).1
  ext x y
  · simp
  · rw [ForestNimPos.move_graph]; simp [Nat.ne_of_gt hpos]

/-- For any `p, q` with `p → q` in `forestNimDigraph V`, there exists a unique `ForestRay V`
containing `p` and `q`. -/
theorem existsUnique_of_adj {p q : ForestNimPos V} (hpq : (forestNimDigraph V).Adj p q) :
    ∃! R : ForestRay V, p ∈ R ∧ q ∈ R := by
  obtain ⟨l, hl, m, hm, rfl⟩ := forestNimDigraph_adj.mp hpq
  refine ⟨ofPlayable p l,
    ⟨⟨p.size l, ofPlayable_seq_self hl⟩, ⟨m, ofPlayable_seq hl m⟩⟩, ?_⟩
  rintro R' ⟨⟨n, rfl⟩, ⟨k, hk⟩⟩
  have hkn : k < n := R'.adj_seq_iff.mp (forestNimDigraph_adj.mpr ⟨l, hl, m, hm, hk⟩)
  have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le k) hkn
  have hleaf : R'.varLeaf = l := by
    by_contra hne
    have h1 : (R'.seq k).size R'.varLeaf = k := R'.size_seq_varLeaf k
    rw [hk, ForestNimPos.move_size_of_ne _ hne, R'.size_seq_varLeaf] at h1
    omega
  have hn_eq : (R'.seq n).size l = n := hleaf ▸ R'.size_seq_varLeaf n
  have hseq_self : (ofPlayable (R'.seq n) l).seq n = R'.seq n := by
    have := ofPlayable_seq_self hl
    rwa [hn_eq] at this
  exact (eq_of_seq_eq_of_pos hn_pos hseq_self hleaf.symm).symm

/-- Non-variable playable leaves in `R.seq n` (`n > 0`) are playable in `R.seq k` for all `k`. -/
theorem isPlayable_seq_of_ne_varLeaf {R : ForestRay V} {n : ℕ} (hn : 0 < n) {w : V}
    (hw_ne : w ≠ R.varLeaf) (hw : (R.seq n).IsPlayable w) (k : ℕ) :
    (R.seq k).IsPlayable w := by
  obtain ⟨hw_mem, hw_sub⟩ := ForestNimPos.isPlayable_iff.mp hw
  have hw_base : w ∈ R.base.verts := by
    rw [ForestNimPos.mem_verts_iff, ← R.size_seq_of_ne hw_ne n]
    exact ForestNimPos.mem_verts_iff.mp hw_mem
  rw [ForestNimPos.isPlayable_iff]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨hw_base, fun a ha b hb ↦ hw_sub ?_ ?_⟩
    · rw [R.seq_graph_of_pos hn]; exact R.base_le_posGraph ha
    · rw [R.seq_graph_of_pos hn]; exact R.base_le_posGraph hb
  · refine ⟨ForestNimPos.mem_verts_iff.mpr ?_, ?_⟩
    · rw [R.size_seq_of_ne hw_ne k]; exact ForestNimPos.mem_verts_iff.mp hw_base
    · rw [R.seq_graph_of_pos hk, ← R.seq_graph_of_pos hn]; exact hw_sub

/-- Moving a non-variable playable leaf `w ≠ R.varLeaf` of `R` to `m` produces a ray `R.moveRay w
hw_ne m` seen by `R`. -/
noncomputable def moveRay (R : ForestRay V) (w : V) (hw_ne : w ≠ R.varLeaf) (m : ℕ) :
    ForestRay V where
  base := R.base.move w m
  varLeaf := R.varLeaf
  varLeaf_notMem := by
    rw [ForestNimPos.mem_verts_iff, ForestNimPos.move_size_of_ne _ hw_ne.symm, size_base_varLeaf]
    exact Nat.lt_irrefl 0
  attach := by classical exact if m = 0 ∧ R.attach = some w then none else R.attach
  attach_mem := by
    classical
    intro v hv
    split_ifs at hv with hcond
    have hv_base : v ∈ R.base.verts := R.attach_mem v hv
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rw [ForestNimPos.move_verts_zero]
      exact Finset.mem_erase.mpr ⟨fun hvw ↦ hcond ⟨rfl, hv.trans (congrArg some hvw)⟩, hv_base⟩
    · rw [ForestNimPos.move_verts_of_pos _ _ hm_pos]
      exact Finset.mem_insert_of_mem hv_base

@[simp]
theorem moveRay_varLeaf (R : ForestRay V) (w : V) (hw_ne : w ≠ R.varLeaf) (m : ℕ) :
    (R.moveRay w hw_ne m).varLeaf = R.varLeaf := by rfl

@[simp]
theorem moveRay_seq (R : ForestRay V) {w : V} (hw_ne : w ≠ R.varLeaf) (m k : ℕ) :
    (R.moveRay w hw_ne m).seq k = (R.seq k).move w m := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [moveRay]
  · ext x y
    · rw [seq_size_of_pos _ hk, ForestNimPos.move_size, seq_size_of_pos R hk]
      dsimp [moveRay]
      rw [ForestNimPos.move_size, Finsupp.update_comm _ hw_ne]
    · rw [seq_graph_of_pos _ hk, ForestNimPos.move_graph, seq_graph_of_pos R hk]
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp only [↓reduceIte]
        dsimp only [posGraph, moveRay]
        cases ha : R.attach with
        | none => simp [ForestNimPos.move_graph]
        | some v =>
          by_cases hvw : v = w
          · subst hvw
            simp only [true_and, ↓reduceIte, ForestNimPos.move_graph,
              deleteIncidenceSet_adj, sup_adj, SimpleGraph.edge_adj]
            refine ⟨fun ⟨h, hav, hbv⟩ ↦ ⟨Or.inl h, hav, hbv⟩, ?_⟩
            rintro ⟨h | ⟨⟨rfl, _⟩ | ⟨_, rfl⟩, _⟩, hav, hbv⟩
            · exact ⟨h, hav, hbv⟩
            · exact (hav rfl).elim
            · exact (hbv rfl).elim
          · have hne_some : ¬ (some v : Option V) = some w := fun h ↦ hvw (Option.some.inj h)
            simp only [true_and, hne_some, ↓reduceIte, ForestNimPos.move_graph,
              sup_adj, deleteIncidenceSet_adj, SimpleGraph.edge_adj]
            constructor
            · rintro (⟨hab, haw, hbw⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hab_ne⟩)
              · exact ⟨Or.inl hab, haw, hbw⟩
              · exact ⟨Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hab_ne⟩, hvw, hw_ne.symm⟩
              · exact ⟨Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hab_ne⟩, hw_ne.symm, hvw⟩
            · rintro ⟨hab | ⟨hsym, hab_ne⟩, haw, hbw⟩
              · exact Or.inl ⟨hab, haw, hbw⟩
              · exact Or.inr ⟨hsym, hab_ne⟩
      · simp [Nat.ne_of_gt hm_pos, posGraph, moveRay, ForestNimPos.move_graph]

theorem sees_moveRay {R : ForestRay V} {n : ℕ} (hn : 0 < n) {w : V} (hw_ne : w ≠ R.varLeaf)
    (hw : (R.seq n).IsPlayable w) {m : ℕ} (hm : m < (R.seq n).size w) :
    R.Sees (R.moveRay w hw_ne m) := by
  intro k
  rw [moveRay_seq, forestNimDigraph_adj]
  refine ⟨w, isPlayable_seq_of_ne_varLeaf hn hw_ne hw k, m, ?_, rfl⟩
  rwa [R.size_seq_of_ne hw_ne k, ← R.size_seq_of_ne hw_ne n]

/-- Given `R : ForestRay V`, `n > 0`, and `p ∉ R` with `R.seq n → p`, there exists a unique ray
`R'` such that `R.Sees R'` and `p ∈ R'`; moreover `R'.seq n = p`. -/
theorem existsUnique_sees_of_adj {R : ForestRay V} {n : ℕ} (hn : 0 < n) {p : ForestNimPos V}
    (hp_notMem : p ∉ R) (hadj : (forestNimDigraph V).Adj (R.seq n) p) :
    (∃! R' : ForestRay V, R.Sees R' ∧ p ∈ R') ∧
      ∀ R' : ForestRay V, R.Sees R' → p ∈ R' → R'.seq n = p := by
  obtain ⟨w, hw, m, hm, rfl⟩ := forestNimDigraph_adj.mp hadj
  have hw_ne : w ≠ R.varLeaf := by
    intro hweq; subst hweq
    exact hp_notMem ⟨m, (R.move_seq_varLeaf hn m).symm⟩
  have hforce : ∀ R'' : ForestRay V, R.Sees R'' → (R.seq n).move w m ∈ R'' →
      R''.seq n = (R.seq n).move w m := by
    intro R'' hsees'' ⟨k, hk⟩
    have hkn : k = n := by
      by_contra hne_kn
      obtain ⟨u, _, m', _, hm'_eq⟩ := forestNimDigraph_adj.mp (hsees'' k)
      rw [hk] at hm'_eq
      have hu_eq : u = w := by
        by_contra huw
        have hsz := congrArg (fun q : ForestNimPos V ↦ q.size w) hm'_eq
        rw [ForestNimPos.move_size_self, ForestNimPos.move_size_of_ne _ (Ne.symm huw),
          R.size_seq_of_ne hw_ne k, ← R.size_seq_of_ne hw_ne n] at hsz
        omega
      subst hu_eq
      have hvar := congrArg (fun q : ForestNimPos V ↦ q.size R.varLeaf) hm'_eq
      rw [ForestNimPos.move_size_of_ne _ hw_ne.symm, ForestNimPos.move_size_of_ne _ hw_ne.symm,
        R.size_seq_varLeaf, R.size_seq_varLeaf] at hvar
      exact hne_kn hvar.symm
    subst hkn; exact hk
  let R' := R.moveRay w hw_ne m
  have hsees : R.Sees R' := sees_moveRay hn hw_ne hw hm
  have hseq_n : R'.seq n = (R.seq n).move w m := moveRay_seq R hw_ne m n
  refine ⟨⟨R', ⟨hsees, ⟨n, hseq_n⟩⟩, ?_⟩, hforce⟩
  rintro R'' ⟨hsees'', hmem''⟩
  have hseq'' := hforce R'' hsees'' hmem''
  exact eq_of_seq_eq_of_pos hn (hseq''.trans hseq_n.symm) hsees''.varLeaf_eq

/-- Playable leaves of `R.seq n` (`n > 0`) other than `R.varLeaf`. -/
noncomputable def otherPlayableLeavesAt (R : ForestRay V) (n : ℕ) : Finset V := by
  classical
  exact ((R.seq n).verts.erase R.varLeaf).filter fun v ↦ (R.seq n).IsPlayable v

/-- Playable leaves of `R.seq 1` other than `R.varLeaf`. -/
noncomputable def otherPlayableLeaves (R : ForestRay V) : Finset V :=
  R.otherPlayableLeavesAt 1

theorem mem_otherPlayableLeavesAt_iff {R : ForestRay V} {n : ℕ} {w : V} :
    w ∈ R.otherPlayableLeavesAt n ↔ w ≠ R.varLeaf ∧ (R.seq n).IsPlayable w := by
  classical
  simp only [otherPlayableLeavesAt, Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨hne, _⟩, hp⟩ ↦ ⟨hne, hp⟩,
    fun ⟨hne, hp⟩ ↦ ⟨⟨hne, (ForestNimPos.isPlayable_iff.mp hp).1⟩, hp⟩⟩

theorem mem_otherPlayableLeaves_iff {R : ForestRay V} {w : V} :
    w ∈ R.otherPlayableLeaves ↔ w ≠ R.varLeaf ∧ (R.seq 1).IsPlayable w :=
  mem_otherPlayableLeavesAt_iff

/-- The **leaf sum** of `R`: sum of stack sizes of all playable leaves of `R.seq 1` excluding
`R.varLeaf`. -/
noncomputable def leafSum (R : ForestRay V) : ℕ :=
  ∑ w ∈ R.otherPlayableLeaves, (R.seq 1).size w

theorem leafSum_def (R : ForestRay V) :
    R.leafSum = ∑ w ∈ R.otherPlayableLeaves, (R.seq 1).size w := by rfl

/-- Replacing `R.seq 1` by `R.seq n` for any `n > 0` yields the same leaf sum. -/
theorem leafSum_eq_of_pos (R : ForestRay V) {n : ℕ} (hn : 0 < n) :
    R.leafSum = ∑ w ∈ R.otherPlayableLeavesAt n, (R.seq n).size w := by
  rw [leafSum_def]
  refine Finset.sum_congr ?_ fun w hw ↦ ?_
  · ext w
    rw [mem_otherPlayableLeaves_iff, mem_otherPlayableLeavesAt_iff]
    exact ⟨fun ⟨hne, hp1⟩ ↦ ⟨hne, isPlayable_seq_of_ne_varLeaf Nat.one_pos hne hp1 n⟩,
      fun ⟨hne, hpn⟩ ↦ ⟨hne, isPlayable_seq_of_ne_varLeaf hn hne hpn 1⟩⟩
  · rw [mem_otherPlayableLeavesAt_iff] at hw
    rw [R.size_seq_of_ne hw.1 1, R.size_seq_of_ne hw.1 n]

/-- Finite set of all rays seen by `R`. -/
noncomputable def seenRays (R : ForestRay V) : Finset (ForestRay V) := by
  classical
  exact R.otherPlayableLeaves.attach.biUnion fun w ↦
    (Finset.range ((R.seq 1).size w.1)).image fun m ↦
      R.moveRay w.1 (mem_otherPlayableLeaves_iff.mp w.2).1 m

@[simp]
theorem mem_seenRays_iff {R R' : ForestRay V} : R' ∈ R.seenRays ↔ R.Sees R' := by
  classical
  simp only [seenRays, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image,
    Finset.mem_range, Subtype.exists]
  constructor
  · rintro ⟨w, hw, m, hm, rfl⟩
    obtain ⟨hw_ne, hw_play⟩ := mem_otherPlayableLeaves_iff.mp hw
    exact sees_moveRay Nat.one_pos hw_ne hw_play hm
  · intro hsees
    obtain ⟨w, hw_play, m, hm, hseq1⟩ := forestNimDigraph_adj.mp (hsees 1)
    have hw_ne : w ≠ R.varLeaf := by
      intro hweq; subst hweq
      have hm0 : m = 0 := by have := R.size_seq_varLeaf 1; omega
      subst hm0
      rw [R.move_seq_varLeaf Nat.one_pos 0, R.seq_zero] at hseq1
      have hsz := congrArg (fun p : ForestNimPos V ↦ p.size R.varLeaf) hseq1
      rw [← hsees.varLeaf_eq, R'.size_seq_varLeaf 1, hsees.varLeaf_eq, R.size_base_varLeaf] at hsz
      omega
    refine ⟨w, mem_otherPlayableLeaves_iff.mpr ⟨hw_ne, hw_play⟩, m, hm, ?_⟩
    apply eq_of_seq_eq_of_pos Nat.one_pos
    · rw [moveRay_seq, ← hseq1]
    · exact hsees.varLeaf_eq.symm

/-- Any `ForestRay` `R` sees finitely many rays, and the number of rays seen by `R` equals
`R.leafSum`. -/
@[simp]
theorem card_seenRays (R : ForestRay V) : R.seenRays.card = R.leafSum := by
  classical
  rw [seenRays, Finset.card_biUnion]
  · simp only [leafSum_def]
    rw [← Finset.sum_attach R.otherPlayableLeaves]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range _
    · intro m₁ m₂ heq
      have hseq := congrArg (fun Q : ForestRay V ↦ (Q.seq 1).size w.1) heq
      simpa [moveRay_seq, ForestNimPos.move_size_self] using hseq
  · intro w₁ _ w₂ _ hw_ne
    rw [Function.onFun, Finset.disjoint_left]
    intro Q hQ₁ hQ₂
    rw [Finset.mem_image] at hQ₁ hQ₂
    obtain ⟨m₁, hm₁, rfl⟩ := hQ₁
    obtain ⟨m₂, _, heq⟩ := hQ₂
    rw [Finset.mem_range] at hm₁
    have hne_val : w₁.1 ≠ w₂.1 := Subtype.coe_ne_coe.mpr hw_ne
    have hseq := congrArg (fun Q : ForestRay V ↦ (Q.seq 1).size w₁.1) heq
    rw [moveRay_seq, moveRay_seq, ForestNimPos.move_size_of_ne _ hne_val,
      ForestNimPos.move_size_self] at hseq
    omega

/-- At most one position in a ray `R` is a P-position. -/
theorem eq_of_isP_seq {R : ForestRay V} {n m : ℕ} (hn : (R.seq n).IsP) (hm : (R.seq m).IsP) :
    n = m := by
  rcases lt_trichotomy n m with hlt | rfl | hgt
  · exact ((ForestNimPos.isP_iff.mp hm _ (R.adj_seq_iff.mpr hlt)) hn).elim
  · rfl
  · exact ((ForestNimPos.isP_iff.mp hn _ (R.adj_seq_iff.mpr hgt)) hm).elim

/-- Every `ForestRay` `R` has an index `k ≤ R.leafSum + 1` such that `(R.seq k).IsP`. -/
theorem exists_isP_seq_le (R : ForestRay V) :
    ∃ k ≤ R.leafSum + 1, (R.seq k).IsP := by
  classical
  by_contra! hall
  have hisN : ∀ k ≤ R.leafSum + 1, (R.seq k).IsN := fun k hk ↦
    ForestNimPos.isN_iff_not_isP.mpr (hall k hk)
  let I : Finset ℕ := Finset.Icc 1 (R.leafSum + 1)
  have hex_ray : ∀ k ∈ I, ∃ R' ∈ R.seenRays, (R'.seq k).IsP := by
    intro k hk
    obtain ⟨hk_ge, hk_le⟩ := Finset.mem_Icc.mp hk
    have hk_pos : 0 < k := by omega
    obtain ⟨p, hadj, hpP⟩ := ForestNimPos.isN_iff.mp (hisN k hk_le)
    have hp_notMem : p ∉ R := by
      rintro ⟨j, rfl⟩
      have hjk : j < k := R.adj_seq_iff.mp hadj
      exact hall j (by omega) hpP
    obtain ⟨⟨R', ⟨hsees, hmem⟩, _⟩, hforce⟩ := existsUnique_sees_of_adj hk_pos hp_notMem hadj
    exact ⟨R', mem_seenRays_iff.mpr hsees, (hforce R' hsees hmem).symm ▸ hpP⟩
  choose f hf_mem hf_isP using fun k : I ↦ hex_ray k.1 k.2
  have hcard_lt : R.seenRays.card < I.attach.card := by
    rw [card_seenRays, Finset.card_attach, Nat.card_Icc]
    omega
  obtain ⟨k₁, _, k₂, _, hk_ne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt fun k _ ↦ hf_mem k
  exact hk_ne (Subtype.ext (eq_of_isP_seq (hf_isP k₁) (hfeq ▸ hf_isP k₂)))

/-- Every `ForestRay` `R` has a unique index `k : ℕ` such that `(R.seq k).IsP`. -/
theorem existsUnique_isP_seq (R : ForestRay V) : ∃! k : ℕ, (R.seq k).IsP := by
  obtain ⟨k, _, hk⟩ := R.exists_isP_seq_le
  exact ⟨k, hk, fun m hm ↦ eq_of_isP_seq hm hk⟩

/-- The **P-completion** of `R`: the unique index `R.pCompletion : ℕ` at which `R.seq` is a
P-position. -/
noncomputable def pCompletion (R : ForestRay V) : ℕ :=
  (R.existsUnique_isP_seq).exists.choose

@[simp]
theorem isP_seq_pCompletion (R : ForestRay V) : (R.seq R.pCompletion).IsP :=
  (R.existsUnique_isP_seq).exists.choose_spec

theorem isP_seq_iff_eq_pCompletion (R : ForestRay V) {n : ℕ} :
    (R.seq n).IsP ↔ n = R.pCompletion :=
  ⟨fun h ↦ eq_of_isP_seq h R.isP_seq_pCompletion, fun h ↦ h ▸ R.isP_seq_pCompletion⟩

/-- The P-completion of any `ForestRay` `R` satisfies `R.pCompletion ≤ R.leafSum + 1`. -/
theorem pCompletion_le_leafSum_add_one (R : ForestRay V) :
    R.pCompletion ≤ R.leafSum + 1 := by
  obtain ⟨k, hk_le, hkP⟩ := R.exists_isP_seq_le
  rwa [eq_of_isP_seq R.isP_seq_pCompletion hkP]

end Propositions

end ForestRay

/-! ### 3. Tree Nim Rays and Section 2 Statements on `TreeRay` -/

/-- A **Tree Nim ray** over vertex label type `V`: a `ForestRay V` whose positions `seq n` are all
connected Tree Nim positions (`IsTreeNimPos`). For any nonempty `r₀ : TreeNimPos V` and `v ∈
r₀.verts`, `TreeRay.mkAttach r₀ v hv l hl` constructs `r₀ #_v l`. -/
@[ext]
structure TreeRay (V : Type*) extends ForestRay V where
  /-- Every position along the ray is a `TreeNimPos`. -/
  isTree_seq : ∀ n : ℕ, (toForestRay.seq n).IsTreeNimPos

namespace TreeRay

variable {V : Type*}

/-- Characterization of when a `ForestRay` is a `TreeRay`: `base` is a `TreeNimPos` and `attach` is
`some v` whenever `base.verts` is nonempty. -/
theorem forall_isTreeNimPos_iff (R : ForestRay V) :
    (∀ n : ℕ, (R.seq n).IsTreeNimPos) ↔
      R.base.IsTreeNimPos ∧ (R.base.verts.Nonempty → R.attach.isSome) := by
  classical
  constructor
  · intro h
    refine ⟨by simpa using h 0, fun ⟨u, hu⟩ ↦ ?_⟩
    cases ha : R.attach with
    | some _ => simp
    | none =>
      have h1 := ForestNimPos.isTreeNimPos_iff.mp (h 1)
      let x : ((R.seq 1).verts : Set V) :=
        ⟨u, by rw [R.verts_seq_of_pos Nat.one_pos]; exact Finset.mem_insert_of_mem hu⟩
      let y : ((R.seq 1).verts : Set V) :=
        ⟨R.varLeaf, by rw [R.verts_seq_of_pos Nat.one_pos]; exact Finset.mem_insert_self _ _⟩
      obtain ⟨w⟩ := h1 x y
      have hreach : R.base.graph.Reachable u R.varLeaf := by
        have hw := w.map (SimpleGraph.Embedding.induce ((R.seq 1).verts : Set V)).toHom
        rw [R.seq_graph_of_pos Nat.one_pos, R.posGraph_none ha] at hw
        exact ⟨hw⟩
      exact (R.base.not_reachable_of_notMem R.varLeaf_notMem
        (fun heq ↦ R.varLeaf_notMem (heq ▸ hu)) hreach).elim
  · rintro ⟨hbase, hatt⟩ n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hbase
    · rw [ForestNimPos.isTreeNimPos_iff]
      have hbase' := ForestNimPos.isTreeNimPos_iff.mp hbase
      by_cases hne : R.base.verts.Nonempty
      · obtain ⟨v, ha⟩ := Option.isSome_iff_exists.mp (hatt hne)
        have hv : v ∈ R.base.verts := R.attach_mem v ha
        have hv_ne : v ≠ R.varLeaf := fun heq ↦ R.varLeaf_notMem (heq ▸ hv)
        have hmem_seq : ∀ {a : V}, a ∈ R.base.verts → a ∈ ((R.seq n).verts : Set V) := by
          intro a ha_mem
          rw [Finset.mem_coe, R.verts_seq_of_pos hn]
          exact Finset.mem_insert_of_mem ha_mem
        intro x y
        have liftBase : ∀ a (ha_mem : a ∈ R.base.verts),
            ((R.seq n).graph.induce ((R.seq n).verts : Set V)).Reachable
              ⟨v, hmem_seq hv⟩ ⟨a, hmem_seq ha_mem⟩ := by
          intro a ha_mem
          obtain ⟨q⟩ := hbase' ⟨v, hv⟩ ⟨a, ha_mem⟩
          have liftWalk : ∀ {b c : (R.base.verts : Set V)},
              (R.base.graph.induce (R.base.verts : Set V)).Walk b c →
              ((R.seq n).graph.induce ((R.seq n).verts : Set V)).Reachable
                ⟨b.1, hmem_seq b.2⟩ ⟨c.1, hmem_seq c.2⟩ := by
            intro b c q'
            induction q' with
            | nil => exact Reachable.refl _
            | @cons b d c hbd rest ih =>
              have hadj : ((R.seq n).graph.induce ((R.seq n).verts : Set V)).Adj
                  ⟨b.1, hmem_seq b.2⟩ ⟨d.1, hmem_seq d.2⟩ := by
                change (R.seq n).graph.Adj b.1 d.1
                rw [R.seq_graph_of_pos hn]
                exact R.base_le_posGraph hbd
              exact hadj.reachable.trans ih
          exact liftWalk q
        have hreach_v : ∀ z : ((R.seq n).verts : Set V),
            ((R.seq n).graph.induce ((R.seq n).verts : Set V)).Reachable
              ⟨v, hmem_seq hv⟩ z := by
          rintro ⟨z, hz⟩
          have hz' : z ∈ insert R.varLeaf R.base.verts := by rwa [← R.verts_seq_of_pos hn]
          rcases Finset.mem_insert.mp hz' with rfl | hz_base
          · refine Adj.reachable ?_
            change (R.seq n).graph.Adj v R.varLeaf
            rw [R.seq_graph_of_pos hn, R.posGraph_some ha, sup_adj, SimpleGraph.edge_adj]
            exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hv_ne⟩
          · exact liftBase z hz_base
        exact (hreach_v x).symm.trans (hreach_v y)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rintro ⟨xv, hxv⟩ ⟨yv, hyv⟩
        have hx' : xv ∈ insert R.varLeaf R.base.verts := by rwa [← R.verts_seq_of_pos hn]
        have hy' : yv ∈ insert R.varLeaf R.base.verts := by rwa [← R.verts_seq_of_pos hn]
        rw [hne] at hx' hy'
        simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hx' hy'
        subst hx' hy'
        exact Reachable.refl _

/-- Adjoin a variable leaf `l ∉ r₀.verts` to a Tree Nim position `r₀` at `v ∈ r₀.verts` (`r₀ #_v
l`). -/
def mkAttach (r₀ : TreeNimPos V) (v : V) (hv : v ∈ r₀.verts) (l : V) (hl : l ∉ r₀.verts) :
    TreeRay V where
  base := r₀.toForestNimPos
  varLeaf := l
  varLeaf_notMem := hl
  attach := some v
  attach_mem _ h := Option.some.inj h ▸ hv
  isTree_seq := (forall_isTreeNimPos_iff _).mpr ⟨r₀.isTreeNim, fun _ ↦ rfl⟩

/-- Single-vertex Tree Nim ray over `r₀ = 0` with variable leaf `l`. -/
def mkSingle (l : V) : TreeRay V where
  base := 0
  varLeaf := l
  varLeaf_notMem := by simp
  attach := none
  attach_mem _ h := by simp at h
  isTree_seq := (forall_isTreeNimPos_iff _).mpr ⟨ForestNimPos.isTreeNimPos_zero, by simp⟩

/-- The `n`-th `TreeNimPos V` along `R`. -/
noncomputable def seq (R : TreeRay V) (n : ℕ) : TreeNimPos V :=
  ⟨R.toForestRay.seq n, R.isTree_seq n⟩

@[simp]
theorem toForestNimPos_seq (R : TreeRay V) (n : ℕ) :
    (R.seq n).toForestNimPos = R.toForestRay.seq n := by rfl

instance instMembership : Membership (TreeNimPos V) (TreeRay V) :=
  ⟨fun R p ↦ p ∈ Set.range R.seq⟩

@[simp] theorem mem_iff {R : TreeRay V} {p : TreeNimPos V} :
    p ∈ R ↔ ∃ n : ℕ, R.seq n = p := by rfl

theorem mem_iff_toForestNimPos {R : TreeRay V} {p : TreeNimPos V} :
    p ∈ R ↔ p.toForestNimPos ∈ R.toForestRay := by
  simp only [mem_iff, ForestRay.mem_iff]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, congrArg TreeNimPos.toForestNimPos hn⟩,
    fun ⟨n, hn⟩ ↦ ⟨n, toForestNimPos_inj hn⟩⟩

/-- Within any `TreeRay` `R`, `R.seq n` sees `R.seq m` if and only if `m < n`. -/
theorem adj_seq_iff (R : TreeRay V) {n m : ℕ} :
    (treeNimDigraph V).Adj (R.seq n) (R.seq m) ↔ m < n := by
  rw [treeNimDigraph_adj, toForestNimPos_seq, toForestNimPos_seq, R.toForestRay.adj_seq_iff]

/-- A `TreeRay` `R` sees `R'` if `R.seq n` sees `R'.seq n` for all `n : ℕ`. -/
def Sees (R R' : TreeRay V) : Prop :=
  ∀ n : ℕ, (treeNimDigraph V).Adj (R.seq n) (R'.seq n)

@[simp]
theorem sees_iff_toForestRay {R R' : TreeRay V} :
    R.Sees R' ↔ R.toForestRay.Sees R'.toForestRay := by
  simp [Sees, ForestRay.Sees]

/-- For any `p, q : TreeNimPos V` with `p → q`, there exists a unique `TreeRay V` containing `p`
and `q`. -/
theorem existsUnique_of_adj {p q : TreeNimPos V} (hpq : (treeNimDigraph V).Adj p q) :
    ∃! R : TreeRay V, p ∈ R ∧ q ∈ R := by
  have hpq_f : (forestNimDigraph V).Adj p.toForestNimPos q.toForestNimPos :=
    treeNimDigraph_adj.mp hpq
  obtain ⟨l, hl, m, hm, hq⟩ := forestNimDigraph_adj.mp hpq_f
  let Rf := ForestRay.ofPlayable p.toForestNimPos l
  have hRf_tree : ∀ k : ℕ, (Rf.seq k).IsTreeNimPos := fun k ↦ by
    rw [ForestRay.ofPlayable_seq hl]
    exact p.isTreeNim.move hl k
  let Rt : TreeRay V := ⟨Rf, hRf_tree⟩
  have hp_mem : p ∈ Rt := by
    rw [mem_iff_toForestNimPos]
    exact ⟨p.size l, ForestRay.ofPlayable_seq_self hl⟩
  have hq_mem : q ∈ Rt := by
    rw [mem_iff_toForestNimPos, hq]
    exact ⟨m, ForestRay.ofPlayable_seq hl m⟩
  refine ⟨Rt, ⟨hp_mem, hq_mem⟩, ?_⟩
  rintro R' ⟨hp', hq'⟩
  obtain ⟨_, _, huniq⟩ := ForestRay.existsUnique_of_adj hpq_f
  have heq : R'.toForestRay = Rf :=
    (huniq R'.toForestRay ⟨mem_iff_toForestNimPos.mp hp', mem_iff_toForestNimPos.mp hq'⟩).trans
      (huniq Rf ⟨⟨p.size l, ForestRay.ofPlayable_seq_self hl⟩,
        hq ▸ ⟨m, ForestRay.ofPlayable_seq hl m⟩⟩).symm
  exact TreeRay.ext (congrArg ForestRay.base heq) (congrArg ForestRay.varLeaf heq)
    (congrArg ForestRay.attach heq)

/-- Given `R : TreeRay V`, `n > 0`, and `p ∉ R` with `R.seq n → p`, there exists a unique `R' :
TreeRay V` with `R.Sees R'` and `p ∈ R'`; moreover `R'.seq n = p`. -/
theorem existsUnique_sees_of_adj {R : TreeRay V} {n : ℕ} (hn : 0 < n) {p : TreeNimPos V}
    (hp_notMem : p ∉ R) (hadj : (treeNimDigraph V).Adj (R.seq n) p) :
    (∃! R' : TreeRay V, R.Sees R' ∧ p ∈ R') ∧
      ∀ R' : TreeRay V, R.Sees R' → p ∈ R' → R'.seq n = p := by
  have hp_not_f : p.toForestNimPos ∉ R.toForestRay :=
    mt mem_iff_toForestNimPos.mpr hp_notMem
  have hadj_f : (forestNimDigraph V).Adj (R.toForestRay.seq n) p.toForestNimPos := by
    simpa using treeNimDigraph_adj.mp hadj
  obtain ⟨w, hw, m, hm, hmove⟩ := forestNimDigraph_adj.mp hadj_f
  have hw_ne : w ≠ R.varLeaf := by
    intro hweq; subst hweq
    exact hp_not_f ⟨m, (hmove.trans (R.toForestRay.move_seq_varLeaf hn m)).symm⟩
  let Rf' := R.toForestRay.moveRay w hw_ne m
  have hRf'_tree : ∀ k : ℕ, (Rf'.seq k).IsTreeNimPos := fun k ↦ by
    rw [ForestRay.moveRay_seq]
    exact (R.isTree_seq k).move (ForestRay.isPlayable_seq_of_ne_varLeaf hn hw_ne hw k) m
  let Rt' : TreeRay V := ⟨Rf', hRf'_tree⟩
  obtain ⟨⟨_, _, huniq_f⟩, hforce_f⟩ :=
    ForestRay.existsUnique_sees_of_adj hn hp_not_f hadj_f
  have hsees' : R.Sees Rt' := sees_iff_toForestRay.mpr (ForestRay.sees_moveRay hn hw_ne hw hm)
  have hp_in' : p ∈ Rt' := by
    rw [mem_iff_toForestNimPos, hmove]
    exact ⟨n, ForestRay.moveRay_seq R.toForestRay hw_ne m n⟩
  have hforce : ∀ R'' : TreeRay V, R.Sees R'' → p ∈ R'' → R''.seq n = p := fun R'' hs hm' ↦
    toForestNimPos_inj
      (hforce_f R''.toForestRay (sees_iff_toForestRay.mp hs) (mem_iff_toForestNimPos.mp hm'))
  refine ⟨⟨Rt', ⟨hsees', hp_in'⟩, fun R'' ⟨hs, hm'⟩ ↦ ?_⟩, hforce⟩
  have heq₁ := huniq_f R''.toForestRay
    ⟨sees_iff_toForestRay.mp hs, mem_iff_toForestNimPos.mp hm'⟩
  have heq₂ := huniq_f Rt'.toForestRay
    ⟨sees_iff_toForestRay.mp hsees', mem_iff_toForestNimPos.mp hp_in'⟩
  have heq : R''.toForestRay = Rt'.toForestRay := heq₁.trans heq₂.symm
  exact TreeRay.ext (congrArg ForestRay.base heq) (congrArg ForestRay.varLeaf heq)
    (congrArg ForestRay.attach heq)

/-- Leaf sum of a `TreeRay`. -/
noncomputable def leafSum (R : TreeRay V) : ℕ := R.toForestRay.leafSum

/-- Finite set of `TreeRay`s seen by `R`. -/
noncomputable def seenRays (R : TreeRay V) : Finset (TreeRay V) := by
  classical
  exact R.toForestRay.seenRays.attach.image fun Rf ↦
    ⟨Rf.1, fun k ↦ by
      obtain ⟨w, hw, m, _, hmove⟩ :=
        forestNimDigraph_adj.mp ((ForestRay.mem_seenRays_iff.mp Rf.2) k)
      exact hmove ▸ (R.isTree_seq k).move hw m⟩

@[simp]
theorem mem_seenRays_iff {R R' : TreeRay V} : R' ∈ R.seenRays ↔ R.Sees R' := by
  classical
  simp only [seenRays, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨Rf, hRf, rfl⟩
    exact sees_iff_toForestRay.mpr (ForestRay.mem_seenRays_iff.mp hRf)
  · intro hs
    exact ⟨R'.toForestRay, ForestRay.mem_seenRays_iff.mpr (sees_iff_toForestRay.mp hs),
      TreeRay.ext rfl rfl rfl⟩

/-- Any `TreeRay` `R` sees `R.leafSum` rays. -/
@[simp]
theorem card_seenRays (R : TreeRay V) : R.seenRays.card = R.leafSum := by
  classical
  rw [seenRays, Finset.card_image_of_injective, Finset.card_attach, leafSum,
    R.toForestRay.card_seenRays]
  intro a b hab
  exact Subtype.ext (congrArg TreeRay.toForestRay hab)

/-- P-completion index of a `TreeRay`. -/
noncomputable def pCompletion (R : TreeRay V) : ℕ := R.toForestRay.pCompletion

theorem isP_seq_pCompletion (R : TreeRay V) : (R.seq R.pCompletion).IsP := by
  rw [TreeNimPos.isP_iff_toForestNimPos, toForestNimPos_seq]
  exact R.toForestRay.isP_seq_pCompletion

theorem isP_seq_iff_eq_pCompletion (R : TreeRay V) {n : ℕ} :
    (R.seq n).IsP ↔ n = R.pCompletion := by
  rw [TreeNimPos.isP_iff_toForestNimPos, toForestNimPos_seq]
  exact R.toForestRay.isP_seq_iff_eq_pCompletion

/-- Every `TreeRay` has a unique P-completion. -/
theorem existsUnique_isP_seq (R : TreeRay V) : ∃! k : ℕ, (R.seq k).IsP := by
  simp_rw [TreeNimPos.isP_iff_toForestNimPos, toForestNimPos_seq]
  exact R.toForestRay.existsUnique_isP_seq

/-- The P-completion of any `TreeRay` `R` satisfies `R.pCompletion ≤ R.leafSum + 1`. -/
theorem pCompletion_le_leafSum_add_one (R : TreeRay V) :
    R.pCompletion ≤ R.leafSum + 1 :=
  R.toForestRay.pCompletion_le_leafSum_add_one

end TreeRay

end Papers.arxiv_2401_07943
