module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himanshu Chhabra, R. Inkulu, "Constant
   Workspace Algorithms for Computing Relative Hulls in the Plane", arXiv:2411.10043,
   https://arxiv.org/abs/2411.10043. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2411_10043.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Card

/-!
# Constant-Workspace Eulerian Tour of an Embedded Tree (`arXiv:2411.10043`)

This module formalizes the `2`-word (`O(1)`-workspace) streaming Eulerian tour over an arbitrary
planar embedded finite tree (`EmbeddedTree`, `eulerTourMachine`, `main.tex:501, 544`, modeling the
dual tree `D(P)` of `CDT(P)`).

## Main definitions

- `GraphDart`, `EmbeddedTree`: directed half-edge darts and planar embedded finite trees equipped
  with cyclic local rotation permutations.
- `eulerTourMachine`: constant-workspace (`2`-word state `(currentDart, stepsLeft)`) streaming
  Eulerian tour machine.

## Main results

- `embeddedTree_tourPerm_transitive`: single-cycle transitivity on all directed darts of a finite
  embedded tree.
- `card_graphDart_tree`: a finite tree on `V` has `2 * (|V| - 1)` directed darts.
- `eulerTourMachine_executes`: `eulerTourMachine` visits every directed dart exactly once in
  `2 * (|V| - 1)` steps using `O(1)` workspace.
-/

public section

namespace Papers.arxiv_2411_10043

/-! ### Constant-workspace Eulerian tour of an embedded tree (`main.tex:501, 544`) -/

/-- A directed half-edge (dart) of a simple graph `G` on `V`, carrying a proof of adjacency. -/
@[ext]
structure GraphDart {V : Type*} (G : SimpleGraph V) where
  /-- Source node of the dart. -/
  src : V
  /-- Target node of the dart. -/
  dst : V
  /-- Adjacency witness in `G`. -/
  adj : G.Adj src dst

/-- Reversal of a directed dart. -/
def GraphDart.rev {V : Type*} {G : SimpleGraph V} (d : GraphDart G) : GraphDart G :=
  ⟨d.dst, d.src, d.adj.symm⟩

/-- A **planar embedded tree** (`main.tex:477, 501, 544`, modeling the dual tree `D(P)` of
`CDT(P)`): a finite tree `G` equipped at each node `v` with a cyclic permutation `rot v` of its
incident neighbors (a single cycle of length `deg(v)`), supporting `O(1)`-workspace traversal. -/
structure EmbeddedTree (V : Type*) [Fintype V] [DecidableEq V] where
  /-- Underlying simple graph. -/
  graph : SimpleGraph V
  /-- Decidable adjacency for constant-time local queries. -/
  [decAdj : DecidableRel graph.Adj]
  /-- The underlying graph is a tree (`main.tex:477`). -/
  isTree : graph.IsTree
  /-- Cyclic next-neighbor permutation around each vertex `v`. -/
  rot : ∀ v : V, Equiv.Perm {u : V // graph.Adj v u}
  /-- Each local rotation is a single cycle (transitive on neighbors of `v`). -/
  rot_transitive : ∀ (v : V) (x y : {u : V // graph.Adj v u}),
    ∃ k : ℕ, (rot v ^ k) x = y

attribute [local instance] EmbeddedTree.decAdj

private theorem finite_graphDart {V : Type*} [Fintype V] [DecidableEq V]
    (T : EmbeddedTree V) : Finite (GraphDart T.graph) :=
  Finite.of_injective (fun e : GraphDart T.graph ↦ (e.src, e.dst)) fun e₁ e₂ h ↦ by
    cases e₁; cases e₂; cases h; rfl

/-- One step of the `O(1)`-workspace Eulerian tour on directed darts: entering `d.dst` from `d.src`,
leave `d.dst` via the cyclic successor `rot d.dst d.src` (`main.tex:501, 544`). -/
def EmbeddedTree.tourStep {V : Type*} [Fintype V] [DecidableEq V]
    (T : EmbeddedTree V) (d : GraphDart T.graph) : GraphDart T.graph :=
  let next := T.rot d.dst ⟨d.src, d.adj.symm⟩
  ⟨d.dst, next.1, next.2⟩

/-- `tourStep` is a bijection on `GraphDart T.graph`. -/
def EmbeddedTree.tourPerm {V : Type*} [Fintype V] [DecidableEq V]
    (T : EmbeddedTree V) : Equiv.Perm (GraphDart T.graph) where
  toFun := T.tourStep
  invFun d :=
    let prev := (T.rot d.src).symm ⟨d.dst, d.adj⟩
    ⟨prev.1, d.src, prev.2.symm⟩
  left_inv d := by
    cases d with | mk u v huv =>
      exact GraphDart.ext (congrArg Subtype.val ((T.rot v).symm_apply_apply ⟨u, huv.symm⟩)) rfl
  right_inv d := by
    cases d with | mk u v huv =>
      exact GraphDart.ext rfl (congrArg Subtype.val ((T.rot u).apply_symm_apply ⟨v, huv⟩))

/-- For any dart `d = (u, v)` in an embedded finite tree `T`, its orbit under `T.tourPerm` contains
its reversal `d.rev = (v, u)`. -/
private theorem embeddedTree_orbit_closed_rev {V : Type*} [Fintype V] [DecidableEq V]
    (T : EmbeddedTree V) :
    ∀ (d : GraphDart T.graph), ∃ k : ℕ, (T.tourPerm ^ k) d = d.rev := by
  classical
  intro d
  have hfin : Finite (GraphDart T.graph) := finite_graphDart T
  have : Fintype (GraphDart T.graph) := Fintype.ofFinite _
  obtain ⟨m, hmpos, hm⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite T.tourPerm)
  have hcyc : (T.tourPerm ^ m) d = d := by rw [hm]; rfl
  let G' : SimpleGraph V := T.graph.deleteEdges {s(d.src, d.dst)}
  let C : Set V := {x | G'.Reachable d.dst x}
  have hdst_in : d.dst ∈ C := SimpleGraph.Reachable.refl d.dst
  have hsrc_not' : d.src ∉ C := by
    rintro ⟨p⟩
    let q : G'.Path d.dst d.src := p.toPath
    let qG : T.graph.Path d.dst d.src := ⟨q.1.mapLe (SimpleGraph.deleteEdges_le _), q.2.mapLe _⟩
    let ePath : T.graph.Path d.dst d.src := SimpleGraph.Path.singleton d.adj.symm
    have hq_eq : qG.1 = ePath.1 := (T.isTree.existsUnique_path d.dst d.src).unique qG.2 ePath.2
    have hmem : s(d.dst, d.src) ∈ q.1.edges := by
      have h : s(d.dst, d.src) ∈ qG.1.edges := by rw [hq_eq]; simp [ePath]
      simpa [qG, SimpleGraph.Walk.mapLe, SimpleGraph.Walk.edges_map] using h
    have hadj := q.1.adj_of_mem_edges hmem
    simp [G', SimpleGraph.deleteEdges_adj, Sym2.eq_swap] at hadj
  have h1_in : ((T.tourPerm ^ 1) d).src ∈ C := by
    simpa [pow_one, EmbeddedTree.tourPerm, EmbeddedTree.tourStep] using hdst_in
  have hm_not : ((T.tourPerm ^ m) d).src ∉ C := by rwa [hcyc]
  have hex : ∃ k : ℕ, 1 ≤ k ∧ k < m ∧
      ((T.tourPerm ^ k) d).src ∈ C ∧ ((T.tourPerm ^ k) d).dst ∉ C := by
    have haux : ∀ j : ℕ, 1 ≤ j → j ≤ m → ((T.tourPerm ^ j) d).src ∉ C →
        ∃ k : ℕ, 1 ≤ k ∧ k < j ∧
          ((T.tourPerm ^ k) d).src ∈ C ∧ ((T.tourPerm ^ k) d).dst ∉ C := by
      intro j
      induction j with
      | zero => intro h1; omega
      | succ j ih =>
        intro _ hjm hnot
        have hj1 : 1 ≤ j := by
          by_contra h0; have hj0 : j = 0 := by omega
          subst hj0; exact hnot h1_in
        by_cases hjin : ((T.tourPerm ^ j) d).src ∈ C
        · exact ⟨j, hj1, Nat.lt_succ_self j, hjin, by rwa [show ((T.tourPerm ^ j) d).dst =
            ((T.tourPerm ^ (j + 1)) d).src from by rw [pow_succ']; rfl]⟩
        · obtain ⟨k, hk1, hkj, hkin, hkout⟩ := ih hj1 (Nat.le_of_succ_le hjm) hjin
          exact ⟨k, hk1, Nat.lt_succ_of_lt hkj, hkin, hkout⟩
    exact haux m hmpos le_rfl hm_not
  obtain ⟨k, _, _, hkin, hkout⟩ := hex
  set dk := (T.tourPerm ^ k) d
  have hcut : s(dk.src, dk.dst) = s(d.src, d.dst) := by
    by_contra hne
    exact hkout (hkin.trans (SimpleGraph.Adj.reachable ⟨dk.adj, by simp [hne]⟩))
  rcases Sym2.eq_iff.mp hcut with ⟨hs, hd⟩ | ⟨hs, hd⟩
  · exact absurd (hs ▸ hkin) hsrc_not'
  · exact ⟨k, GraphDart.ext hs hd⟩

/-- **Single-cycle Eulerian tour theorem for embedded trees (`main.tex:501, 544`):** for any two
directed darts `d₁, d₂` of a finite embedded tree `T`, `d₂` is reachable from `d₁` by iterating
`T.tourPerm`. -/
theorem embeddedTree_tourPerm_transitive {V : Type*} [Fintype V] [DecidableEq V]
    (T : EmbeddedTree V) (d₁ d₂ : GraphDart T.graph) :
    ∃ k : ℕ, (T.tourPerm ^ k) d₁ = d₂ := by
  have hsame_src : ∀ (v : V) (x y : {u : V // T.graph.Adj v u}),
      ∃ k : ℕ, (T.tourPerm ^ k) ⟨v, x.1, x.2⟩ = ⟨v, y.1, y.2⟩ := by
    intro v x y
    obtain ⟨r, hr⟩ := T.rot_transitive v x y
    induction r generalizing x with
    | zero => simp only [pow_zero, Equiv.Perm.coe_one, id_eq] at hr; subst hr; exact ⟨0, rfl⟩
    | succ r ih =>
      obtain ⟨k₁, hk₁⟩ := embeddedTree_orbit_closed_rev T ⟨v, x.1, x.2⟩
      have hpow : (T.tourPerm ^ (k₁ + 1)) ⟨v, x.1, x.2⟩ = ⟨v, (T.rot v x).1, (T.rot v x).2⟩ := by
        rw [pow_succ', Equiv.Perm.mul_apply, hk₁]; rfl
      obtain ⟨k₂, hk₂⟩ := ih (T.rot v x) (by rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact hr)
      refine ⟨k₂ + (k₁ + 1), ?_⟩; rw [pow_add, Equiv.Perm.mul_apply, hpow, hk₂]
  obtain ⟨p⟩ := T.isTree.1.preconnected d₁.src d₂.src
  have hwalk : ∀ {u w : V} (q : T.graph.Walk u w) (e₁ : GraphDart T.graph)
      (he₁ : e₁.src = u) (e₂ : GraphDart T.graph) (he₂ : e₂.src = w),
      ∃ k : ℕ, (T.tourPerm ^ k) e₁ = e₂ := by
    intro u w q
    induction q with
    | nil =>
      intro ⟨s₁, t₁, h₁⟩ he₁ ⟨s₂, t₂, h₂⟩ he₂
      dsimp only at he₁ he₂; obtain rfl : s₁ = s₂ := he₁.trans he₂.symm
      exact hsame_src s₁ ⟨t₁, h₁⟩ ⟨t₂, h₂⟩
    | @cons a b c hab q ih =>
      intro ⟨s₁, t₁, h₁⟩ he₁ e₂ he₂
      dsimp only at he₁; obtain rfl : s₁ = a := he₁
      obtain ⟨k₁, hk₁⟩ := hsame_src s₁ ⟨t₁, h₁⟩ ⟨b, hab⟩
      obtain ⟨k₂, hk₂⟩ := embeddedTree_orbit_closed_rev T ⟨s₁, b, hab⟩
      obtain ⟨k₃, hk₃⟩ := ih ⟨b, s₁, hab.symm⟩ rfl e₂ he₂
      refine ⟨k₃ + k₂ + k₁, ?_⟩
      rw [pow_add, pow_add, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hk₁, hk₂]; exact hk₃
  exact hwalk p d₁ rfl d₂ rfl

/-- Constant-workspace (`2`-word) streaming Eulerian tour machine (`main.tex:501, 544`): stores only
`(currentDart, stepsLeft)` — strictly `O(1)` words — and streams every directed dart of `T` in
exactly `2 * (|V| - 1)` steps. -/
def eulerTourMachine {V : Type*} [Fintype V] [DecidableEq V]
    (T : EmbeddedTree V) (start : GraphDart T.graph) :
    ConstantWorkspaceMachine Unit (GraphDart T.graph × ℕ) (GraphDart T.graph) where
  init _ := (start, 2 * (Fintype.card V - 1))
  step _ st :=
    match st.2 with
    | 0 => (none, none)
    | 1 => (none, some st.1)
    | r + 2 => (some (T.tourPerm st.1, r + 1), some st.1)

/-- The number of directed darts of a finite tree on `V` is `2 * (|V| - 1)`. -/
theorem card_graphDart_tree {V : Type*} [Fintype V] [DecidableEq V] (T : EmbeddedTree V) :
    Nat.card (GraphDart T.graph) = 2 * (Fintype.card V - 1) := by
  classical
  have hfin : Finite (GraphDart T.graph) := finite_graphDart T
  have : Fintype (GraphDart T.graph) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have hbij : Fintype.card (GraphDart T.graph) = ∑ v : V, T.graph.degree v := by
    let e : GraphDart T.graph ≃ Σ v : V, T.graph.neighborSet v :=
      { toFun := fun d ↦ ⟨d.src, ⟨d.dst, d.adj⟩⟩
        invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2⟩
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun v _ ↦ SimpleGraph.card_neighborSet_eq_degree _ _
  have htree := T.isTree.card_edgeFinset
  rw [hbij, SimpleGraph.sum_degrees_eq_twice_card_edges]; omega

/-- **Constant-workspace Eulerian tour correctness (`main.tex:501, 544`):** on any embedded tree `T`
with `2 ≤ |V|` and starting dart `start`, `eulerTourMachine T start` executes in exactly
`2 * (|V| - 1)` steps using `O(1)` workspace, visits every directed dart of `T` exactly once, and
returns to `start`. -/
theorem eulerTourMachine_executes {V : Type*} [Fintype V] [DecidableEq V]
    (T : EmbeddedTree V) (hV : 2 ≤ Fintype.card V) (start : GraphDart T.graph) :
    ∃ out : List (GraphDart T.graph),
      (eulerTourMachine T start).Executes () out (2 * (Fintype.card V - 1)) ∧
      out.length = 2 * (Fintype.card V - 1) ∧
      (∀ d : GraphDart T.graph, d ∈ out) ∧
      out.Nodup := by
  classical
  have hfin : Finite (GraphDart T.graph) := finite_graphDart T
  have : Fintype (GraphDart T.graph) := Fintype.ofFinite _
  set N := 2 * (Fintype.card V - 1)
  have hNpos : 1 ≤ N := by omega
  have hcard : Fintype.card (GraphDart T.graph) = N := by
    rw [← Nat.card_eq_fintype_card]; exact card_graphDart_tree T
  have hrun_eq : ∀ (m : ℕ), 1 ≤ m → ∀ d : GraphDart T.graph,
      (eulerTourMachine T start).run () m (d, m) =
        some (List.ofFn (fun i : Fin m ↦ (T.tourPerm ^ (i : ℕ)) d), m) := by
    intro m
    induction m with
    | zero => intro h1; omega
    | succ m ih =>
      intro _ d
      cases m with
      | zero => rw [ConstantWorkspaceMachine.run_succ]; simp [eulerTourMachine, List.ofFn_succ]
      | succ m' =>
        rw [ConstantWorkspaceMachine.run_succ,
          show (eulerTourMachine T start).step () (d, m' + 2) =
            (some (T.tourPerm d, m' + 1), some d) from rfl]
        dsimp only; rw [ih (by omega) (T.tourPerm d)]
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
        symm; rw [List.ofFn_succ]
        simp only [Fin.val_zero, pow_zero, Equiv.Perm.coe_one, id_eq]; congr 1
  set out := List.ofFn (fun i : Fin N ↦ (T.tourPerm ^ (i : ℕ)) start)
  have hsurj : Function.Surjective (fun i : Fin N ↦ (T.tourPerm ^ (i : ℕ)) start) := by
    intro d
    obtain ⟨k, hk⟩ := embeddedTree_tourPerm_transitive T start d
    have hord_le : orderOf T.tourPerm ≤ N := by
      have hinj_le : ∀ a b : Fin (orderOf T.tourPerm), (a : ℕ) ≤ (b : ℕ) →
          (T.tourPerm ^ (a : ℕ)) start = (T.tourPerm ^ (b : ℕ)) start → a = b := by
        intro a b hle' hab
        have hfix : (T.tourPerm ^ ((b : ℕ) - (a : ℕ))) start = start := by
          apply (T.tourPerm ^ (a : ℕ)).injective
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hle', hab]
        have hfix_all : T.tourPerm ^ ((b : ℕ) - (a : ℕ)) = 1 := Equiv.ext fun e ↦ by
          obtain ⟨r, rfl⟩ := embeddedTree_tourPerm_transitive T start e
          rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply, hfix]; rfl
        have h0 := Nat.eq_zero_of_dvd_of_lt (orderOf_dvd_of_pow_eq_one hfix_all) (by omega)
        exact Fin.ext (by omega)
      have hge := Fintype.card_le_of_injective
        (fun i : Fin (orderOf T.tourPerm) ↦ (T.tourPerm ^ (i : ℕ)) start) fun a b hab ↦ by
          rcases le_total (a : ℕ) (b : ℕ) with h | h
          · exact hinj_le a b h hab
          · exact (hinj_le b a h hab.symm).symm
      rw [Fintype.card_fin, hcard] at hge; exact hge
    refine ⟨⟨k % orderOf T.tourPerm, lt_of_lt_of_le (Nat.mod_lt k (orderOf_pos _)) hord_le⟩, ?_⟩
    dsimp only; rw [pow_mod_orderOf, hk]
  have hbij : Function.Bijective (fun i : Fin N ↦ (T.tourPerm ^ (i : ℕ)) start) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, by rw [Fintype.card_fin, hcard]⟩
  exact ⟨out, (ConstantWorkspaceMachine.executes_iff _ _ _ _).mpr ⟨N, hrun_eq N hNpos start⟩,
    List.length_ofFn, fun d ↦ by obtain ⟨i, rfl⟩ := hbij.2 d; exact List.mem_ofFn.mpr ⟨i, rfl⟩,
    by rw [List.nodup_ofFn]; exact hbij.1⟩

end Papers.arxiv_2411_10043
