module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Soto, Victor Verdugo, "Prophet Upper
   Bounds for Online Matching and Auctions", arXiv:2410.12756, https://arxiv.org/abs/2410.12756.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Cslib.Probability.PMF
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.EquivFin

/-!
# Core Definitions for Online 2-Bounded Auctions and Prophet Matching

This module formalizes the model of Section 2 (`sec:prelim`) of José Soto and Victor Verdugo,
*Prophet Upper Bounds for Online Matching and Auctions* (`arXiv:2410.12756`).

## Main definitions

- `WeightFn G`: nonnegative weight functions on the edge set of a simple graph `G`.
- `IsFeasibleAllocation G M`: allocations of edges to agents forming a matching with distinct
  edges assigned to distinct agents (bridged to Mathlib's `SimpleGraph.Subgraph.IsMatching`).
- `optValue G w` and `expectedOpt G D`: offline maximum matching weight and its expectation under
  the independent product distribution `jointDist D`.
- `IsSingleMinded D`, `IsSimpleEdgeArrival D`, `IsIID D`: structural restrictions for prophet
  matching and IID instances.
- `OnlineAlgorithm G A`: adaptive, history-dependent, per-step randomized online algorithms
  respecting matching feasibility.
- `expectedWeightOrder`, `expectedWeightRandomOrder`, `expectedWeightUniformSub`: expected weights
  under adversarial and uniformly random arrival orders.

## Main results

- `isFeasibleAllocation_iff_inj_and_isMatching`: equivalence with injectivity on assigned agents
  plus Mathlib's `SimpleGraph.Subgraph.IsMatching`.
- `tsum_runPMF_traceWeight_eq_expectedWeightFrom`: execution-trace expectation equals recursive
  Bellman expectation.
- `expectedWeightUniformSub_eq_step`: one-step random-order Bellman decomposition.
- `tsum_pure_mul`: point-mass expectation helper used in deterministic-arrival Bellman steps.
-/

public section

namespace Papers.arxiv_2410_12756

open scoped NNReal ENNReal

/-- A nonnegative weight function on the edges (size-2 item bundles) of a simple graph `G`.
Unassigned agents (`none`) receive weight `0` implicitly. -/
abbrev WeightFn {V : Type*} (G : SimpleGraph V) : Type _ :=
  G.edgeSet → ℝ≥0

/-- Two edges of `G` are vertex-disjoint (share no incident vertex). -/
@[expose] def EdgesDisjoint {V : Type*} {G : SimpleGraph V} (e₁ e₂ : G.edgeSet) : Prop :=
  ∀ v : V, v ∈ (e₁ : Sym2 V) → v ∉ (e₂ : Sym2 V)

instance instDecidableEdgesDisjoint {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (e₁ e₂ : G.edgeSet) : Decidable (EdgesDisjoint e₁ e₂) :=
  inferInstanceAs (Decidable (∀ v : V, v ∈ (e₁ : Sym2 V) → v ∉ (e₂ : Sym2 V)))

/-- Vertex-disjointness of edges is symmetric. -/
theorem edgesDisjoint_symm {V : Type*} {G : SimpleGraph V} {e₁ e₂ : G.edgeSet}
    (h : EdgesDisjoint e₁ e₂) : EdgesDisjoint e₂ e₁ :=
  fun v hv₂ hv₁ ↦ h v hv₁ hv₂

/-- Vertex-disjoint edges are distinct. -/
theorem ne_of_edgesDisjoint {V : Type*} {G : SimpleGraph V} {e₁ e₂ : G.edgeSet}
    (h : EdgesDisjoint e₁ e₂) : e₁ ≠ e₂ := by
  intro heq
  subst heq
  rcases e₁ with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v => exact h u (Sym2.mem_mk_left u v) (Sym2.mem_mk_left u v)

/-- A feasible allocation `M : A → Option G.edgeSet` assigns edges to agents so that distinct
assigned agents receive vertex-disjoint edges (which in particular forbids assigning the same
edge to two distinct agents and ensures the assigned edges form a matching in `G`). -/
@[expose] def IsFeasibleAllocation {V A : Type*} (G : SimpleGraph V)
    (M : A → Option G.edgeSet) : Prop :=
  ∀ a₁ a₂ : A, a₁ ≠ a₂ → ∀ e₁ e₂ : G.edgeSet,
    M a₁ = some e₁ → M a₂ = some e₂ → EdgesDisjoint e₁ e₂

instance instDecidableIsFeasibleAllocation {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] {G : SimpleGraph V} [DecidableRel G.Adj]
    (M : A → Option G.edgeSet) :
    Decidable (IsFeasibleAllocation G M) :=
  inferInstanceAs (Decidable (∀ a₁ a₂ : A, a₁ ≠ a₂ → ∀ e₁ e₂ : G.edgeSet,
    M a₁ = some e₁ → M a₂ = some e₂ → EdgesDisjoint e₁ e₂))

/-- The empty allocation assigning `none` to every agent is feasible. -/
theorem isFeasibleAllocation_none {V A : Type*} (G : SimpleGraph V) :
    IsFeasibleAllocation G (fun _ : A ↦ none) := by
  intro _ _ _ _ _ h
  cases h

/-- The subgraph of `G` spanned by the edges assigned by `M`. -/
def allocationSubgraph {V A : Type*} (G : SimpleGraph V)
    (M : A → Option G.edgeSet) : G.Subgraph where
  verts := { v : V | ∃ (a : A) (e : G.edgeSet), M a = some e ∧ v ∈ (e : Sym2 V) }
  Adj u v := ∃ (a : A) (e : G.edgeSet), M a = some e ∧ (e : Sym2 V) = s(u, v)
  adj_sub := by
    intro u v ⟨_, e, _, he⟩
    have hmem : s(u, v) ∈ G.edgeSet := he ▸ e.2
    exact hmem
  edge_vert := by
    intro u v ⟨a, e, hM, he⟩
    exact ⟨a, e, hM, he.symm ▸ Sym2.mem_mk_left u v⟩
  symm := ⟨fun _ _ ⟨a, e, hM, he⟩ ↦ ⟨a, e, hM, by rw [he, Sym2.eq_swap]⟩⟩

/-- Equivalence between `IsFeasibleAllocation` and the literal definition from Section 2:
no two agents receive the same edge, and the assigned edges form a Mathlib matching in `G`. -/
theorem isFeasibleAllocation_iff_inj_and_isMatching {V A : Type*} (G : SimpleGraph V)
    (M : A → Option G.edgeSet) :
    IsFeasibleAllocation G M ↔
      (∀ a₁ a₂ e, M a₁ = some e → M a₂ = some e → a₁ = a₂) ∧
        (allocationSubgraph G M).IsMatching := by
  constructor
  · intro hfeas
    refine ⟨?_, ?_⟩
    · intro a₁ a₂ e h₁ h₂
      by_contra hne
      exact ne_of_edgesDisjoint (hfeas a₁ a₂ hne e e h₁ h₂) rfl
    · intro v ⟨a, e, hM, hv⟩
      rcases e with ⟨e₀, he₀⟩
      induction e₀ using Sym2.ind with
      | _ x y =>
        simp only [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl
        · refine ⟨y, ⟨a, ⟨s(v, y), he₀⟩, hM, rfl⟩, ?_⟩
          intro w ⟨a', e', hM', he'⟩
          by_cases ha : a' = a
          · subst ha
            have heq : e' = ⟨s(v, y), he₀⟩ := Option.some.inj (hM'.symm.trans hM)
            have hsw : s(v, y) = s(v, w) := by
              simpa [heq] using he'
            have hmem : w ∈ (s(v, y) : Sym2 V) := by
              rw [hsw]; exact Sym2.mem_mk_right v w
            rcases Sym2.mem_iff.mp hmem with rfl | rfl
            · simp [hsw] at he₀
            · rfl
          · exfalso
            have hdisj := hfeas a' a ha e' ⟨s(v, y), he₀⟩ hM' hM
            exact hdisj v (by rw [he']; exact Sym2.mem_mk_left v w) (Sym2.mem_mk_left v y)
        · refine ⟨x, ⟨a, ⟨s(x, v), he₀⟩, hM, Sym2.eq_swap⟩, ?_⟩
          intro w ⟨a', e', hM', he'⟩
          by_cases ha : a' = a
          · subst ha
            have heq : e' = ⟨s(x, v), he₀⟩ := Option.some.inj (hM'.symm.trans hM)
            have hsw : s(x, v) = s(v, w) := by
              simpa [heq] using he'
            have hmem : w ∈ (s(x, v) : Sym2 V) := by
              rw [hsw]; exact Sym2.mem_mk_right v w
            rcases Sym2.mem_iff.mp hmem with rfl | rfl
            · rfl
            · simp [hsw] at he₀
          · exfalso
            have hdisj := hfeas a' a ha e' ⟨s(x, v), he₀⟩ hM' hM
            exact hdisj v (by rw [he']; exact Sym2.mem_mk_left v w) (Sym2.mem_mk_right x v)
  · rintro ⟨hinj, hmatch⟩ a₁ a₂ hne e₁ e₂ h₁ h₂ v hv₁ hv₂
    have hv_mem : v ∈ (allocationSubgraph G M).verts := ⟨a₁, e₁, h₁, hv₁⟩
    rcases hmatch hv_mem with ⟨w, hw, huniq⟩
    rcases e₁ with ⟨s₁, hs₁⟩
    rcases e₂ with ⟨s₂, hs₂⟩
    induction s₁ using Sym2.ind with
    | _ x₁ y₁ =>
      induction s₂ using Sym2.ind with
      | _ x₂ y₂ =>
        have hother₁ : ∃ u₁, (s(x₁, y₁) : Sym2 V) = s(v, u₁) := by
          rcases Sym2.mem_iff.mp hv₁ with rfl | rfl
          · exact ⟨y₁, rfl⟩
          · exact ⟨x₁, Sym2.eq_swap⟩
        have hother₂ : ∃ u₂, (s(x₂, y₂) : Sym2 V) = s(v, u₂) := by
          rcases Sym2.mem_iff.mp hv₂ with rfl | rfl
          · exact ⟨y₂, rfl⟩
          · exact ⟨x₂, Sym2.eq_swap⟩
        rcases hother₁ with ⟨u₁, hu₁⟩
        rcases hother₂ with ⟨u₂, hu₂⟩
        have hwu₁ : u₁ = w := huniq u₁ ⟨a₁, ⟨s(x₁, y₁), hs₁⟩, h₁, hu₁⟩
        have hwu₂ : u₂ = w := huniq u₂ ⟨a₂, ⟨s(x₂, y₂), hs₂⟩, h₂, hu₂⟩
        have heq : (⟨s(x₁, y₁), hs₁⟩ : G.edgeSet) = ⟨s(x₂, y₂), hs₂⟩ := by
          apply Subtype.ext
          change s(x₁, y₁) = s(x₂, y₂)
          rw [hu₁, hu₂, hwu₁, hwu₂]
        exact hne (hinj a₁ a₂ _ h₁ (heq ▸ h₂))

/-- Total weight of an allocation `M` under agent weight functions `w`. -/
@[expose] def allocationWeight {V A : Type*} [Fintype A] {G : SimpleGraph V}
    (w : A → WeightFn G) (M : A → Option G.edgeSet) : ℝ≥0 :=
  ∑ a : A, (M a).elim 0 (w a)

/-- Characterization of `allocationWeight` as the finite sum of per-agent assigned weights. -/
theorem allocationWeight_eq_sum {V A : Type*} [Fintype A] {G : SimpleGraph V}
    (w : A → WeightFn G) (M : A → Option G.edgeSet) :
    allocationWeight w M = ∑ a : A, (M a).elim 0 (w a) := by
  rfl

/-- Offline optimal weight `OPT(w)` for the 2-bounded auction problem (equation (1) of the
paper). -/
noncomputable def optValue {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : A → WeightFn G) : ℝ≥0 :=
  (Finset.univ.filter (IsFeasibleAllocation G)).sup (allocationWeight w)

/-- Every feasible allocation has weight at most `optValue G w`. -/
theorem le_optValue {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] {G : SimpleGraph V} [DecidableRel G.Adj]
    (w : A → WeightFn G) {M : A → Option G.edgeSet} (hM : IsFeasibleAllocation G M) :
    allocationWeight w M ≤ optValue G w := by
  unfold optValue
  exact Finset.le_sup (f := allocationWeight w) (by simp [hM])

/-- `optValue G w ≤ c` whenever every feasible allocation has weight at most `c`. -/
theorem optValue_le {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] {G : SimpleGraph V} [DecidableRel G.Adj]
    (w : A → WeightFn G) {c : ℝ≥0}
    (hc : ∀ M, IsFeasibleAllocation G M → allocationWeight w M ≤ c) :
    optValue G w ≤ c := by
  unfold optValue
  rw [Finset.sup_le_iff]
  intro M hM
  exact hc M (Finset.mem_filter.mp hM).2

/-- Characterization of `optValue G w = c` via a witness feasible allocation and an upper bound. -/
theorem optValue_eq_of_exists {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] {G : SimpleGraph V} [DecidableRel G.Adj]
    (w : A → WeightFn G) {c : ℝ≥0}
    (hup : ∀ M, IsFeasibleAllocation G M → allocationWeight w M ≤ c)
    (hwit : ∃ M, IsFeasibleAllocation G M ∧ allocationWeight w M = c) :
    optValue G w = c := by
  rcases hwit with ⟨M, hM, hMeq⟩
  exact le_antisymm (optValue_le w hup) (hMeq ▸ le_optValue w hM)

/-- Single-minded agents (prophet matching): each agent puts all nonzero weight in every
realization in the support of its distribution on a single fixed edge of `G`. -/
@[expose] def IsSingleMinded {V A : Type*} {G : SimpleGraph V}
    (D : A → PMF (WeightFn G)) : Prop :=
  ∀ a : A, ∃ e : G.edgeSet, ∀ w ∈ (D a).support, ∀ e' : G.edgeSet, e' ≠ e → w e' = 0

/-- Stronger simple-graph edge-arrival property: distinct agents correspond to distinct edges of
the simple graph `G` (satisfied in particular by the Theorem 1(b) construction). -/
@[expose] def IsSimpleEdgeArrival {V A : Type*} {G : SimpleGraph V}
    (D : A → PMF (WeightFn G)) : Prop :=
  ∃ target : A ↪ G.edgeSet, ∀ a : A, ∀ w ∈ (D a).support, ∀ e' : G.edgeSet,
    e' ≠ target a → w e' = 0

/-- Every simple-graph edge-arrival instance is single-minded. -/
theorem isSingleMinded_of_isSimpleEdgeArrival {V A : Type*} {G : SimpleGraph V}
    {D : A → PMF (WeightFn G)} (h : IsSimpleEdgeArrival D) : IsSingleMinded D := by
  rcases h with ⟨target, htarget⟩
  exact fun a ↦ ⟨target a, htarget a⟩

/-- Identically distributed agents (prophet IID model): all agents share the same distribution. -/
@[expose] def IsIID {V A : Type*} {G : SimpleGraph V} (D : A → PMF (WeightFn G)) : Prop :=
  ∀ a₁ a₂ : A, D a₁ = D a₂

section JointDist

private theorem tsum_prod_finset_eq_prod_tsum {A β : Type*}
    (s : Finset A) (f : A → β → ℝ≥0∞) :
    (∑' g : {a : A // a ∈ s} → β, ∏ a : {a : A // a ∈ s}, f a.1 (g a)) =
      ∏ a ∈ s, ∑' x : β, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [tsum_fintype, Fintype.sum_unique]
    simp
  | insert a s ha ih =>
    let e : ({x : A // x ∈ insert a s} → β) ≃ β × ({x : A // x ∈ s} → β) :=
      { toFun := fun g ↦ (g ⟨a, Finset.mem_insert_self a s⟩,
          fun x ↦ g ⟨x.1, Finset.mem_insert_of_mem x.2⟩)
        invFun := fun p x ↦ if hx : x.1 = a then p.1 else
          p.2 ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩
        left_inv := by
          intro g
          funext ⟨x, hx⟩
          by_cases hxa : x = a
          · subst hxa; simp
          · simp [hxa]
        right_inv := by
          rintro ⟨b, h⟩
          ext
          · simp
          · rename_i x
            have hne : x.1 ≠ a := fun hxa ↦ ha (hxa ▸ x.2)
            simp [hne] }
    rw [← e.symm.tsum_eq]
    have hprod : ∀ p : β × ({x : A // x ∈ s} → β),
        (∏ x : {x : A // x ∈ insert a s}, f x.1 (e.symm p x)) =
          f a p.1 * ∏ x : {x : A // x ∈ s}, f x.1 (p.2 x) := by
      intro p
      have h1 : (∏ x : {x : A // x ∈ insert a s}, f x.1 (e.symm p x)) =
          ∏ x ∈ (insert a s).attach, f x.1 (e.symm p x) := rfl
      rw [h1]
      have hmem : (⟨a, Finset.mem_insert_self a s⟩ : {x // x ∈ insert a s}) ∈
          (insert a s).attach := Finset.mem_attach _ _
      rw [← Finset.mul_prod_erase _ _ hmem]
      congr 1
      · simp [e]
      · refine Finset.prod_bij (fun (x : {y // y ∈ insert a s})
            (hx : x ∈ (insert a s).attach.erase ⟨a, Finset.mem_insert_self a s⟩) ↦
            (⟨x.1, (Finset.mem_insert.mp x.2).resolve_left
              (fun hxa ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext hxa))⟩ : {y // y ∈ s}))
            (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · intro x₁ hx₁ x₂ hx₂ heq
          exact Subtype.ext (congrArg (fun z : {y // y ∈ s} ↦ z.1) heq)
        · intro y _
          refine ⟨⟨y.1, Finset.mem_insert_of_mem y.2⟩, ?_, by simp⟩
          rw [Finset.mem_erase]
          refine ⟨?_, Finset.mem_attach _ _⟩
          intro heq
          have hya : y.1 = a := congrArg Subtype.val heq
          exact ha (hya ▸ y.2)
        · intro x hx
          have hne : x.1 ≠ a := fun hxa ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext hxa)
          simp [e, hne]
    simp_rw [hprod]
    rw [tsum_prod']
    dsimp only
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right, ih, Finset.prod_insert ha]

private theorem tsum_prod_pi_eq_prod_tsum {A β : Type*} [Fintype A]
    (f : A → β → ℝ≥0∞) :
    (∑' g : A → β, ∏ a : A, f a (g a)) = ∏ a : A, ∑' x : β, f a x := by
  let e : (A → β) ≃ ({a : A // a ∈ (Finset.univ : Finset A)} → β) :=
    { toFun := fun g a ↦ g a.1
      invFun := fun g a ↦ g ⟨a, Finset.mem_univ a⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.symm.tsum_eq]
  have hrew : ∀ g : ({a : A // a ∈ (Finset.univ : Finset A)} → β),
      (∏ a : A, f a (e.symm g a)) =
        ∏ a : {a : A // a ∈ (Finset.univ : Finset A)}, f a.1 (g a) := by
    intro g
    exact Fintype.prod_equiv (Equiv.subtypeUnivEquiv Finset.mem_univ).symm
      (fun a : A ↦ f a (e.symm g a))
      (fun a : {a : A // a ∈ (Finset.univ : Finset A)} ↦ f a.1 (g a)) (fun _ ↦ rfl)
  simp_rw [hrew]
  exact tsum_prod_finset_eq_prod_tsum Finset.univ f

/-- Independent product `PMF` over a finite index type `A`, valid for arbitrary (possibly infinite)
codomains `β` such as `WeightFn G`. -/
noncomputable def jointDist {A β : Type*} [Fintype A] (D : A → PMF β) : PMF (A → β) :=
  ⟨fun f ↦ ∏ a : A, D a (f a), by
    rw [(CompleteLattice.summable (f := fun f : A → β ↦ ∏ a : A, D a (f a))).hasSum_iff,
      tsum_prod_pi_eq_prod_tsum]
    simp [PMF.tsum_coe]⟩

@[simp]
theorem jointDist_apply {A β : Type*} [Fintype A] (D : A → PMF β) (f : A → β) :
    jointDist D f = ∏ a : A, D a (f a) := by
  unfold jointDist
  rfl

/-- Product of mapped `PMF`s equals mapping the product `PMF`. -/
theorem jointDist_map {A α β : Type*} [Fintype A] (ν : A → PMF α) (f : A → α → β) :
    jointDist (fun a ↦ (ν a).map (f a)) = (jointDist ν).map (fun z a ↦ f a (z a)) := by
  classical
  ext w
  rw [jointDist_apply, PMF.map_apply]
  simp_rw [PMF.map_apply, jointDist_apply]
  rw [← tsum_prod_pi_eq_prod_tsum]
  congr 1
  ext z
  by_cases h : w = fun a ↦ f a (z a)
  · subst h
    simp
  · rw [ite_eq_right (fun hc ↦ (h hc).elim)]
    have hex : ∃ a, w a ≠ f a (z a) := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨a, ha⟩
    symm
    apply (Finset.prod_eq_zero (Finset.mem_univ a) _).symm
    exact ite_eq_right fun hc ↦ (ha hc).elim

/-- Expectation under a product of mapped distributions pulls back to the latent product space. -/
theorem tsum_jointDist_map_mul {A α β : Type*} [Fintype A] (ν : A → PMF α) (f : A → α → β)
    (k : (A → β) → ℝ≥0∞) :
    (∑' w : A → β, jointDist (fun a ↦ (ν a).map (f a)) w * k w) =
      ∑' z : A → α, jointDist ν z * k (fun a ↦ f a (z a)) := by
  rw [jointDist_map, Cslib.Probability.PMF.tsum_map_mul]

/-- Factoring the product expectation on `Fin (m + 1)` into coordinate `0` and the tail `Fin m`. -/
theorem tsum_jointDist_fin_succ {m : ℕ} {β : Type*} (D : Fin (m + 1) → PMF β)
    (k : (Fin (m + 1) → β) → ℝ≥0∞) :
    (∑' w : Fin (m + 1) → β, jointDist D w * k w) =
      ∑' x : β, D 0 x *
        ∑' w' : Fin m → β, jointDist (fun i ↦ D i.succ) w' * k (Fin.cons x w') := by
  let e : β × (Fin m → β) ≃ (Fin (m + 1) → β) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2
      invFun := fun w ↦ (w 0, fun i ↦ w i.succ)
      left_inv := by rintro ⟨x, w'⟩; ext <;> simp
      right_inv := by intro w; ext i; refine Fin.cases ?_ ?_ i <;> simp }
  rw [← e.tsum_eq, tsum_prod']
  congr 1
  ext x
  rw [← ENNReal.tsum_mul_left]
  congr 1
  ext w'
  simp only [e, Equiv.coe_fn_mk, jointDist_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    mul_assoc]

end JointDist

/-- Expected offline optimal weight `E[OPT]` of a 2-bounded auction instance `(G, D)`. -/
noncomputable def expectedOpt {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : A → PMF (WeightFn G)) : ℝ≥0∞ :=
  ∑' w : A → WeightFn G, jointDist D w * (optValue G w : ℝ≥0∞)

/-- Expansion of `expectedOpt` as a `tsum` over `jointDist D`. -/
theorem expectedOpt_eq_tsum {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : A → PMF (WeightFn G)) :
    expectedOpt G D = ∑' w : A → WeightFn G, jointDist D w * (optValue G w : ℝ≥0∞) := by
  unfold expectedOpt; rfl

/-- Pullback formula for `expectedOpt` when each agent's distribution is pushed forward from a
latent space `α`. -/
theorem expectedOpt_map {V A α : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ν : A → PMF α) (f : A → α → WeightFn G) :
    expectedOpt G (fun a ↦ (ν a).map (f a)) =
      ∑' z : A → α, jointDist ν z * (optValue G (fun a ↦ f a (z a)) : ℝ≥0∞) :=
  tsum_jointDist_map_mul ν f (fun w ↦ (optValue G w : ℝ≥0∞))

/-- History of past arrivals and irrevocable online choices (newest entry first). -/
abbrev History {V : Type*} (G : SimpleGraph V) (A : Type*) : Type _ :=
  List (A × WeightFn G × Option G.edgeSet)

/-- An edge `e` is available given past history `hist` if it is vertex-disjoint from every edge
previously assigned in `hist`. -/
@[expose] def EdgeAvailable {V A : Type*} {G : SimpleGraph V}
    (hist : History G A) (e : G.edgeSet) : Prop :=
  ∀ x ∈ hist, ∀ e' : G.edgeSet, x.2.2 = some e' → EdgesDisjoint e e'

/-- Every edge is available when the history is empty. -/
theorem edgeAvailable_nil {V A : Type*} {G : SimpleGraph V} (e : G.edgeSet) :
    EdgeAvailable ([] : History G A) e := by
  intro _ hx
  cases hx

/-- Availability after recording a choice `c`: equivalent to availability before `c` plus
disjointness from `c` if `c = some e'`. -/
theorem edgeAvailable_cons {V A : Type*} {G : SimpleGraph V}
    (a : A) (w : WeightFn G) (c : Option G.edgeSet) (hist : History G A) (e : G.edgeSet) :
    EdgeAvailable ((a, w, c) :: hist) e ↔
      (∀ e', c = some e' → EdgesDisjoint e e') ∧ EdgeAvailable hist e := by
  simp [EdgeAvailable]

/-- Whether a vertex `v` is already covered by some allocated edge in `hist`. -/
@[expose] def VertUsed {V A : Type*} {G : SimpleGraph V} (hist : History G A) (v : V) : Prop :=
  ∃ x ∈ hist, ∃ e : G.edgeSet, x.2.2 = some e ∧ v ∈ (e : Sym2 V)

/-- No vertex is used in the empty history. -/
@[simp]
theorem not_vertUsed_nil {V A : Type*} {G : SimpleGraph V} (v : V) :
    ¬ VertUsed ([] : History G A) v := by
  rintro ⟨_, hx, _⟩
  cases hx

/-- Vertex usage after recording a choice `c`. -/
theorem vertUsed_cons {V A : Type*} {G : SimpleGraph V}
    (a : A) (w : WeightFn G) (c : Option G.edgeSet) (hist : History G A) (v : V) :
    VertUsed ((a, w, c) :: hist) v ↔
      (∃ e : G.edgeSet, c = some e ∧ v ∈ (e : Sym2 V)) ∨ VertUsed hist v := by
  simp [VertUsed]

instance instDecidableEdgeAvailable {V A : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hist : History G A) (e : G.edgeSet) :
    Decidable (EdgeAvailable hist e) := by
  induction hist with
  | nil => exact isTrue (edgeAvailable_nil e)
  | cons hd tl ih =>
    rcases hd with ⟨a, w, c⟩
    exact decidable_of_iff _ (edgeAvailable_cons a w c tl e).symm

instance instDecidableVertUsed {V A : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hist : History G A) (v : V) :
    Decidable (VertUsed hist v) := by
  induction hist with
  | nil => exact isFalse (not_vertUsed_nil v)
  | cons hd tl ih =>
    rcases hd with ⟨a, w, c⟩
    exact decidable_of_iff _ (vertUsed_cons a w c tl v).symm

/-- An edge `e` is available iff neither of its endpoints is already used in `hist`. -/
theorem edgeAvailable_iff_not_vertUsed {V A : Type*} {G : SimpleGraph V}
    (hist : History G A) (e : G.edgeSet) :
    EdgeAvailable hist e ↔ ∀ v : V, v ∈ (e : Sym2 V) → ¬ VertUsed hist v := by
  constructor
  · intro hav v hv ⟨x, hx, e', hce', hve'⟩
    exact hav x hx e' hce' v hv hve'
  · intro hnot x hx e' hce' v hv hve'
    exact hnot v hv ⟨x, hx, e', hce', hve'⟩

/-- Adaptive, history-dependent, per-step randomized online algorithm for the 2-bounded auction
problem on `(G, A)`. Every deterministic online algorithm embeds via `PMF.pure`. -/
@[ext]
structure OnlineAlgorithm {V : Type*} (G : SimpleGraph V) (A : Type*) where
  /-- Randomized allocation rule at the current arrival `(a, w)` given history `hist`. -/
  choose : History G A → A → WeightFn G → PMF (Option G.edgeSet)
  /-- Every edge in the support of `choose hist a w` is vertex-disjoint from all previously
  allocated edges in `hist`. -/
  feasible : ∀ hist a w e, some e ∈ (choose hist a w).support → EdgeAvailable hist e

/-- Probability distribution over execution traces when running `alg` on remaining arrival order
`rem` starting from history `hist`. -/
noncomputable def runPMF {V A : Type*} {G : SimpleGraph V}
    (D : A → PMF (WeightFn G)) (alg : OnlineAlgorithm G A) :
    List A → History G A → PMF (History G A)
  | [], hist => PMF.pure hist
  | a :: rem, hist =>
      (D a).bind fun w ↦
        (alg.choose hist a w).bind fun c ↦
          runPMF D alg rem ((a, w, c) :: hist)

/-- Total realized weight collected along an execution trace `hist`. -/
def traceWeight {V A : Type*} {G : SimpleGraph V} : History G A → ℝ≥0
  | [] => 0
  | (_, w, c) :: hist => c.elim 0 w + traceWeight hist

/-- The allocation function extracted from a trace `hist`. -/
def traceAllocation {V A : Type*} [DecidableEq A] {G : SimpleGraph V} :
    History G A → A → Option G.edgeSet
  | [], _ => none
  | (a', _, c) :: hist, a => if a = a' then c else traceAllocation hist a

private def TraceValid {V A : Type*} {G : SimpleGraph V} : History G A → Prop
  | [] => True
  | (a, _, c) :: hist =>
      (∀ x ∈ hist, x.1 ≠ a) ∧
        (∀ e, c = some e → EdgeAvailable hist e) ∧
        TraceValid hist

private theorem mem_support_runPMF_traceValid {V A : Type*} {G : SimpleGraph V}
    (D : A → PMF (WeightFn G)) (alg : OnlineAlgorithm G A) :
    ∀ (rem : List A) (hist : History G A),
      rem.Nodup → (∀ a ∈ rem, ∀ x ∈ hist, x.1 ≠ a) → TraceValid hist →
      ∀ tr ∈ (runPMF D alg rem hist).support, TraceValid tr
  | [], hist, _, _, hval, tr, htr => by
    simp only [runPMF, PMF.support_pure, Set.mem_singleton_iff] at htr
    exact htr ▸ hval
  | a :: rem, hist, hnodup, hdisj, hval, tr, htr => by
    simp only [runPMF, PMF.mem_support_bind_iff] at htr
    rcases htr with ⟨w, _, c, hc, htr'⟩
    have hnodup' : rem.Nodup := (List.nodup_cons.mp hnodup).2
    have ha_not_rem : a ∉ rem := (List.nodup_cons.mp hnodup).1
    have hdisj' : ∀ b ∈ rem, ∀ x ∈ (a, w, c) :: hist, x.1 ≠ b := by
      intro b hb x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · intro hab
        dsimp only at hab
        exact ha_not_rem (hab ▸ hb)
      · exact hdisj b (List.mem_cons_of_mem a hb) x hx'
    have hval' : TraceValid ((a, w, c) :: hist) := by
      refine ⟨fun x hx ↦ hdisj a List.mem_cons_self x hx, ?_, hval⟩
      intro e hce
      exact alg.feasible hist a w e (hce ▸ hc)
    exact mem_support_runPMF_traceValid D alg rem ((a, w, c) :: hist) hnodup' hdisj' hval' tr htr'

private theorem traceAllocation_eq_some_mem {V A : Type*} [DecidableEq A] {G : SimpleGraph V} :
    ∀ (hist : History G A) (a : A) (e : G.edgeSet),
      traceAllocation hist a = some e → ∃ w, (a, w, some e) ∈ hist
  | [], _, _, h => by cases h
  | (a', w', c') :: hist, a, e, h => by
    simp only [traceAllocation] at h
    split_ifs at h with ha
    · subst ha
      exact ⟨w', by rw [h]; exact List.mem_cons_self⟩
    · rcases traceAllocation_eq_some_mem hist a e h with ⟨w, hw⟩
      exact ⟨w, List.mem_cons_of_mem _ hw⟩

private theorem isFeasibleAllocation_of_traceValid {V A : Type*} [DecidableEq A]
    {G : SimpleGraph V} :
    ∀ (hist : History G A), TraceValid hist → IsFeasibleAllocation G (traceAllocation hist)
  | [], _ => isFeasibleAllocation_none G
  | (a', w', c') :: hist, ⟨hfresh, hfeas_c, hval⟩ => by
    intro a₁ a₂ hne e₁ e₂ h₁ h₂
    simp only [traceAllocation] at h₁ h₂
    by_cases ha1 : a₁ = a' <;> by_cases ha2 : a₂ = a'
    · exact (hne (ha1.trans ha2.symm)).elim
    · simp only [ha1, ↓reduceIte, ha2] at h₁ h₂
      rcases traceAllocation_eq_some_mem hist a₂ e₂ h₂ with ⟨w₂, hw₂⟩
      exact hfeas_c e₁ h₁ (a₂, w₂, some e₂) hw₂ e₂ rfl
    · simp only [ha1, ↓reduceIte, ha2] at h₁ h₂
      rcases traceAllocation_eq_some_mem hist a₁ e₁ h₁ with ⟨w₁, hw₁⟩
      exact edgesDisjoint_symm (hfeas_c e₂ h₂ (a₁, w₁, some e₁) hw₁ e₁ rfl)
    · simp only [ha1, ↓reduceIte, ha2] at h₁ h₂
      exact isFeasibleAllocation_of_traceValid hist hval a₁ a₂ hne e₁ e₂ h₁ h₂

/-- Every execution trace produced by `runPMF D alg order []` on a duplicate-free arrival order
yields a feasible allocation of `G`. -/
theorem mem_support_runPMF_feasible {V A : Type*} [DecidableEq A] {G : SimpleGraph V}
    (D : A → PMF (WeightFn G)) (alg : OnlineAlgorithm G A) (order : List A)
    (horder : order.Nodup) {tr : History G A} (htr : tr ∈ (runPMF D alg order []).support) :
    IsFeasibleAllocation G (traceAllocation tr) :=
  isFeasibleAllocation_of_traceValid tr
    (mem_support_runPMF_traceValid D alg order [] horder
      (fun _ _ _ hx ↦ by cases hx) trivial tr htr)

/-- Recursive expected future weight collected by `alg` on remaining arrivals `rem` from history
`hist`. -/
noncomputable def expectedWeightFrom {V A : Type*} {G : SimpleGraph V}
    (D : A → PMF (WeightFn G)) (alg : OnlineAlgorithm G A) :
    List A → History G A → ℝ≥0∞
  | [], _ => 0
  | a :: rem, hist =>
      ∑' w : WeightFn G, D a w *
        ∑' c : Option G.edgeSet, alg.choose hist a w c *
          (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) +
            expectedWeightFrom D alg rem ((a, w, c) :: hist))

@[simp]
theorem expectedWeightFrom_nil {V A : Type*} {G : SimpleGraph V}
    (D : A → PMF (WeightFn G)) (alg : OnlineAlgorithm G A) (hist : History G A) :
    expectedWeightFrom D alg [] hist = 0 := by
  simp [expectedWeightFrom]

theorem expectedWeightFrom_cons {V A : Type*} {G : SimpleGraph V}
    (D : A → PMF (WeightFn G)) (alg : OnlineAlgorithm G A) (a : A) (rem : List A)
    (hist : History G A) :
    expectedWeightFrom D alg (a :: rem) hist =
      ∑' w : WeightFn G, D a w *
        ∑' c : Option G.edgeSet, alg.choose hist a w c *
          (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) +
            expectedWeightFrom D alg rem ((a, w, c) :: hist)) := by
  simp [expectedWeightFrom]

/-- The expected total weight of a trace drawn from `runPMF D alg rem hist` equals the already
collected `traceWeight hist` plus `expectedWeightFrom D alg rem hist`. -/
theorem tsum_runPMF_traceWeight_eq {V A : Type*} {G : SimpleGraph V}
    (D : A → PMF (WeightFn G)) (alg : OnlineAlgorithm G A) :
    ∀ (rem : List A) (hist : History G A),
      (∑' tr, runPMF D alg rem hist tr * (traceWeight tr : ℝ≥0∞)) =
        (traceWeight hist : ℝ≥0∞) + expectedWeightFrom D alg rem hist
  | [], hist => by
    simp [runPMF, expectedWeightFrom]
  | a :: rem, hist => by
    simp only [runPMF, expectedWeightFrom]
    rw [Cslib.Probability.PMF.tsum_bind_mul]
    have hinner : ∀ w : WeightFn G,
        (∑' tr, ((alg.choose hist a w).bind fun c ↦
            runPMF D alg rem ((a, w, c) :: hist)) tr * (traceWeight tr : ℝ≥0∞)) =
          (traceWeight hist : ℝ≥0∞) +
            ∑' c : Option G.edgeSet, alg.choose hist a w c *
              (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) +
                expectedWeightFrom D alg rem ((a, w, c) :: hist)) := by
      intro w
      rw [Cslib.Probability.PMF.tsum_bind_mul]
      simp_rw [tsum_runPMF_traceWeight_eq D alg rem, traceWeight, ENNReal.coe_add]
      have hcomm : ∀ c : Option G.edgeSet,
          alg.choose hist a w c *
            ((((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) + (traceWeight hist : ℝ≥0∞)) +
              expectedWeightFrom D alg rem ((a, w, c) :: hist)) =
          alg.choose hist a w c * (traceWeight hist : ℝ≥0∞) +
            alg.choose hist a w c *
              (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) +
                expectedWeightFrom D alg rem ((a, w, c) :: hist)) := by
        intro c
        rw [← mul_add]
        congr 1
        ac_rfl
      simp_rw [hcomm]
      rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    simp_rw [hinner]
    have houter : ∀ w : WeightFn G,
        D a w * ((traceWeight hist : ℝ≥0∞) +
          ∑' c : Option G.edgeSet, alg.choose hist a w c *
            (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) +
              expectedWeightFrom D alg rem ((a, w, c) :: hist))) =
        D a w * (traceWeight hist : ℝ≥0∞) +
          D a w * ∑' c : Option G.edgeSet, alg.choose hist a w c *
            (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) +
              expectedWeightFrom D alg rem ((a, w, c) :: hist)) := by
      intro w
      exact mul_add _ _ _
    simp_rw [houter]
    rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- At the empty initial history, the trace-level expectation equals `expectedWeightFrom`. -/
theorem tsum_runPMF_traceWeight_eq_expectedWeightFrom {V A : Type*} {G : SimpleGraph V}
    (D : A → PMF (WeightFn G)) (alg : OnlineAlgorithm G A) (order : List A) :
    (∑' tr, runPMF D alg order [] tr * (traceWeight tr : ℝ≥0∞)) =
      expectedWeightFrom D alg order [] := by
  rw [tsum_runPMF_traceWeight_eq]
  simp [traceWeight]

/-- Expected weight of `alg` under a fixed (adversarial) arrival order `order : List A`. -/
noncomputable def expectedWeightOrder {V A : Type*} {G : SimpleGraph V}
    (D : A → PMF (WeightFn G)) (order : List A) (alg : OnlineAlgorithm G A) : ℝ≥0∞ :=
  expectedWeightFrom D alg order []

/-- Characterization of `expectedWeightOrder` via `expectedWeightFrom` at the empty history. -/
theorem expectedWeightOrder_eq {V A : Type*} {G : SimpleGraph V}
    (D : A → PMF (WeightFn G)) (order : List A) (alg : OnlineAlgorithm G A) :
    expectedWeightOrder D order alg = expectedWeightFrom D alg order [] := by
  unfold expectedWeightOrder; rfl

/-- Expected future weight of `alg` when the remaining agents `S : Finset A` arrive in a
uniformly random order starting from history `hist`. -/
noncomputable def expectedWeightUniformSub {V A : Type*} [DecidableEq A] {G : SimpleGraph V}
    (D : A → PMF (WeightFn G)) (alg : OnlineAlgorithm G A)
    (S : Finset A) (hist : History G A) : ℝ≥0∞ :=
  ((Nat.factorial S.card : ℝ≥0∞)⁻¹) *
    ∑ σ : Fin S.card ≃ S, expectedWeightFrom D alg (List.ofFn (fun i ↦ (σ i : A))) hist

/-- Expected weight of `alg` in the prophet-secretary (uniformly random arrival order) model. -/
noncomputable def expectedWeightRandomOrder {V A : Type*} [Fintype A] [DecidableEq A]
    {G : SimpleGraph V} (D : A → PMF (WeightFn G)) (alg : OnlineAlgorithm G A) : ℝ≥0∞ :=
  ((Nat.factorial (Fintype.card A) : ℝ≥0∞)⁻¹) *
    ∑ σ : Fin (Fintype.card A) ≃ A, expectedWeightOrder D (List.ofFn σ) alg

/-- On the empty remaining set, `expectedWeightUniformSub` is zero. -/
@[simp]
theorem expectedWeightUniformSub_empty {V A : Type*} [DecidableEq A] {G : SimpleGraph V}
    (D : A → PMF (WeightFn G)) (alg : OnlineAlgorithm G A) (hist : History G A) :
    expectedWeightUniformSub D alg ∅ hist = 0 := by
  simp [expectedWeightUniformSub]

/-- `expectedWeightRandomOrder` equals the uniform expectation over `Fin (card A) ≃ A` under
`Cslib.Probability.PMF.uniformOfFintype`. -/
theorem expectedWeightRandomOrder_eq_tsum_uniform {V A : Type*} [Fintype A] [DecidableEq A]
    {G : SimpleGraph V} (D : A → PMF (WeightFn G)) (alg : OnlineAlgorithm G A) :
    let _ : Nonempty (Fin (Fintype.card A) ≃ A) := ⟨(Fintype.equivFin A).symm⟩
    expectedWeightRandomOrder D alg =
      ∑' σ : Fin (Fintype.card A) ≃ A,
        Cslib.Probability.PMF.uniformOfFintype (Fin (Fintype.card A) ≃ A) σ *
          expectedWeightOrder D (List.ofFn σ) alg := by
  let _ : Nonempty (Fin (Fintype.card A) ≃ A) := ⟨(Fintype.equivFin A).symm⟩
  dsimp only
  unfold expectedWeightRandomOrder
  rw [tsum_fintype]
  simp_rw [Cslib.Probability.PMF.uniformOfFintype_apply]
  rw [← Finset.mul_sum]
  have hcard : Fintype.card (Fin (Fintype.card A) ≃ A) = Nat.factorial (Fintype.card A) := by
    rw [Fintype.card_congr
      (Equiv.equivCongr (Equiv.refl (Fin (Fintype.card A))) (Fintype.equivFin A)),
      Fintype.card_perm, Fintype.card_fin]
  rw [hcard]

/-- `expectedWeightRandomOrder` coincides with `expectedWeightUniformSub` on `Finset.univ`. -/
theorem expectedWeightRandomOrder_eq_uniformSub_univ {V A : Type*} [Fintype A] [DecidableEq A]
    {G : SimpleGraph V} (D : A → PMF (WeightFn G)) (alg : OnlineAlgorithm G A) :
    expectedWeightRandomOrder D alg = expectedWeightUniformSub D alg Finset.univ [] := by
  unfold expectedWeightRandomOrder expectedWeightUniformSub expectedWeightOrder
  rw [Finset.card_univ]
  congr 1
  let e : (Fin (Fintype.card A) ≃ A) ≃
      (Fin (Finset.univ : Finset A).card ≃ (Finset.univ : Finset A)) :=
    Equiv.equivCongr (finCongr Finset.card_univ.symm)
      (Equiv.subtypeUnivEquiv Finset.mem_univ).symm
  refine Fintype.sum_equiv e _ _ ?_
  intro σ
  have hlist : List.ofFn σ = List.ofFn (fun i ↦ (e σ i : A)) := by
    apply List.ext_getElem
    · simp
    · intro n h₁ h₂
      simp only [List.getElem_ofFn]
      rfl
  rw [hlist]
  rfl

private def equivDecomp {A : Type*} [DecidableEq A] {S : Finset A} {k : ℕ}
    (_hk : S.card = k + 1) :
    (Fin (k + 1) ≃ S) ≃ Σ a : S, (Fin k ≃ S.erase a.1) where
  toFun σ :=
    ⟨σ 0,
      { toFun := fun i ↦
          ⟨(σ i.succ).1, Finset.mem_erase.mpr
            ⟨fun heq ↦ Fin.succ_ne_zero i (σ.injective (Subtype.ext heq)), (σ i.succ).2⟩⟩
        invFun := fun y ↦
          let j := σ.symm ⟨y.1, Finset.mem_of_mem_erase y.2⟩
          have hj : j ≠ 0 := by
            intro h0
            have h1 : (⟨y.1, Finset.mem_of_mem_erase y.2⟩ : S) = σ 0 := by
              simpa [j, h0] using (σ.apply_symm_apply ⟨y.1, Finset.mem_of_mem_erase y.2⟩).symm
            exact (Finset.mem_erase.mp y.2).1 (congrArg Subtype.val h1)
          j.pred hj
        left_inv := by
          intro i
          simp
        right_inv := by
          intro y
          apply Subtype.ext
          change (σ ((σ.symm ⟨y.1, Finset.mem_of_mem_erase y.2⟩).pred _).succ).1 = y.1
          rw [Fin.succ_pred, σ.apply_symm_apply] }⟩
  invFun p :=
    { toFun := Fin.cases p.1 (fun i ↦ ⟨(p.2 i).1, Finset.mem_of_mem_erase (p.2 i).2⟩)
      invFun := fun y ↦
        if hy : y.1 = p.1.1 then 0
        else (p.2.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).succ
      left_inv := by
        intro i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j
          have hne : (p.2 j).1 ≠ p.1.1 := (Finset.mem_erase.mp (p.2 j).2).1
          simp [hne]
      right_inv := by
        intro y
        by_cases hy : y.1 = p.1.1
        · simp only [hy, ↓reduceDIte, Fin.cases_zero]
          exact Subtype.ext hy.symm
        · simp [hy] }
  left_inv := by
    intro σ
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  right_inv := by
    rintro ⟨a, τ⟩
    refine Sigma.ext (by simp) ?_
    refine heq_of_eq ?_
    ext i
    rfl

private theorem tsum_finset_sum_ennreal {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    (∑' a : α, ∑ i ∈ s, f i a) = ∑ i ∈ s, ∑' a : α, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [tsum_add, ih]

/-- One-step Bellman decomposition for uniformly random arrival order on any nonempty finite
remaining agent set `S`. -/
theorem expectedWeightUniformSub_eq_step {V A : Type*} [DecidableEq A] {G : SimpleGraph V}
    (D : A → PMF (WeightFn G)) (alg : OnlineAlgorithm G A)
    {S : Finset A} (hS : S.Nonempty) (hist : History G A) :
    expectedWeightUniformSub D alg S hist =
      ((S.card : ℝ≥0∞)⁻¹) * ∑ a ∈ S,
        ∑' w : WeightFn G, D a w *
          ∑' c : Option G.edgeSet, alg.choose hist a w c *
            (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) +
              expectedWeightUniformSub D alg (S.erase a) ((a, w, c) :: hist)) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hS)
  unfold expectedWeightUniformSub
  have hcast :
      (∑ σ : Fin S.card ≃ S,
          expectedWeightFrom D alg (List.ofFn (fun i ↦ (σ i : A))) hist) =
        ∑ σ : Fin (k + 1) ≃ S,
          expectedWeightFrom D alg (List.ofFn (fun i ↦ (σ i : A))) hist := by
    let ec : (Fin S.card ≃ S) ≃ (Fin (k + 1) ≃ S) :=
      Equiv.equivCongr (finCongr hk) (Equiv.refl S)
    refine Fintype.sum_equiv ec _ _ ?_
    intro σ
    have hlist : List.ofFn (fun i : Fin S.card ↦ (σ i : A)) =
        List.ofFn (fun i : Fin (k + 1) ↦ (ec σ i : A)) := by
      apply List.ext_getElem
      · simp [hk]
      · intro n h₁ h₂
        simp only [List.getElem_ofFn]
        rfl
    rw [hlist]
  rw [hcast]
  rw [Fintype.sum_equiv (equivDecomp hk) _
    (fun p : Σ a : S, (Fin k ≃ S.erase a.1) ↦
      expectedWeightFrom D alg (p.1.1 :: List.ofFn (fun i ↦ (p.2 i : A))) hist)]
  · rw [Fintype.sum_sigma]
    have hfac : (Nat.factorial S.card : ℝ≥0∞)⁻¹ =
        (S.card : ℝ≥0∞)⁻¹ * (Nat.factorial k : ℝ≥0∞)⁻¹ := by
      rw [hk, Nat.factorial_succ, Nat.cast_mul,
        ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]
    rw [hfac, mul_assoc, Finset.mul_sum]
    have hsumS :
        (∑ a : S, (Nat.factorial k : ℝ≥0∞)⁻¹ *
          ∑ τ : Fin k ≃ S.erase a.1,
            expectedWeightFrom D alg (a.1 :: List.ofFn (fun i ↦ (τ i : A))) hist) =
        ∑ a ∈ S,
          ∑' w : WeightFn G, D a w *
            ∑' c : Option G.edgeSet, alg.choose hist a w c *
              (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) +
                ((Nat.factorial (S.erase a).card : ℝ≥0∞)⁻¹) *
                  ∑ τ : Fin (S.erase a).card ≃ S.erase a,
                    expectedWeightFrom D alg (List.ofFn (fun i ↦ (τ i : A)))
                      ((a, w, c) :: hist)) := by
      rw [← Finset.sum_attach S]
      refine Finset.sum_congr rfl ?_
      intro a _
      have herase : (S.erase a.1).card = k := by
        rw [Finset.card_erase_of_mem a.2, hk]
        omega
      simp_rw [expectedWeightFrom]
      rw [← tsum_finset_sum_ennreal, ← ENNReal.tsum_mul_left]
      congr 1
      ext w
      rw [← Finset.mul_sum, ← tsum_finset_sum_ennreal]
      rw [← mul_assoc, mul_comm ((Nat.factorial k : ℝ≥0∞)⁻¹), mul_assoc]
      congr 1
      rw [← ENNReal.tsum_mul_left]
      congr 1
      ext c
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((Nat.factorial k : ℝ≥0∞)⁻¹), mul_assoc]
      congr 1
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
      have hcardτ : Fintype.card (Fin k ≃ S.erase a.1) = Nat.factorial k := by
        have heq : Fintype.card (S.erase a.1) = k := by
          rw [Fintype.card_coe]; exact herase
        rw [Fintype.card_congr
          (Equiv.equivCongr (Equiv.refl (Fin k)) (Fintype.equivFinOfCardEq heq)),
          Fintype.card_perm, Fintype.card_fin]
      rw [hcardτ, nsmul_eq_mul, mul_add, ← mul_assoc]
      have hne0 : (Nat.factorial k : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hnetop : (Nat.factorial k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      rw [ENNReal.inv_mul_cancel hne0 hnetop, one_mul]
      congr 1
      rw [herase]
    rw [← hsumS]
  · intro σ
    have hlist : List.ofFn (fun i : Fin (k + 1) ↦ (σ i : A)) =
        (σ 0 : A) :: List.ofFn (fun i : Fin k ↦ ((equivDecomp hk σ).2 i : A)) := by
      rw [List.ofFn_succ]
      rfl
    rw [hlist]
    rfl

/-- Bellman step upper bound: the expected value of a randomized online choice `alg.choose` is
bounded by `B` whenever `none` and every available edge `e` achieve at most `B`. -/
theorem tsum_choose_le {V A : Type*} {G : SimpleGraph V}
    (alg : OnlineAlgorithm G A) (hist : History G A) (a : A) (w : WeightFn G)
    (f : Option G.edgeSet → ℝ≥0∞) (B : ℝ≥0∞)
    (hnone : f none ≤ B)
    (hsome : ∀ e : G.edgeSet, EdgeAvailable hist e → ((w e : ℝ≥0) : ℝ≥0∞) + f (some e) ≤ B) :
    (∑' c : Option G.edgeSet,
        alg.choose hist a w c * (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) + f c)) ≤ B := by
  calc
    (∑' c : Option G.edgeSet,
        alg.choose hist a w c * (((c.elim (0 : ℝ≥0) w : ℝ≥0) : ℝ≥0∞) + f c))
        ≤ ∑' c : Option G.edgeSet, alg.choose hist a w c * B := by
          refine tsum_le_tsum (fun c ↦ ?_)
          by_cases hc : alg.choose hist a w c = 0
          · simp [hc]
          · gcongr
            cases c with
            | none => simpa using hnone
            | some e =>
              have hmem : some e ∈ (alg.choose hist a w).support := by
                simpa [PMF.mem_support_iff] using hc
              simpa using hsome e (alg.feasible hist a w e hmem)
    _ = B := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Two-point `PMF` on `Bool` taking `true` with probability `p` and `false` with probability
`1 - p`. -/
noncomputable def bernoulliPMF (p : ℝ≥0) (hp : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then (p : ℝ≥0∞) else ((1 - p : ℝ≥0) : ℝ≥0∞)) (by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.coe_add, add_tsub_cancel_of_le hp, ENNReal.coe_one])

@[simp]
theorem bernoulliPMF_apply (p : ℝ≥0) (hp : p ≤ 1) (b : Bool) :
    bernoulliPMF p hp b = if b then (p : ℝ≥0∞) else ((1 - p : ℝ≥0) : ℝ≥0∞) := by
  unfold bernoulliPMF
  simp

/-- Two-point `PMF` taking value `x` with probability `p` and `y` with probability `1 - p`. -/
noncomputable def twoPointPMF {α : Type*} (p : ℝ≥0) (hp : p ≤ 1) (x y : α) : PMF α :=
  (bernoulliPMF p hp).map (fun b ↦ if b then x else y)

/-- Characterization of `twoPointPMF` as a mapped `bernoulliPMF`. -/
theorem twoPointPMF_eq {α : Type*} (p : ℝ≥0) (hp : p ≤ 1) (x y : α) :
    twoPointPMF p hp x y = (bernoulliPMF p hp).map (fun b ↦ if b then x else y) := by
  unfold twoPointPMF; rfl

/-- Expectation of any `ℝ≥0∞`-valued function under `twoPointPMF`. -/
theorem tsum_twoPointPMF_mul {α : Type*} (p : ℝ≥0) (hp : p ≤ 1) (x y : α) (f : α → ℝ≥0∞) :
    (∑' a, twoPointPMF p hp x y a * f a) = (p : ℝ≥0∞) * f x + ((1 - p : ℝ≥0) : ℝ≥0∞) * f y := by
  rw [twoPointPMF, Cslib.Probability.PMF.tsum_map_mul, tsum_fintype]
  simp [bernoulliPMF_apply]

/-- Support characterization for `twoPointPMF`. -/
theorem mem_support_twoPointPMF_iff {α : Type*} (p : ℝ≥0) (hp : p ≤ 1) (x y a : α) :
    a ∈ (twoPointPMF p hp x y).support ↔ (p ≠ 0 ∧ a = x) ∨ (p ≠ 1 ∧ a = y) := by
  rw [twoPointPMF, PMF.mem_support_map_iff]
  simp only [PMF.mem_support_iff, bernoulliPMF_apply]
  constructor
  · rintro ⟨b, hb, rfl⟩
    cases b
    · right
      refine ⟨?_, rfl⟩
      intro h1
      subst h1
      simp at hb
    · left
      exact ⟨by simpa using hb, rfl⟩
  · rintro (⟨hp0, rfl⟩ | ⟨hp1, rfl⟩)
    · exact ⟨true, by simpa using hp0, rfl⟩
    · refine ⟨false, ?_, rfl⟩
      simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, ENNReal.coe_eq_zero, tsub_eq_zero_iff_le]
      exact fun hle ↦ hp1 (le_antisymm hp hle)

/-- Expectation under `PMF.pure`. -/
theorem tsum_pure_mul {α : Type*} (x : α) (f : α → ℝ≥0∞) :
    (∑' a, PMF.pure x a * f a) = f x := by
  simp

end Papers.arxiv_2410_12756

end
