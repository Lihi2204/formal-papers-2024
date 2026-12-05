module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katarzyna Paluch, Mateusz Wasylkiewicz,
   "Clique-free t-matchings in degree-bounded graphs", arXiv:2405.00429 (v1),
   https://arxiv.org/abs/2405.00429v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00429.Compat
public import PaperLib.Combinatorics.SimpleGraph.PartiteMatching.EdgePotential
public import PaperLib.Combinatorics.SimpleGraph.PartiteMatching.IntervalMatching
public import PaperLib.Combinatorics.SimpleGraph.PartiteMatching.PartiteGraph
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Shared Definitions for Clique-Free $t$-Matchings in Degree-Bounded Graphs

This module provides the shared problem definitions, degree-bound and vertex-induced weight
hypotheses, forbidden-subgraph wrappers, optimality characterizations, complement-duality bridges,
and edge-degree/weight helper lemmas used throughout the formalization of
Paluch and Wasylkiewicz (`arXiv:2405.00429v1`).

## Main declarations

- `Papers.arxiv_2405_00429.IsBoundedGraph`,
  `Papers.arxiv_2405_00429.IsNonnegWeight`,
  `Papers.arxiv_2405_00429.IsRestrictedVertexInduced`,
  `Papers.arxiv_2405_00429.IsPartiteVertexInduced`.
- `Papers.arxiv_2405_00429.ForbiddenRestricted`,
  `Papers.arxiv_2405_00429.ForbiddenRestricted.verts`,
  `Papers.arxiv_2405_00429.ForbiddenRestricted.edges`,
  `Papers.arxiv_2405_00429.ForbiddenRestricted.weight`,
  `Papers.arxiv_2405_00429.ForbiddenRestricted.IsCoveredBy`,
  `Papers.arxiv_2405_00429.isCoveringCoTMatching_iff_forall_forbiddenRestricted`.
- `Papers.arxiv_2405_00429.origLower`, `Papers.arxiv_2405_00429.origUpper`.
- `Papers.arxiv_2405_00429.IsMaxWeightRestrictedTMatching`,
  `Papers.arxiv_2405_00429.IsMinWeightCoveringCoTMatching`,
  `Papers.arxiv_2405_00429.isMaxWeightRestrictedTMatching_iff_compl`,
  `Papers.arxiv_2405_00429.IsMaxWeightPartiteFreeTMatching`,
  `Papers.arxiv_2405_00429.IsMinWeightPartiteCoveringCoTMatching`,
  `Papers.arxiv_2405_00429.isMaxWeightPartiteFreeTMatching_iff_compl`.
- `Papers.arxiv_2405_00429.IsMinWeightIntervalMatching`,
  `Papers.arxiv_2405_00429.exists_minCard_minWeight_isIntervalMatching`.

## Source correspondence

`preliminaries.tex` and `outline.tex` (`arXiv:2405.00429v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_00429

open SimpleGraph Graph Finset

section StandingAssumptions

variable {V : Type*}

/-- A finite simple graph `G` is `t`-bounded if every vertex has degree at most `t + 1`. -/
def IsBoundedGraph (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (t : ℕ) : Prop :=
  ∀ v : V, G.degree v ≤ t + 1

/-- Definitional unfolding of `IsBoundedGraph`. -/
theorem isBoundedGraph_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (t : ℕ) :
    IsBoundedGraph G t = (∀ v : V, G.degree v ≤ t + 1) := rfl

/-- Characterization of `IsBoundedGraph`. -/
@[simp, grind =]
theorem isBoundedGraph_iff (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (t : ℕ) :
    IsBoundedGraph G t ↔ ∀ v : V, G.degree v ≤ t + 1 := Iff.rfl

/-- An edge weight function `w : Sym2 V → ℝ` is nonnegative on `G` if `0 ≤ w e` for every edge
`e ∈ G.edgeSet`. -/
def IsNonnegWeight (G : SimpleGraph V) (w : Sym2 V → ℝ) : Prop :=
  ∀ e ∈ G.edgeSet, 0 ≤ w e

/-- Definitional unfolding of `IsNonnegWeight`. -/
theorem isNonnegWeight_def (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    IsNonnegWeight G w = (∀ e ∈ G.edgeSet, 0 ≤ w e) := rfl

/-- Characterization of `IsNonnegWeight`. -/
@[simp, grind =]
theorem isNonnegWeight_iff (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    IsNonnegWeight G w ↔ ∀ e ∈ G.edgeSet, 0 ≤ w e := Iff.rfl

/-- The weight function `w` is vertex-induced on every forbidden `K_{t+1}` and `K_{t,t}` subgraph
of `G` (measured on the edges of each forbidden subgraph). -/
def IsRestrictedVertexInduced (G : SimpleGraph V) (t : ℕ) (w : Sym2 V → ℝ) : Prop :=
  (∀ H : G.EquipartiteSubgraph (t + 1) 1, H.IsVertexInduced w) ∧
    (∀ H : G.EquipartiteSubgraph 2 t, H.IsVertexInduced w)

/-- Definitional unfolding of `IsRestrictedVertexInduced`. -/
theorem isRestrictedVertexInduced_def (G : SimpleGraph V) (t : ℕ) (w : Sym2 V → ℝ) :
    IsRestrictedVertexInduced G t w =
      ((∀ H : G.EquipartiteSubgraph (t + 1) 1, H.IsVertexInduced w) ∧
        (∀ H : G.EquipartiteSubgraph 2 t, H.IsVertexInduced w)) := rfl

/-- The weight function `w` is vertex-induced on every `K^p_q` subgraph of `G` (measured on the
cross-class edges of each `K^p_q`). -/
def IsPartiteVertexInduced (G : SimpleGraph V) (p q : ℕ) (w : Sym2 V → ℝ) : Prop :=
  ∀ H : G.EquipartiteSubgraph p q, H.IsVertexInduced w

/-- Definitional unfolding of `IsPartiteVertexInduced`. -/
theorem isPartiteVertexInduced_def (G : SimpleGraph V) (p q : ℕ) (w : Sym2 V → ℝ) :
    IsPartiteVertexInduced G p q w =
      (∀ H : G.EquipartiteSubgraph p q, H.IsVertexInduced w) := rfl

/-- Lower degree capacity `l(v)` for original vertices of `G` in the auxiliary multigraph `G'`:
`1` when `G.degree v = t + 1` and `0` otherwise. -/
def origLower (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (t : ℕ) (v : V) : ℕ :=
  if G.degree v = t + 1 then 1 else 0

/-- Upper degree capacity `b(v)` for original vertices of `G` in the auxiliary multigraph `G'`,
equal to `G.degree v` (which equals `t + 1` whenever `G.degree v = t + 1`). -/
def origUpper (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) : ℕ :=
  G.degree v

/-- Definitional unfolding of `origLower`. -/
theorem origLower_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (t : ℕ) (v : V) :
    origLower G t v = (if G.degree v = t + 1 then 1 else 0) := rfl

/-- Definitional unfolding of `origUpper`. -/
theorem origUpper_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) :
    origUpper G v = G.degree v := rfl

/-- `origLower G t v ≤ origUpper G v` holds for every vertex `v`. -/
theorem origLower_le_origUpper (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (t : ℕ) (v : V) : origLower G t v ≤ origUpper G v := by
  rw [origLower_def, origUpper_def]
  split_ifs with h <;> omega

end StandingAssumptions

section ForbiddenRestricted

variable {V : Type*} {G : SimpleGraph V} {t : ℕ}

/-- A forbidden subgraph in the bounded restricted `t`-matching problem is either a `K_{t+1}`
subgraph (`kt H`) or a `K_{t,t}` subgraph (`ktt H`). -/
inductive ForbiddenRestricted (G : SimpleGraph V) (t : ℕ) : Type _ where
  /-- A forbidden `(t + 1)`-clique `K_{t+1}` represented as `EquipartiteSubgraph (t + 1) 1`. -/
  | kt (H : G.EquipartiteSubgraph (t + 1) 1)
  /-- A forbidden balanced biclique `K_{t,t}` represented as `EquipartiteSubgraph 2 t`. -/
  | ktt (H : G.EquipartiteSubgraph 2 t)

namespace ForbiddenRestricted

/-- Decidable equality on `ForbiddenRestricted G t`. -/
instance instDecidableEq [DecidableEq V] : DecidableEq (ForbiddenRestricted G t) := fun a b ↦
  match a, b with
  | .kt H₁, .kt H₂ => decidable_of_iff (H₁ = H₂) ⟨congrArg kt, kt.inj⟩
  | .ktt H₁, .ktt H₂ => decidable_of_iff (H₁ = H₂) ⟨congrArg ktt, ktt.inj⟩
  | .kt _, .ktt _ => isFalse (by intro h; cases h)
  | .ktt _, .kt _ => isFalse (by intro h; cases h)

/-- Finiteness of `ForbiddenRestricted G t` when `V` is finite. -/
noncomputable instance instFintype [Fintype V] : Fintype (ForbiddenRestricted G t) :=
  Fintype.ofEquiv (G.EquipartiteSubgraph (t + 1) 1 ⊕ G.EquipartiteSubgraph 2 t)
    { toFun := Sum.elim kt ktt
      invFun := fun | .kt H => .inl H | .ktt H => .inr H
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun f => by cases f <;> rfl }

/-- The vertex finset of a forbidden restricted subgraph. -/
def verts : ForbiddenRestricted G t → Finset V
  | .kt H => H.verts
  | .ktt H => H.verts

/-- The edge finset of a forbidden restricted subgraph. -/
def edges [DecidableEq V] : ForbiddenRestricted G t → Finset (Sym2 V)
  | .kt H => H.edges
  | .ktt H => H.edges

/-- The total edge weight of a forbidden restricted subgraph. -/
def weight [DecidableEq V] (w : Sym2 V → ℝ) : ForbiddenRestricted G t → ℝ
  | .kt H => H.weight w
  | .ktt H => H.weight w

/-- An edge set `M` covers a forbidden restricted subgraph `F` if `M` contains at least one edge
of `F`. -/
def IsCoveredBy [DecidableEq V] (F : ForbiddenRestricted G t) (M : Finset (Sym2 V)) : Prop :=
  (F.edges ∩ M).Nonempty

/-- Unfolding of `ForbiddenRestricted.verts` on `.kt`. -/
@[simp]
theorem verts_kt (H : G.EquipartiteSubgraph (t + 1) 1) :
    (ForbiddenRestricted.kt H).verts = H.verts := rfl

/-- Unfolding of `ForbiddenRestricted.verts` on `.ktt`. -/
@[simp]
theorem verts_ktt (H : G.EquipartiteSubgraph 2 t) :
    (ForbiddenRestricted.ktt H).verts = H.verts := rfl

/-- Unfolding of `ForbiddenRestricted.edges` on `.kt`. -/
@[simp]
theorem edges_kt [DecidableEq V] (H : G.EquipartiteSubgraph (t + 1) 1) :
    (ForbiddenRestricted.kt H).edges = H.edges := rfl

/-- Unfolding of `ForbiddenRestricted.edges` on `.ktt`. -/
@[simp]
theorem edges_ktt [DecidableEq V] (H : G.EquipartiteSubgraph 2 t) :
    (ForbiddenRestricted.ktt H).edges = H.edges := rfl

/-- Unfolding of `ForbiddenRestricted.weight` on `.kt`. -/
@[simp]
theorem weight_kt [DecidableEq V] (w : Sym2 V → ℝ) (H : G.EquipartiteSubgraph (t + 1) 1) :
    (ForbiddenRestricted.kt H).weight w = H.weight w := rfl

/-- Unfolding of `ForbiddenRestricted.weight` on `.ktt`. -/
@[simp]
theorem weight_ktt [DecidableEq V] (w : Sym2 V → ℝ) (H : G.EquipartiteSubgraph 2 t) :
    (ForbiddenRestricted.ktt H).weight w = H.weight w := rfl

/-- Characterization of `ForbiddenRestricted.IsCoveredBy`. -/
@[simp]
theorem isCoveredBy_iff [DecidableEq V] (F : ForbiddenRestricted G t) (M : Finset (Sym2 V)) :
    F.IsCoveredBy M ↔ ∃ e ∈ F.edges, e ∈ M := by
  simp [IsCoveredBy, Finset.Nonempty]

/-- Every edge of a forbidden restricted subgraph lies in `G.edgeFinset`. -/
theorem edges_subset_edgeFinset [Fintype G.edgeSet] [DecidableEq V]
    (F : ForbiddenRestricted G t) : F.edges ⊆ G.edgeFinset := by
  cases F with
  | kt H => exact H.edges_subset_edgeFinset
  | ktt H => exact H.edges_subset_edgeFinset

end ForbiddenRestricted

/-- For `1 ≤ t`, `G.IsCoveringCoTMatching t M` holds if and only if `M` is a co-`t`-matching
covering every `F : ForbiddenRestricted G t`. -/
theorem isCoveringCoTMatching_iff_forall_forbiddenRestricted
    [Fintype G.edgeSet] [DecidableEq V] (ht : 1 ≤ t) (M : Finset (Sym2 V)) :
    G.IsCoveringCoTMatching t M ↔
      G.IsCoTMatching t M ∧ ∀ F : ForbiddenRestricted G t, F.IsCoveredBy M := by
  rw [SimpleGraph.isCoveringCoTMatching_iff_isPartiteCoveringCoTMatching_and ht,
    SimpleGraph.isPartiteCoveringCoTMatching_iff, SimpleGraph.isPartiteCoveringCoTMatching_iff]
  constructor
  · rintro ⟨⟨hco, hkt⟩, ⟨_, hktt⟩⟩
    refine ⟨hco, fun F ↦ ?_⟩
    cases F with
    | kt H => exact (ForbiddenRestricted.isCoveredBy_iff _ _).mpr (hkt H)
    | ktt H => exact (ForbiddenRestricted.isCoveredBy_iff _ _).mpr (hktt H)
  · rintro ⟨hco, hcov⟩
    exact ⟨⟨hco, fun H ↦ (ForbiddenRestricted.isCoveredBy_iff _ _).mp (hcov (.kt H))⟩,
      ⟨hco, fun H ↦ (ForbiddenRestricted.isCoveredBy_iff _ _).mp (hcov (.ktt H))⟩⟩

end ForbiddenRestricted

section EdgeDegreeHelpers

variable {V : Type*}

/-- Monotonicity of `edgeSetWeight` under nonnegative weights. -/
theorem edgeSetWeight_mono_of_nonneg {w : Sym2 V → ℝ} {M₁ M₂ : Finset (Sym2 V)}
    (hsub : M₁ ⊆ M₂) (hw : ∀ e ∈ M₂, 0 ≤ w e) :
    SimpleGraph.edgeSetWeight w M₁ ≤ SimpleGraph.edgeSetWeight w M₂ := by
  rw [SimpleGraph.edgeSetWeight_def, SimpleGraph.edgeSetWeight_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun e he _ ↦ hw e he

variable [DecidableEq V]

/-- `SimpleGraph.edgeDegree` on an inserted edge not already in `M`. -/
theorem edgeDegree_insert_of_notMem {M : Finset (Sym2 V)} {e : Sym2 V} (he : e ∉ M) (v : V) :
    SimpleGraph.edgeDegree (insert e M) v =
      SimpleGraph.edgeDegree M v + if v ∈ e then 1 else 0 := by
  rw [SimpleGraph.edgeDegree_def, SimpleGraph.edgeDegree_def, Finset.filter_insert]
  split_ifs with hv
  · rw [Finset.card_insert_of_notMem (fun h ↦ he (Finset.mem_filter.mp h).1)]
  · omega

/-- `SimpleGraph.edgeDegree` after erasing an edge belonging to `M`. -/
theorem edgeDegree_erase_of_mem {M : Finset (Sym2 V)} {e : Sym2 V} (he : e ∈ M) (v : V) :
    SimpleGraph.edgeDegree (M.erase e) v =
      SimpleGraph.edgeDegree M v - if v ∈ e then 1 else 0 := by
  have hins := edgeDegree_insert_of_notMem (Finset.notMem_erase e M) v
  rw [Finset.insert_erase he] at hins
  omega

/-- `SimpleGraph.edgeDegree` is monotone under edge-set inclusion. -/
theorem edgeDegree_mono {M₁ M₂ : Finset (Sym2 V)} (h : M₁ ⊆ M₂) (v : V) :
    SimpleGraph.edgeDegree M₁ v ≤ SimpleGraph.edgeDegree M₂ v := by
  rw [SimpleGraph.edgeDegree_def, SimpleGraph.edgeDegree_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

/-- A vertex has positive `edgeDegree M v` iff some edge of `M` contains `v`. -/
theorem edgeDegree_pos_iff {M : Finset (Sym2 V)} {v : V} :
    0 < SimpleGraph.edgeDegree M v ↔ ∃ e ∈ M, v ∈ e := by
  rw [SimpleGraph.edgeDegree_def, Finset.card_pos]
  simp [Finset.Nonempty]

/-- `edgeSetWeight` on `insert e M` when `e ∉ M`. -/
theorem edgeSetWeight_insert_of_notMem (w : Sym2 V → ℝ) {M : Finset (Sym2 V)} {e : Sym2 V}
    (he : e ∉ M) :
    SimpleGraph.edgeSetWeight w (insert e M) = w e + SimpleGraph.edgeSetWeight w M := by
  rw [SimpleGraph.edgeSetWeight_def, SimpleGraph.edgeSetWeight_def, Finset.sum_insert he]

/-- `edgeSetWeight` on `M.erase e` when `e ∈ M`. -/
theorem edgeSetWeight_erase_of_mem (w : Sym2 V → ℝ) {M : Finset (Sym2 V)} {e : Sym2 V}
    (he : e ∈ M) :
    SimpleGraph.edgeSetWeight w (M.erase e) = SimpleGraph.edgeSetWeight w M - w e := by
  have hins := edgeSetWeight_insert_of_notMem w (Finset.notMem_erase e M)
  rw [Finset.insert_erase he] at hins
  linarith

/-- Adding an edge of nonnegative weight to `M` adds at most `w e` to `edgeSetWeight w M`
(with equality when `e ∉ M`, and zero change when `e ∈ M`). -/
theorem edgeSetWeight_insert_le (w : Sym2 V → ℝ) {M : Finset (Sym2 V)} {e : Sym2 V}
    (hw : 0 ≤ w e) :
    SimpleGraph.edgeSetWeight w (insert e M) ≤ SimpleGraph.edgeSetWeight w M + w e := by
  by_cases he : e ∈ M
  · rw [Finset.insert_eq_of_mem he]
    linarith
  · rw [edgeSetWeight_insert_of_notMem w he]
    linarith

end EdgeDegreeHelpers

section Optimality

variable {V : Type*} [DecidableEq V]

/-- `M` is a maximum-weight restricted `t`-matching of `G`. -/
def IsMaxWeightRestrictedTMatching (G : SimpleGraph V) (t : ℕ) (w : Sym2 V → ℝ)
    (M : Finset (Sym2 V)) : Prop :=
  G.IsRestrictedTMatching t M ∧
    ∀ N : Finset (Sym2 V), G.IsRestrictedTMatching t N →
      SimpleGraph.edgeSetWeight w N ≤ SimpleGraph.edgeSetWeight w M

/-- `M` is a minimum-weight covering co-`t`-matching of `G`. -/
def IsMinWeightCoveringCoTMatching (G : SimpleGraph V) [Fintype G.edgeSet] (t : ℕ)
    (w : Sym2 V → ℝ) (M : Finset (Sym2 V)) : Prop :=
  G.IsCoveringCoTMatching t M ∧
    ∀ N : Finset (Sym2 V), G.IsCoveringCoTMatching t N →
      SimpleGraph.edgeSetWeight w M ≤ SimpleGraph.edgeSetWeight w N

/-- Complement duality for optimal restricted `t`-matchings and optimal covering
co-`t`-matchings: for `M ⊆ G.edgeFinset`, `M` has maximum weight among restricted `t`-matchings
iff `G.edgeFinset \ M` has minimum weight among covering co-`t`-matchings. -/
theorem isMaxWeightRestrictedTMatching_iff_compl {G : SimpleGraph V} [Fintype G.edgeSet]
    (t : ℕ) (w : Sym2 V → ℝ) {M : Finset (Sym2 V)} (hM : M ⊆ G.edgeFinset) :
    IsMaxWeightRestrictedTMatching G t w M ↔
      IsMinWeightCoveringCoTMatching G t w (G.edgeFinset \ M) := by
  constructor
  · rintro ⟨hMres, hMmax⟩
    refine ⟨(SimpleGraph.isRestrictedTMatching_iff_compl t hM).mp hMres, fun N hNcov ↦ ?_⟩
    have hNsub : N ⊆ G.edgeFinset :=
      ((SimpleGraph.isCoTMatching_iff G t N).mp
        ((SimpleGraph.isCoveringCoTMatching_iff G t N).mp hNcov).1).1
    have hNres : G.IsRestrictedTMatching t (G.edgeFinset \ N) := by
      rw [SimpleGraph.isRestrictedTMatching_iff_compl t Finset.sdiff_subset,
        Finset.sdiff_sdiff_eq_self hNsub]
      exact hNcov
    have hle := hMmax (G.edgeFinset \ N) hNres
    rw [SimpleGraph.edgeSetWeight_sdiff G w hM, SimpleGraph.edgeSetWeight_sdiff G w hNsub] at *
    linarith
  · rintro ⟨hMcov, hMmin⟩
    refine ⟨(SimpleGraph.isRestrictedTMatching_iff_compl t hM).mpr hMcov, fun N hNres ↦ ?_⟩
    have hNsub : N ⊆ G.edgeFinset := by
      intro e he
      exact SimpleGraph.mem_edgeFinset.mpr
        (((SimpleGraph.isTMatching_iff G t N).mp
          ((SimpleGraph.isRestrictedTMatching_iff G t N).mp hNres).1).1 e he)
    have hNcov : G.IsCoveringCoTMatching t (G.edgeFinset \ N) :=
      (SimpleGraph.isRestrictedTMatching_iff_compl t hNsub).mp hNres
    have hle := hMmin (G.edgeFinset \ N) hNcov
    rw [SimpleGraph.edgeSetWeight_sdiff G w hM, SimpleGraph.edgeSetWeight_sdiff G w hNsub] at hle
    linarith

/-- `M` is a maximum-weight `K^p_q`-free `t`-matching of `G`. -/
def IsMaxWeightPartiteFreeTMatching (G : SimpleGraph V) (p q t : ℕ) (w : Sym2 V → ℝ)
    (M : Finset (Sym2 V)) : Prop :=
  G.IsPartiteFreeTMatching p q t M ∧
    ∀ N : Finset (Sym2 V), G.IsPartiteFreeTMatching p q t N →
      SimpleGraph.edgeSetWeight w N ≤ SimpleGraph.edgeSetWeight w M

/-- `M` is a minimum-weight `K^p_q`-covering co-`t`-matching of `G`. -/
def IsMinWeightPartiteCoveringCoTMatching (G : SimpleGraph V) [Fintype G.edgeSet]
    (p q t : ℕ) (w : Sym2 V → ℝ) (M : Finset (Sym2 V)) : Prop :=
  G.IsPartiteCoveringCoTMatching p q t M ∧
    ∀ N : Finset (Sym2 V), G.IsPartiteCoveringCoTMatching p q t N →
      SimpleGraph.edgeSetWeight w M ≤ SimpleGraph.edgeSetWeight w N

/-- Complement duality for optimal `K^p_q`-free `t`-matchings and optimal `K^p_q`-covering
co-`t`-matchings. -/
theorem isMaxWeightPartiteFreeTMatching_iff_compl {G : SimpleGraph V} [Fintype G.edgeSet]
    (p q t : ℕ) (w : Sym2 V → ℝ) {M : Finset (Sym2 V)} (hM : M ⊆ G.edgeFinset) :
    IsMaxWeightPartiteFreeTMatching G p q t w M ↔
      IsMinWeightPartiteCoveringCoTMatching G p q t w (G.edgeFinset \ M) := by
  constructor
  · rintro ⟨hMfree, hMmax⟩
    refine ⟨(SimpleGraph.isPartiteFreeTMatching_iff_compl p q t hM).mp hMfree, fun N hNcov ↦ ?_⟩
    have hNsub : N ⊆ G.edgeFinset :=
      ((SimpleGraph.isCoTMatching_iff G t N).mp
        ((SimpleGraph.isPartiteCoveringCoTMatching_iff G p q t N).mp hNcov).1).1
    have hNfree : G.IsPartiteFreeTMatching p q t (G.edgeFinset \ N) := by
      rw [SimpleGraph.isPartiteFreeTMatching_iff_compl p q t Finset.sdiff_subset,
        Finset.sdiff_sdiff_eq_self hNsub]
      exact hNcov
    have hle := hMmax (G.edgeFinset \ N) hNfree
    rw [SimpleGraph.edgeSetWeight_sdiff G w hM, SimpleGraph.edgeSetWeight_sdiff G w hNsub] at *
    linarith
  · rintro ⟨hMcov, hMmin⟩
    refine ⟨(SimpleGraph.isPartiteFreeTMatching_iff_compl p q t hM).mpr hMcov, fun N hNfree ↦ ?_⟩
    have hNsub : N ⊆ G.edgeFinset := by
      intro e he
      exact SimpleGraph.mem_edgeFinset.mpr
        (((SimpleGraph.isTMatching_iff G t N).mp
          ((SimpleGraph.isPartiteFreeTMatching_iff G p q t N).mp hNfree).1).1 e he)
    have hNcov : G.IsPartiteCoveringCoTMatching p q t (G.edgeFinset \ N) :=
      (SimpleGraph.isPartiteFreeTMatching_iff_compl p q t hNsub).mp hNfree
    have hle := hMmin (G.edgeFinset \ N) hNcov
    rw [SimpleGraph.edgeSetWeight_sdiff G w hM, SimpleGraph.edgeSetWeight_sdiff G w hNsub] at hle
    linarith

/-- `M` is a minimum-weight `(l, b)`-matching of a multigraph `G`. -/
def IsMinWeightIntervalMatching {α β : Type*} (G : Graph α β) (l b : V(G) → ℕ)
    (w : E(G) → ℝ) (M : Finset E(G)) : Prop :=
  G.IsIntervalMatching l b M ∧
    ∀ N : Finset E(G), G.IsIntervalMatching l b N → G.edgeWeightSum w M ≤ G.edgeWeightSum w N

/-- Given a minimum-weight `(l, b)`-matching `M` on a finite multigraph `G`, there exists a
minimum-weight `(l, b)`-matching `M₀` of the same weight that also minimizes cardinality among all
minimum-weight `(l, b)`-matchings. -/
theorem exists_minCard_minWeight_isIntervalMatching {α β : Type*} {G : Graph α β}
    [Finite G.edgeSet] {l b : V(G) → ℕ} {w : E(G) → ℝ} {M : Finset E(G)}
    (hM : IsMinWeightIntervalMatching G l b w M) :
    ∃ M₀ : Finset E(G), IsMinWeightIntervalMatching G l b w M₀ ∧
      G.edgeWeightSum w M₀ = G.edgeWeightSum w M ∧
      ∀ N : Finset E(G), IsMinWeightIntervalMatching G l b w N → M₀.card ≤ N.card := by
  classical
  let _ := Fintype.ofFinite G.edgeSet
  let S : Finset (Finset E(G)) := Finset.univ.filter (IsMinWeightIntervalMatching G l b w)
  have hS : S.Nonempty := ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ M, hM⟩⟩
  obtain ⟨M₀, hM₀S, hmin⟩ := S.exists_min_image Finset.card hS
  have hM₀ : IsMinWeightIntervalMatching G l b w M₀ := (Finset.mem_filter.mp hM₀S).2
  have hweq : G.edgeWeightSum w M₀ = G.edgeWeightSum w M :=
    le_antisymm (hM₀.2 M hM.1) (hM.2 M₀ hM₀.1)
  refine ⟨M₀, hM₀, hweq, fun N hN ↦ hmin N (Finset.mem_filter.mpr ⟨Finset.mem_univ N, hN⟩)⟩

end Optimality

end Papers.arxiv_2405_00429
