module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inkee Jung, Siu-Cheong Lau, "Logifold: A
   Geometrical Foundation of Ensemble Machine Learning", arXiv:2407.16177 (v2),
   https://arxiv.org/abs/2407.16177. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Topology.Algebra.Affine
public import TauCeti.Geometry.Neuromanifold.Activation

/-!
# Linear Logical Graphs, Linear Logical Functions, and ReLU Neural Networks

This module formalizes Section II of Inkee Jung and Siu-Cheong Lau,
*Logifold: A Geometrical Foundation of Ensemble Machine Learning* (`arXiv:2407.16177v2`).

Given an input domain $D \subseteq \mathbb{R}^n$ and a finite target set $T = \{t_1, \ldots, t_k\}$,
an affine linear map $l : \mathbb{R}^n \to \mathbb{R}^m$ partitions $D$ into sign chambers defined
by the inequalities $l_j(x) \ge 0$ and $l_j(x) < 0$. A linear logical graph $(G, L)$ is a finite
directed acyclic graph with a unique source vertex (in-degree $0$, with every other internal vertex
having an incoming edge and hence reachable from the source) and finite target set $T$, where each
branching vertex $v$ carries an affine map $l_v : \mathbb{R}^n \to \mathbb{R}^m$ ($m > 0$) whose
sign chambers correspond one-to-one to the $2^m \ge 2$ outgoing arrows of $v$. Path traversal from
the source vertex defines the linear logical function $f_{G,L} : D \to T$. We prove Proposition
II.3: every feed-forward neural network composed of affine linear layers, entrywise ReLU
activations (`TauCeti.Neuromanifold.reluActivation`), and a final index-max layer is realized by a
linear logical graph, using the pairwise difference map $\tilde{L}_N = (l_i - l_j : i < j)$. We
also formalize the Section II three-layer TikZ diagram example (`section2DiagramGraph`).

## Main declarations

* `Papers.arxiv_2407_16177.SignPattern`: sign patterns `Fin m → Bool` encoding chamber
  inequalities $l_j(x) \ge 0$ (`true`) vs. $l_j(x) < 0$ (`false`).
* `Papers.arxiv_2407_16177.affineSignPattern`: the sign pattern of an affine map
  `l : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ)` at `x : Fin n → ℝ`.
* `Papers.arxiv_2407_16177.affineChamber`: the chamber of $D \subseteq \mathbb{R}^n$ cut out by an
  affine map `l` and a sign pattern `σ`.
* `Papers.arxiv_2407_16177.LinearLogicalGraph`: Definition II.1 (`def: linear logical graph`).
* `Papers.arxiv_2407_16177.LinearLogicalGraph.eval`: Definition II.2
  (`def: linear logical function`), evaluating a linear logical graph at $x \in \mathbb{R}^n$.
* `Papers.arxiv_2407_16177.IsLinearLogicalFunction`: predicate characterizing functions $D \to T$
  induced by a linear logical graph.
* `Papers.arxiv_2407_16177.entrywiseReLU`: entrywise ReLU activation via
  `TauCeti.Neuromanifold.reluActivation ()`.
* `Papers.arxiv_2407_16177.indexMax`: the index-max function $\sigma : \mathbb{R}^{k+1} \to
  \mathrm{Fin}(k+1)$ selecting the first coordinate index attaining the maximum value.
* `Papers.arxiv_2407_16177.pairwiseDiffAffine`: pairwise difference affine map
  $\tilde{L}_N = (l_i - l_j : i < j)$.
* `Papers.arxiv_2407_16177.ReLUNetwork`: a multi-layer feed-forward ReLU neural network with
  affine layers $L_1, \ldots, L_N$, entrywise ReLU activations $r_1, \ldots, r_{N-1}$, and final
  index-max layer $\sigma$.
* `Papers.arxiv_2407_16177.exists_linearLogicalGraph_of_reluNetwork`: Proposition II.3, proving
  that every feed-forward ReLU neural network with index-max output is realized by a linear logical
  graph $(G, L)$.
* `Papers.arxiv_2407_16177.section2DiagramGraph`: the explicit three-layer linear logical graph
  from the TikZ figure in Section II.

## Source correspondence

* Definition II.1 (`def: linear logical graph`, `submission.tex`): `LinearLogicalGraph`,
  `LinearLogicalNode`.
* Definition II.2 (`def: linear logical function`, `submission.tex`): `LinearLogicalGraph.eval`,
  `LinearLogicalGraph.evalOnDomain`, `IsLinearLogicalFunction`.
* Proposition II.3 (`submission.tex`): `exists_linearLogicalGraph_of_reluNetwork`,
  `reluNetwork_isLinearLogicalFunction`.
* Section II TikZ diagram example (`submission.tex`): `section2DiagramGraph`,
  `section2DiagramGraph_eval_eq`.
-/

public section

namespace Papers.arxiv_2407_16177

open Set

/-! ### Sign patterns and affine sign chambers -/

/-- A sign pattern of length `m` assigns a boolean sign (`true` for $\ge 0$, `false` for $< 0$)
to each of the `m` real coordinates of an affine map. -/
abbrev SignPattern (m : ℕ) : Type := Fin m → Bool

/-- The sign pattern of an affine linear map `l : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ)` at a point
`x : Fin n → ℝ`, recording for each coordinate `j : Fin m` whether `0 ≤ l x j`. -/
noncomputable def affineSignPattern {n m : ℕ} (l : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    (x : Fin n → ℝ) : SignPattern m :=
  fun j ↦ decide (0 ≤ l x j)

lemma affineSignPattern_def {n m : ℕ} (l : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    (x : Fin n → ℝ) :
    affineSignPattern l x = fun j ↦ decide (0 ≤ l x j) := by
  rfl

@[simp]
lemma affineSignPattern_apply_eq_true_iff {n m : ℕ} (l : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    (x : Fin n → ℝ) (j : Fin m) :
    affineSignPattern l x j = true ↔ 0 ≤ l x j := by
  simp [affineSignPattern]

@[simp]
lemma affineSignPattern_apply_eq_false_iff {n m : ℕ} (l : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    (x : Fin n → ℝ) (j : Fin m) :
    affineSignPattern l x j = false ↔ l x j < 0 := by
  simp [affineSignPattern]

/-- The chamber in a domain `D : Set (Fin n → ℝ)` associated to an affine linear map
`l : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ)` and a sign pattern `σ : SignPattern m`, consisting of all
`x ∈ D` whose coordinate signs `0 ≤ l x j` vs. `l x j < 0` match `σ`. -/
def affineChamber {n m : ℕ} (l : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    (D : Set (Fin n → ℝ)) (σ : SignPattern m) : Set (Fin n → ℝ) :=
  {x ∈ D | ∀ j : Fin m, σ j = true ↔ 0 ≤ l x j}

@[simp]
lemma mem_affineChamber_iff {n m : ℕ} (l : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    (D : Set (Fin n → ℝ)) (σ : SignPattern m) (x : Fin n → ℝ) :
    x ∈ affineChamber l D σ ↔ x ∈ D ∧ affineSignPattern l x = σ := by
  constructor
  · rintro ⟨hxD, hσ⟩
    refine ⟨hxD, funext fun j ↦ ?_⟩
    by_cases h : 0 ≤ l x j
    · have hj : σ j = true := (hσ j).2 h
      simp [affineSignPattern, h, hj]
    · have hj : σ j ≠ true := fun htrue ↦ h ((hσ j).1 htrue)
      have hjf : σ j = false := Bool.eq_false_iff.2 hj
      simp [affineSignPattern, h, hjf]
  · rintro ⟨hxD, rfl⟩
    exact ⟨hxD, fun j ↦ affineSignPattern_apply_eq_true_iff l x j⟩

/-- Every point `x ∈ D` lies in the affine chamber corresponding to its own sign pattern
`affineSignPattern l x`. -/
lemma mem_affineChamber_self {n m : ℕ} (l : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    {D : Set (Fin n → ℝ)} {x : Fin n → ℝ} (hx : x ∈ D) :
    x ∈ affineChamber l D (affineSignPattern l x) :=
  (mem_affineChamber_iff l D (affineSignPattern l x) x).2 ⟨hx, rfl⟩

/-- Distinct sign patterns define disjoint chambers of `D`. -/
lemma disjoint_affineChamber_of_ne {n m : ℕ} (l : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    (D : Set (Fin n → ℝ)) {σ₁ σ₂ : SignPattern m} (h : σ₁ ≠ σ₂) :
    Disjoint (affineChamber l D σ₁) (affineChamber l D σ₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_affineChamber_iff] at hx₁ hx₂
  exact h (hx₁.2.symm.trans hx₂.2)

/-- The union of all affine sign chambers of `l` in `D` equals `D`. -/
lemma iUnion_affineChamber {n m : ℕ} (l : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    (D : Set (Fin n → ℝ)) :
    (⋃ σ : SignPattern m, affineChamber l D σ) = D := by
  ext x
  simp only [mem_iUnion, mem_affineChamber_iff]
  exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨affineSignPattern l x, hx, rfl⟩⟩

/-! ### Definition II.1 and Definition II.2: Linear logical graphs and functions -/

/-- Transition rule at an internal vertex of a linear logical graph with ambient dimension `n`,
internal vertex type `I`, and target vertex type `T`. An internal vertex either has a single
outgoing arrow (`.single`) or `2^m ≥ 2` outgoing arrows (`0 < m`) indexed one-to-one by the sign
chambers of an affine linear map `l : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ)` (`.branch`). -/
inductive LinearLogicalNode (n : ℕ) (I T : Type*) : Type _
  | /-- A vertex with a single outgoing arrow to `next : I ⊕ T`. -/
    single (next : I ⊕ T) : LinearLogicalNode n I T
  | /-- A vertex with multiple outgoing arrows (`0 < m`, so `2^m ≥ 2` chambers) indexed by the sign
    chambers of an affine map `l`. -/
    branch (m : ℕ) (hm : 0 < m) (l : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ))
      (next : SignPattern m → I ⊕ T) : LinearLogicalNode n I T

/-- Directed adjacency predicate for a `LinearLogicalNode`: `nd.HasEdge u` holds when `u : I ⊕ T`
is the endpoint of at least one outgoing arrow of `nd`. -/
def LinearLogicalNode.HasEdge {n : ℕ} {I T : Type*} (nd : LinearLogicalNode n I T)
    (u : I ⊕ T) : Prop :=
  match nd with
  | .single next => u = next
  | .branch _ _ _ next => ∃ σ, next σ = u

@[simp]
lemma LinearLogicalNode.hasEdge_single_iff {n : ℕ} {I T : Type*} (next u : I ⊕ T) :
    (LinearLogicalNode.single (n := n) next).HasEdge u ↔ u = next :=
  Iff.rfl

@[simp]
lemma LinearLogicalNode.hasEdge_branch_iff {n m : ℕ} {I T : Type*} (hm : 0 < m)
    (l : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ)) (next : SignPattern m → I ⊕ T) (u : I ⊕ T) :
    (LinearLogicalNode.branch m hm l next).HasEdge u ↔ ∃ σ, next σ = u :=
  Iff.rfl

/-- Definition II.1 (`def: linear logical graph`): A linear logical graph `(G, L)` over
$\mathbb{R}^n$ with finite target set `T` consists of a finite directed acyclic graph with full
vertex set `I ⊕ T` (where `I` are the non-target vertices and `T` are the target sink vertices),
a unique source vertex `source : I` (zero incoming arrows, while every other internal vertex has
at least one incoming arrow and is hence reachable from `source`), a topological rank `rank : I → ℕ`
strictly decreasing along every directed edge between internal vertices, and at each internal vertex
`v : I` either a single outgoing arrow or an affine linear map `l_v : ℝ^n → ℝ^m` (`m > 0`) whose
$2^m \ge 2$ sign chambers index the outgoing arrows of `v`. -/
structure LinearLogicalGraph (n : ℕ) (T : Type*) [Finite T] where
  /-- The finite type of internal (non-target) vertices of the graph. -/
  I : Type
  /-- Finiteness of the internal vertex set. -/
  [instFintypeI : Fintype I]
  /-- Decidable equality on internal vertices. -/
  [instDecidableEqI : DecidableEq I]
  /-- The unique source vertex of the graph. -/
  source : I
  /-- Topological rank witnessing that the directed graph is acyclic. -/
  rank : I → ℕ
  /-- The outgoing arrow rule and affine linear map assignment at each internal vertex. -/
  node : I → LinearLogicalNode n I T
  /-- Acyclicity: every outgoing arrow from `v : I` targeting an internal vertex `w : I` strictly
  decreases the topological rank (`rank w < rank v`). -/
  rank_lt : ∀ v w : I, (node v).HasEdge (.inl w) → rank w < rank v
  /-- `source` is a source vertex: no internal vertex has an outgoing arrow to `source`. -/
  no_incoming_source : ∀ v : I, ¬ (node v).HasEdge (.inl source)
  /-- Uniqueness of the source vertex: every internal vertex other than `source` has at least one
  incoming arrow from some internal vertex. -/
  has_incoming_of_ne_source : ∀ v : I, v ≠ source → ∃ u : I, (node u).HasEdge (.inl v)

attribute [local instance] LinearLogicalGraph.instFintypeI LinearLogicalGraph.instDecidableEqI

/-- Reachability of internal vertices from a starting vertex along directed edges of `G`. -/
inductive LinearLogicalGraph.Reachable {n : ℕ} {T : Type*} [Finite T]
    (G : LinearLogicalGraph n T) : G.I → G.I → Prop
  | /-- Every internal vertex is reachable from itself in zero steps. -/
    refl (v : G.I) : G.Reachable v v
  | /-- If `w` is reachable from `u` and there is a directed edge `u → v`, then `v` is reachable
    from `u` via any prefix reaching `u`. -/
    tail {u v w : G.I} : G.Reachable u v → (G.node v).HasEdge (.inl w) → G.Reachable u w

/-- Because `G` is finite, acyclic, and has a unique source vertex, every internal vertex `v : G.I`
is reachable from `G.source` along directed edges. -/
theorem LinearLogicalGraph.reachable_from_source {n : ℕ} {T : Type*} [Finite T]
    (G : LinearLogicalGraph n T) (v : G.I) :
    G.Reachable G.source v := by
  let M : ℕ := Finset.univ.sup G.rank
  have hle : ∀ u : G.I, G.rank u ≤ M := fun u ↦ Finset.le_sup (Finset.mem_univ u)
  suffices ∀ d : ℕ, ∀ u : G.I, M - G.rank u = d → G.Reachable G.source u from
    this (M - G.rank v) v rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro u hd
    by_cases hu : u = G.source
    · subst hu
      exact .refl _
    · obtain ⟨p, hp⟩ := G.has_incoming_of_ne_source u hu
      have hlt : G.rank u < G.rank p := G.rank_lt p u hp
      have hpM : G.rank p ≤ M := hle p
      have hdl : M - G.rank p < d := by omega
      exact .tail (ih (M - G.rank p) hdl p rfl) hp

/-- The single-step transition of a linear logical graph at an internal vertex `v : G.I` for a point
`x : Fin n → ℝ`, following the unique outgoing arrow when `v` has one outgoing arrow, or selecting
the outgoing arrow corresponding to the chamber of `l_v` containing `x`. -/
noncomputable def LinearLogicalGraph.stepVertex {n : ℕ} {T : Type*} [Finite T]
    (G : LinearLogicalGraph n T) (v : G.I) (x : Fin n → ℝ) : G.I ⊕ T :=
  match G.node v with
  | .single next => next
  | .branch _ _ l next => next (affineSignPattern l x)

lemma LinearLogicalGraph.stepVertex_def {n : ℕ} {T : Type*} [Finite T]
    (G : LinearLogicalGraph n T) (v : G.I) (x : Fin n → ℝ) :
    G.stepVertex v x = match G.node v with
      | .single next => next
      | .branch _ _ l next => next (affineSignPattern l x) := by
  rfl

@[simp]
lemma LinearLogicalGraph.stepVertex_of_single {n : ℕ} {T : Type*} [Finite T]
    (G : LinearLogicalGraph n T) (v : G.I) (x : Fin n → ℝ) (next : G.I ⊕ T)
    (h : G.node v = .single next) :
    G.stepVertex v x = next := by
  rw [stepVertex_def, h]

lemma LinearLogicalGraph.stepVertex_of_branch {n : ℕ} {T : Type*} [Finite T]
    (G : LinearLogicalGraph n T) (v : G.I) (x : Fin n → ℝ) (m : ℕ) (hm : 0 < m)
    (l : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ)) (next : SignPattern m → G.I ⊕ T)
    (h : G.node v = .branch m hm l next) :
    G.stepVertex v x = next (affineSignPattern l x) := by
  rw [stepVertex_def, h]

/-- Every single step `G.stepVertex v x` traverses a valid directed edge of `G`. -/
lemma LinearLogicalGraph.hasEdge_stepVertex {n : ℕ} {T : Type*} [Finite T]
    (G : LinearLogicalGraph n T) (v : G.I) (x : Fin n → ℝ) :
    (G.node v).HasEdge (G.stepVertex v x) := by
  rw [stepVertex_def]
  cases G.node v with
  | single next => rfl
  | branch m hm l next => exact ⟨affineSignPattern l x, rfl⟩

/-- Along any single step from an internal vertex `v : G.I` that lands in another internal vertex
`w : G.I`, the topological rank strictly decreases. -/
lemma LinearLogicalGraph.rank_stepVertex_lt {n : ℕ} {T : Type*} [Finite T]
    (G : LinearLogicalGraph n T) (v : G.I) (x : Fin n → ℝ) {w : G.I}
    (h : G.stepVertex v x = .inl w) :
    G.rank w < G.rank v :=
  G.rank_lt v w (h ▸ G.hasEdge_stepVertex v x)

/-- Recursive path evaluation in a linear logical graph starting from an arbitrary internal vertex
`v : G.I` at input `x : Fin n → ℝ`. Since `G` is finite and acyclic, the path terminates in finitely
many steps at a target vertex `t : T`. -/
noncomputable def LinearLogicalGraph.evalFrom {n : ℕ} {T : Type*} [Finite T]
    (G : LinearLogicalGraph n T) (v : G.I) (x : Fin n → ℝ) : T :=
  match _h : G.stepVertex v x with
  | .inr t => t
  | .inl w => G.evalFrom w x
termination_by G.rank v
decreasing_by exact G.rank_stepVertex_lt v x _h

lemma LinearLogicalGraph.evalFrom_eq {n : ℕ} {T : Type*} [Finite T]
    (G : LinearLogicalGraph n T) (v : G.I) (x : Fin n → ℝ) :
    G.evalFrom v x = match G.stepVertex v x with
      | .inr t => t
      | .inl w => G.evalFrom w x := by
  conv_lhs => rw [LinearLogicalGraph.evalFrom]
  cases G.stepVertex v x <;> rfl

@[simp]
lemma LinearLogicalGraph.evalFrom_of_stepVertex_inr {n : ℕ} {T : Type*} [Finite T]
    (G : LinearLogicalGraph n T) (v : G.I) (x : Fin n → ℝ) (t : T)
    (h : G.stepVertex v x = .inr t) :
    G.evalFrom v x = t := by
  rw [G.evalFrom_eq, h]

lemma LinearLogicalGraph.evalFrom_of_stepVertex_inl {n : ℕ} {T : Type*} [Finite T]
    (G : LinearLogicalGraph n T) (v : G.I) (x : Fin n → ℝ) (w : G.I)
    (h : G.stepVertex v x = .inl w) :
    G.evalFrom v x = G.evalFrom w x := by
  rw [G.evalFrom_eq, h]

/-- Definition II.2 (`def: linear logical function`): The linear logical function
$f_{G,L} : \mathbb{R}^n \to T$ determined by a linear logical graph `G`, defined by starting at
`G.source` and following the unique outgoing path determined by the chamber inequalities until
reaching a target vertex in `T`. -/
noncomputable def LinearLogicalGraph.eval {n : ℕ} {T : Type*} [Finite T]
    (G : LinearLogicalGraph n T) (x : Fin n → ℝ) : T :=
  G.evalFrom G.source x

lemma LinearLogicalGraph.eval_def {n : ℕ} {T : Type*} [Finite T]
    (G : LinearLogicalGraph n T) (x : Fin n → ℝ) :
    G.eval x = G.evalFrom G.source x := by
  rfl

/-- The restriction $f_{G,L} : D \to T$ of the linear logical function determined by `G` to a
domain `D : Set (Fin n → ℝ)`. -/
noncomputable def LinearLogicalGraph.evalOnDomain {n : ℕ} {T : Type*} [Finite T]
    (G : LinearLogicalGraph n T) (D : Set (Fin n → ℝ)) (x : D) : T :=
  G.eval x.1

@[simp]
lemma LinearLogicalGraph.evalOnDomain_apply {n : ℕ} {T : Type*} [Finite T]
    (G : LinearLogicalGraph n T) (D : Set (Fin n → ℝ)) (x : D) :
    G.evalOnDomain D x = G.eval x.1 := by
  rfl

/-- A function `f : (Fin n → ℝ) → T` is a linear logical function on `D` if there exists a linear
logical graph `G` with finite target set `T` whose evaluation agrees with `f` on every point of
`D`. -/
def IsLinearLogicalFunction {n : ℕ} (D : Set (Fin n → ℝ)) {T : Type*} [Finite T]
    (f : (Fin n → ℝ) → T) : Prop :=
  ∃ G : LinearLogicalGraph n T, ∀ x ∈ D, G.eval x = f x

@[simp]
lemma LinearLogicalGraph.isLinearLogicalFunction_eval {n : ℕ} (D : Set (Fin n → ℝ))
    {T : Type*} [Finite T] (G : LinearLogicalGraph n T) :
    IsLinearLogicalFunction D G.eval :=
  ⟨G, fun _ _ ↦ rfl⟩

/-! ### Tree grafting and constant/depth-1 linear logical graphs -/

/-- A constant linear logical graph with a single source vertex having one outgoing arrow to the
target vertex `t₀ : T`. -/
def LinearLogicalGraph.const (n : ℕ) {T : Type*} [Finite T] (t₀ : T) :
    LinearLogicalGraph n T where
  I := Unit
  source := ()
  rank := fun _ ↦ 0
  node := fun _ ↦ .single (.inr t₀)
  rank_lt := fun _ _ h ↦ by cases h
  no_incoming_source := fun _ h ↦ by cases h
  has_incoming_of_ne_source := fun v hv ↦ False.elim (hv (Subsingleton.elim v ()))

@[simp]
lemma LinearLogicalGraph.const_eval (n : ℕ) {T : Type*} [Finite T] (t₀ : T)
    (x : Fin n → ℝ) :
    (LinearLogicalGraph.const n t₀).eval x = t₀ := by
  rw [eval_def, evalFrom_eq, stepVertex_def]
  rfl

/-- Lift an internal node of `G σ` into an internal node on
`Option (Σ σ : SignPattern m, (G σ).I)`. -/
private def LinearLogicalNode.liftBranch {n m : ℕ} {T : Type*} [Finite T]
    (G : SignPattern m → LinearLogicalGraph n T) (σ : SignPattern m)
    (nd : LinearLogicalNode n (G σ).I T) :
    LinearLogicalNode n (Option (Σ σ' : SignPattern m, (G σ').I)) T :=
  match nd with
  | .single (.inl w) => .single (.inl (some ⟨σ, w⟩))
  | .single (.inr t) => .single (.inr t)
  | .branch m' hm' l' next' =>
    .branch m' hm' l' (fun τ ↦ match next' τ with
      | .inl w => .inl (some ⟨σ, w⟩)
      | .inr t => .inr t)

private lemma LinearLogicalNode.hasEdge_liftBranch_inl_iff {n m : ℕ} {T : Type*} [Finite T]
    (G : SignPattern m → LinearLogicalGraph n T) (σ : SignPattern m)
    (nd : LinearLogicalNode n (G σ).I T)
    (u : Option (Σ σ' : SignPattern m, (G σ').I)) :
    (LinearLogicalNode.liftBranch G σ nd).HasEdge (.inl u) ↔
      ∃ w : (G σ).I, u = some ⟨σ, w⟩ ∧ nd.HasEdge (.inl w) := by
  cases nd with
  | single next =>
    cases next with
    | inl w =>
      simp only [liftBranch, hasEdge_single_iff, Sum.inl.injEq]
      exact ⟨fun h ↦ ⟨w, h, rfl⟩, fun ⟨w', hw', hww⟩ ↦ hww ▸ hw'⟩
    | inr t =>
      simp [liftBranch]
  | branch m' hm' l' next' =>
    simp only [liftBranch, hasEdge_branch_iff]
    constructor
    · rintro ⟨τ, hτ⟩
      cases hnt : next' τ with
      | inl w =>
        rw [hnt] at hτ
        cases hτ
        exact ⟨w, rfl, τ, hnt⟩
      | inr t =>
        rw [hnt] at hτ
        cases hτ
    · rintro ⟨w, rfl, τ, hτ⟩
      exact ⟨τ, by rw [hτ]⟩

/-- Branching graft for `0 < m`: introduces a new source vertex `none` branching on the `2^m ≥ 2`
sign chambers of `l` into the source vertex of each subgraph `G σ`. -/
private def LinearLogicalGraph.branchGraftPos {n m : ℕ} (hm : 0 < m) {T : Type*} [Finite T]
    (l : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    (G : SignPattern m → LinearLogicalGraph n T) :
    LinearLogicalGraph n T where
  I := Option (Σ σ : SignPattern m, (G σ).I)
  source := none
  rank := fun
    | none => (Finset.univ.sup fun σ : SignPattern m ↦ (G σ).rank (G σ).source) + 1
    | some ⟨σ, v⟩ => (G σ).rank v
  node := fun
    | none => .branch m hm l (fun σ ↦ .inl (some ⟨σ, (G σ).source⟩))
    | some ⟨σ, v⟩ => LinearLogicalNode.liftBranch G σ ((G σ).node v)
  rank_lt := by
    intro u w h
    cases u with
    | none =>
      rcases h with ⟨σ, hσ⟩
      cases hσ
      exact Nat.lt_succ_of_le (Finset.le_sup (f := fun σ' : SignPattern m ↦
        (G σ').rank (G σ').source) (Finset.mem_univ σ))
    | some p =>
      rcases p with ⟨σ, v⟩
      rw [LinearLogicalNode.hasEdge_liftBranch_inl_iff] at h
      rcases h with ⟨w', rfl, hw'⟩
      exact (G σ).rank_lt v w' hw'
  no_incoming_source := by
    intro u h
    cases u with
    | none =>
      rcases h with ⟨σ, hσ⟩
      cases hσ
    | some p =>
      rcases p with ⟨σ, v⟩
      rw [LinearLogicalNode.hasEdge_liftBranch_inl_iff] at h
      rcases h with ⟨w', hw', _⟩
      cases hw'
  has_incoming_of_ne_source := by
    intro v hv
    cases v with
    | none => exact False.elim (hv rfl)
    | some p =>
      rcases p with ⟨σ, v⟩
      by_cases hvs : v = (G σ).source
      · subst hvs
        exact ⟨none, ⟨σ, rfl⟩⟩
      · obtain ⟨u, hu⟩ := (G σ).has_incoming_of_ne_source v hvs
        refine ⟨some ⟨σ, u⟩, ?_⟩
        rw [LinearLogicalNode.hasEdge_liftBranch_inl_iff]
        exact ⟨v, rfl, hu⟩

private def LinearLogicalGraph.branchGraftPosVertex {n m : ℕ} (hm : 0 < m)
    {T : Type*} [Finite T] (l : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    (G : SignPattern m → LinearLogicalGraph n T)
    (σ : SignPattern m) (v : (G σ).I) : (LinearLogicalGraph.branchGraftPos hm l G).I :=
  some ⟨σ, v⟩

private lemma LinearLogicalGraph.branchGraftPos_stepVertex_some {n m : ℕ} (hm : 0 < m)
    {T : Type*} [Finite T] (l : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    (G : SignPattern m → LinearLogicalGraph n T)
    (σ : SignPattern m) (v : (G σ).I) (x : Fin n → ℝ) :
    (LinearLogicalGraph.branchGraftPos hm l G).stepVertex
        (LinearLogicalGraph.branchGraftPosVertex hm l G σ v) x =
      match (G σ).stepVertex v x with
      | .inl w => .inl (LinearLogicalGraph.branchGraftPosVertex hm l G σ w)
      | .inr t => .inr t := by
  unfold LinearLogicalGraph.stepVertex LinearLogicalGraph.branchGraftPosVertex
  dsimp [branchGraftPos]
  cases (G σ).node v with
  | single next =>
    cases next <;> rfl
  | branch m' hm' l' next' =>
    dsimp [LinearLogicalNode.liftBranch]

private lemma LinearLogicalGraph.branchGraftPos_evalFrom_some {n m : ℕ} (hm : 0 < m)
    {T : Type*} [Finite T] (l : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    (G : SignPattern m → LinearLogicalGraph n T)
    (σ : SignPattern m) :
    ∀ (r : ℕ) (v : (G σ).I), (G σ).rank v = r → ∀ (x : Fin n → ℝ),
      (LinearLogicalGraph.branchGraftPos hm l G).evalFrom
          (LinearLogicalGraph.branchGraftPosVertex hm l G σ v) x =
        (G σ).evalFrom v x := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro v hrank x
    rw [evalFrom_eq, (G σ).evalFrom_eq, branchGraftPos_stepVertex_some]
    cases hstep : (G σ).stepVertex v x with
    | inr t => rfl
    | inl w =>
      dsimp
      have hlt : (G σ).rank w < r := by
        rw [← hrank]
        exact (G σ).rank_stepVertex_lt v x hstep
      exact ih ((G σ).rank w) hlt w rfl x

private lemma LinearLogicalGraph.branchGraftPos_eval {n m : ℕ} (hm : 0 < m)
    {T : Type*} [Finite T] (l : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    (G : SignPattern m → LinearLogicalGraph n T) (x : Fin n → ℝ) :
    (LinearLogicalGraph.branchGraftPos hm l G).eval x = (G (affineSignPattern l x)).eval x := by
  rw [eval_def, evalFrom_eq]
  have hstep : (LinearLogicalGraph.branchGraftPos hm l G).stepVertex
      (LinearLogicalGraph.branchGraftPos hm l G).source x =
      .inl (LinearLogicalGraph.branchGraftPosVertex hm l G (affineSignPattern l x)
        (G (affineSignPattern l x)).source) := rfl
  rw [hstep]
  dsimp
  exact LinearLogicalGraph.branchGraftPos_evalFrom_some hm l G (affineSignPattern l x)
    ((G (affineSignPattern l x)).rank (G (affineSignPattern l x)).source)
    (G (affineSignPattern l x)).source rfl x

/-- Given an affine map `l : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ)` and a family of linear logical graphs
`G : SignPattern m → LinearLogicalGraph n T`, `branchGraft l G` constructs a combined linear
logical graph whose evaluation at `x` equals `(G (affineSignPattern l x)).eval x`. When `0 < m`,
the new source vertex branches on the `2^m ≥ 2` sign chambers of `l`; when `m = 0`, there is a
unique sign pattern and `G` is returned directly without introducing a degenerate branching node. -/
def LinearLogicalGraph.branchGraft {n m : ℕ} {T : Type*} [Finite T]
    (l : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    (G : SignPattern m → LinearLogicalGraph n T) :
    LinearLogicalGraph n T :=
  if hm : 0 < m then
    LinearLogicalGraph.branchGraftPos hm l G
  else
    G (fun i ↦ False.elim (hm (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)))

@[simp]
lemma LinearLogicalGraph.branchGraft_eval {n m : ℕ} {T : Type*} [Finite T]
    (l : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    (G : SignPattern m → LinearLogicalGraph n T) (x : Fin n → ℝ) :
    (LinearLogicalGraph.branchGraft l G).eval x = (G (affineSignPattern l x)).eval x := by
  unfold LinearLogicalGraph.branchGraft
  split_ifs with hm
  · exact LinearLogicalGraph.branchGraftPos_eval hm l G x
  · have hpat : (fun i : Fin m ↦
        False.elim (hm (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))) =
        affineSignPattern l x := by
      ext i
      exact False.elim (hm (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))
    rw [hpat]

/-- A two-layer (depth-1 branching) linear logical graph that branches at the source vertex via an
affine map `l : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ)` into chamber vertices, each of which has a single
outgoing arrow to the target vertex `assign σ : T`. -/
def LinearLogicalGraph.ofChamberAssignment {n m : ℕ} {T : Type*} [Finite T]
    (l : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ)) (assign : SignPattern m → T) :
    LinearLogicalGraph n T :=
  LinearLogicalGraph.branchGraft l (fun σ ↦ LinearLogicalGraph.const n (assign σ))

@[simp]
lemma LinearLogicalGraph.ofChamberAssignment_eval {n m : ℕ} {T : Type*} [Finite T]
    (l : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ)) (assign : SignPattern m → T) (x : Fin n → ℝ) :
    (LinearLogicalGraph.ofChamberAssignment l assign).eval x =
      assign (affineSignPattern l x) := by
  simp [LinearLogicalGraph.ofChamberAssignment]

/-! ### ReLU activations, index-max, and feed-forward neural networks (Proposition II.3) -/

/-- The entrywise ReLU activation function $r : \mathbb{R}^m \to \mathbb{R}^m$, defined via the
canonical `TauCeti.Neuromanifold.reluActivation` operator: $r(y)_j = \max(0, y_j)$. -/
abbrev entrywiseReLU {m : ℕ} : (Fin m → ℝ) → (Fin m → ℝ) :=
  TauCeti.Neuromanifold.reluActivation ()

lemma entrywiseReLU_apply {m : ℕ} (y : Fin m → ℝ) (j : Fin m) :
    entrywiseReLU y j = max 0 (y j) :=
  TauCeti.Neuromanifold.reluActivation_apply () y j

/-- For a fixed sign pattern `σ : SignPattern m`, the coordinate projection linear map sending
coordinate `j` to `y j` when `σ j = true` and to `0` when `σ j = false`. -/
def signProjectionLinear {m : ℕ} (σ : SignPattern m) : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun y j := if σ j = true then y j else 0
  map_add' x y := by
    ext j
    by_cases h : σ j = true <;> simp [h]
  map_smul' c x := by
    ext j
    by_cases h : σ j = true <;> simp [h]

/-- For a fixed sign pattern `σ : SignPattern m`, the affine map coinciding with `entrywiseReLU` on
the sign chamber corresponding to `σ`. -/
def signProjectionAffine {m : ℕ} (σ : SignPattern m) : (Fin m → ℝ) →ᵃ[ℝ] (Fin m → ℝ) :=
  (signProjectionLinear σ).toAffineMap

@[simp]
lemma signProjectionAffine_apply {m : ℕ} (σ : SignPattern m) (y : Fin m → ℝ) (j : Fin m) :
    signProjectionAffine σ y j = if σ j = true then y j else 0 := by
  rfl

/-- On the chamber of `l : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ)` with sign pattern
`σ = affineSignPattern l x`, composing `entrywiseReLU` with `l` coincides with the affine map
`(signProjectionAffine σ).comp l`. -/
lemma entrywiseReLU_comp_affine_eq {n m : ℕ} (l : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    (x : Fin n → ℝ) :
    entrywiseReLU (l x) = ((signProjectionAffine (affineSignPattern l x)).comp l) x := by
  ext j
  rw [entrywiseReLU_apply, AffineMap.comp_apply, signProjectionAffine_apply]
  by_cases h : 0 ≤ l x j
  · have htrue : affineSignPattern l x j = true :=
      (affineSignPattern_apply_eq_true_iff l x j).2 h
    rw [htrue]
    simp [max_eq_right h]
  · have hfalse : affineSignPattern l x j = false :=
      (affineSignPattern_apply_eq_false_iff l x j).2 (lt_of_not_ge h)
    rw [hfalse]
    simp [max_eq_left (le_of_lt (lt_of_not_ge h))]

/-- Every vector `y : Fin (k + 1) → ℝ` attains its maximum at some coordinate index
`i : Fin (k + 1)`. -/
lemma exists_max_index {k : ℕ} (y : Fin (k + 1) → ℝ) :
    ∃ i : Fin (k + 1), ∀ j : Fin (k + 1), y j ≤ y i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ y Finset.univ_nonempty
  exact ⟨i, fun j ↦ hi j (Finset.mem_univ j)⟩

/-- Given an output vector `y : Fin (k + 1) → ℝ`, `indexMax y : Fin (k + 1)` is the index-max
function $\sigma(y)$, returning the first coordinate index `i : Fin (k + 1)` that maximizes `y i`
(so `∀ j, y j ≤ y i`, and `y j < y i` for all `j < i`). -/
noncomputable def indexMax {k : ℕ} (y : Fin (k + 1) → ℝ) : Fin (k + 1) :=
  (Fin.find? (fun i : Fin (k + 1) ↦ decide (∀ j : Fin (k + 1), y j ≤ y i))).getD 0

/-- The coordinate index `indexMax y` attains the maximum value of `y`. -/
lemma le_indexMax_apply {k : ℕ} (y : Fin (k + 1) → ℝ) (j : Fin (k + 1)) :
    y j ≤ y (indexMax y) := by
  classical
  have hex : ∃ i : Fin (k + 1), decide (∀ j' : Fin (k + 1), y j' ≤ y i) = true := by
    obtain ⟨i, hi⟩ := exists_max_index y
    exact ⟨i, decide_eq_true hi⟩
  unfold indexMax
  rw [Fin.find?_eq_some_find_of_exists hex, Option.getD_some]
  have hspec := Fin.find_spec (p := fun i : Fin (k + 1) ↦
    decide (∀ j' : Fin (k + 1), y j' ≤ y i) = true) hex
  exact (of_decide_eq_true hspec) j

/-- Every coordinate strictly preceding `indexMax y` is strictly smaller than `y (indexMax y)`. -/
lemma lt_indexMax_apply_of_lt {k : ℕ} (y : Fin (k + 1) → ℝ) {j : Fin (k + 1)}
    (hj : j < indexMax y) :
    y j < y (indexMax y) := by
  classical
  have hex : ∃ i : Fin (k + 1), decide (∀ j' : Fin (k + 1), y j' ≤ y i) = true := by
    obtain ⟨i, hi⟩ := exists_max_index y
    exact ⟨i, decide_eq_true hi⟩
  have hfind : indexMax y = Fin.find (fun i : Fin (k + 1) ↦
      decide (∀ j' : Fin (k + 1), y j' ≤ y i) = true) hex := by
    unfold indexMax
    rw [Fin.find?_eq_some_find_of_exists hex, Option.getD_some]
  rw [hfind] at hj
  have hmin := Fin.find_min (p := fun i : Fin (k + 1) ↦
    decide (∀ j' : Fin (k + 1), y j' ≤ y i) = true) hex hj
  have hnotmax : ¬ ∀ j' : Fin (k + 1), y j' ≤ y j := fun h ↦ hmin (decide_eq_true h)
  push Not at hnotmax
  rcases hnotmax with ⟨j', hj'⟩
  exact lt_of_lt_of_le hj' (le_indexMax_apply y j')

/-- Characterization of `indexMax y`: an index `i` equals `indexMax y` iff every preceding
coordinate satisfies `y j < y i` and every succeeding coordinate satisfies `y j ≤ y i`. -/
lemma eq_indexMax_iff {k : ℕ} (y : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    i = indexMax y ↔
      (∀ j : Fin (k + 1), j < i → y j < y i) ∧ (∀ j : Fin (k + 1), i < j → y j ≤ y i) := by
  constructor
  · rintro rfl
    exact ⟨fun _ hj ↦ lt_indexMax_apply_of_lt y hj, fun j _ ↦ le_indexMax_apply y j⟩
  · rintro ⟨hlt, hle⟩
    rcases lt_trichotomy i (indexMax y) with h1 | h1 | h1
    · exfalso
      have hA : y i < y (indexMax y) := lt_indexMax_apply_of_lt y h1
      have hB : y (indexMax y) ≤ y i := hle (indexMax y) h1
      linarith
    · exact h1
    · exfalso
      have hA : y (indexMax y) < y i := hlt (indexMax y) h1
      have hB : y i ≤ y (indexMax y) := le_indexMax_apply y i
      linarith

/-- Strict ordered pairs `(i, j)` with `i < j` in `Fin (k + 1)`, indexing the coordinates of
$\tilde{L}_N = (l_i - l_j : i < j)$ in Proposition II.3 (line 145). -/
abbrev StrictPair (k : ℕ) : Type := {p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2}

/-- For an affine map `L : (Fin n → ℝ) →ᵃ[ℝ] (Fin (k + 1) → ℝ)`, the pairwise difference affine map
$\tilde{L} := (l_i - l_j : i < j) : \mathbb{R}^n \to \mathbb{R}^{\binom{k+1}{2}}$
from the proof of Proposition II.3 (line 145). -/
noncomputable def pairwiseDiffAffine {n k : ℕ}
    (L : (Fin n → ℝ) →ᵃ[ℝ] (Fin (k + 1) → ℝ)) :
    (Fin n → ℝ) →ᵃ[ℝ] (Fin (Fintype.card (StrictPair k)) → ℝ) :=
  let e := Fintype.equivFin (StrictPair k)
  ( { toFun := fun (y : Fin (k + 1) → ℝ) (idx : Fin (Fintype.card (StrictPair k))) ↦
        let p := (e.symm idx).1
        y p.1 - y p.2
      map_add' := fun y₁ y₂ ↦ by
        ext idx
        dsimp
        ring
      map_smul' := fun c y ↦ by
        ext idx
        dsimp
        ring } : (Fin (k + 1) → ℝ) →ₗ[ℝ]
      (Fin (Fintype.card (StrictPair k)) → ℝ) ).toAffineMap.comp L

@[simp]
lemma pairwiseDiffAffine_apply {n k : ℕ} (L : (Fin n → ℝ) →ᵃ[ℝ] (Fin (k + 1) → ℝ))
    (x : Fin n → ℝ) (p : StrictPair k) :
    pairwiseDiffAffine L x (Fintype.equivFin (StrictPair k) p) = L x p.1.1 - L x p.1.2 := by
  change (L x (Fintype.equivFin (StrictPair k) |>.symm (Fintype.equivFin (StrictPair k) p)).1.1 -
    L x (Fintype.equivFin (StrictPair k) |>.symm (Fintype.equivFin (StrictPair k) p)).1.2) =
    L x p.1.1 - L x p.1.2
  simp

/-- From a sign pattern `τ` of `pairwiseDiffAffine L` (recording the signs of $l_i - l_j$ for
$i < j$), extract the winning coordinate index in `Fin (k + 1)`: the unique index `i` such that
$l_j - l_i < 0$ (`false`) for all $j < i$ and $l_i - l_j \ge 0$ (`true`) for all $i < j$. -/
noncomputable def winnerOfPairwiseSign {k : ℕ}
    (τ : SignPattern (Fintype.card (StrictPair k))) : Fin (k + 1) :=
  let e := Fintype.equivFin (StrictPair k)
  (Fin.find? (fun i : Fin (k + 1) ↦
    decide ((∀ j : Fin (k + 1), (h : j < i) → τ (e ⟨(j, i), h⟩) = false) ∧
      (∀ j : Fin (k + 1), (h : i < j) → τ (e ⟨(i, j), h⟩) = true)))).getD 0

/-- Within each chamber of `pairwiseDiffAffine L`, `winnerOfPairwiseSign` recovers the exact
`indexMax` of `L x`. -/
lemma winnerOfPairwiseSign_affineSignPattern {n k : ℕ}
    (L : (Fin n → ℝ) →ᵃ[ℝ] (Fin (k + 1) → ℝ)) (x : Fin n → ℝ) :
    winnerOfPairwiseSign (affineSignPattern (pairwiseDiffAffine L) x) = indexMax (L x) := by
  classical
  let e := Fintype.equivFin (StrictPair k)
  let P : Fin (k + 1) → Prop := fun i ↦
    (∀ j : Fin (k + 1), (h : j < i) →
      affineSignPattern (pairwiseDiffAffine L) x (e ⟨(j, i), h⟩) = false) ∧
    (∀ j : Fin (k + 1), (h : i < j) →
      affineSignPattern (pairwiseDiffAffine L) x (e ⟨(i, j), h⟩) = true)
  have hP_iff : ∀ i : Fin (k + 1), P i ↔ i = indexMax (L x) := by
    intro i
    rw [eq_indexMax_iff (L x) i]
    constructor
    · rintro ⟨hlt, hle⟩
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · have h1 := (affineSignPattern_apply_eq_false_iff (pairwiseDiffAffine L) x
          (e ⟨(j, i), hj⟩)).1 (hlt j hj)
        rw [pairwiseDiffAffine_apply] at h1
        linarith
      · have h1 := (affineSignPattern_apply_eq_true_iff (pairwiseDiffAffine L) x
          (e ⟨(i, j), hj⟩)).1 (hle j hj)
        rw [pairwiseDiffAffine_apply] at h1
        linarith
    · rintro ⟨hlt, hle⟩
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · rw [affineSignPattern_apply_eq_false_iff, pairwiseDiffAffine_apply]
        linarith [hlt j hj]
      · rw [affineSignPattern_apply_eq_true_iff, pairwiseDiffAffine_apply]
        linarith [hle j hj]
  have hex : ∃ i : Fin (k + 1), decide (P i) = true :=
    ⟨indexMax (L x), decide_eq_true ((hP_iff _).2 rfl)⟩
  unfold winnerOfPairwiseSign
  change (Fin.find? (fun i ↦ decide (P i))).getD 0 = indexMax (L x)
  rw [Fin.find?_eq_some_find_of_exists hex, Option.getD_some]
  exact (hP_iff _).1 (of_decide_eq_true (Fin.find_spec hex))

/-- Sequence of hidden affine layers and entrywise ReLU activations of a feed-forward ReLU neural
network from input dimension `n` to final hidden dimension `m`. -/
inductive ReLUHiddenLayers : ℕ → ℕ → Type
  | /-- Zero hidden ReLU layers (direct input to the final output affine map). -/
    nil (n : ℕ) : ReLUHiddenLayers n n
  | /-- An affine layer `L₁ : (Fin n → ℝ) →ᵃ[ℝ] (Fin h → ℝ)` followed by entrywise ReLU `r₁` and
    remaining hidden layers from dimension `h` to `m`. -/
    cons {n h m : ℕ} (L₁ : (Fin n → ℝ) →ᵃ[ℝ] (Fin h → ℝ))
      (rest : ReLUHiddenLayers h m) : ReLUHiddenLayers n m

/-- Evaluate the hidden layers $r_{N-1} \circ L_{N-1} \circ \cdots \circ r_1 \circ L_1(x)$ of a
feed-forward ReLU network at `x : Fin n → ℝ`. -/
def ReLUHiddenLayers.eval : {n m : ℕ} → ReLUHiddenLayers n m → (Fin n → ℝ) → (Fin m → ℝ)
  | _, _, .nil _, x => x
  | _, _, .cons L₁ rest, x => rest.eval (entrywiseReLU (L₁ x))

@[simp]
lemma ReLUHiddenLayers.eval_nil (n : ℕ) (x : Fin n → ℝ) :
    (ReLUHiddenLayers.nil n).eval x = x := by
  rfl

@[simp]
lemma ReLUHiddenLayers.eval_cons {n h m : ℕ} (L₁ : (Fin n → ℝ) →ᵃ[ℝ] (Fin h → ℝ))
    (rest : ReLUHiddenLayers h m) (x : Fin n → ℝ) :
    (ReLUHiddenLayers.cons L₁ rest).eval x = rest.eval (entrywiseReLU (L₁ x)) := by
  rfl

/-- A feed-forward ReLU neural network
$f(x) = \sigma \circ L_N \circ r_{N-1} \circ L_{N-1} \circ \cdots \circ r_1 \circ L_1(x)$
from $\mathbb{R}^n$ to a finite target set $T$ of cardinality $k + 1$, where each hidden layer uses
an affine map $L_i$ followed by entrywise ReLU $r_i$, and the final layer applies an affine map
$L_N : \mathbb{R}^m \to \mathbb{R}^{k+1}$ followed by the index-max map $\sigma$ into $T$. -/
structure ReLUNetwork (n k : ℕ) (T : Type*) [Finite T] where
  /-- Dimension of the final hidden layer entering $L_N$. -/
  hiddenDim : ℕ
  /-- The chain of hidden affine and entrywise ReLU layers $r_{N-1} \circ L_{N-1} \circ \cdots
  \circ r_1 \circ L_1$. -/
  hidden : ReLUHiddenLayers n hiddenDim
  /-- The final affine linear map $L_N : \mathbb{R}^{\mathrm{hiddenDim}} \to \mathbb{R}^{k+1}$. -/
  outputAffine : (Fin hiddenDim → ℝ) →ᵃ[ℝ] (Fin (k + 1) → ℝ)
  /-- Target labels $t_0, \ldots, t_k \in T$ corresponding to the output indices. -/
  targetLabel : Fin (k + 1) → T

/-- The pre-argmax output vector $L_N \circ r_{N-1} \circ \cdots \circ r_1 \circ L_1(x)
\in \mathbb{R}^{k+1}$ of a feed-forward ReLU network at `x : Fin n → ℝ`. -/
def ReLUNetwork.preOutput {n k : ℕ} {T : Type*} [Finite T] (net : ReLUNetwork n k T)
    (x : Fin n → ℝ) : Fin (k + 1) → ℝ :=
  net.outputAffine (net.hidden.eval x)

/-- Evaluate the feed-forward ReLU neural network
$f(x) = \sigma \circ L_N \circ r_{N-1} \circ L_{N-1} \circ \cdots \circ r_1 \circ L_1(x)$
at `x : Fin n → ℝ`. -/
noncomputable def ReLUNetwork.eval {n k : ℕ} {T : Type*} [Finite T] (net : ReLUNetwork n k T)
    (x : Fin n → ℝ) : T :=
  net.targetLabel (indexMax (net.preOutput x))

lemma ReLUNetwork.eval_def {n k : ℕ} {T : Type*} [Finite T] (net : ReLUNetwork n k T)
    (x : Fin n → ℝ) :
    net.eval x = net.targetLabel (indexMax (net.outputAffine (net.hidden.eval x))) := by
  rfl

/-- Construct a linear logical graph realizing
$x \mapsto \mathrm{targetLabel}(\sigma(L_N(\mathrm{hidden}(A(x)))))$ by recursion on the hidden
ReLU layers, following the proof of Proposition II.3: at each hidden layer we branch on the sign
chambers of the composed affine map, replace ReLU on each chamber by the affine projection
`signProjectionAffine`, and at the final layer branch on the pairwise difference affine map
$\tilde{L}_N = (l_i - l_j : i < j)$. -/
noncomputable def ReLUHiddenLayers.toLinearLogicalGraph {n₀ n m k : ℕ}
    {T : Type*} [Finite T]
    (hidden : ReLUHiddenLayers n m)
    (Lout : (Fin m → ℝ) →ᵃ[ℝ] (Fin (k + 1) → ℝ))
    (targetLabel : Fin (k + 1) → T)
    (A : (Fin n₀ → ℝ) →ᵃ[ℝ] (Fin n → ℝ)) :
    LinearLogicalGraph n₀ T :=
  match hidden with
  | .nil _ =>
    LinearLogicalGraph.ofChamberAssignment (pairwiseDiffAffine (Lout.comp A))
      (fun τ ↦ targetLabel (winnerOfPairwiseSign τ))
  | .cons L₁ rest =>
    LinearLogicalGraph.branchGraft (L₁.comp A) (fun σ ↦
      rest.toLinearLogicalGraph Lout targetLabel
        ((signProjectionAffine σ).comp (L₁.comp A)))

lemma ReLUHiddenLayers.toLinearLogicalGraph_eval {n₀ n m k : ℕ}
    {T : Type*} [Finite T]
    (hidden : ReLUHiddenLayers n m)
    (Lout : (Fin m → ℝ) →ᵃ[ℝ] (Fin (k + 1) → ℝ))
    (targetLabel : Fin (k + 1) → T)
    (A : (Fin n₀ → ℝ) →ᵃ[ℝ] (Fin n → ℝ)) (x : Fin n₀ → ℝ) :
    (hidden.toLinearLogicalGraph Lout targetLabel A).eval x =
      targetLabel (indexMax (Lout (hidden.eval (A x)))) := by
  induction hidden with
  | nil _ =>
    dsimp [ReLUHiddenLayers.toLinearLogicalGraph, ReLUHiddenLayers.eval]
    rw [LinearLogicalGraph.ofChamberAssignment_eval,
      winnerOfPairwiseSign_affineSignPattern]
    rfl
  | cons L₁ rest ih =>
    dsimp [ReLUHiddenLayers.toLinearLogicalGraph, ReLUHiddenLayers.eval]
    rw [LinearLogicalGraph.branchGraft_eval, ih]
    have hrelu : ((signProjectionAffine (affineSignPattern (L₁.comp A) x)).comp (L₁.comp A)) x =
        entrywiseReLU (L₁ (A x)) :=
      (entrywiseReLU_comp_affine_eq (L₁.comp A) x).symm
    rw [hrelu]

/-- The canonical linear logical graph $(G, L)$ realizing a feed-forward ReLU neural network
`net`. -/
noncomputable def ReLUNetwork.toLinearLogicalGraph {n k : ℕ} {T : Type*} [Finite T]
    (net : ReLUNetwork n k T) : LinearLogicalGraph n T :=
  net.hidden.toLinearLogicalGraph net.outputAffine net.targetLabel (AffineMap.id ℝ (Fin n → ℝ))

@[simp]
lemma ReLUNetwork.toLinearLogicalGraph_eval {n k : ℕ} {T : Type*} [Finite T]
    (net : ReLUNetwork n k T) (x : Fin n → ℝ) :
    net.toLinearLogicalGraph.eval x = net.eval x := by
  rw [ReLUNetwork.toLinearLogicalGraph, ReLUHiddenLayers.toLinearLogicalGraph_eval,
    ReLUNetwork.eval_def]
  rfl

/-- Proposition II.3: For any feed-forward neural network `net` composed of affine linear functions,
the entrywise ReLU function, and the index-max function, there exists a linear logical graph
$(G, L)$ whose linear logical function $f_{G,L}$ equals `net.eval` everywhere on $\mathbb{R}^n$
(and in particular on any domain $D \subseteq \mathbb{R}^n$). -/
theorem exists_linearLogicalGraph_of_reluNetwork {n k : ℕ} {T : Type*} [Finite T]
    (net : ReLUNetwork n k T) :
    ∃ G : LinearLogicalGraph n T, ∀ x : Fin n → ℝ, G.eval x = net.eval x :=
  ⟨net.toLinearLogicalGraph, net.toLinearLogicalGraph_eval⟩

/-- Corollary of Proposition II.3: Every feed-forward ReLU neural network with index-max output
defines a linear logical function on any domain $D \subseteq \mathbb{R}^n$. -/
theorem reluNetwork_isLinearLogicalFunction {n k : ℕ} (D : Set (Fin n → ℝ))
    {T : Type*} [Finite T] (net : ReLUNetwork n k T) :
    IsLinearLogicalFunction D net.eval :=
  ⟨net.toLinearLogicalGraph, fun x _ ↦ net.toLinearLogicalGraph_eval x⟩

/-! ### Section II TikZ diagram example: three-layer linear logical graph -/

/-- The three target classes $\{t_1, t_2, t_3\}$ in the TikZ linear logical graph example of
Section II (lines 150–213). -/
inductive DiagramTarget : Type
  | /-- First target vertex $t_1$. -/
    t1 : DiagramTarget
  | /-- Second target vertex $t_2$. -/
    t2 : DiagramTarget
  | /-- Third target vertex $t_3$. -/
    t3 : DiagramTarget
  deriving DecidableEq

/-- Finiteness instance for the three target vertices `{t1, t2, t3}`. -/
instance instFintypeDiagramTarget : Fintype DiagramTarget where
  elems := {.t1, .t2, .t3}
  complete x := by cases x <;> decide

/-- In the Section II TikZ diagram (lines 164–213), the source vertex $v_0$ branches via an affine
map $L_1 = (l_{11}, l_{12}) : \mathbb{R}^2 \to \mathbb{R}^2$ into four hidden vertices $v_1, v_2,
v_3, v_4$ corresponding to the four sign chambers $(+,+), (+,-), (-,+), (-,-)$, which then connect
to target vertices $t_2, t_2, t_1, t_3$ respectively (lines 207–210). -/
def section2DiagramChamberTarget (σ : SignPattern 2) : DiagramTarget :=
  match σ 0, σ 1 with
  | true, true => .t2
  | true, false => .t2
  | false, true => .t1
  | false, false => .t3

/-- The explicit linear logical graph from the TikZ figure in Section II (lines 164–213) for a
given first-layer affine map $L_1 : \mathbb{R}^2 \to \mathbb{R}^2$. -/
def section2DiagramGraph (L₁ : (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ)) :
    LinearLogicalGraph 2 DiagramTarget :=
  LinearLogicalGraph.ofChamberAssignment L₁ section2DiagramChamberTarget

/-- Evaluation of the Section II TikZ linear logical graph matches the four chamber rules
$(+,+) \mapsto t_2$, $(+,-) \mapsto t_2$, $(-,+) \mapsto t_1$, $(-,-) \mapsto t_3$. -/
@[simp]
theorem section2DiagramGraph_eval_eq (L₁ : (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    (section2DiagramGraph L₁).eval x =
      section2DiagramChamberTarget (affineSignPattern L₁ x) :=
  LinearLogicalGraph.ofChamberAssignment_eval L₁ section2DiagramChamberTarget x

end Papers.arxiv_2407_16177
