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

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Topology.ContinuousMap.Basic
public import Papers.arxiv_2407_16177.LinearLogifold
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Fuzzy Linear Logical Graphs, SoftMax Networks, and Fuzzy Linear Logifolds

Formalizes Section IV of Inkee Jung and Siu-Cheong Lau, *Logifold: A Geometrical Foundation of
Ensemble Machine Learning* (`arXiv:2407.16177v2`).

Each vertex $v$ of a finite DAG $G$ with unique source and finite target set $T$ carries a product
of canonical Mathlib standard simplices $P_v = \prod_{k=1}^{m_v} S^{d_{v,k}}$
(`Convexity.StdSimplex ℝ (Fin (d_{v,k} + 1))`). Each branching vertex carries an affine map
$l_v : \prod_{k=1}^{m_v} \mathbb{R}^{d_{v,k}} \to \mathbb{R}^j$ ($j > 0$) indexing its $2^j \ge 2$
outgoing arrows with continuous transition maps $p_a : P_{s(a)} \to P_{t(a)}$. We prove that every
feed-forward ReLU + SoftMax network (`Finset.univ.softmax`) is realized by a fuzzy linear logical
graph and construct a concrete multi-layer witness. We also formalize state vertices (corners of
$P_v$), induced fuzzy graphs $\mathcal{F}_i : D_i \times T_i \to [0, 1]$, and fuzzy linear
logifolds (Definition IV.2) together with a concrete overlapping two-chart non-vacuity witness.

## Source correspondence

* Definition IV.1 (`submission.tex`, Section IV): `InternalStateSignature`, `InternalStateSpace`,
  `InternalAmbientSpace`, `stateToAmbient`, `FuzzyLinearLogicalNode`, `FuzzyLinearLogicalGraph`,
  `FuzzyLinearLogicalGraph.reachable_from_source`, `FuzzyLinearLogicalGraph.eval`,
  `IsFuzzyLinearLogicalFunction`.
* Section IV ReLU + SoftMax realization (`submission.tex`, Section IV): `softMaxVec`, `softMax`,
  `softMaxContinuousMap`, `ReLUSoftMaxNetwork`, `ChamberAffineTree`,
  `ReLUSoftMaxNetwork.toFuzzyLinearLogicalGraph`,
  `exists_fuzzyLinearLogicalGraph_of_reluSoftMaxNetwork`,
  `reluSoftMaxNetwork_isFuzzyLinearLogicalFunction`, `exampleReLUSoftMaxNetwork`.
* State vertices and Definition IV.2 (`submission.tex`, Section IV): `StateMultiIndex`,
  `stdSimplexCorner`, `stateVertex`, `IsStateVertex`, `OutputStateVertex`, `stateVertexWeight`,
  `FuzzyLinearLogicalGraph.inducedFuzzyGraph`, `FuzzyLinearLogifoldChart`,
  `FuzzyLinearLogifold`, `exampleFuzzyLinearLogifold`, `exists_nonempty_fuzzyLinearLogifold`.
-/

public section

namespace Papers.arxiv_2407_16177

open MeasureTheory MeasureTheory.Measure Set

/-! ### Products of standard simplices and ambient coordinate charts -/

/-- Signature $(m_v, (d_{v,1}, \ldots, d_{v,m_v}))$ of a product of standard simplices
$P_v = \prod_{k=1}^{m_v} S^{d_{v,k}}$ at a vertex $v$. -/
structure InternalStateSignature where
  /-- Number of simplex factors $m_v > 0$. -/
  m : ℕ
  /-- Positivity of $m_v > 0$. -/
  hm : 0 < m
  /-- Dimension $d_{v,k} \ge 0$ of the $k$-th standard simplex factor $S^{d_{v,k}}$. -/
  d : Fin m → ℕ

/-- Internal state space $P_v = \prod_{k=1}^{m_v} S^{d_{v,k}}$ on `Convexity.StdSimplex`. -/
abbrev InternalStateSpace (sig : InternalStateSignature) : Type :=
  ∀ k : Fin sig.m, Convexity.StdSimplex ℝ (Fin (sig.d k + 1))

/-- Ambient Euclidean product $\prod_{k=1}^{m_v} \mathbb{R}^{d_{v,k}}$ identified with the
product of affine hyperplanes $\{\sum_{i=0}^{d_{v,k}} y_i = 1\} \supseteq S^{d_{v,k}}$. -/
abbrev InternalAmbientSpace (sig : InternalStateSignature) : Type :=
  ∀ k : Fin sig.m, Fin (sig.d k) → ℝ

/-- Coordinate projection $P_v \to \prod_{k=1}^{m_v} \mathbb{R}^{d_{v,k}}$ retaining the first
$d_{v,k}$ coordinates of each simplex factor. -/
def stateToAmbient (sig : InternalStateSignature) (y : InternalStateSpace sig) :
    InternalAmbientSpace sig := fun k i ↦ (y k).weights i.castSucc

@[simp] lemma stateToAmbient_apply (sig : InternalStateSignature) (y : InternalStateSpace sig)
    (k : Fin sig.m) (i : Fin (sig.d k)) :
    stateToAmbient sig y k i = (y k).weights i.castSucc := by rfl

/-- Continuity of `stateToAmbient sig`. -/
lemma continuous_stateToAmbient (sig : InternalStateSignature) : Continuous (stateToAmbient sig) :=
  continuous_pi fun k ↦ continuous_pi fun i ↦
    (Convexity.StdSimplex.continuous_weights_apply (R := ℝ) i.castSucc).comp (continuous_apply k)

/-- On each factor $S^{d_{v,k}}$, the last coordinate is $1 - \sum_{i=0}^{d_{v,k}-1} y_i$. -/
lemma last_coord_eq_one_sub_sum_stateToAmbient (sig : InternalStateSignature)
    (y : InternalStateSpace sig) (k : Fin sig.m) :
    (y k).weights (Fin.last (sig.d k)) = 1 - ∑ i : Fin (sig.d k), stateToAmbient sig y k i := by
  have hsum := (y k).total_of_fintype
  rw [Fin.sum_univ_castSucc] at hsum; simp only [stateToAmbient_apply]; linarith

/-- Injectivity of `stateToAmbient sig`. -/
lemma stateToAmbient_injective (sig : InternalStateSignature) :
    Function.Injective (stateToAmbient sig) := by
  intro y₁ y₂ h; funext k; rw [← Convexity.StdSimplex.weights_inj]; ext i
  induction i using Fin.lastCases with
  | last =>
    rw [last_coord_eq_one_sub_sum_stateToAmbient, last_coord_eq_one_sub_sum_stateToAmbient, h]
  | cast j => exact congrFun (congrFun h k) j

/-- Signature of a single standard simplex $S^d$ ($m_v = 1$, $d_{v,0} = d$). -/
abbrev InternalStateSignature.simplex (d : ℕ) : InternalStateSignature :=
  ⟨1, Nat.zero_lt_one, fun _ ↦ d⟩

/-- Embed $S^d$ into `InternalStateSpace (InternalStateSignature.simplex d)`. -/
def simplexToSingleState {d : ℕ} (y : Convexity.StdSimplex ℝ (Fin (d + 1))) :
    InternalStateSpace (InternalStateSignature.simplex d) := fun _ ↦ y

/-- Extract $S^d$ from `InternalStateSpace (InternalStateSignature.simplex d)`. -/
def singleStateToSimplex {d : ℕ} (y : InternalStateSpace (InternalStateSignature.simplex d)) :
    Convexity.StdSimplex ℝ (Fin (d + 1)) := y 0

@[simp] lemma singleStateToSimplex_simplexToSingleState {d : ℕ}
    (y : Convexity.StdSimplex ℝ (Fin (d + 1))) :
    singleStateToSimplex (simplexToSingleState y) = y := by rfl

@[simp] lemma simplexToSingleState_apply {d : ℕ} (y : Convexity.StdSimplex ℝ (Fin (d + 1)))
    (k : Fin 1) : simplexToSingleState y k = y := by rfl

/-- Continuity of `simplexToSingleState`. -/
lemma continuous_simplexToSingleState (d : ℕ) : Continuous (simplexToSingleState (d := d)) :=
  continuous_pi fun _ ↦ continuous_id

/-- Signature of the $n$-fold product of $1$-simplices $(S^1)^n$ ($m_v = n$, $d_{v,k} = 1$). -/
abbrev InternalStateSignature.cube (n : ℕ) (hn : 0 < n) : InternalStateSignature :=
  ⟨n, hn, fun _ ↦ 1⟩

/-- Extract $\mathbb{R}^n$ from $(S^1)^n$ via the initial coordinate of each $S^1$ factor. -/
def cubeStateToVec {n : ℕ} {hn : 0 < n}
    (y : InternalStateSpace (InternalStateSignature.cube n hn)) : Fin n → ℝ :=
  fun k ↦ (y k).weights 0

@[simp] lemma cubeStateToVec_apply {n : ℕ} {hn : 0 < n}
    (y : InternalStateSpace (InternalStateSignature.cube n hn)) (k : Fin n) :
    cubeStateToVec y k = (y k).weights 0 := by rfl

/-- Every coordinate of `cubeStateToVec y` lies in $[0, 1]$. -/
lemma cubeStateToVec_mem_Icc {n : ℕ} {hn : 0 < n}
    (y : InternalStateSpace (InternalStateSignature.cube n hn)) (k : Fin n) :
    cubeStateToVec y k ∈ Icc (0 : ℝ) 1 := ⟨(y k).weights_nonneg 0, (y k).weights_apply_le_one 0⟩

/-- Continuity of `cubeStateToVec`. -/
lemma continuous_cubeStateToVec {n : ℕ} {hn : 0 < n} :
    Continuous (cubeStateToVec (n := n) (hn := hn)) :=
  continuous_pi fun k ↦
    (Convexity.StdSimplex.continuous_weights_apply (R := ℝ) (0 : Fin 2)).comp (continuous_apply k)

/-- Embed $x \in [0, 1]^n$ into $(S^1)^n$ via $x_k \mapsto (x_k, 1 - x_k) \in S^1$. -/
noncomputable def vecInIccToCubeState {n : ℕ} {hn : 0 < n} (x : Fin n → ℝ)
    (hx : ∀ k : Fin n, x k ∈ Icc (0 : ℝ) 1) :
    InternalStateSpace (InternalStateSignature.cube n hn) := fun k ↦
  ⟨Finsupp.equivFunOnFinite.symm ![x k, 1 - x k],
    fun i ↦ by
      change 0 ≤ (![x k, 1 - x k] : Fin 2 → ℝ) i
      fin_cases i; · exact (hx k).1
      · dsimp; linarith [(hx k).2],
    by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      change ∑ i : Fin 2, (![x k, 1 - x k] : Fin 2 → ℝ) i = 1
      rw [Fin.sum_univ_two]; dsimp; ring⟩

@[simp] lemma cubeStateToVec_vecInIccToCubeState {n : ℕ} {hn : 0 < n} (x : Fin n → ℝ)
    (hx : ∀ k : Fin n, x k ∈ Icc (0 : ℝ) 1) :
    cubeStateToVec (vecInIccToCubeState (hn := hn) x hx) = x := by ext k; rfl

/-- Linear map from `InternalAmbientSpace (InternalStateSignature.cube n hn)` to $\mathbb{R}^n$. -/
def cubeAmbientLinearMap (n : ℕ) (hn : 0 < n) :
    InternalAmbientSpace (InternalStateSignature.cube n hn) →ₗ[ℝ] (Fin n → ℝ) :=
  ⟨⟨fun z k ↦ z k 0, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- Affine map from `InternalAmbientSpace (InternalStateSignature.cube n hn)` to $\mathbb{R}^n$. -/
def cubeAmbientAffineMap (n : ℕ) (hn : 0 < n) :
    InternalAmbientSpace (InternalStateSignature.cube n hn) →ᵃ[ℝ] (Fin n → ℝ) :=
  (cubeAmbientLinearMap n hn).toAffineMap

@[simp] lemma cubeAmbientAffineMap_stateToAmbient {n : ℕ} {hn : 0 < n}
    (y : InternalStateSpace (InternalStateSignature.cube n hn)) :
    cubeAmbientAffineMap n hn (stateToAmbient (InternalStateSignature.cube n hn) y) =
      cubeStateToVec y := by rfl

/-! ### Definition IV.1: Fuzzy linear logical graphs and functions -/

/-- Sign pattern of an affine map `l : InternalAmbientSpace sig →ᵃ[ℝ] (Fin j → ℝ)` at `z`. -/
noncomputable def ambientSignPattern {sig : InternalStateSignature} {j : ℕ}
    (l : InternalAmbientSpace sig →ᵃ[ℝ] (Fin j → ℝ)) (z : InternalAmbientSpace sig) :
    SignPattern j := fun i ↦ decide (0 ≤ l z i)

lemma ambientSignPattern_def {sig : InternalStateSignature} {j : ℕ}
    (l : InternalAmbientSpace sig →ᵃ[ℝ] (Fin j → ℝ)) (z : InternalAmbientSpace sig) :
    ambientSignPattern l z = fun i ↦ decide (0 ≤ l z i) := by rfl

@[simp] lemma ambientSignPattern_comp_cubeAmbientAffineMap {n j : ℕ} (hn : 0 < n)
    (l : (Fin n → ℝ) →ᵃ[ℝ] (Fin j → ℝ))
    (y : InternalStateSpace (InternalStateSignature.cube n hn)) :
    ambientSignPattern (l.comp (cubeAmbientAffineMap n hn))
      (stateToAmbient (InternalStateSignature.cube n hn) y) =
      affineSignPattern l (cubeStateToVec y) := by
  rw [ambientSignPattern_def, affineSignPattern_def]; rfl

/-- Outgoing transition rule at an internal vertex `v : I` of a fuzzy linear logical graph:
either a single outgoing arrow with continuous map `p`, or $2^j \ge 2$ arrows (`0 < j`) indexed by
the sign chambers of an affine map `l`, each carrying a continuous transition map `p σ`. -/
inductive FuzzyLinearLogicalNode {I T : Type*} (sig : I ⊕ T → InternalStateSignature)
    (v : I) : Type _
  | /-- Single outgoing arrow to `next` with continuous transition map `p`. -/
    single (next : I ⊕ T)
      (p : C(InternalStateSpace (sig (.inl v)), InternalStateSpace (sig next))) :
      FuzzyLinearLogicalNode sig v
  | /-- Branching (`0 < j`, giving `2^j ≥ 2` chambers) on the sign chambers of `l`. -/
    branch (j : ℕ) (hj : 0 < j)
      (l : InternalAmbientSpace (sig (.inl v)) →ᵃ[ℝ] (Fin j → ℝ))
      (next : SignPattern j → I ⊕ T)
      (p : ∀ σ : SignPattern j,
        C(InternalStateSpace (sig (.inl v)), InternalStateSpace (sig (next σ)))) :
      FuzzyLinearLogicalNode sig v

/-- Directed adjacency predicate for a `FuzzyLinearLogicalNode`. -/
def FuzzyLinearLogicalNode.HasEdge {I T : Type*} {sig : I ⊕ T → InternalStateSignature} {v : I}
    (nd : FuzzyLinearLogicalNode sig v) (u : I ⊕ T) : Prop :=
  match nd with
  | .single next _ => u = next
  | .branch _ _ _ next _ => ∃ σ, next σ = u

@[simp] lemma FuzzyLinearLogicalNode.hasEdge_single_iff {I T : Type*}
    {sig : I ⊕ T → InternalStateSignature} {v : I} (next : I ⊕ T)
    (p : C(InternalStateSpace (sig (.inl v)), InternalStateSpace (sig next))) (u : I ⊕ T) :
    (FuzzyLinearLogicalNode.single next p).HasEdge u ↔ u = next := by rfl

@[simp] lemma FuzzyLinearLogicalNode.hasEdge_branch_iff {I T : Type*}
    {sig : I ⊕ T → InternalStateSignature} {v : I} (j : ℕ) (hj : 0 < j)
    (l : InternalAmbientSpace (sig (.inl v)) →ᵃ[ℝ] (Fin j → ℝ))
    (next : SignPattern j → I ⊕ T)
    (p : ∀ σ : SignPattern j,
      C(InternalStateSpace (sig (.inl v)), InternalStateSpace (sig (next σ)))) (u : I ⊕ T) :
    (FuzzyLinearLogicalNode.branch j hj l next p).HasEdge u ↔ ∃ σ, next σ = u := by rfl

/-- A fuzzy linear logical graph $(G, L, P, p)$ with finite target set `T` consists of a finite DAG
with internal vertices `I`, target sinks `T`, unique source `source : I`, acyclic topological rank
`rank : I → ℕ`, product-simplex signatures `sig`, and per-vertex rules with $j > 0$ branching and
continuous transition maps $p_a : P_{s(a)} \to P_{t(a)}$. -/
structure FuzzyLinearLogicalGraph (T : Type*) [Finite T] where
  /-- Finite type of internal (non-target) vertices. -/
  I : Type
  /-- Finiteness of internal vertices. -/
  [instFintypeI : Fintype I]
  /-- Decidable equality on internal vertices. -/
  [instDecidableEqI : DecidableEq I]
  /-- Unique source vertex. -/
  source : I
  /-- Topological rank witnessing acyclicity. -/
  rank : I → ℕ
  /-- Internal state space signature $P_v = \prod_{k=1}^{m_v} S^{d_{v,k}}$. -/
  sig : I ⊕ T → InternalStateSignature
  /-- Outgoing arrow rule, affine chamber map, and continuous transition maps at each vertex. -/
  node : ∀ v : I, FuzzyLinearLogicalNode sig v
  /-- Acyclicity: every internal edge strictly decreases `rank`. -/
  rank_lt : ∀ v w : I, (node v).HasEdge (.inl w) → rank w < rank v
  /-- `source` has no incoming internal edge. -/
  no_incoming_source : ∀ v : I, ¬ (node v).HasEdge (.inl source)
  /-- Uniqueness of source: every non-source internal vertex has an incoming internal edge. -/
  has_incoming_of_ne_source : ∀ v : I, v ≠ source → ∃ u : I, (node u).HasEdge (.inl v)

attribute [local instance] FuzzyLinearLogicalGraph.instFintypeI
  FuzzyLinearLogicalGraph.instDecidableEqI

section FuzzyGraphAPI
variable {T : Type*} [Finite T]

/-- Reachability of internal vertices along directed edges of `G`. -/
inductive FuzzyLinearLogicalGraph.Reachable (G : FuzzyLinearLogicalGraph T) : G.I → G.I → Prop
  | /-- Every internal vertex is reachable from itself. -/
    refl (v : G.I) : G.Reachable v v
  | /-- Extend a path along a directed internal edge `v → w`. -/
    tail {u v w : G.I} : G.Reachable u v → (G.node v).HasEdge (.inl w) → G.Reachable u w

/-- Every internal vertex of a fuzzy linear logical graph is reachable from `G.source`. -/
theorem FuzzyLinearLogicalGraph.reachable_from_source (G : FuzzyLinearLogicalGraph T) (v : G.I) :
    G.Reachable G.source v := by
  let M : ℕ := Finset.univ.sup G.rank
  have hle : ∀ u : G.I, G.rank u ≤ M := fun u ↦ Finset.le_sup (Finset.mem_univ u)
  suffices ∀ d : ℕ, ∀ u : G.I, M - G.rank u = d → G.Reachable G.source u from
    this (M - G.rank v) v rfl
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro u hd; by_cases hu : u = G.source
    · subst hu; exact .refl _
    · obtain ⟨p, hp⟩ := G.has_incoming_of_ne_source u hu
      have hlt := G.rank_lt p u hp; have hpM := hle p
      exact .tail (ih (M - G.rank p) (by omega) p rfl) hp

/-- Single-step transition of `G` at internal vertex `v` and state `y`. -/
noncomputable def FuzzyLinearLogicalGraph.step (G : FuzzyLinearLogicalGraph T) (v : G.I)
    (y : InternalStateSpace (G.sig (.inl v))) : Σ u : G.I ⊕ T, InternalStateSpace (G.sig u) :=
  match G.node v with
  | .single next p => ⟨next, p y⟩
  | .branch _ _ l next p =>
    let σ := ambientSignPattern l (stateToAmbient (G.sig (.inl v)) y); ⟨next σ, p σ y⟩

lemma FuzzyLinearLogicalGraph.step_def (G : FuzzyLinearLogicalGraph T) (v : G.I)
    (y : InternalStateSpace (G.sig (.inl v))) :
    G.step v y = match G.node v with
      | .single next p => ⟨next, p y⟩
      | .branch _ _ l next p =>
        let σ := ambientSignPattern l (stateToAmbient (G.sig (.inl v)) y); ⟨next σ, p σ y⟩ := by
  rfl

/-- Every single step `G.step v y` traverses a valid directed edge of `G`. -/
lemma FuzzyLinearLogicalGraph.hasEdge_step (G : FuzzyLinearLogicalGraph T) (v : G.I)
    (y : InternalStateSpace (G.sig (.inl v))) : (G.node v).HasEdge (G.step v y).1 := by
  rw [step_def]; cases G.node v with
  | single _ _ => rfl
  | branch _ _ l _ _ => exact ⟨ambientSignPattern l (stateToAmbient (G.sig (.inl v)) y), rfl⟩

/-- Along any internal single step, the topological rank strictly decreases. -/
lemma FuzzyLinearLogicalGraph.rank_step_lt (G : FuzzyLinearLogicalGraph T) (v : G.I)
    (y : InternalStateSpace (G.sig (.inl v))) {w : G.I} (h : (G.step v y).1 = .inl w) :
    G.rank w < G.rank v := G.rank_lt v w (h ▸ G.hasEdge_step v y)

/-- Recursive path evaluation in `G` from vertex `v` and state `y` into $\coprod_{t \in T} P_t$. -/
noncomputable def FuzzyLinearLogicalGraph.evalFrom (G : FuzzyLinearLogicalGraph T) (v : G.I)
    (y : InternalStateSpace (G.sig (.inl v))) : Σ t : T, InternalStateSpace (G.sig (.inr t)) :=
  match _h : G.step v y with
  | ⟨.inr t, y'⟩ => ⟨t, y'⟩
  | ⟨.inl w, y'⟩ => G.evalFrom w y'
termination_by G.rank v
decreasing_by exact G.rank_step_lt v y (congrArg Sigma.fst _h)

lemma FuzzyLinearLogicalGraph.evalFrom_eq (G : FuzzyLinearLogicalGraph T) (v : G.I)
    (y : InternalStateSpace (G.sig (.inl v))) :
    G.evalFrom v y = match G.step v y with
      | ⟨.inr t, y'⟩ => ⟨t, y'⟩
      | ⟨.inl w, y'⟩ => G.evalFrom w y' := by
  conv_lhs => rw [FuzzyLinearLogicalGraph.evalFrom]
  cases h : G.step v y with | mk u y' => cases u <;> rfl

/-- The fuzzy linear logical function $f_{(G, L, P, p)}$ evaluated from `G.source`. -/
noncomputable def FuzzyLinearLogicalGraph.eval (G : FuzzyLinearLogicalGraph T)
    (x : InternalStateSpace (G.sig (.inl G.source))) :
    Σ t : T, InternalStateSpace (G.sig (.inr t)) := G.evalFrom G.source x

lemma FuzzyLinearLogicalGraph.eval_def (G : FuzzyLinearLogicalGraph T)
    (x : InternalStateSpace (G.sig (.inl G.source))) : G.eval x = G.evalFrom G.source x := by rfl

/-- Restriction of $f_{(G, L, P, p)}$ to `D ⊆ InternalStateSpace (G.sig (.inl G.source))`. -/
noncomputable def FuzzyLinearLogicalGraph.evalOnDomain (G : FuzzyLinearLogicalGraph T)
    (D : Set (InternalStateSpace (G.sig (.inl G.source)))) (x : D) :
    Σ t : T, InternalStateSpace (G.sig (.inr t)) := G.eval x.1

@[simp] lemma FuzzyLinearLogicalGraph.evalOnDomain_apply (G : FuzzyLinearLogicalGraph T)
    (D : Set (InternalStateSpace (G.sig (.inl G.source)))) (x : D) :
    G.evalOnDomain D x = G.eval x.1 := by rfl

end FuzzyGraphAPI

/-- A function $f : P_{\mathrm{source}} \to \coprod_{t \in T} P_t$ on `D` is a fuzzy linear
logical function if it agrees on `D` with the evaluation of some fuzzy linear logical graph `G`. -/
def IsFuzzyLinearLogicalFunction (sigSrc : InternalStateSignature)
    (D : Set (InternalStateSpace sigSrc)) {T : Type*} [Finite T]
    (sigTgt : T → InternalStateSignature)
    (f : InternalStateSpace sigSrc → Σ t : T, InternalStateSpace (sigTgt t)) : Prop :=
  ∃ (G : FuzzyLinearLogicalGraph T)
    (hsrc : G.sig (.inl G.source) = sigSrc) (htgt : ∀ t : T, G.sig (.inr t) = sigTgt t),
    ∀ x ∈ D,
      (⟨(G.eval (hsrc ▸ x)).1, htgt (G.eval (hsrc ▸ x)).1 ▸ (G.eval (hsrc ▸ x)).2⟩ :
        Σ t : T, InternalStateSpace (sigTgt t)) = f x

@[simp] lemma FuzzyLinearLogicalGraph.isFuzzyLinearLogicalFunction_eval {T : Type*} [Finite T]
    (G : FuzzyLinearLogicalGraph T) (D : Set (InternalStateSpace (G.sig (.inl G.source)))) :
    IsFuzzyLinearLogicalFunction (G.sig (.inl G.source)) D (fun t ↦ G.sig (.inr t)) G.eval :=
  ⟨G, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-! ### SoftMax map and feed-forward ReLU + SoftMax neural networks -/

/-- The SoftMax coordinate vector $\mathrm{SoftMax} : \mathbb{R}^{d+1} \to \mathbb{R}^{d+1}$,
realized directly via `Finset.univ.softmax`. -/
noncomputable abbrev softMaxVec {d : ℕ} (z : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  Finset.univ.softmax z

/-- Continuity of `softMaxVec : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)`. -/
lemma continuous_softMaxVec (d : ℕ) : Continuous (softMaxVec (d := d)) := by
  have hfun : softMaxVec (d := d) =
      fun z i ↦ Real.exp (z i) / ∑ j : Fin (d + 1), Real.exp (z j) := by
    funext z i; exact Finset.softmax_apply Finset.univ z i
  rw [hfun]
  exact continuous_pi fun i ↦ (Real.continuous_exp.comp (continuous_apply i)).div (by fun_prop)
    (fun z ↦ ne_of_gt (Finset.sum_exp_pos Finset.univ_nonempty z))

/-- SoftMax $\mathrm{SoftMax} : \mathbb{R}^{d+1} \to S^d$ valued in `Convexity.StdSimplex`. -/
noncomputable def softMax {d : ℕ} (z : Fin (d + 1) → ℝ) :
    Convexity.StdSimplex ℝ (Fin (d + 1)) where
  weights := Finsupp.equivFunOnFinite.symm (softMaxVec z)
  nonneg := fun i ↦ Finset.softmax_nonneg Finset.univ z i
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; exact Finset.sum_softmax Finset.univ_nonempty z

@[simp] lemma softMax_weights_apply {d : ℕ} (z : Fin (d + 1) → ℝ) (i : Fin (d + 1)) :
    (softMax z).weights i = softMaxVec z i := by rfl

/-- `softMaxVec z` lies in the standard simplex image. -/
lemma softMaxVec_mem_stdSimplex {d : ℕ} (z : Fin (d + 1) → ℝ) :
    softMaxVec z ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin (d + 1)) ↦
      (t.weights : Fin (d + 1) → ℝ)) := ⟨softMax z, rfl⟩

/-- Continuity of `softMax`. -/
lemma continuous_softMax (d : ℕ) : Continuous (softMax (d := d)) := by
  rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights (R := ℝ) (Fin (d + 1))).continuous_iff]
  exact continuous_softMaxVec d

/-- SoftMax $\mathbb{R}^{d+1} \to S^d$ bundled as a continuous map. -/
noncomputable def softMaxContinuousMap (d : ℕ) :
    C(Fin (d + 1) → ℝ, Convexity.StdSimplex ℝ (Fin (d + 1))) := ⟨softMax, continuous_softMax d⟩

@[simp] lemma softMaxContinuousMap_apply {d : ℕ} (z : Fin (d + 1) → ℝ) :
    softMaxContinuousMap d z = softMax z := by rfl

/-- Every affine map `(Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ)` is continuous. -/
lemma continuous_affineMap_pi {n m : ℕ} (l : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ)) : Continuous l :=
  l.continuous_of_finiteDimensional

/-- Feed-forward neural network
$f(x) = \mathrm{SoftMax} \circ L_N \circ r_{N-1} \circ \cdots \circ r_1 \circ L_1(x)$
from $\mathbb{R}^n$ to $S^d$. -/
structure ReLUSoftMaxNetwork (n d : ℕ) where
  /-- Dimension of the final hidden layer entering $L_N$. -/
  hiddenDim : ℕ
  /-- Chain of hidden affine and entrywise ReLU layers. -/
  hidden : ReLUHiddenLayers n hiddenDim
  /-- Final affine map $L_N : \mathbb{R}^{\mathrm{hiddenDim}} \to \mathbb{R}^{d+1}$. -/
  outputAffine : (Fin hiddenDim → ℝ) →ᵃ[ℝ] (Fin (d + 1) → ℝ)

/-- Pre-SoftMax logit vector $L_N \circ r_{N-1} \circ \cdots \circ r_1 \circ L_1(x)$. -/
def ReLUSoftMaxNetwork.preOutput {n d : ℕ} (net : ReLUSoftMaxNetwork n d) (x : Fin n → ℝ) :
    Fin (d + 1) → ℝ := net.outputAffine (net.hidden.eval x)

lemma ReLUSoftMaxNetwork.preOutput_def {n d : ℕ} (net : ReLUSoftMaxNetwork n d) (x : Fin n → ℝ) :
    net.preOutput x = net.outputAffine (net.hidden.eval x) := by rfl

/-- Evaluate a ReLU + SoftMax network at `x : Fin n → ℝ`. -/
noncomputable def ReLUSoftMaxNetwork.eval {n d : ℕ} (net : ReLUSoftMaxNetwork n d)
    (x : Fin n → ℝ) : Convexity.StdSimplex ℝ (Fin (d + 1)) := softMax (net.preOutput x)

lemma ReLUSoftMaxNetwork.eval_def {n d : ℕ} (net : ReLUSoftMaxNetwork n d) (x : Fin n → ℝ) :
    net.eval x = softMax (net.outputAffine (net.hidden.eval x)) := by rfl

/-- Internal state space assignment for a ReLU + SoftMax network: $(S^1)^n$ at non-target vertices
and $S^d$ at the unique target `() : Unit`. -/
abbrev reluSoftMaxSig (n : ℕ) (hn : 0 < n) (d : ℕ) {I : Type*} :
    I ⊕ Unit → InternalStateSignature
  | .inl _ => InternalStateSignature.cube n hn
  | .inr _ => InternalStateSignature.simplex d

/-- Continuous transition map $p_a = \mathrm{SoftMax} \circ l : (S^1)^n \to S^d$ targeting `()`. -/
noncomputable def softMaxCompAffineTransition {n : ℕ} (hn : 0 < n) {d : ℕ}
    (l : (Fin n → ℝ) →ᵃ[ℝ] (Fin (d + 1) → ℝ)) :
    C(InternalStateSpace (InternalStateSignature.cube n hn),
      InternalStateSpace (InternalStateSignature.simplex d)) where
  toFun y := simplexToSingleState (softMax (l (cubeStateToVec y)))
  continuous_toFun :=
    (continuous_simplexToSingleState d).comp
      ((continuous_softMax d).comp ((continuous_affineMap_pi l).comp continuous_cubeStateToVec))

@[simp] lemma softMaxCompAffineTransition_apply {n : ℕ} (hn : 0 < n) {d : ℕ}
    (l : (Fin n → ℝ) →ᵃ[ℝ] (Fin (d + 1) → ℝ))
    (y : InternalStateSpace (InternalStateSignature.cube n hn)) :
    softMaxCompAffineTransition hn l y =
      simplexToSingleState (softMax (l (cubeStateToVec y))) := by rfl

/-- Finite branching tree of chamber affine maps on $\mathbb{R}^{n_0}$ terminating in leaf affine
maps $\mathbb{R}^{n_0} \to \mathbb{R}^{d+1}$, with `0 < j` on every branching node. -/
inductive ChamberAffineTree (n₀ d : ℕ) : Type
  | /-- Leaf carrying the restricted pre-SoftMax affine map on a chamber. -/
    leaf (l : (Fin n₀ → ℝ) →ᵃ[ℝ] (Fin (d + 1) → ℝ)) : ChamberAffineTree n₀ d
  | /-- Branching node splitting on the $2^j \ge 2$ sign chambers (`0 < j`) of `l`. -/
    branch (j : ℕ) (hj : 0 < j) (l : (Fin n₀ → ℝ) →ᵃ[ℝ] (Fin j → ℝ))
      (sub : SignPattern j → ChamberAffineTree n₀ d) : ChamberAffineTree n₀ d

section ChamberTree
variable {n₀ d : ℕ}

/-- Evaluate a `ChamberAffineTree` on `x : Fin n₀ → ℝ` and apply `softMax`. -/
noncomputable def ChamberAffineTree.eval :
    ChamberAffineTree n₀ d → (Fin n₀ → ℝ) → Convexity.StdSimplex ℝ (Fin (d + 1))
  | .leaf l, x => softMax (l x)
  | .branch _ _ l sub, x => (sub (affineSignPattern l x)).eval x

/-- Finite type of internal vertices of a `ChamberAffineTree`. -/
abbrev ChamberAffineTree.Vertex : ChamberAffineTree n₀ d → Type
  | .leaf _ => Unit
  | .branch j _ _ sub => Option (Σ σ : SignPattern j, (sub σ).Vertex)

/-- Finiteness of `ChamberAffineTree.Vertex`. -/
instance instFintypeChamberAffineTreeVertex : (t : ChamberAffineTree n₀ d) → Fintype t.Vertex
  | .leaf _ => inferInstanceAs (Fintype Unit)
  | .branch j _ _ sub =>
    let : ∀ σ : SignPattern j, Fintype (sub σ).Vertex :=
      fun σ ↦ instFintypeChamberAffineTreeVertex (sub σ)
    inferInstanceAs (Fintype (Option (Σ σ : SignPattern j, (sub σ).Vertex)))

/-- Decidable equality on `ChamberAffineTree.Vertex`. -/
instance instDecidableEqChamberAffineTreeVertex :
    (t : ChamberAffineTree n₀ d) → DecidableEq t.Vertex
  | .leaf _ => inferInstanceAs (DecidableEq Unit)
  | .branch j _ _ sub =>
    let : ∀ σ : SignPattern j, DecidableEq (sub σ).Vertex :=
      fun σ ↦ instDecidableEqChamberAffineTreeVertex (sub σ)
    inferInstanceAs (DecidableEq (Option (Σ σ : SignPattern j, (sub σ).Vertex)))

/-- Root source vertex of a `ChamberAffineTree`. -/
def ChamberAffineTree.source : (t : ChamberAffineTree n₀ d) → t.Vertex
  | .leaf _ => ()
  | .branch _ _ _ _ => none

/-- Topological rank of vertices in a `ChamberAffineTree`. -/
def ChamberAffineTree.rank : (t : ChamberAffineTree n₀ d) → t.Vertex → ℕ
  | .leaf _, _ => 0
  | .branch j _ _ sub, none =>
    (Finset.univ.sup fun σ : SignPattern j ↦ (sub σ).rank (sub σ).source) + 1
  | .branch _ _ _ sub, some ⟨σ, v⟩ => (sub σ).rank v

private def liftCubeNext {I J : Type*} (embed : I → J) : I ⊕ Unit → J ⊕ Unit
  | .inl w => .inl (embed w)
  | .inr () => .inr ()

private def liftCubeTransition (hn : 0 < n₀) {I J : Type*} (embed : I → J) (v : I) :
    ∀ (u : I ⊕ Unit),
      C(InternalStateSpace (reluSoftMaxSig n₀ hn d (.inl v)),
        InternalStateSpace (reluSoftMaxSig n₀ hn d u)) →
      C(InternalStateSpace (reluSoftMaxSig n₀ hn d (.inl (embed v))),
        InternalStateSpace (reluSoftMaxSig n₀ hn d (liftCubeNext embed u)))
  | .inl _, p => p
  | .inr (), p => p

private def liftCubeFuzzyNode (hn : 0 < n₀) {I J : Type*} (embed : I → J) (v : I)
    (nd : FuzzyLinearLogicalNode (reluSoftMaxSig n₀ hn d (I := I)) v) :
    FuzzyLinearLogicalNode (reluSoftMaxSig n₀ hn d (I := J)) (embed v) :=
  match nd with
  | .single next p => .single (liftCubeNext embed next) (liftCubeTransition hn embed v next p)
  | .branch j hj l next p =>
    .branch j hj l (fun τ ↦ liftCubeNext embed (next τ))
      (fun τ ↦ liftCubeTransition hn embed v (next τ) (p τ))

private lemma liftCubeFuzzyNode_hasEdge_inl_iff (hn : 0 < n₀) {I J : Type*} (embed : I → J)
    (v : I) (nd : FuzzyLinearLogicalNode (reluSoftMaxSig n₀ hn d (I := I)) v) (u : J) :
    (liftCubeFuzzyNode hn embed v nd).HasEdge (.inl u) ↔
      ∃ w : I, u = embed w ∧ nd.HasEdge (.inl w) := by
  cases nd with
  | single next p =>
    dsimp [liftCubeFuzzyNode]; rw [FuzzyLinearLogicalNode.hasEdge_single_iff]
    cases next with
    | inl w =>
      dsimp [liftCubeNext]; rw [Sum.inl.injEq]
      exact ⟨fun h ↦ ⟨w, h, rfl⟩, fun ⟨_, hw', hww⟩ ↦ by
        rw [FuzzyLinearLogicalNode.hasEdge_single_iff, Sum.inl.injEq] at hww; exact hww ▸ hw'⟩
    | inr u₀ => cases u₀; exact ⟨fun h ↦ (by cases h), fun ⟨_, _, hw⟩ ↦ (by cases hw)⟩
  | branch _ _ _ next _ =>
    dsimp [liftCubeFuzzyNode]; rw [FuzzyLinearLogicalNode.hasEdge_branch_iff]
    refine ⟨?_, fun ⟨_, h, τ, hτ⟩ ↦ ⟨τ, by rw [hτ, h]; rfl⟩⟩
    rintro ⟨τ, hτ⟩
    cases hnext : next τ with
    | inl w => rw [hnext] at hτ; cases hτ; exact ⟨w, rfl, τ, hnext⟩
    | inr u₀ => cases u₀; rw [hnext] at hτ; cases hτ

/-- Transition node rule at each vertex of a `ChamberAffineTree`. -/
noncomputable def ChamberAffineTree.node (hn₀ : 0 < n₀) :
    (t : ChamberAffineTree n₀ d) → (v : t.Vertex) →
      FuzzyLinearLogicalNode (reluSoftMaxSig n₀ hn₀ d (I := t.Vertex)) v
  | .leaf l, () => .single (.inr ()) (softMaxCompAffineTransition hn₀ l)
  | .branch j hj l sub, none =>
    .branch j hj (l.comp (cubeAmbientAffineMap n₀ hn₀))
      (fun σ ↦ .inl (some ⟨σ, (sub σ).source⟩))
      (fun _ ↦ ContinuousMap.id (InternalStateSpace (InternalStateSignature.cube n₀ hn₀)))
  | .branch _ _ _ sub, some ⟨σ, v⟩ =>
    liftCubeFuzzyNode hn₀ (fun w ↦ (some ⟨σ, w⟩ : (ChamberAffineTree.branch _ _ _ sub).Vertex))
      v ((sub σ).node hn₀ v)

/-- Acyclicity of `ChamberAffineTree`: every internal edge strictly decreases `rank`. -/
lemma ChamberAffineTree.rank_lt (hn₀ : 0 < n₀) :
    ∀ (t : ChamberAffineTree n₀ d) (v w : t.Vertex),
      (t.node hn₀ v).HasEdge (.inl w) → t.rank w < t.rank v := by
  intro t; induction t with
  | leaf _ => intro v w hw; cases v; cases hw
  | branch j _ _ sub ih =>
    intro v w hw
    cases v with
    | none =>
      rcases hw with ⟨σ, hσ⟩; cases hσ
      exact Nat.lt_succ_of_le (Finset.le_sup (f := fun σ' : SignPattern j ↦
        (sub σ').rank (sub σ').source) (Finset.mem_univ σ))
    | some p =>
      rcases p with ⟨σ, v⟩; dsimp [ChamberAffineTree.node] at hw
      rw [liftCubeFuzzyNode_hasEdge_inl_iff] at hw
      rcases hw with ⟨w', rfl, hw'⟩; exact ih σ v w' hw'

/-- No internal edge of a `ChamberAffineTree` enters its root source vertex. -/
lemma ChamberAffineTree.no_incoming_source (hn₀ : 0 < n₀) :
    ∀ (t : ChamberAffineTree n₀ d) (v : t.Vertex), ¬ (t.node hn₀ v).HasEdge (.inl t.source) := by
  intro t; induction t with
  | leaf _ => intro v hv; cases v; cases hv
  | branch _ _ _ sub _ =>
    intro v hv
    cases v with
    | none => rcases hv with ⟨_, hσ⟩; cases hσ
    | some p =>
      rcases p with ⟨σ, v⟩; dsimp [ChamberAffineTree.node, ChamberAffineTree.source] at hv
      rw [liftCubeFuzzyNode_hasEdge_inl_iff] at hv
      rcases hv with ⟨_, hw', _⟩; cases hw'

/-- Every non-source vertex of a `ChamberAffineTree` has at least one incoming internal edge. -/
lemma ChamberAffineTree.has_incoming_of_ne_source (hn₀ : 0 < n₀) :
    ∀ (t : ChamberAffineTree n₀ d) (v : t.Vertex),
      v ≠ t.source → ∃ u : t.Vertex, (t.node hn₀ u).HasEdge (.inl v) := by
  intro t; induction t with
  | leaf _ => intro v hv; exact False.elim (hv (Subsingleton.elim v ()))
  | branch _ _ _ sub ih =>
    intro v hv
    cases v with
    | none => exact False.elim (hv rfl)
    | some p =>
      rcases p with ⟨σ, v⟩
      by_cases hvs : v = (sub σ).source
      · subst hvs; exact ⟨none, ⟨σ, rfl⟩⟩
      · obtain ⟨u, hu⟩ := ih σ v hvs
        refine ⟨some ⟨σ, u⟩, ?_⟩
        dsimp [ChamberAffineTree.node]; rw [liftCubeFuzzyNode_hasEdge_inl_iff]; exact ⟨v, rfl, hu⟩

/-- Convert a `ChamberAffineTree` into a `FuzzyLinearLogicalGraph Unit` with internal state space
$(S^1)^{n_0}$ at non-target vertices and $S^d$ at `() : Unit`. -/
@[expose, reducible] noncomputable def ChamberAffineTree.toFuzzyGraph (hn₀ : 0 < n₀)
    (t : ChamberAffineTree n₀ d) : FuzzyLinearLogicalGraph Unit where
  I := t.Vertex
  instFintypeI := instFintypeChamberAffineTreeVertex t
  instDecidableEqI := instDecidableEqChamberAffineTreeVertex t
  source := t.source
  rank := t.rank
  sig := reluSoftMaxSig n₀ hn₀ d (I := t.Vertex)
  node := t.node hn₀
  rank_lt := ChamberAffineTree.rank_lt hn₀ t
  no_incoming_source := ChamberAffineTree.no_incoming_source hn₀ t
  has_incoming_of_ne_source := ChamberAffineTree.has_incoming_of_ne_source hn₀ t

private lemma ChamberAffineTree.toFuzzyGraph_step_some {j : ℕ} (hn₀ : 0 < n₀) (hj : 0 < j)
    (l : (Fin n₀ → ℝ) →ᵃ[ℝ] (Fin j → ℝ)) (sub : SignPattern j → ChamberAffineTree n₀ d)
    (σ : SignPattern j) (v : (sub σ).Vertex)
    (y : InternalStateSpace (InternalStateSignature.cube n₀ hn₀)) :
    ((ChamberAffineTree.branch j hj l sub).toFuzzyGraph hn₀).step (some ⟨σ, v⟩) y =
      match ((sub σ).toFuzzyGraph hn₀).step v y with
      | ⟨.inl w, y'⟩ => ⟨.inl (some ⟨σ, w⟩), y'⟩
      | ⟨.inr (), y'⟩ => ⟨.inr (), y'⟩ := by
  rw [FuzzyLinearLogicalGraph.step_def, FuzzyLinearLogicalGraph.step_def]
  dsimp [ChamberAffineTree.toFuzzyGraph, ChamberAffineTree.node]
  cases ((sub σ).node hn₀ v) with
  | single next _ => cases next with | inl _ => rfl | inr u => cases u; rfl
  | branch _ _ l' next' p' =>
    dsimp [liftCubeFuzzyNode]
    set arg := ambientSignPattern l' (stateToAmbient (InternalStateSignature.cube n₀ hn₀) y)
    let emb : (sub σ).Vertex → (ChamberAffineTree.branch j hj l sub).Vertex := fun w ↦ some ⟨σ, w⟩
    suffices ∀ (u : (sub σ).Vertex ⊕ Unit) (q : C(_, _)),
        (⟨liftCubeNext emb u, liftCubeTransition hn₀ emb v u q y⟩ :
          Σ u' : (ChamberAffineTree.branch j hj l sub).Vertex ⊕ Unit,
            InternalStateSpace (reluSoftMaxSig n₀ hn₀ d u')) =
        match (⟨u, q y⟩ : Σ u' : (sub σ).Vertex ⊕ Unit,
            InternalStateSpace (reluSoftMaxSig n₀ hn₀ d u')) with
        | ⟨.inl w, y'⟩ => ⟨.inl (some ⟨σ, w⟩), y'⟩ | ⟨.inr (), y'⟩ => ⟨.inr (), y'⟩ from
      this (next' arg) (p' arg)
    intro u _; cases u with | inl _ => rfl | inr u₀ => cases u₀; rfl

private lemma ChamberAffineTree.toFuzzyGraph_evalFrom_some {j : ℕ} (hn₀ : 0 < n₀) (hj : 0 < j)
    (l : (Fin n₀ → ℝ) →ᵃ[ℝ] (Fin j → ℝ)) (sub : SignPattern j → ChamberAffineTree n₀ d)
    (σ : SignPattern j) :
    ∀ (r : ℕ) (v : (sub σ).Vertex), (sub σ).rank v = r →
      ∀ (y : InternalStateSpace (InternalStateSignature.cube n₀ hn₀)),
        ((ChamberAffineTree.branch j hj l sub).toFuzzyGraph hn₀).evalFrom (some ⟨σ, v⟩) y =
          ((sub σ).toFuzzyGraph hn₀).evalFrom v y := by
  intro r; induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro v hrank y
    rw [FuzzyLinearLogicalGraph.evalFrom_eq, FuzzyLinearLogicalGraph.evalFrom_eq,
      ChamberAffineTree.toFuzzyGraph_step_some]
    cases hstep : ((sub σ).toFuzzyGraph hn₀).step v y with
    | mk u y' =>
      cases u with
      | inr t => cases t; rfl
      | inl w =>
        have hlt : (sub σ).rank w < r := by
          rw [← hrank]; exact ((sub σ).toFuzzyGraph hn₀).rank_step_lt v y (congrArg Sigma.fst hstep)
        exact ih ((sub σ).rank w) hlt w rfl y'

private lemma ChamberAffineTree.toFuzzyGraph_eval (hn₀ : 0 < n₀) (t : ChamberAffineTree n₀ d)
    (y : InternalStateSpace (InternalStateSignature.cube n₀ hn₀)) :
    (t.toFuzzyGraph hn₀).eval y = ⟨(), simplexToSingleState (t.eval (cubeStateToVec y))⟩ := by
  induction t with
  | leaf _ =>
    rw [FuzzyLinearLogicalGraph.eval_def, FuzzyLinearLogicalGraph.evalFrom_eq,
      FuzzyLinearLogicalGraph.step_def]; rfl
  | branch j hj l sub ih =>
    rw [FuzzyLinearLogicalGraph.eval_def, FuzzyLinearLogicalGraph.evalFrom_eq]
    set σ := affineSignPattern l (cubeStateToVec y)
    have hstep : ((ChamberAffineTree.branch j hj l sub).toFuzzyGraph hn₀).step
        ((ChamberAffineTree.branch j hj l sub).toFuzzyGraph hn₀).source y =
        ⟨.inl (some ⟨σ, (sub σ).source⟩), y⟩ := by
      rw [FuzzyLinearLogicalGraph.step_def]
      dsimp [ChamberAffineTree.toFuzzyGraph, ChamberAffineTree.source, ChamberAffineTree.node]
      rw [ambientSignPattern_comp_cubeAmbientAffineMap]
    rw [hstep]; dsimp [ChamberAffineTree.eval]
    rw [ChamberAffineTree.toFuzzyGraph_evalFrom_some hn₀ hj l sub σ
      ((sub σ).rank (sub σ).source) (sub σ).source rfl y]
    exact ih σ

end ChamberTree

/-- Compile hidden ReLU layers and an output affine map into a `ChamberAffineTree`. When `0 < h`,
a branching node with $2^h \ge 2$ chambers is emitted; when `h = 0`, `Fin 0 → ℝ` is a singleton and
ReLU acts as the identity, avoiding any degenerate branch. -/
def ReLUHiddenLayers.toChamberAffineTree {n₀ n m d : ℕ} (hidden : ReLUHiddenLayers n m)
    (Lout : (Fin m → ℝ) →ᵃ[ℝ] (Fin (d + 1) → ℝ)) (A : (Fin n₀ → ℝ) →ᵃ[ℝ] (Fin n → ℝ)) :
    ChamberAffineTree n₀ d :=
  match hidden with
  | .nil _ => .leaf (Lout.comp A)
  | .cons (h := h) L₁ rest =>
    if hh : 0 < h then
      .branch h hh (L₁.comp A) (fun σ ↦
        rest.toChamberAffineTree Lout ((signProjectionAffine σ).comp (L₁.comp A)))
    else rest.toChamberAffineTree Lout (L₁.comp A)

private lemma ReLUHiddenLayers.toChamberAffineTree_eval {n₀ n m d : ℕ}
    (hidden : ReLUHiddenLayers n m) (Lout : (Fin m → ℝ) →ᵃ[ℝ] (Fin (d + 1) → ℝ))
    (A : (Fin n₀ → ℝ) →ᵃ[ℝ] (Fin n → ℝ)) (x : Fin n₀ → ℝ) :
    (hidden.toChamberAffineTree Lout A).eval x = softMax (Lout (hidden.eval (A x))) := by
  induction hidden with
  | nil _ => rw [ReLUHiddenLayers.eval_nil]; rfl
  | @cons _ h _ L₁ rest ih =>
    dsimp [ReLUHiddenLayers.toChamberAffineTree]; split_ifs with hh
    · dsimp [ChamberAffineTree.eval]
      rw [ih, ReLUHiddenLayers.eval_cons, ← entrywiseReLU_comp_affine_eq (L₁.comp A) x]; rfl
    · rw [ih, ReLUHiddenLayers.eval_cons]
      have hsub : (L₁.comp A) x = entrywiseReLU (L₁ (A x)) := by
        ext i; exact False.elim (hh (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))
      rw [hsub]

/-- Canonical fuzzy linear logical graph $(G, L, P, p)$ realizing `net : ReLUSoftMaxNetwork n d`
(`0 < n`) with unique target `() : Unit`, source space $(S^1)^n$, and target space $S^d$. -/
@[expose] noncomputable def ReLUSoftMaxNetwork.toFuzzyLinearLogicalGraph {n d : ℕ}
    (hn : 0 < n) (net : ReLUSoftMaxNetwork n d) : FuzzyLinearLogicalGraph Unit :=
  (ReLUHiddenLayers.toChamberAffineTree net.hidden net.outputAffine
    (AffineMap.id ℝ (Fin n → ℝ))).toFuzzyGraph hn

@[simp] lemma ReLUSoftMaxNetwork.toFuzzyLinearLogicalGraph_sig {n d : ℕ} (hn : 0 < n)
    (net : ReLUSoftMaxNetwork n d) :
    (net.toFuzzyLinearLogicalGraph hn).sig = reluSoftMaxSig n hn d := by rfl

/-- Evaluating `net.toFuzzyLinearLogicalGraph hn` at $y \in (S^1)^n$ recovers
`net.eval (cubeStateToVec y)` at `() : Unit`. -/
@[simp] theorem ReLUSoftMaxNetwork.toFuzzyLinearLogicalGraph_eval {n d : ℕ} (hn : 0 < n)
    (net : ReLUSoftMaxNetwork n d) (y : InternalStateSpace (InternalStateSignature.cube n hn)) :
    (net.toFuzzyLinearLogicalGraph hn).eval y =
      ⟨(), simplexToSingleState (net.eval (cubeStateToVec y))⟩ := by
  rw [ReLUSoftMaxNetwork.eval_def]
  change ((ReLUHiddenLayers.toChamberAffineTree net.hidden net.outputAffine
    (AffineMap.id ℝ (Fin n → ℝ))).toFuzzyGraph hn).eval y = _
  rw [ChamberAffineTree.toFuzzyGraph_eval, ReLUHiddenLayers.toChamberAffineTree_eval]; rfl

/-- Every ReLU + SoftMax network (`0 < n`) is realized by a fuzzy linear logical graph with
unique target `() : Unit`, source state space $(S^1)^n$, and target $S^d$. -/
theorem exists_fuzzyLinearLogicalGraph_of_reluSoftMaxNetwork {n d : ℕ} (hn : 0 < n)
    (net : ReLUSoftMaxNetwork n d) :
    ∃ (G : FuzzyLinearLogicalGraph Unit)
      (hsrc : G.sig (.inl G.source) = InternalStateSignature.cube n hn)
      (htgt : G.sig (.inr ()) = InternalStateSignature.simplex d),
      ∀ y : InternalStateSpace (InternalStateSignature.cube n hn),
        singleStateToSimplex (htgt ▸ (G.eval (hsrc ▸ y)).2) = net.eval (cubeStateToVec y) :=
  ⟨net.toFuzzyLinearLogicalGraph hn, rfl, rfl, fun y ↦ by
    rw [net.toFuzzyLinearLogicalGraph_eval hn y]; rfl⟩

/-- Every ReLU + SoftMax network defines a fuzzy linear logical function on any domain $D$. -/
theorem reluSoftMaxNetwork_isFuzzyLinearLogicalFunction {n d : ℕ} (hn : 0 < n)
    (D : Set (InternalStateSpace (InternalStateSignature.cube n hn)))
    (net : ReLUSoftMaxNetwork n d) :
    IsFuzzyLinearLogicalFunction (InternalStateSignature.cube n hn) D
      (fun _ : Unit ↦ InternalStateSignature.simplex d)
      (fun y ↦ ⟨(), simplexToSingleState (net.eval (cubeStateToVec y))⟩) :=
  ⟨net.toFuzzyLinearLogicalGraph hn, rfl, fun _ ↦ rfl, fun y _ ↦
    net.toFuzzyLinearLogicalGraph_eval hn y⟩

/-! ### Concrete non-degenerate multi-layer ReLU + SoftMax network witness -/

/-- Hidden-layer affine map $L_1(x_0, x_1) = (x_0 - x_1,\; 2 x_1 - 1)$. -/
def exampleHiddenAffine : (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ) :=
  ⟨fun x ↦ ![x 0 - x 1, 2 * x 1 - 1],
    ⟨⟨fun x ↦ ![x 0 - x 1, 2 * x 1], fun _ _ ↦ by ext i; fin_cases i <;> dsimp <;> ring⟩,
      fun _ _ ↦ by ext i; fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul] <;> ring⟩,
    fun _ _ ↦ by ext i; fin_cases i <;> dsimp <;> ring⟩

@[simp] lemma exampleHiddenAffine_apply (x : Fin 2 → ℝ) :
    exampleHiddenAffine x = ![x 0 - x 1, 2 * x 1 - 1] := by rfl

/-- Output affine map $L_2(h_0, h_1) = (2 h_0 + h_1,\; -h_0 + 2 h_1 + 1,\; h_1)$. -/
def exampleOutputAffine : (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 3 → ℝ) :=
  ⟨fun h ↦ ![2 * h 0 + h 1, -h 0 + 2 * h 1 + 1, h 1],
    ⟨⟨fun h ↦ ![2 * h 0 + h 1, -h 0 + 2 * h 1, h 1],
        fun _ _ ↦ by ext i; fin_cases i <;> dsimp <;> ring⟩,
      fun _ _ ↦ by ext i; fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul] <;> ring⟩,
    fun _ _ ↦ by ext i; fin_cases i <;> dsimp <;> ring⟩

@[simp] lemma exampleOutputAffine_apply (h : Fin 2 → ℝ) :
    exampleOutputAffine h = ![2 * h 0 + h 1, -h 0 + 2 * h 1 + 1, h 1] := by rfl

/-- Two-layer ReLU + SoftMax network on $\mathbb{R}^2$ (width-$2$ hidden layer, output in $S^2$). -/
def exampleReLUSoftMaxNetwork : ReLUSoftMaxNetwork 2 2 :=
  ⟨2, .cons exampleHiddenAffine (.nil 2), exampleOutputAffine⟩

/-- Input vector $x_0 = (3/4, 1/4) \in [0, 1]^2$ in the $(+, -)$ chamber of $L_1$. -/
noncomputable def exampleInputVec : Fin 2 → ℝ := ![3 / 4, 1 / 4]

/-- Internal state $y_0 \in (S^1)^2$ corresponding to $x_0 = (3/4, 1/4)$. -/
noncomputable def exampleInputState :
    InternalStateSpace (InternalStateSignature.cube 2 (by decide)) :=
  vecInIccToCubeState (hn := by decide) exampleInputVec (fun k ↦ by
    fin_cases k <;> constructor <;> norm_num [exampleInputVec])

/-- At $x_0 = (3/4, 1/4)$, ReLU clamps $(1/2, -1/2)$ to $(1/2, 0)$ yielding logits $(1, 1/2, 0)$. -/
theorem exampleReLUSoftMaxNetwork_eval :
    exampleReLUSoftMaxNetwork.eval exampleInputVec = softMax ![(1 : ℝ), 1 / 2, 0] := by
  rw [ReLUSoftMaxNetwork.eval_def]
  change softMax (exampleOutputAffine
    ((ReLUHiddenLayers.cons exampleHiddenAffine (.nil 2)).eval exampleInputVec)) = _
  congr 1; rw [ReLUHiddenLayers.eval_cons, ReLUHiddenLayers.eval_nil]
  have hrelu : entrywiseReLU (exampleHiddenAffine exampleInputVec) = ![(1 / 2 : ℝ), 0] := by
    ext j; fin_cases j <;>
      norm_num [entrywiseReLU_apply, exampleHiddenAffine_apply, exampleInputVec]
  rw [hrelu, exampleOutputAffine_apply]; ext i; fin_cases i <;> norm_num

/-- The fuzzy linear logical graph of `exampleReLUSoftMaxNetwork` evaluates at `exampleInputState`
to `softMax ![1, 1 / 2, 0]` in $S^2$ at `() : Unit`. -/
theorem exampleReLUSoftMaxNetwork_fuzzyGraph_eval :
    (exampleReLUSoftMaxNetwork.toFuzzyLinearLogicalGraph (by decide)).eval exampleInputState =
      ⟨(), simplexToSingleState (softMax ![(1 : ℝ), 1 / 2, 0])⟩ := by
  rw [ReLUSoftMaxNetwork.toFuzzyLinearLogicalGraph_eval]
  rw [show cubeStateToVec exampleInputState = exampleInputVec from
    cubeStateToVec_vecInIccToCubeState exampleInputVec _, exampleReLUSoftMaxNetwork_eval]

/-! ### State vertices (corners of $P_v$) and Euclidean ambient embedding -/

/-- Multi-index $I = (i_1, \ldots, i_{m_v})$ indexing a corner of $P_v = \prod_{k=1}^{m_v}
S^{d_{v,k}}$. -/
abbrev StateMultiIndex (sig : InternalStateSignature) : Type :=
  ∀ k : Fin sig.m, Fin (sig.d k + 1)

/-- Standard basis corner $e_i \in S^d$ (`Convexity.StdSimplex ℝ (Fin (d + 1))`). -/
noncomputable def stdSimplexCorner {d : ℕ} (i : Fin (d + 1)) :
    Convexity.StdSimplex ℝ (Fin (d + 1)) where
  weights := Finsupp.single i 1
  nonneg := fun j ↦ by by_cases h : j = i <;> simp [h]
  total := by simp

@[simp] lemma stdSimplexCorner_weights_apply {d : ℕ} (i j : Fin (d + 1)) :
    (stdSimplexCorner i).weights j = if i = j then 1 else 0 := by
  unfold stdSimplexCorner; simp [Finsupp.single_apply]

/-- State vertex (corner) $e_I = (e_{i_1}, \ldots, e_{i_{m_v}}) \in P_v$ associated to `I`. -/
noncomputable def stateVertex (sig : InternalStateSignature) (I : StateMultiIndex sig) :
    InternalStateSpace sig :=
  fun k ↦ stdSimplexCorner (I k)

@[simp] lemma stateVertex_apply (sig : InternalStateSignature) (I : StateMultiIndex sig)
    (k : Fin sig.m) : stateVertex sig I k = stdSimplexCorner (I k) := by
  unfold stateVertex; rfl

/-- Distinct multi-indices yield distinct state vertices. -/
lemma stateVertex_injective (sig : InternalStateSignature) :
    Function.Injective (stateVertex sig) := by
  intro I₁ I₂ h; funext k
  have hk : (stateVertex sig I₁ k).weights (I₁ k) = (stateVertex sig I₂ k).weights (I₁ k) := by
    rw [h]
  simp only [stateVertex_apply, stdSimplexCorner_weights_apply, ↓reduceIte] at hk
  by_contra hne; simp [Ne.symm hne] at hk

/-- Predicate characterizing whether `y ∈ P_v` is a state vertex (corner) of $P_v$. -/
def IsStateVertex (sig : InternalStateSignature) (y : InternalStateSpace sig) : Prop :=
  ∃ I : StateMultiIndex sig, y = stateVertex sig I

lemma isStateVertex_iff (sig : InternalStateSignature) (y : InternalStateSpace sig) :
    IsStateVertex sig y ↔ ∃ I : StateMultiIndex sig, y = stateVertex sig I := by
  unfold IsStateVertex; rfl

lemma stateVertex_isStateVertex (sig : InternalStateSignature) (I : StateMultiIndex sig) :
    IsStateVertex sig (stateVertex sig I) := ⟨I, rfl⟩

/-- Total Euclidean dimension $n_v = \sum_{k=1}^{m_v} d_{v,k}$ of `InternalAmbientSpace sig`. -/
abbrev InternalStateSignature.ambientDim (sig : InternalStateSignature) : ℕ :=
  ∑ k : Fin sig.m, sig.d k

@[simp] lemma InternalStateSignature.ambientDim_cube (n : ℕ) (hn : 0 < n) :
    (InternalStateSignature.cube n hn).ambientDim = n := by
  simp [InternalStateSignature.ambientDim]

/-- Canonical coordinate equivalence between `(k, i)` and `Fin sig.ambientDim`. -/
noncomputable def ambientCoordEquiv (sig : InternalStateSignature) :
    (Σ k : Fin sig.m, Fin (sig.d k)) ≃ Fin sig.ambientDim :=
  Fintype.equivFinOfCardEq (by simp [InternalStateSignature.ambientDim])

/-- Continuous linear equivalence identifying `InternalAmbientSpace sig` with
$\mathbb{R}^{\mathrm{ambientDim}}$. -/
noncomputable def ambientToVec (sig : InternalStateSignature) :
    InternalAmbientSpace sig ≃L[ℝ] (Fin sig.ambientDim → ℝ) where
  toFun z idx := let q := (ambientCoordEquiv sig).symm idx; z q.1 q.2
  invFun x k i := x (ambientCoordEquiv sig ⟨k, i⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := by
    funext k i; have h := (ambientCoordEquiv sig).symm_apply_apply ⟨k, i⟩; dsimp only; rw [h]
  right_inv x := by funext idx; simp
  continuous_toFun := continuous_pi fun _ ↦ (continuous_apply _).comp (continuous_apply _)
  continuous_invFun := continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_apply _

/-- Embed `InternalStateSpace sig` into $\mathbb{R}^{\mathrm{ambientDim}}$ via `stateToAmbient`. -/
noncomputable def stateToAmbientVec (sig : InternalStateSignature) (y : InternalStateSpace sig) :
    Fin sig.ambientDim → ℝ :=
  ambientToVec sig (stateToAmbient sig y)

lemma stateToAmbientVec_eq (sig : InternalStateSignature) (y : InternalStateSpace sig) :
    stateToAmbientVec sig y = ambientToVec sig (stateToAmbient sig y) := by
  unfold stateToAmbientVec; rfl

lemma stateToAmbientVec_injective (sig : InternalStateSignature) :
    Function.Injective (stateToAmbientVec sig) :=
  (ambientToVec sig).injective.comp (stateToAmbient_injective sig)

lemma continuous_stateToAmbientVec (sig : InternalStateSignature) :
    Continuous (stateToAmbientVec sig) :=
  (ambientToVec sig).continuous.comp (continuous_stateToAmbient sig)

/-- Recover the unique state in `InternalStateSpace sig` from a point in
`Set.range (stateToAmbientVec sig)`. -/
noncomputable def ambientVecToState (sig : InternalStateSignature)
    (x : Fin sig.ambientDim → ℝ) (hx : x ∈ Set.range (stateToAmbientVec sig)) :
    InternalStateSpace sig :=
  Classical.choose hx

lemma stateToAmbientVec_ambientVecToState (sig : InternalStateSignature)
    (x : Fin sig.ambientDim → ℝ) (hx : x ∈ Set.range (stateToAmbientVec sig)) :
    stateToAmbientVec sig (ambientVecToState sig x hx) = x := by
  have h : stateToAmbientVec sig (ambientVecToState sig x hx) = x := Classical.choose_spec hx
  exact h

lemma ambientVecToState_stateToAmbientVec (sig : InternalStateSignature)
    (y : InternalStateSpace sig)
    (hy : stateToAmbientVec sig y ∈ Set.range (stateToAmbientVec sig)) :
    ambientVecToState sig (stateToAmbientVec sig y) hy = y :=
  stateToAmbientVec_injective sig (stateToAmbientVec_ambientVecToState sig _ hy)

/-! ### Output state vertices and induced fuzzy graph $\mathcal{F}_f$ -/

/-- Output state vertices of a fuzzy linear logical graph `G`: pairs `(t, I)` consisting of a
target vertex `t : V_tgt` and a corner multi-index `I` of $P_t$. -/
abbrev OutputStateVertex {V_tgt : Type*} [Finite V_tgt]
    (G : FuzzyLinearLogicalGraph V_tgt) : Type _ :=
  Σ t : V_tgt, StateMultiIndex (G.sig (.inr t))

/-- Multilinear barycentric weight $\prod_{k=1}^{m_v} (y_k)_{I_k} \in [0, 1]$ of an internal state
`y ∈ P_v` at the state vertex $e_I$. -/
def stateVertexWeight (sig : InternalStateSignature) (y : InternalStateSpace sig)
    (I : StateMultiIndex sig) : ℝ :=
  ∏ k : Fin sig.m, (y k).weights (I k)

lemma stateVertexWeight_eq (sig : InternalStateSignature) (y : InternalStateSpace sig)
    (I : StateMultiIndex sig) :
    stateVertexWeight sig y I = ∏ k : Fin sig.m, (y k).weights (I k) := by
  unfold stateVertexWeight; rfl

lemma stateVertexWeight_mem_Icc (sig : InternalStateSignature) (y : InternalStateSpace sig)
    (I : StateMultiIndex sig) : stateVertexWeight sig y I ∈ Set.Icc (0 : ℝ) 1 := by
  unfold stateVertexWeight
  exact Finset.prod_induction (fun k ↦ (y k).weights (I k)) (fun r ↦ r ∈ Set.Icc (0 : ℝ) 1)
    (fun _ _ ha hb ↦ ⟨mul_nonneg ha.1 hb.1, by nlinarith [ha.1, ha.2, hb.1, hb.2]⟩)
    ⟨zero_le_one, le_rfl⟩ (fun k _ ↦ ⟨(y k).weights_nonneg _, (y k).weights_apply_le_one _⟩)

/-- Barycentric weights of `y ∈ P_v` across all state vertices of $P_v$ sum to `1`. -/
lemma sum_stateVertexWeight (sig : InternalStateSignature) (y : InternalStateSpace sig) :
    ∑ I : StateMultiIndex sig, stateVertexWeight sig y I = 1 := by
  unfold stateVertexWeight
  rw [← Fintype.prod_sum (fun k i ↦ (y k).weights i)]
  exact Finset.prod_eq_one fun k _ ↦ (y k).total_of_fintype

@[simp] lemma stateVertexWeight_stateVertex (sig : InternalStateSignature)
    (I J : StateMultiIndex sig) :
    stateVertexWeight sig (stateVertex sig I) J = if I = J then 1 else 0 := by
  by_cases h : I = J
  · subst h; simp [stateVertexWeight]
  · simp only [h, ↓reduceIte]; unfold stateVertexWeight
    obtain ⟨k, hk⟩ : ∃ k : Fin sig.m, I k ≠ J k := by
      by_contra hall; push Not at hall; exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

/-- Induced fuzzy graph $\mathcal{F}_G : P_{v_0} \times T_{\mathrm{out}} \to [0, 1]$ of a
fuzzy linear logical graph `G`, evaluating at `x` to the barycentric weight on each output state
vertex `(t, I)`. -/
noncomputable def FuzzyLinearLogicalGraph.inducedFuzzyGraph {V_tgt : Type*} [Finite V_tgt]
    (G : FuzzyLinearLogicalGraph V_tgt)
    (x : InternalStateSpace (G.sig (.inl G.source))) (q : OutputStateVertex G) : ℝ := by
  classical
  exact if h : (G.eval x).1 = q.1 then
    stateVertexWeight (G.sig (.inr q.1)) (h ▸ (G.eval x).2) q.2
  else 0

lemma FuzzyLinearLogicalGraph.inducedFuzzyGraph_eq {V_tgt : Type*} [Finite V_tgt]
    (G : FuzzyLinearLogicalGraph V_tgt)
    (x : InternalStateSpace (G.sig (.inl G.source))) (q : OutputStateVertex G) :
    G.inducedFuzzyGraph x q = let _ := Classical.propDecidable; if h : (G.eval x).1 = q.1 then
      stateVertexWeight (G.sig (.inr q.1)) (h ▸ (G.eval x).2) q.2 else 0 := by
  unfold FuzzyLinearLogicalGraph.inducedFuzzyGraph; rfl

lemma FuzzyLinearLogicalGraph.inducedFuzzyGraph_mem_Icc {V_tgt : Type*} [Finite V_tgt]
    (G : FuzzyLinearLogicalGraph V_tgt)
    (x : InternalStateSpace (G.sig (.inl G.source))) (q : OutputStateVertex G) :
    G.inducedFuzzyGraph x q ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  unfold FuzzyLinearLogicalGraph.inducedFuzzyGraph
  split_ifs
  · exact stateVertexWeight_mem_Icc _ _ _
  · exact ⟨le_rfl, zero_le_one⟩

/-- Across all output state vertices of `G`, the induced fuzzy graph weights sum to `1`. -/
lemma FuzzyLinearLogicalGraph.sum_inducedFuzzyGraph {V_tgt : Type*} [Fintype V_tgt]
    (G : FuzzyLinearLogicalGraph V_tgt)
    (x : InternalStateSpace (G.sig (.inl G.source))) :
    ∑ q : OutputStateVertex G, G.inducedFuzzyGraph x q = 1 := by
  classical
  unfold FuzzyLinearLogicalGraph.inducedFuzzyGraph
  rw [Fintype.sum_sigma, Finset.sum_eq_single (G.eval x).1]
  · simp only [↓reduceDIte]; exact sum_stateVertexWeight _ _
  · intro t _ ht; exact Finset.sum_eq_zero fun I _ ↦ by simp [ht.symm]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- On the fuzzy linear logical graph realizing a ReLU + SoftMax network `net`, the induced fuzzy
graph weight at output corner `c : Fin (d + 1)` equals the `c`-th SoftMax class probability. -/
theorem ReLUSoftMaxNetwork.toFuzzyLinearLogicalGraph_inducedFuzzyGraph {n d : ℕ} (hn : 0 < n)
    (net : ReLUSoftMaxNetwork n d) (y : InternalStateSpace (InternalStateSignature.cube n hn))
    (c : Fin (d + 1)) :
    (net.toFuzzyLinearLogicalGraph hn).inducedFuzzyGraph y ⟨(), fun _ ↦ c⟩ =
      softMaxVec (net.preOutput (cubeStateToVec y)) c := by
  classical
  unfold FuzzyLinearLogicalGraph.inducedFuzzyGraph
  rw [net.toFuzzyLinearLogicalGraph_eval hn y]; simp only [↓reduceDIte]
  unfold stateVertexWeight
  change (∏ k : Fin 1, (simplexToSingleState (net.eval (cubeStateToVec y)) k).weights c) = _
  simp [simplexToSingleState, ReLUSoftMaxNetwork.eval_def, ReLUSoftMaxNetwork.preOutput_def]

/-! ### Definition IV.2: Fuzzy linear logifold charts and fuzzy linear logifolds -/

/-- Definition IV.2 (chart data): A fuzzy chart `(ρ_i, φ_i, f_i)` on `(X, μ)`, consisting of a
measurable fuzzy membership function `ρ : X → [0, 1]` with support `U = {x | 0 < ρ x}`, a
Lebesgue measurable Euclidean domain `D ⊆ P_{v_0} ⊆ ℝ^{dim}`, a finite discrete target set `T`
identified with the output state vertices of `G`, and a bidirectional measure-preserving
homeomorphism `φ : U ≃ₜ D × T`. -/
structure FuzzyLinearLogifoldChart.{u, v} (X : Type u) [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) where
  /-- Fuzzy membership $\rho_i : X \to [0, 1]$ with support $U_i = \{x : \rho_i(x) > 0\}$. -/
  ρ : X → ℝ
  /-- Range condition $\rho_i(x) \in [0, 1]$ for all $x \in X$. -/
  ρ_mem : ∀ x : X, ρ x ∈ Set.Icc (0 : ℝ) 1
  /-- Measurability of the fuzzy membership function $\rho_i$. -/
  measurable_ρ : Measurable ρ
  /-- Finite type of target vertices of the chart's fuzzy linear logical graph $G_i$. -/
  Vtgt : Type v
  [instFiniteVtgt : Finite Vtgt]
  /-- Fuzzy linear logical graph $G_i$ defining $f_i$ on $D_i$. -/
  G : FuzzyLinearLogicalGraph Vtgt
  /-- Ambient Euclidean dimension $n_i = \sum_k d_{v_0, k}$ of the chart domain $D_i$. -/
  dim : ℕ
  /-- Equality between `dim` and the ambient dimension of the source state space $P_{v_0}$. -/
  hdim : dim = (G.sig (.inl G.source)).ambientDim
  /-- Measurable Euclidean domain $D_i \subseteq \mathbb{R}^{\mathrm{dim}}$. -/
  D : Set (Fin dim → ℝ)
  /-- Measurability of $D_i \subseteq \mathbb{R}^{\mathrm{dim}}$. -/
  measurableSet_D : MeasurableSet D
  /-- Inclusion of $D_i$ into the image of the source state space $P_{v_0}$. -/
  D_sub_state :
    ∀ x ∈ D, (x ∘ Fin.cast hdim.symm) ∈ Set.range (stateToAmbientVec (G.sig (.inl G.source)))
  /-- Finite discrete target label space $T_i$ of the chart. -/
  T : Type v
  [instFiniteT : Finite T]
  /-- Topology on the target label space $T_i$. -/
  [instTopologicalSpaceT : TopologicalSpace T]
  [instDiscreteTopologyT : DiscreteTopology T]
  /-- Measurable space on the target label space $T_i$. -/
  [instMeasurableSpaceT : MeasurableSpace T]
  [instDiscreteMeasurableSpaceT : DiscreteMeasurableSpace T]
  /-- Identification between $T_i$ and the output state vertices `OutputStateVertex G`. -/
  targetEquiv : T ≃ OutputStateVertex G
  /-- Chart homeomorphism $\phi_i : U_i \simeq_{\mathrm{top}} D_i \times T_i$. -/
  φ : {x : X | 0 < ρ x} ≃ₜ (D × T)
  /-- Forward measure preservation of $\phi_i$ onto
  $(D_i, \mathrm{vol}) \times (T_i, \mathrm{count})$. -/
  measurePreserving_φ :
    MeasurePreserving φ (restrictSubtypeMeasure μ {x : X | 0 < ρ x})
      ((restrictSubtypeMeasure volume D).prod Measure.count)
  /-- Inverse measure preservation of $\phi_i^{-1}$ onto $(U_i, \mu|_{U_i})$. -/
  measurePreserving_φ_symm :
    MeasurePreserving φ.symm ((restrictSubtypeMeasure volume D).prod Measure.count)
      (restrictSubtypeMeasure μ {x : X | 0 < ρ x})

attribute [local instance] FuzzyLinearLogifoldChart.instFiniteVtgt
  FuzzyLinearLogifoldChart.instFiniteT FuzzyLinearLogifoldChart.instTopologicalSpaceT
  FuzzyLinearLogifoldChart.instDiscreteTopologyT FuzzyLinearLogifoldChart.instMeasurableSpaceT
  FuzzyLinearLogifoldChart.instDiscreteMeasurableSpaceT

section FuzzyLogifoldChartAPI
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}

/-- The support $U_i = \{x \in X : \rho_i(x) > 0\}$ of a fuzzy linear logifold chart. -/
def FuzzyLinearLogifoldChart.U (c : FuzzyLinearLogifoldChart X μ) : Set X := {x : X | 0 < c.ρ x}

lemma FuzzyLinearLogifoldChart.mem_U_iff (c : FuzzyLinearLogifoldChart X μ) (x : X) :
    x ∈ c.U ↔ 0 < c.ρ x := by unfold FuzzyLinearLogifoldChart.U; rfl

lemma FuzzyLinearLogifoldChart.measurableSet_U (c : FuzzyLinearLogifoldChart X μ) :
    MeasurableSet c.U := measurableSet_Ioi.preimage c.measurable_ρ

/-- Induced fuzzy graph $\mathcal{F}_i : D_i \times T_i \to [0, 1]$ of the chart's fuzzy linear
logical function $f_i$. -/
noncomputable def FuzzyLinearLogifoldChart.inducedFuzzyGraph
    (c : FuzzyLinearLogifoldChart X μ) (p : c.D × c.T) : ℝ :=
  c.G.inducedFuzzyGraph
    (ambientVecToState _ (p.1.1 ∘ Fin.cast c.hdim.symm) (c.D_sub_state p.1.1 p.1.2))
    (c.targetEquiv p.2)

lemma FuzzyLinearLogifoldChart.inducedFuzzyGraph_eq (c : FuzzyLinearLogifoldChart X μ)
    (p : c.D × c.T) :
    c.inducedFuzzyGraph p = c.G.inducedFuzzyGraph
      (ambientVecToState _ (p.1.1 ∘ Fin.cast c.hdim.symm) (c.D_sub_state p.1.1 p.1.2))
      (c.targetEquiv p.2) := by unfold FuzzyLinearLogifoldChart.inducedFuzzyGraph; rfl

lemma FuzzyLinearLogifoldChart.inducedFuzzyGraph_mem_Icc (c : FuzzyLinearLogifoldChart X μ)
    (p : c.D × c.T) : c.inducedFuzzyGraph p ∈ Set.Icc (0 : ℝ) 1 :=
  c.G.inducedFuzzyGraph_mem_Icc _ _

/-- Pullback $\phi_i^*(\mathcal{F}_i) : X \to [0, 1]$ extended by `0` outside the support $U_i$. -/
noncomputable def FuzzyLinearLogifoldChart.pullbackFuzzyGraph
    (c : FuzzyLinearLogifoldChart X μ) (x : X) : ℝ := by
  classical exact if hx : 0 < c.ρ x then c.inducedFuzzyGraph (c.φ ⟨x, hx⟩) else 0

lemma FuzzyLinearLogifoldChart.pullbackFuzzyGraph_of_pos (c : FuzzyLinearLogifoldChart X μ)
    {x : X} (hx : 0 < c.ρ x) :
    c.pullbackFuzzyGraph x = c.inducedFuzzyGraph (c.φ ⟨x, hx⟩) := by
  classical
  unfold FuzzyLinearLogifoldChart.pullbackFuzzyGraph; simp only [hx, ↓reduceDIte]

lemma FuzzyLinearLogifoldChart.pullbackFuzzyGraph_of_nonpos (c : FuzzyLinearLogifoldChart X μ)
    {x : X} (hx : ¬ 0 < c.ρ x) : c.pullbackFuzzyGraph x = 0 := by
  classical
  unfold FuzzyLinearLogifoldChart.pullbackFuzzyGraph; simp only [hx, ↓reduceDIte]

lemma FuzzyLinearLogifoldChart.pullbackFuzzyGraph_mem_Icc (c : FuzzyLinearLogifoldChart X μ)
    (x : X) : c.pullbackFuzzyGraph x ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  unfold FuzzyLinearLogifoldChart.pullbackFuzzyGraph; split_ifs
  · exact c.inducedFuzzyGraph_mem_Icc _
  · exact ⟨le_rfl, zero_le_one⟩

end FuzzyLogifoldChartAPI

/-- Definition IV.2 (Fuzzy linear logifold): A tuple $(X, \mathcal{P}, \mathcal{U})$ consisting of
a topological measure space $(X, \mu)$, a continuous measurable function $\mathcal{P} : X \to
[0, 1]$, and an indexed collection $\mathcal{U}$ of fuzzy linear logifold charts
$(\rho_i, \phi_i, f_i)$ satisfying $\sum_i \rho_i \le 1_X$ and
$\mathcal{P} = \sum_i \rho_i \cdot \phi_i^*(\mathcal{F}_i)$. -/
structure FuzzyLinearLogifold.{u, v, w} (X : Type u) [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) where
  /-- Global fuzzy membership / probability function $\mathcal{P} : X \to [0, 1]$. -/
  P : X → ℝ
  /-- Range condition $\mathcal{P}(x) \in [0, 1]$ for all $x \in X$. -/
  P_mem : ∀ x : X, P x ∈ Set.Icc (0 : ℝ) 1
  /-- Continuity of $\mathcal{P}$. -/
  continuous_P : Continuous P
  /-- Measurability of $\mathcal{P}$. -/
  measurable_P : Measurable P
  /-- Index type of the family of fuzzy linear logifold charts. -/
  ι : Type w
  /-- The indexed family of fuzzy linear logifold charts on `(X, μ)`. -/
  chart : ι → FuzzyLinearLogifoldChart.{u, v} X μ
  /-- Pointwise summability of the partition-of-subunity weights $\rho_i(x)$. -/
  summable_ρ : ∀ x : X, Summable (fun i : ι ↦ (chart i).ρ x)
  /-- Sub-partition-of-unity bound $\sum_i \rho_i(x) \le 1$ for all $x \in X$. -/
  tsum_ρ_le_one : ∀ x : X, (∑' i : ι, (chart i).ρ x) ≤ 1
  /-- Decomposition $\mathcal{P}(x) = \sum_i \rho_i(x) \cdot \phi_i^*(\mathcal{F}_i)(x)$. -/
  P_eq_tsum : ∀ x : X, P x = ∑' i : ι, (chart i).ρ x * (chart i).pullbackFuzzyGraph x

/-- Unconditional summability of the series $\sum_i \rho_i(x) \cdot \phi_i^*(\mathcal{F}_i)(x)$
in `FuzzyLinearLogifold.P_eq_tsum`. -/
lemma FuzzyLinearLogifold.summable_term {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} (L : FuzzyLinearLogifold X μ) (x : X) :
    Summable (fun i : L.ι ↦ (L.chart i).ρ x * (L.chart i).pullbackFuzzyGraph x) :=
  Summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg ((L.chart i).ρ_mem x).1 ((L.chart i).pullbackFuzzyGraph_mem_Icc x).1)
    (fun i ↦ mul_le_of_le_one_right ((L.chart i).ρ_mem x).1
      ((L.chart i).pullbackFuzzyGraph_mem_Icc x).2)
    (L.summable_ρ x)

/-! ### Non-vacuity witness for Definition IV.2: overlapping two-chart fuzzy linear logifold -/

private def exampleOpenUnitDomain : Set (Fin 1 → ℝ) :=
  Set.univ.pi (fun _ : Fin 1 ↦ Set.Ioo (0 : ℝ) 1)

private lemma mem_exampleOpenUnitDomain_iff (x : Fin 1 → ℝ) :
    x ∈ exampleOpenUnitDomain ↔ x 0 ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨fun h ↦ h 0 (Set.mem_univ 0), fun h i _ ↦ (Subsingleton.elim i 0).symm ▸ h⟩

private def mkAffine1D (a b : ℝ) : (Fin 1 → ℝ) →ᵃ[ℝ] (Fin 1 → ℝ) :=
  ⟨fun x _ ↦ a * x 0 + b, ⟨⟨fun x _ ↦ a * x 0, fun _ _ ↦ by ext _; dsimp; ring⟩,
    fun _ _ ↦ by ext _; simp [Pi.smul_apply, smul_eq_mul]; ring⟩, fun _ _ ↦ by ext _; dsimp; ring⟩

private def mkOutAffine1D (a₀ a₁ : ℝ) : (Fin 1 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ) :=
  ⟨fun h ↦ ![a₀ * h 0, a₁ * h 0], ⟨⟨fun h ↦ ![a₀ * h 0, a₁ * h 0],
    fun _ _ ↦ by ext i; fin_cases i <;> (dsimp; ring)⟩,
    fun _ _ ↦ by ext i; fin_cases i <;> (simp [Pi.smul_apply, smul_eq_mul]; ring)⟩,
    fun _ _ ↦ by ext i; fin_cases i <;> (dsimp; ring)⟩

private def example1DNet₀ : ReLUSoftMaxNetwork 1 1 :=
  ⟨1, .cons (mkAffine1D 2 (-1)) (.nil 1), mkOutAffine1D 1 0⟩
private def example1DNet₁ : ReLUSoftMaxNetwork 1 1 :=
  ⟨1, .cons (mkAffine1D 1 0) (.nil 1), mkOutAffine1D 0 2⟩

lemma continuous_reluSoftMaxNetwork_eval {n d : ℕ} (net : ReLUSoftMaxNetwork n d) :
    Continuous net.eval := by
  have hhidden : ∀ {a b : ℕ} (h : ReLUHiddenLayers a b), Continuous h.eval := by
    intro a b h; induction h with
    | nil _ =>
      rw [show (ReLUHiddenLayers.nil _).eval = id from funext (ReLUHiddenLayers.eval_nil _)]
      exact continuous_id
    | @cons _ m _ L rest ih =>
      have hrelu : Continuous (entrywiseReLU (m := m)) := continuous_pi fun j ↦ by
        simpa only [entrywiseReLU_apply] using continuous_const.max (continuous_apply j)
      rw [show (ReLUHiddenLayers.cons L rest).eval = rest.eval ∘ entrywiseReLU ∘ L from
        funext (ReLUHiddenLayers.eval_cons L rest)]
      exact ih.comp (hrelu.comp (continuous_affineMap_pi L))
  exact (continuous_softMax d).comp ((continuous_affineMap_pi net.outputAffine).comp
    (hhidden net.hidden))

private lemma cube_stateToAmbientVec_mem_range_of_subset_Icc {n : ℕ} (hn : 0 < n)
    (hdim : n = (InternalStateSignature.cube n hn).ambientDim)
    {x : Fin n → ℝ} (hx : ∀ k : Fin n, x k ∈ Set.Icc (0 : ℝ) 1) :
    (x ∘ Fin.cast hdim.symm) ∈
      Set.range (stateToAmbientVec (InternalStateSignature.cube n hn)) := by
  let e := ambientCoordEquiv (InternalStateSignature.cube n hn)
  let x' : Fin n → ℝ := fun k ↦ (x ∘ Fin.cast hdim.symm) (e ⟨k, 0⟩)
  let y := vecInIccToCubeState (hn := hn) x' (fun k ↦ hx _)
  refine ⟨y, ?_⟩; ext idx
  have hq : (⟨(e.symm idx).1, (0 : Fin 1)⟩ :
      Σ k : Fin n, Fin ((InternalStateSignature.cube n hn).d k)) = e.symm idx :=
    Sigma.ext rfl (heq_of_eq (by rw [Subsingleton.elim (e.symm idx).2 0]))
  have h0 : ((e.symm idx).2).castSucc = (0 : Fin 2) := by
    rw [Subsingleton.elim (e.symm idx).2 0]; rfl
  change stateToAmbient _ y (e.symm idx).1 (e.symm idx).2 = _
  rw [stateToAmbient_apply, h0]; change x' (e.symm idx).1 = (x ∘ Fin.cast hdim.symm) idx
  dsimp only [x']; rw [hq, Equiv.apply_symm_apply]

private lemma cubeStateToVec_ambientVecToState_one
    (hdim : 1 = (InternalStateSignature.cube 1 Nat.zero_lt_one).ambientDim) {x : Fin 1 → ℝ}
    (hx : (x ∘ Fin.cast hdim.symm) ∈
      Set.range (stateToAmbientVec (InternalStateSignature.cube 1 Nat.zero_lt_one))) :
    cubeStateToVec (ambientVecToState (InternalStateSignature.cube 1 Nat.zero_lt_one)
      (x ∘ Fin.cast hdim.symm) hx) = x := by
  ext k; rw [Subsingleton.elim k 0]
  have h0 := congrFun (stateToAmbientVec_ambientVecToState
    (InternalStateSignature.cube 1 Nat.zero_lt_one) (x ∘ Fin.cast hdim.symm) hx) (Fin.cast hdim 0)
  have hq1 : (ambientCoordEquiv (InternalStateSignature.cube 1 Nat.zero_lt_one)).symm
      (Fin.cast hdim 0) = ⟨0, 0⟩ := by ext <;> simp [Subsingleton.elim _ (0 : Fin 1)]
  change stateToAmbient _ _ ((ambientCoordEquiv _).symm _).1
    ((ambientCoordEquiv _).symm _).2 = _ at h0
  rw [hq1, stateToAmbient_apply] at h0; simpa [Function.comp_apply] using h0

/-- Ambient product space $X = (0, 1] \times \mathrm{Fin}\;2$ for the Definition IV.2 witness. -/
abbrev ExampleFuzzySpace : Type := exampleUnitDomain × Fin 2

/-- Product measure `(restrictSubtypeMeasure volume exampleUnitDomain).prod Measure.count` on
`ExampleFuzzySpace`. -/
noncomputable def exampleFuzzyMeasure : Measure ExampleFuzzySpace :=
  (restrictSubtypeMeasure volume exampleUnitDomain).prod Measure.count

private lemma isFiniteMeasure_restrict_of_subset_exampleUnitDomain {S : Set (Fin 1 → ℝ)}
    (hS : MeasurableSet S) (hsub : S ⊆ exampleUnitDomain) :
    IsFiniteMeasure (restrictSubtypeMeasure volume S) := ⟨by
  rw [restrictSubtypeMeasure_eq_comap volume hS, comap_subtype_coe_apply hS]
  exact (measure_mono (fun x hx ↦ hsub (by simpa using hx))).trans_lt
    (by rw [volume_exampleUnitDomain]; exact ENNReal.one_lt_top)⟩

private lemma exampleFuzzy_measurePreserving_subchart {D : Set (Fin 1 → ℝ)}
    (hD_meas : MeasurableSet D) (hD_sub : D ⊆ exampleUnitDomain)
    {U : Set ExampleFuzzySpace} (hU_eq : U = {p : ExampleFuzzySpace | p.1.1 ∈ D})
    (φ : U ≃ₜ (D × Fin 2)) (hφ_val : ∀ u : U, (φ u).1.1 = u.1.1.1 ∧ (φ u).2 = u.1.2) :
    MeasurePreserving φ (restrictSubtypeMeasure exampleFuzzyMeasure U)
      ((restrictSubtypeMeasure volume D).prod Measure.count) := by
  have := isFiniteMeasure_restrict_of_subset_exampleUnitDomain
    measurableSet_exampleUnitDomain Subset.rfl
  have := isFiniteMeasure_restrict_of_subset_exampleUnitDomain hD_meas hD_sub
  have hU_meas : MeasurableSet U :=
    hU_eq ▸ hD_meas.preimage (measurable_subtype_coe.comp measurable_fst)
  have hφ_meas : Measurable φ := φ.continuous.measurable
  refine ⟨hφ_meas, Measure.ext fun A hA ↦ ?_⟩
  rw [Measure.map_apply hφ_meas hA, restrictSubtypeMeasure_eq_comap exampleFuzzyMeasure hU_meas,
    comap_subtype_coe_apply hU_meas]
  have himg : MeasurableSet (((↑) : U → ExampleFuzzySpace) '' (φ ⁻¹' A)) :=
    (MeasurableEmbedding.subtype_coe hU_meas).measurableSet_image.2 (hA.preimage hφ_meas)
  rw [exampleFuzzyMeasure, Measure.prod_apply_symm himg, Measure.prod_apply_symm hA]
  simp only [MeasureTheory.lintegral_count, tsum_fintype]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [restrictSubtypeMeasure_eq_comap volume measurableSet_exampleUnitDomain,
    comap_subtype_coe_apply measurableSet_exampleUnitDomain,
    restrictSubtypeMeasure_eq_comap volume hD_meas, comap_subtype_coe_apply hD_meas]
  congr 1; ext x; simp only [Set.mem_image, Set.mem_preimage]; constructor
  · rintro ⟨y, ⟨u, huA, hu_eq⟩, hyx⟩
    have huD : x ∈ D := by
      have hxD : u.1.1.1 ∈ D := (Set.ext_iff.1 hU_eq u.1).1 u.2; simpa [← hyx, hu_eq] using hxD
    have hφu : φ u = (⟨x, huD⟩, c) := Prod.ext
      (Subtype.ext ((hφ_val u).1.trans (by rw [hu_eq, hyx]))) ((hφ_val u).2.trans (by rw [hu_eq]))
    exact ⟨⟨x, huD⟩, hφu ▸ huA, rfl⟩
  · rintro ⟨dx, hdx, rfl⟩
    have hxU : (⟨dx.1, hD_sub dx.2⟩, c) ∈ U := by rw [hU_eq]; exact dx.2
    have hφ_eq : φ ⟨(⟨dx.1, hD_sub dx.2⟩, c), hxU⟩ = (dx, c) :=
      Prod.ext (Subtype.ext (hφ_val _).1) (hφ_val _).2
    exact ⟨⟨dx.1, hD_sub dx.2⟩, ⟨⟨(⟨dx.1, hD_sub dx.2⟩, c), hxU⟩, hφ_eq ▸ hdx, rfl⟩, rfl⟩

private def exampleTargetEquiv (net : ReLUSoftMaxNetwork 1 1) :
    Fin 2 ≃ OutputStateVertex (net.toFuzzyLinearLogicalGraph Nat.zero_lt_one) :=
  let i0 : Fin ((net.toFuzzyLinearLogicalGraph Nat.zero_lt_one).sig (.inr ())).m :=
    ⟨0, by simp [ReLUSoftMaxNetwork.toFuzzyLinearLogicalGraph_sig]⟩
  { toFun := fun c ↦ ⟨(), fun _ ↦ c⟩, invFun := fun q ↦ q.2 i0, left_inv := fun _ ↦ rfl
    right_inv := fun ⟨⟨⟩, f⟩ ↦
      congrArg (fun g ↦ (⟨(), g⟩ : OutputStateVertex _)) <| funext fun k ↦ by
        have hm : ((net.toFuzzyLinearLogicalGraph Nat.zero_lt_one).sig (.inr ())).m = 1 := by
          simp [ReLUSoftMaxNetwork.toFuzzyLinearLogicalGraph_sig]
        have hk : k = i0 := Fin.ext (Nat.lt_one_iff.1 (Nat.lt_of_lt_of_eq k.isLt hm))
        dsimp only; rw [hk] }

private def exampleRho₀ (p : ExampleFuzzySpace) : ℝ := 1 - p.1.1 0
private def exampleRho₁ (p : ExampleFuzzySpace) : ℝ := p.1.1 0

private noncomputable def mkExampleChart (D : Set (Fin 1 → ℝ)) (hD_meas : MeasurableSet D)
    (hD_sub : D ⊆ exampleUnitDomain) (ρ : ExampleFuzzySpace → ℝ)
    (hρ_mem : ∀ p, ρ p ∈ Set.Icc (0 : ℝ) 1) (hρ_cont : Continuous ρ)
    (hU_eq : ∀ p : ExampleFuzzySpace, 0 < ρ p ↔ p.1.1 ∈ D) (net : ReLUSoftMaxNetwork 1 1) :
    FuzzyLinearLogifoldChart.{0, 0} ExampleFuzzySpace exampleFuzzyMeasure :=
  let φ : {p : ExampleFuzzySpace | 0 < ρ p} ≃ₜ (D × Fin 2) :=
    { toFun := fun u ↦ (⟨u.1.1.1, (hU_eq u.1).1 u.2⟩, u.1.2)
      invFun := fun q ↦ ⟨(⟨q.1.1, hD_sub q.1.2⟩, q.2), (hU_eq _).2 q.1.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := ((continuous_subtype_val.comp
        (continuous_fst.comp continuous_subtype_val)).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)
      continuous_invFun := (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
        continuous_snd).subtype_mk _ }
  have hmp := exampleFuzzy_measurePreserving_subchart hD_meas hD_sub (Set.ext hU_eq) φ
    (fun _ ↦ ⟨rfl, rfl⟩)
  { ρ := ρ, ρ_mem := hρ_mem, measurable_ρ := hρ_cont.measurable, Vtgt := Unit,
    G := net.toFuzzyLinearLogicalGraph Nat.zero_lt_one, dim := 1, hdim := by simp, D := D,
    measurableSet_D := hD_meas,
    D_sub_state := fun x hx ↦ cube_stateToAmbientVec_mem_range_of_subset_Icc Nat.zero_lt_one
      (by simp) fun k ↦ by
        rw [Subsingleton.elim k 0]
        have hx0 := (mem_exampleUnitDomain_iff x).1 (hD_sub hx); exact ⟨le_of_lt hx0.1, hx0.2⟩,
    T := Fin 2, targetEquiv := exampleTargetEquiv net, φ := φ, measurePreserving_φ := hmp,
    measurePreserving_φ_symm := ⟨φ.symm.continuous.measurable, by
      rw [← hmp.map_eq, Measure.map_map φ.symm.continuous.measurable hmp.measurable,
        show (φ.symm ∘ φ) = id from funext φ.symm_apply_apply, Measure.map_id]⟩ }

private lemma exampleChart_mul_pullback (D : Set (Fin 1 → ℝ)) (hD_meas : MeasurableSet D)
    (hD_sub : D ⊆ exampleUnitDomain) (ρ : ExampleFuzzySpace → ℝ)
    (hρ_mem : ∀ p, ρ p ∈ Set.Icc (0 : ℝ) 1) (hρ_cont : Continuous ρ)
    (hU_eq : ∀ p : ExampleFuzzySpace, 0 < ρ p ↔ p.1.1 ∈ D) (net : ReLUSoftMaxNetwork 1 1)
    {p : ExampleFuzzySpace} (hp : 0 < ρ p) :
    (mkExampleChart D hD_meas hD_sub ρ hρ_mem hρ_cont hU_eq net).ρ p *
      (mkExampleChart D hD_meas hD_sub ρ hρ_mem hρ_cont hU_eq net).pullbackFuzzyGraph p =
      ρ p * (net.eval p.1.1).weights p.2 := by
  rw [FuzzyLinearLogifoldChart.pullbackFuzzyGraph_of_pos _ hp,
    FuzzyLinearLogifoldChart.inducedFuzzyGraph_eq]; dsimp [mkExampleChart, exampleTargetEquiv]
  exact congrArg (ρ p * ·) ((ReLUSoftMaxNetwork.toFuzzyLinearLogicalGraph_inducedFuzzyGraph
    Nat.zero_lt_one net _ p.2).trans (congrArg (fun v ↦ softMaxVec (net.preOutput v) p.2)
    (cubeStateToVec_ambientVecToState_one (by simp) _)))

private noncomputable def exampleChart₀ :
    FuzzyLinearLogifoldChart.{0, 0} ExampleFuzzySpace exampleFuzzyMeasure :=
  mkExampleChart exampleOpenUnitDomain (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
    (fun x hx ↦ (mem_exampleUnitDomain_iff x).2 <|
      let h := (mem_exampleOpenUnitDomain_iff x).1 hx; ⟨h.1, le_of_lt h.2⟩)
    exampleRho₀ (fun p ↦ let h := (mem_exampleUnitDomain_iff p.1.1).1 p.1.2
      ⟨by dsimp [exampleRho₀]; linarith [h.2], by dsimp [exampleRho₀]; linarith [h.1]⟩)
    (continuous_const.sub ((continuous_apply (0 : Fin 1)).comp
      (continuous_subtype_val.comp continuous_fst)))
    (fun p ↦ by
      have h := (mem_exampleUnitDomain_iff p.1.1).1 p.1.2
      simp [exampleRho₀, mem_exampleOpenUnitDomain_iff, h.1]) example1DNet₀

private noncomputable def exampleChart₁ :
    FuzzyLinearLogifoldChart.{0, 0} ExampleFuzzySpace exampleFuzzyMeasure :=
  mkExampleChart exampleUnitDomain measurableSet_exampleUnitDomain Subset.rfl exampleRho₁
    (fun p ↦ let h := (mem_exampleUnitDomain_iff p.1.1).1 p.1.2; ⟨le_of_lt h.1, h.2⟩)
    ((continuous_apply (0 : Fin 1)).comp (continuous_subtype_val.comp continuous_fst))
    (fun p ↦ by have h := (mem_exampleUnitDomain_iff p.1.1).1 p.1.2; simp [exampleRho₁, h.1, p.1.2])
    example1DNet₁

private noncomputable def exampleFuzzyGlobalP (p : ExampleFuzzySpace) : ℝ :=
  (1 - p.1.1 0) * (example1DNet₀.eval p.1.1).weights p.2 +
    p.1.1 0 * (example1DNet₁.eval p.1.1).weights p.2

private lemma continuous_example1DNet_weights (net : ReLUSoftMaxNetwork 1 1) :
    Continuous (fun p : ExampleFuzzySpace ↦ (net.eval p.1.1).weights p.2) := by
  refine continuous_iff_continuousAt.2 fun p₀ ↦ ((Convexity.StdSimplex.continuous_weights_apply
    (R := ℝ) p₀.2).comp ((continuous_reluSoftMaxNetwork_eval net).comp
      (continuous_subtype_val.comp continuous_fst))).continuousAt.congr ?_
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
    (IsOpen.mem_nhds (isOpen_discrete _) (Set.mem_singleton p₀.2))] with p hp
  change p.2 = p₀.2 at hp; dsimp; rw [hp]

private lemma continuous_exampleFuzzyGlobalP : Continuous exampleFuzzyGlobalP :=
  have hx0 : Continuous (fun p : ExampleFuzzySpace ↦ p.1.1 0) :=
    (continuous_apply (0 : Fin 1)).comp (continuous_subtype_val.comp continuous_fst)
  ((continuous_const.sub hx0).mul (continuous_example1DNet_weights example1DNet₀)).add
    (hx0.mul (continuous_example1DNet_weights example1DNet₁))

/-- Non-vacuity witness for Definition IV.2: an explicit overlapping two-chart fuzzy linear
logifold on $(0, 1] \times \mathrm{Fin}\;2$ with distinct chart supports $U_0 \ne U_1$ and
non-constant global function $\mathcal{P}$. -/
noncomputable def exampleFuzzyLinearLogifold :
    FuzzyLinearLogifold.{0, 0, 0} ExampleFuzzySpace exampleFuzzyMeasure where
  P := exampleFuzzyGlobalP
  P_mem := fun p ↦ by
    have hp := (mem_exampleUnitDomain_iff p.1.1).1 p.1.2
    refine ⟨add_nonneg
      (mul_nonneg (by linarith [hp.2]) ((example1DNet₀.eval p.1.1).weights_nonneg _))
      (mul_nonneg (by linarith [hp.1]) ((example1DNet₁.eval p.1.1).weights_nonneg _)), ?_⟩
    calc (1 - p.1.1 0) * (example1DNet₀.eval p.1.1).weights p.2 +
          p.1.1 0 * (example1DNet₁.eval p.1.1).weights p.2
          ≤ (1 - p.1.1 0) * 1 + p.1.1 0 * 1 := by
            gcongr; exacts [by linarith [hp.2], (example1DNet₀.eval p.1.1).weights_apply_le_one p.2,
              by linarith [hp.1], (example1DNet₁.eval p.1.1).weights_apply_le_one p.2]
        _ = 1 := by ring
  continuous_P := continuous_exampleFuzzyGlobalP
  measurable_P := continuous_exampleFuzzyGlobalP.measurable
  ι := Fin 2; chart := ![exampleChart₀, exampleChart₁]
  summable_ρ := fun _ ↦ (hasSum_fintype _).summable
  tsum_ρ_le_one := fun p ↦ by
    rw [tsum_fintype, Fin.sum_univ_two]; change exampleRho₀ p + exampleRho₁ p ≤ 1
    dsimp [exampleRho₀, exampleRho₁]; linarith
  P_eq_tsum := fun p ↦ by
    rw [tsum_fintype, Fin.sum_univ_two]; dsimp [exampleFuzzyGlobalP]
    have hterm1 : exampleChart₁.ρ p * exampleChart₁.pullbackFuzzyGraph p =
        p.1.1 0 * (example1DNet₁.eval p.1.1).weights p.2 :=
      exampleChart_mul_pullback _ _ _ _ _ _ _ _ ((mem_exampleUnitDomain_iff p.1.1).1 p.1.2).1
    have hterm0 : exampleChart₀.ρ p * exampleChart₀.pullbackFuzzyGraph p =
        (1 - p.1.1 0) * (example1DNet₀.eval p.1.1).weights p.2 := by
      by_cases hp0 : 0 < exampleChart₀.ρ p
      · exact exampleChart_mul_pullback _ _ _ _ _ _ _ _ hp0
      · have hzero : exampleChart₀.ρ p = 0 := le_antisymm (not_lt.1 hp0) (exampleChart₀.ρ_mem p).1
        have hx1 : p.1.1 0 = 1 := by
          change exampleRho₀ p = 0 at hzero; dsimp [exampleRho₀] at hzero; linarith
        rw [hzero, zero_mul, hx1, sub_self, zero_mul]
    rw [hterm0, hterm1]

/-- Non-vacuity theorem for Definition IV.2: there exists a non-constant fuzzy linear logifold
with nonempty chart family and distinct overlapping chart domains `U₀ ≠ U₁`. -/
theorem exists_nonempty_fuzzyLinearLogifold :
    ∃ L : FuzzyLinearLogifold.{0, 0, 0} ExampleFuzzySpace exampleFuzzyMeasure,
      Nonempty L.ι ∧ (∃ i j : L.ι, (L.chart i).U ≠ (L.chart j).U) ∧
      (∃ p q : ExampleFuzzySpace, L.P p ≠ L.P q) := by
  let x1 : exampleUnitDomain := ⟨fun _ ↦ 1, by rw [mem_exampleUnitDomain_iff]; norm_num⟩
  refine ⟨exampleFuzzyLinearLogifold, ?_, ?_, ?_⟩
  · dsimp only [exampleFuzzyLinearLogifold]; exact ⟨0⟩
  · dsimp only [exampleFuzzyLinearLogifold]; refine ⟨0, 1, fun hU ↦ ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hU
    have hp : (x1, (0 : Fin 2)) ∈ exampleChart₁.U := by
      rw [FuzzyLinearLogifoldChart.mem_U_iff]
      dsimp [exampleChart₁, mkExampleChart, exampleRho₁, x1]; norm_num
    rw [← hU, FuzzyLinearLogifoldChart.mem_U_iff] at hp
    dsimp [exampleChart₀, mkExampleChart, exampleRho₀, x1] at hp; norm_num at hp
  · dsimp only [exampleFuzzyLinearLogifold]; refine ⟨(x1, 0), (x1, 1), ?_⟩
    dsimp [exampleFuzzyGlobalP, x1]
    simp only [sub_self, zero_mul, zero_add, one_mul, ReLUSoftMaxNetwork.eval_def,
      softMax_weights_apply]
    have hev1 : example1DNet₁.hidden.eval (fun _ ↦ 1) = fun _ ↦ 1 := by
      dsimp [example1DNet₁]; rw [ReLUHiddenLayers.eval_cons, ReLUHiddenLayers.eval_nil]
      ext j; simp [mkAffine1D]
    let v := example1DNet₁.outputAffine (example1DNet₁.hidden.eval (fun _ ↦ 1))
    have h0 : v 0 < v 1 := by dsimp only [v]; rw [hev1]; change (0 : ℝ) * 1 < 2 * 1; norm_num
    have hsm := Finset.softmax_apply Finset.univ v
    exact (show softMaxVec v 0 < softMaxVec v 1 by
      dsimp only [softMaxVec]; rw [hsm 0, hsm 1]
      exact div_lt_div_of_pos_right (Real.exp_lt_exp.2 h0)
        (Finset.sum_exp_pos Finset.univ_nonempty _)).ne

end Papers.arxiv_2407_16177
