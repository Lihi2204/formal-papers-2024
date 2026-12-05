module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natalia Cardona-Tobón, Anja Sturm, Jan M. Swart, "A min-max random game on a graph that is not a
tree", arXiv:2409.02660v1, https://arxiv.org/abs/2409.02660v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Logic.Relation
public import PaperLib.Probability.Percolation.BernoulliProduct

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card

/-!
# Turn-Based Game-Graphs, Decision Graphs, and Random Min-Max Games

Formalizes the directed-graph foundations of Sections 1.2 and 2.3 of Cardona-Tobón–Sturm–Swart
(`arXiv:2409.02660`):

1. **General turn-based game-graphs** (`Papers.arxiv_2409_02660.GameGraph`,
   `Papers.arxiv_2409_02660.IsGameGraph`): finite acyclic directed graphs on `Digraph V` with a
   global root and a turn assignment `turn : V → Player`, pure strategies (`Strategy`),
   deterministic game outcome `o(σ₁, σ₂)` (`GameGraph.outcome`), backward-induction minimax
   evaluation `x̄` (`GameGraph.evalExtend`), monotone Boolean winner map `L`
   (`GameGraph.booleanFn`), and Zermelo determinacy (`alice_winning_iff_booleanFn_eq_false`,
   `bob_winning_iff_booleanFn_eq_true`, `determined`).
2. **Decision graphs and semidirect products** (`Papers.arxiv_2409_02660.DecisionGraph`,
   `Papers.arxiv_2409_02660.IsDecisionGraph`): graded rooted digraphs with finite
   out-neighborhoods and nonempty out-sets, height-$n$ truncations `truncateGraph` ($G_n(D)$) and
   `truncateGraph'` ($G'_n(D)$), alternating semidirect products `ltimes` ($D^1 \ltimes D^2$) and
   `rtimes` ($D^1 \rtimes D^2$), and concrete instances `binTreeGraph` ($\mathbb{T}$) and
   `gridGraph` ($\mathbb{N}^2$).
3. **Random min-max games** (`probAB`, `probAb`, `probaB`, `probab`, `aliceWinProbAb'`,
   `aliceWinProbab'`): i.i.d. Bernoulli($p$) winner assignment on the leaf boundary
   $\partial G_{2n}$ and corresponding winning probabilities for Bob (and Alice in the
   Bob-starts variants).

## Main declarations

- `Papers.arxiv_2409_02660.Player`, `Papers.arxiv_2409_02660.GameGraph`,
  `Papers.arxiv_2409_02660.IsGameGraph`
- `Papers.arxiv_2409_02660.GameGraph.outcome`, `Papers.arxiv_2409_02660.GameGraph.evalExtend`,
  `Papers.arxiv_2409_02660.GameGraph.booleanFn`, `Papers.arxiv_2409_02660.GameGraph.determined`
- `Papers.arxiv_2409_02660.DecisionGraph`, `Papers.arxiv_2409_02660.IsDecisionGraph`,
  `Papers.arxiv_2409_02660.DecisionGraph.truncateGraph`,
  `Papers.arxiv_2409_02660.DecisionGraph.truncateGraph'`,
  `Papers.arxiv_2409_02660.DecisionGraph.ltimes`,
  `Papers.arxiv_2409_02660.DecisionGraph.rtimes`
- `Papers.arxiv_2409_02660.binTreeGraph`, `Papers.arxiv_2409_02660.gridGraph`
- `Papers.arxiv_2409_02660.probAB`, `Papers.arxiv_2409_02660.probAb`,
  `Papers.arxiv_2409_02660.probaB`, `Papers.arxiv_2409_02660.probab`,
  `Papers.arxiv_2409_02660.aliceWinProbAb'`, `Papers.arxiv_2409_02660.aliceWinProbab'`

## Source correspondence

- `minmax.tex` §§1.2, 2.3 (`\eqref{out}`, `\eqref{minmax}`,
  `\eqref{Fdef}`, `\eqref{decgr}`, `\eqref{GnDD1}`, `\eqref{ltimes}`, `\eqref{ltimesF}`,
  `\eqref{gagr}`, `\eqref{FAB}`, `\eqref{Pminmax}`, `\eqref{Gacn}`, `\eqref{rtimes}`,
  `\eqref{Abgr}`, `\eqref{moves}`).

## Formalization Notes

None in this module.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2409_02660

open ProbabilityTheory

/-! ### Players and General Game-Graphs -/

/-- The two players in a turn-based min-max game (Alice = `1`, Bob = `2`). -/
inductive Player : Type
  | alice
  | bob
  deriving DecidableEq, Repr

instance : Fintype Player :=
  Fintype.ofEquiv Bool
    ⟨fun b ↦ if b then .alice else .bob,
     fun | .alice => true | .bob => false,
     fun b ↦ by cases b <;> rfl,
     fun p ↦ by cases p <;> rfl⟩

namespace Player

/-- Switches from Alice to Bob and vice versa. -/
def other : Player → Player
  | alice => bob
  | bob => alice

@[simp] lemma other_alice : other .alice = .bob := rfl
@[simp] lemma other_bob : other .bob = .alice := rfl
@[simp] lemma other_other (p : Player) : p.other.other = p := by cases p <;> rfl

end Player

/-- A turn-based game-graph quadruple `(G, E, 0, τ)` on a vertex type `V`, built on Mathlib's
`Digraph V`. -/
@[ext]
structure GameGraph (V : Type*) where
  /-- Directed edge relation $\vec E \subseteq V \times V$. -/
  graph : Digraph V
  /-- Initial state (root) $0 \in V$. -/
  root : V
  /-- Turn function $\tau : V \to \{1, 2\}$ assigning each non-final vertex to a player. -/
  turn : V → Player

/-- Well-formedness axioms for a finite acyclic rooted turn-based game-graph. -/
class IsGameGraph {V : Type*} (G : GameGraph V) : Prop where
  /-- Vertex set $V$ is finite. -/
  finite : Finite V
  /-- The digraph has no directed cycles (including self-loops). -/
  acyclic : ∀ v : V, ¬ Relation.TransGen G.graph.Adj v v
  /-- Every vertex $v \in V$ is reachable from `G.root`. -/
  reachable : ∀ v : V, Relation.ReflTransGen G.graph.Adj G.root v

namespace GameGraph

section Basic

variable {V : Type*} (G : GameGraph V)

/-- Out-neighborhood $\mathcal{O}(v) = \{w \in V \mid (v, w) \in \vec E\}$. -/
def outSet (v : V) : Set V := {w : V | G.graph.Adj v w}

lemma outSet_def (v : V) : G.outSet v = {w : V | G.graph.Adj v w} := rfl

@[simp, grind =] lemma mem_outSet_iff {v w : V} : w ∈ G.outSet v ↔ G.graph.Adj v w := Iff.rfl

/-- Leaf boundary $\partial G = \{v \in V \mid \mathcal{O}(v) = \emptyset\}$ of outcomes. -/
def boundary : Set V := {v : V | ∀ w : V, ¬ G.graph.Adj v w}

lemma boundary_def : G.boundary = {v : V | ∀ w : V, ¬ G.graph.Adj v w} := rfl

@[simp, grind =] lemma mem_boundary_iff {v : V} :
    v ∈ G.boundary ↔ ∀ w : V, ¬ G.graph.Adj v w := Iff.rfl

/-- Non-final interior states $\mathring{G} = \{v \in V \mid \mathcal{O}(v) \ne \emptyset\}$. -/
def interior : Set V := {v : V | ∃ w : V, G.graph.Adj v w}

lemma interior_def : G.interior = {v : V | ∃ w : V, G.graph.Adj v w} := rfl

@[simp, grind =] lemma mem_interior_iff {v : V} :
    v ∈ G.interior ↔ ∃ w : V, G.graph.Adj v w := Iff.rfl

lemma not_mem_boundary_iff_mem_interior {v : V} :
    v ∉ G.boundary ↔ v ∈ G.interior := by
  simp [boundary_def, interior_def]

/-- Non-final states where it is player `p`'s turn ($\mathring{G}^1$ or $\mathring{G}^2$). -/
def interiorPlayer (p : Player) : Set V := {v : V | v ∈ G.interior ∧ G.turn v = p}

lemma interiorPlayer_def (p : Player) :
    G.interiorPlayer p = {v : V | v ∈ G.interior ∧ G.turn v = p} := rfl

@[simp, grind =] lemma mem_interiorPlayer_iff {p : Player} {v : V} :
    v ∈ G.interiorPlayer p ↔ v ∈ G.interior ∧ G.turn v = p := Iff.rfl

/-- A pure strategy for player `p` chooses a legal next move from each state in
`interiorPlayer p`. -/
def Strategy (p : Player) : Type _ :=
  ∀ v : G.interiorPlayer p, {w : V // G.graph.Adj v.1 w}

/-- Pure strategies for Alice (`Σ₁`). -/
abbrev AliceStrategy : Type _ := G.Strategy .alice

/-- Pure strategies for Bob (`Σ₂`). -/
abbrev BobStrategy : Type _ := G.Strategy .bob

end Basic

section Determinacy

variable {V : Type*} (G : GameGraph V) [hG : IsGameGraph G]

lemma finite_boundary : Finite G.boundary := by
  have : Finite V := hG.finite
  exact Subtype.finite

lemma finite_strategy (p : Player) : Finite (G.Strategy p) := by
  have : Finite V := hG.finite
  exact Pi.finite

/-- Reverse-edge relation on `G` is well-founded because `G` is finite and acyclic. -/
lemma wellFounded_flip : WellFounded (fun w v : V ↦ G.graph.Adj v w) := by
  have : Finite V := hG.finite
  have hTrans : IsTrans V (fun w v : V ↦ Relation.TransGen G.graph.Adj v w) :=
    ⟨fun _ _ _ h₁ h₂ ↦ h₂.trans h₁⟩
  have hIrrefl : Std.Irrefl (fun w v : V ↦ Relation.TransGen G.graph.Adj v w) :=
    ⟨hG.acyclic⟩
  exact Subrelation.wf (fun {_ _} hab ↦ Relation.TransGen.single hab)
    (Finite.wellFounded_of_trans_of_irrefl (fun w v : V ↦ Relation.TransGen G.graph.Adj v w))

/-- Outcome in `G.boundary` obtained by following `σ₁` and `σ₂` starting from vertex `v`. -/
def outcomeFrom (σ₁ : G.AliceStrategy) (σ₂ : G.BobStrategy) : V → G.boundary :=
  WellFounded.fix (wellFounded_flip G) fun v rec ↦ by
    classical
    exact if hv : v ∈ G.boundary then ⟨v, hv⟩
    else
      have hvInt : v ∈ G.interior := (G.not_mem_boundary_iff_mem_interior).mp hv
      match ht : G.turn v with
      | .alice =>
        let nxt := σ₁ ⟨v, hvInt, ht⟩
        rec nxt.1 nxt.2
      | .bob =>
        let nxt := σ₂ ⟨v, hvInt, ht⟩
        rec nxt.1 nxt.2

@[simp] lemma outcomeFrom_boundary (σ₁ : G.AliceStrategy) (σ₂ : G.BobStrategy)
    {v : V} (hv : v ∈ G.boundary) : G.outcomeFrom σ₁ σ₂ v = ⟨v, hv⟩ := by
  classical
  rw [outcomeFrom, WellFounded.fix_eq]
  simp [hv]

lemma outcomeFrom_alice (σ₁ : G.AliceStrategy) (σ₂ : G.BobStrategy)
    {v : V} (hv : v ∈ G.interior) (ht : G.turn v = .alice) :
    G.outcomeFrom σ₁ σ₂ v = G.outcomeFrom σ₁ σ₂ (σ₁ ⟨v, hv, ht⟩).1 := by
  classical
  have hnb : v ∉ G.boundary := (G.not_mem_boundary_iff_mem_interior).mpr hv
  rw [outcomeFrom, WellFounded.fix_eq]
  simp only [hnb, ↓reduceDIte]
  split
  · rfl
  · next h => simp [ht] at h

lemma outcomeFrom_bob (σ₁ : G.AliceStrategy) (σ₂ : G.BobStrategy)
    {v : V} (hv : v ∈ G.interior) (ht : G.turn v = .bob) :
    G.outcomeFrom σ₁ σ₂ v = G.outcomeFrom σ₁ σ₂ (σ₂ ⟨v, hv, ht⟩).1 := by
  classical
  have hnb : v ∉ G.boundary := (G.not_mem_boundary_iff_mem_interior).mpr hv
  rw [outcomeFrom, WellFounded.fix_eq]
  simp only [hnb, ↓reduceDIte]
  split
  · next h => simp [ht] at h
  · rfl

/-- Outcome $o(\sigma_1, \sigma_2) \in \partial G$ (`\eqref{out}`) starting from `G.root`. -/
def outcome (σ₁ : G.AliceStrategy) (σ₂ : G.BobStrategy) : G.boundary :=
  G.outcomeFrom σ₁ σ₂ G.root

lemma outcome_def (σ₁ : G.AliceStrategy) (σ₂ : G.BobStrategy) :
    G.outcome σ₁ σ₂ = G.outcomeFrom σ₁ σ₂ G.root := rfl

/-- Backward-induction minimax evaluation $\overline{x} : V \to \{0, 1\}$ (`\eqref{minmax}`). -/
def evalExtend (x : G.boundary → Bool) : V → Bool :=
  WellFounded.fix (wellFounded_flip G) fun v rec ↦ by
    classical
    exact if hv : v ∈ G.boundary then x ⟨v, hv⟩
    else match G.turn v with
    | .alice => decide (∀ w, (h : G.graph.Adj v w) → rec w h = true)
    | .bob => decide (∃ w, ∃ h : G.graph.Adj v w, rec w h = true)

@[simp] lemma evalExtend_boundary (x : G.boundary → Bool) {v : V} (hv : v ∈ G.boundary) :
    G.evalExtend x v = x ⟨v, hv⟩ := by
  classical
  rw [evalExtend, WellFounded.fix_eq]
  simp [hv]

lemma evalExtend_alice_eq_true_iff (x : G.boundary → Bool) {v : V} (hv : v ∈ G.interior)
    (ht : G.turn v = .alice) :
    G.evalExtend x v = true ↔ ∀ w, G.graph.Adj v w → G.evalExtend x w = true := by
  classical
  have hnb : v ∉ G.boundary := (G.not_mem_boundary_iff_mem_interior).mpr hv
  rw [evalExtend, WellFounded.fix_eq]
  simp only [hnb, ↓reduceDIte, ht, decide_eq_true_eq]

lemma evalExtend_alice_eq_false_iff (x : G.boundary → Bool) {v : V} (hv : v ∈ G.interior)
    (ht : G.turn v = .alice) :
    G.evalExtend x v = false ↔ ∃ w, G.graph.Adj v w ∧ G.evalExtend x w = false := by
  have h := not_congr (G.evalExtend_alice_eq_true_iff x hv ht)
  simpa [Bool.not_eq_true] using h

lemma evalExtend_bob_eq_true_iff (x : G.boundary → Bool) {v : V} (hv : v ∈ G.interior)
    (ht : G.turn v = .bob) :
    G.evalExtend x v = true ↔ ∃ w, G.graph.Adj v w ∧ G.evalExtend x w = true := by
  classical
  have hnb : v ∉ G.boundary := (G.not_mem_boundary_iff_mem_interior).mpr hv
  rw [evalExtend, WellFounded.fix_eq]
  simp only [hnb, ↓reduceDIte, ht, decide_eq_true_eq]
  simp_rw [exists_prop]

lemma evalExtend_bob_eq_false_iff (x : G.boundary → Bool) {v : V} (hv : v ∈ G.interior)
    (ht : G.turn v = .bob) :
    G.evalExtend x v = false ↔ ∀ w, G.graph.Adj v w → G.evalExtend x w = false := by
  have h := not_congr (G.evalExtend_bob_eq_true_iff x hv ht)
  simpa [Bool.not_eq_true] using h

/-- Monotone Boolean function $L : \{0, 1\}^{\partial G} \to \{0, 1\}$ (`\eqref{Fdef}`),
returning `true` (`1`) iff Bob has a winning strategy given outcome-assignment $x$. -/
def booleanFn (x : G.boundary → Bool) : Bool :=
  G.evalExtend x G.root

lemma booleanFn_def (x : G.boundary → Bool) :
    G.booleanFn x = G.evalExtend x G.root := rfl

/-- Pointwise monotonicity of `GameGraph.evalExtend` and `GameGraph.booleanFn`. -/
lemma evalExtend_monotone : Monotone (G.evalExtend) := by
  intro x y hxy v
  induction v using (wellFounded_flip G).induction with
  | h v ih =>
    by_cases hv : v ∈ G.boundary
    · rw [G.evalExtend_boundary x hv, G.evalExtend_boundary y hv]
      exact hxy ⟨v, hv⟩
    · have hvInt := (G.not_mem_boundary_iff_mem_interior).mp hv
      cases ht : G.turn v
      · cases hx : G.evalExtend x v
        · exact Bool.false_le _
        · have hxAll := (G.evalExtend_alice_eq_true_iff x hvInt ht).mp hx
          have hyAll : ∀ w, G.graph.Adj v w → G.evalExtend y w = true := fun w hvw ↦
            Bool.eq_true_of_true_le ((hxAll w hvw) ▸ ih w hvw)
          rw [(G.evalExtend_alice_eq_true_iff y hvInt ht).mpr hyAll]
      · cases hx : G.evalExtend x v
        · exact Bool.false_le _
        · obtain ⟨w, hvw, hxw⟩ := (G.evalExtend_bob_eq_true_iff x hvInt ht).mp hx
          have hyw : G.evalExtend y w = true := Bool.eq_true_of_true_le (hxw ▸ ih w hvw)
          rw [(G.evalExtend_bob_eq_true_iff y hvInt ht).mpr ⟨w, hvw, hyw⟩]

theorem booleanFn_monotone : Monotone (G.booleanFn) :=
  fun _ _ hxy ↦ G.evalExtend_monotone hxy G.root

private lemma exists_aliceStrategy_of_evalExtend_eq_false (x : G.boundary → Bool) :
    ∃ σ₁ : G.AliceStrategy, ∀ v : V, G.evalExtend x v = false →
      ∀ σ₂ : G.BobStrategy, x (G.outcomeFrom σ₁ σ₂ v) = false := by
  classical
  have hChoice : ∀ v : G.interiorPlayer .alice,
      {w : V // G.graph.Adj v.1 w ∧
        (G.evalExtend x v.1 = false → G.evalExtend x w = false)} := fun v ↦ by
    have hvInt : v.1 ∈ G.interior := v.2.1
    have ht : G.turn v.1 = .alice := v.2.2
    by_cases hx : G.evalExtend x v.1 = false
    · have hEx := (G.evalExtend_alice_eq_false_iff x hvInt ht).mp hx
      exact ⟨Classical.choose hEx, (Classical.choose_spec hEx).1,
        fun _ ↦ (Classical.choose_spec hEx).2⟩
    · exact ⟨Classical.choose hvInt, Classical.choose_spec hvInt, fun h ↦ absurd h hx⟩
  let σ₁ : G.AliceStrategy := fun v ↦ ⟨(hChoice v).1, (hChoice v).2.1⟩
  refine ⟨σ₁, fun v ↦ ?_⟩
  induction v using (wellFounded_flip G).induction with
  | h v ih =>
    intro hx σ₂
    by_cases hv : v ∈ G.boundary
    · rw [G.outcomeFrom_boundary σ₁ σ₂ hv]
      rwa [G.evalExtend_boundary x hv] at hx
    · have hvInt := (G.not_mem_boundary_iff_mem_interior).mp hv
      cases ht : G.turn v
      · rw [G.outcomeFrom_alice σ₁ σ₂ hvInt ht]
        exact ih _ (hChoice ⟨v, hvInt, ht⟩).2.1 ((hChoice ⟨v, hvInt, ht⟩).2.2 hx) σ₂
      · rw [G.outcomeFrom_bob σ₁ σ₂ hvInt ht]
        have hAll := (G.evalExtend_bob_eq_false_iff x hvInt ht).mp hx
        exact ih _ (σ₂ ⟨v, hvInt, ht⟩).2 (hAll _ (σ₂ ⟨v, hvInt, ht⟩).2) σ₂

private lemma exists_bobStrategy_of_evalExtend_eq_true (x : G.boundary → Bool) :
    ∃ σ₂ : G.BobStrategy, ∀ v : V, G.evalExtend x v = true →
      ∀ σ₁ : G.AliceStrategy, x (G.outcomeFrom σ₁ σ₂ v) = true := by
  classical
  have hChoice : ∀ v : G.interiorPlayer .bob,
      {w : V // G.graph.Adj v.1 w ∧
        (G.evalExtend x v.1 = true → G.evalExtend x w = true)} := fun v ↦ by
    have hvInt : v.1 ∈ G.interior := v.2.1
    have ht : G.turn v.1 = .bob := v.2.2
    by_cases hx : G.evalExtend x v.1 = true
    · have hEx := (G.evalExtend_bob_eq_true_iff x hvInt ht).mp hx
      exact ⟨Classical.choose hEx, (Classical.choose_spec hEx).1,
        fun _ ↦ (Classical.choose_spec hEx).2⟩
    · exact ⟨Classical.choose hvInt, Classical.choose_spec hvInt, fun h ↦ absurd h hx⟩
  let σ₂ : G.BobStrategy := fun v ↦ ⟨(hChoice v).1, (hChoice v).2.1⟩
  refine ⟨σ₂, fun v ↦ ?_⟩
  induction v using (wellFounded_flip G).induction with
  | h v ih =>
    intro hx σ₁
    by_cases hv : v ∈ G.boundary
    · rw [G.outcomeFrom_boundary σ₁ σ₂ hv]
      rwa [G.evalExtend_boundary x hv] at hx
    · have hvInt := (G.not_mem_boundary_iff_mem_interior).mp hv
      cases ht : G.turn v
      · rw [G.outcomeFrom_alice σ₁ σ₂ hvInt ht]
        have hAll := (G.evalExtend_alice_eq_true_iff x hvInt ht).mp hx
        exact ih _ (σ₁ ⟨v, hvInt, ht⟩).2 (hAll _ (σ₁ ⟨v, hvInt, ht⟩).2) σ₁
      · rw [G.outcomeFrom_bob σ₁ σ₂ hvInt ht]
        exact ih _ (hChoice ⟨v, hvInt, ht⟩).2.1 ((hChoice ⟨v, hvInt, ht⟩).2.2 hx) σ₁

/-- Alice has a winning strategy given $x$ if and only if $L(x) = 0$. -/
theorem alice_winning_iff_booleanFn_eq_false (x : G.boundary → Bool) :
    (∃ σ₁ : G.AliceStrategy, ∀ σ₂ : G.BobStrategy, x (G.outcome σ₁ σ₂) = false) ↔
      G.booleanFn x = false := by
  constructor
  · rintro ⟨σ₁, hWin⟩
    by_contra hTrue
    have hEqTrue : G.booleanFn x = true := Bool.eq_true_of_not_eq_false hTrue
    obtain ⟨σ₂, hBob⟩ := exists_bobStrategy_of_evalExtend_eq_true G x
    have h1 := hWin σ₂
    have h2 := hBob G.root hEqTrue σ₁
    exact Bool.false_ne_true (h1.symm.trans h2)
  · intro hFalse
    obtain ⟨σ₁, hAlice⟩ := exists_aliceStrategy_of_evalExtend_eq_false G x
    exact ⟨σ₁, hAlice G.root hFalse⟩

/-- Bob has a winning strategy given $x$ if and only if $L(x) = 1$. -/
theorem bob_winning_iff_booleanFn_eq_true (x : G.boundary → Bool) :
    (∃ σ₂ : G.BobStrategy, ∀ σ₁ : G.AliceStrategy, x (G.outcome σ₁ σ₂) = true) ↔
      G.booleanFn x = true := by
  constructor
  · rintro ⟨σ₂, hWin⟩
    by_contra hFalse
    have hEqFalse : G.booleanFn x = false := Bool.eq_false_of_not_eq_true hFalse
    obtain ⟨σ₁, hAlice⟩ := exists_aliceStrategy_of_evalExtend_eq_false G x
    have h1 := hWin σ₁
    have h2 := hAlice G.root hEqFalse σ₂
    exact Bool.false_ne_true (h2.symm.trans h1)
  · intro hTrue
    obtain ⟨σ₂, hBob⟩ := exists_bobStrategy_of_evalExtend_eq_true G x
    exact ⟨σ₂, hBob G.root hTrue⟩

/-- **Zermelo determinacy**: for every outcome-winner assignment $x : \partial G \to \{0, 1\}$,
precisely one of Alice and Bob has a winning strategy. -/
theorem determined (x : G.boundary → Bool) :
    (∃ σ₁ : G.AliceStrategy, ∀ σ₂ : G.BobStrategy, x (G.outcome σ₁ σ₂) = false) ↔
      ¬ (∃ σ₂ : G.BobStrategy, ∀ σ₁ : G.AliceStrategy, x (G.outcome σ₁ σ₂) = true) := by
  rw [G.alice_winning_iff_booleanFn_eq_false x, G.bob_winning_iff_booleanFn_eq_true x]
  cases G.booleanFn x <;> simp

end Determinacy

end GameGraph

/-! ### Decision Graphs, Truncations $G_n(D)$ and $G'_n(D)$, and Semidirect Products -/

/-- A graded infinite decision graph `(D, F, 0)` with height function `depth`. -/
@[ext]
structure DecisionGraph (D : Type*) where
  /-- Directed edge relation $\vec F \subseteq D \times D$. -/
  graph : Digraph D
  /-- Root vertex $0 \in D$. -/
  root : D
  /-- Distance / level function $|\cdot| : D \to \mathbb{N}$ from the root. -/
  depth : D → ℕ

/-- Well-formedness axioms for a locally finite decision graph (`§1.2`, L471–478). -/
class IsDecisionGraph {D : Type*} (G : DecisionGraph D) : Prop where
  /-- Every vertex is reachable from `G.root`. -/
  reachable : ∀ w : D, Relation.ReflTransGen G.graph.Adj G.root w
  /-- Root has depth $0$. -/
  depth_root : G.depth G.root = 0
  /-- Every directed edge increments depth by $1$. -/
  depth_adj : ∀ {v w : D}, G.graph.Adj v w → G.depth w = G.depth v + 1
  /-- Every vertex has at least one outgoing move. -/
  out_nonempty : ∀ w : D, ∃ u : D, G.graph.Adj w u
  /-- Every vertex has finitely many outgoing edges (ensuring finite depth truncations). -/
  out_finite : ∀ w : D, {u : D | G.graph.Adj w u}.Finite

namespace DecisionGraph

section Truncation

variable {D : Type*} (G : DecisionGraph D)

/-- Boundary layer $\partial_n D = \{w \in D \mid |w| = n\}$. -/
abbrev Layer (n : ℕ) : Type _ := {w : D // G.depth w = n}

/-- Truncated ball $[D]_n = \{w \in D \mid |w| \le n\}$. -/
abbrev LeDepth (n : ℕ) : Type _ := {w : D // G.depth w ≤ n}

section WellFormed

variable [hG : IsDecisionGraph G]

lemma eq_root_of_depth_eq_zero {w : D} (hw : G.depth w = 0) : w = G.root := by
  have hReach := hG.reachable w
  rcases Relation.ReflTransGen.cases_tail hReach with rfl | ⟨u, _, huw⟩
  · rfl
  · exfalso; have := hG.depth_adj huw; omega

lemma depth_eq_zero_iff {w : D} : G.depth w = 0 ↔ w = G.root :=
  ⟨G.eq_root_of_depth_eq_zero, fun h ↦ h ▸ hG.depth_root⟩

lemma finite_leDepth (n : ℕ) : Finite (G.LeDepth n) := by
  induction n with
  | zero =>
    have : Subsingleton (G.LeDepth 0) := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
      have ha0 := G.eq_root_of_depth_eq_zero (Nat.eq_zero_of_le_zero ha)
      have hb0 := G.eq_root_of_depth_eq_zero (Nat.eq_zero_of_le_zero hb)
      exact Subtype.ext (ha0.trans hb0.symm)⟩
    exact Finite.of_subsingleton
  | succ k ih =>
    have : Finite (G.LeDepth k) := ih
    have : ∀ u : G.LeDepth k, Finite {w : D // G.graph.Adj u.1 w} := fun u ↦
      (hG.out_finite u.1).to_subtype
    let f : G.LeDepth k ⊕ (Σ u : G.LeDepth k, {w : D // G.graph.Adj u.1 w}) →
        G.LeDepth (k + 1)
      | .inl u => ⟨u.1, Nat.le_succ_of_le u.2⟩
      | .inr ⟨u, w⟩ => ⟨w.1, by rw [hG.depth_adj w.2]; omega⟩
    refine Finite.of_surjective f fun ⟨v, hv⟩ ↦ ?_
    by_cases hle : G.depth v ≤ k
    · exact ⟨.inl ⟨v, hle⟩, rfl⟩
    · have hvEq : G.depth v = k + 1 := by omega
      have hReach := hG.reachable v
      rcases Relation.ReflTransGen.cases_tail hReach with h | ⟨u, _, huv⟩
      · exfalso
        subst h
        have h0 := hG.depth_root
        omega
      · have huDepth : G.depth u = k := by have := hG.depth_adj huv; omega
        exact ⟨.inr ⟨⟨u, huDepth.le⟩, ⟨v, huv⟩⟩, rfl⟩

lemma finite_layer (n : ℕ) : Finite (G.Layer n) := by
  have : Finite (G.LeDepth n) := G.finite_leDepth n
  exact Finite.of_injective (fun v : G.Layer n ↦ (⟨v.1, v.2.le⟩ : G.LeDepth n))
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl

/-- Truncated game-graph $G_n(D)$ (`\eqref{GnDD1}`): Alice plays at even depths, Bob at odd. -/
def truncateGraph (n : ℕ) : GameGraph (G.LeDepth n) where
  graph := ⟨fun v w ↦ G.graph.Adj v.1 w.1⟩
  root := ⟨G.root, by rw [hG.depth_root]; exact Nat.zero_le n⟩
  turn v := if G.depth v.1 % 2 = 0 then .alice else .bob

@[simp] lemma truncateGraph_root_val (n : ℕ) : ((G.truncateGraph n).root).1 = G.root := rfl
@[simp] lemma truncateGraph_adj (n : ℕ) (v w : G.LeDepth n) :
    (G.truncateGraph n).graph.Adj v w ↔ G.graph.Adj v.1 w.1 := Iff.rfl
@[simp] lemma truncateGraph_turn (n : ℕ) (v : G.LeDepth n) :
    (G.truncateGraph n).turn v = if G.depth v.1 % 2 = 0 then .alice else .bob := rfl

/-- Swapped-turn truncated game-graph $G'_n(D)$ (`\eqref{Gacn}`): Bob plays at even depths, Alice
at odd. -/
def truncateGraph' (n : ℕ) : GameGraph (G.LeDepth n) where
  graph := ⟨fun v w ↦ G.graph.Adj v.1 w.1⟩
  root := ⟨G.root, by rw [hG.depth_root]; exact Nat.zero_le n⟩
  turn v := if G.depth v.1 % 2 = 0 then .bob else .alice

@[simp] lemma truncateGraph'_root_val (n : ℕ) : ((G.truncateGraph' n).root).1 = G.root := rfl
@[simp] lemma truncateGraph'_adj (n : ℕ) (v w : G.LeDepth n) :
    (G.truncateGraph' n).graph.Adj v w ↔ G.graph.Adj v.1 w.1 := Iff.rfl
@[simp] lemma truncateGraph'_turn (n : ℕ) (v : G.LeDepth n) :
    (G.truncateGraph' n).turn v = if G.depth v.1 % 2 = 0 then .bob else .alice := rfl

private lemma reflTransGen_truncate {n : ℕ} (v : G.LeDepth n) :
    Relation.ReflTransGen (fun a b : G.LeDepth n ↦ G.graph.Adj a.1 b.1)
      ⟨G.root, by rw [hG.depth_root]; exact Nat.zero_le n⟩ v := by
  have hReach := hG.reachable v.1
  suffices h : ∀ {a b : D}, Relation.ReflTransGen G.graph.Adj a b →
      ∀ (hb : G.depth b ≤ n) (ha : G.depth a ≤ n),
      Relation.ReflTransGen (fun x y : G.LeDepth n ↦ G.graph.Adj x.1 y.1) ⟨a, ha⟩ ⟨b, hb⟩ from
    h hReach v.2 (by rw [hG.depth_root]; exact Nat.zero_le n)
  intro a b hab
  induction hab with
  | refl => intro hb ha; exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    intro hc ha
    have hb : G.depth b ≤ n := by have := hG.depth_adj hbc; omega
    exact (ih hb ha).tail hbc

private lemma acyclic_truncate (n : ℕ) (v : G.LeDepth n) :
    ¬ Relation.TransGen (fun a b : G.LeDepth n ↦ G.graph.Adj a.1 b.1) v v := by
  intro hCycle
  have hLt : ∀ {a b : G.LeDepth n},
      Relation.TransGen (fun x y : G.LeDepth n ↦ G.graph.Adj x.1 y.1) a b →
      G.depth a.1 < G.depth b.1 := by
    intro a b hab
    induction hab with
    | single h => have := hG.depth_adj h; omega
    | tail _ hbc ih => have := hG.depth_adj hbc; omega
  exact Nat.lt_irrefl _ (hLt hCycle)

instance instIsGameGraphTruncateGraph (n : ℕ) : IsGameGraph (G.truncateGraph n) where
  finite := G.finite_leDepth n
  acyclic := G.acyclic_truncate n
  reachable := G.reflTransGen_truncate

instance instIsGameGraphTruncateGraph' (n : ℕ) : IsGameGraph (G.truncateGraph' n) where
  finite := G.finite_leDepth n
  acyclic := G.acyclic_truncate n
  reachable := G.reflTransGen_truncate

lemma mem_boundary_truncateGraph_iff (n : ℕ) (v : G.LeDepth n) :
    v ∈ (G.truncateGraph n).boundary ↔ G.depth v.1 = n := by
  simp only [GameGraph.mem_boundary_iff, truncateGraph]
  constructor
  · intro hNo
    by_contra hNe
    have hLt : G.depth v.1 < n := lt_of_le_of_ne v.2 hNe
    obtain ⟨w, hvw⟩ := hG.out_nonempty v.1
    have hw : G.depth w ≤ n := by rw [hG.depth_adj hvw]; omega
    exact hNo ⟨w, hw⟩ hvw
  · intro hEq w hvw
    have := hG.depth_adj hvw
    have := w.2
    omega

lemma mem_boundary_truncateGraph'_iff (n : ℕ) (v : G.LeDepth n) :
    v ∈ (G.truncateGraph' n).boundary ↔ G.depth v.1 = n := by
  simpa [truncateGraph', truncateGraph] using G.mem_boundary_truncateGraph_iff n v

/-- Canonical equivalence $\partial G_n(D) \simeq \partial_n D$. -/
def boundaryTruncateEquiv (n : ℕ) : (G.truncateGraph n).boundary ≃ G.Layer n where
  toFun v := ⟨v.1.1, (G.mem_boundary_truncateGraph_iff n v.1).mp v.2⟩
  invFun v := ⟨⟨v.1, v.2.le⟩, (G.mem_boundary_truncateGraph_iff n ⟨v.1, v.2.le⟩).mpr v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical equivalence $\partial G'_n(D) \simeq \partial_n D$. -/
def boundaryTruncateEquiv' (n : ℕ) : (G.truncateGraph' n).boundary ≃ G.Layer n where
  toFun v := ⟨v.1.1, (G.mem_boundary_truncateGraph'_iff n v.1).mp v.2⟩
  invFun v := ⟨⟨v.1, v.2.le⟩, (G.mem_boundary_truncateGraph'_iff n ⟨v.1, v.2.le⟩).mpr v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end WellFormed

end Truncation

section SemidirectProducts

/-- Vertex condition for $D^1 \ltimes D^2$ (`\eqref{ltimes}`): $|a| = |b|$ or $|a| = |b| + 1$. -/
def LtimesVert {α β : Type*} (D₁ : DecisionGraph α) (D₂ : DecisionGraph β) : Type _ :=
  {p : α × β // D₁.depth p.1 = D₂.depth p.2 ∨ D₁.depth p.1 = D₂.depth p.2 + 1}

/-- Semidirect product $D^1 \ltimes D^2$ (`\eqref{ltimes}`, `\eqref{ltimesF}`): Alice moves at even
total depth $|a| + |b| = 2n$, Bob at odd total depth $2n + 1$. -/
def ltimes {α β : Type*} (D₁ : DecisionGraph α) (D₂ : DecisionGraph β)
    [h₁ : IsDecisionGraph D₁] [h₂ : IsDecisionGraph D₂] :
    DecisionGraph (LtimesVert D₁ D₂) where
  graph := ⟨fun p q ↦
    (D₁.depth p.1.1 = D₂.depth p.1.2 ∧ D₁.graph.Adj p.1.1 q.1.1 ∧ p.1.2 = q.1.2) ∨
    (D₁.depth p.1.1 = D₂.depth p.1.2 + 1 ∧ p.1.1 = q.1.1 ∧ D₂.graph.Adj p.1.2 q.1.2)⟩
  root := ⟨(D₁.root, D₂.root), Or.inl (by rw [h₁.depth_root, h₂.depth_root])⟩
  depth p := D₁.depth p.1.1 + D₂.depth p.1.2

@[simp] lemma ltimes_root_val {α β : Type*} (D₁ : DecisionGraph α) (D₂ : DecisionGraph β)
    [IsDecisionGraph D₁] [IsDecisionGraph D₂] :
    ((ltimes D₁ D₂).root : LtimesVert D₁ D₂).1 = (D₁.root, D₂.root) := rfl

@[simp] lemma ltimes_depth {α β : Type*} (D₁ : DecisionGraph α) (D₂ : DecisionGraph β)
    [IsDecisionGraph D₁] [IsDecisionGraph D₂] (p : LtimesVert D₁ D₂) :
    (ltimes D₁ D₂).depth p = D₁.depth p.1.1 + D₂.depth p.1.2 := rfl

@[simp] lemma ltimes_adj {α β : Type*} (D₁ : DecisionGraph α) (D₂ : DecisionGraph β)
    [IsDecisionGraph D₁] [IsDecisionGraph D₂] (p q : LtimesVert D₁ D₂) :
    (ltimes D₁ D₂).graph.Adj p q ↔
      (D₁.depth p.1.1 = D₂.depth p.1.2 ∧ D₁.graph.Adj p.1.1 q.1.1 ∧ p.1.2 = q.1.2) ∨
      (D₁.depth p.1.1 = D₂.depth p.1.2 + 1 ∧ p.1.1 = q.1.1 ∧ D₂.graph.Adj p.1.2 q.1.2) :=
  Iff.rfl

/-- Vertex condition for $D^1 \rtimes D^2$ (`\eqref{rtimes}`): $|b| = |a|$ or $|b| = |a| + 1$. -/
def RtimesVert {α β : Type*} (D₁ : DecisionGraph α) (D₂ : DecisionGraph β) : Type _ :=
  {p : α × β // D₂.depth p.2 = D₁.depth p.1 ∨ D₂.depth p.2 = D₁.depth p.1 + 1}

/-- Semidirect product $D^1 \rtimes D^2$ (`\eqref{rtimes}`): Bob moves at even total depth, Alice at
odd total depth. -/
def rtimes {α β : Type*} (D₁ : DecisionGraph α) (D₂ : DecisionGraph β)
    [h₁ : IsDecisionGraph D₁] [h₂ : IsDecisionGraph D₂] :
    DecisionGraph (RtimesVert D₁ D₂) where
  graph := ⟨fun p q ↦
    (D₂.depth p.1.2 = D₁.depth p.1.1 ∧ p.1.1 = q.1.1 ∧ D₂.graph.Adj p.1.2 q.1.2) ∨
    (D₂.depth p.1.2 = D₁.depth p.1.1 + 1 ∧ D₁.graph.Adj p.1.1 q.1.1 ∧ p.1.2 = q.1.2)⟩
  root := ⟨(D₁.root, D₂.root), Or.inl (by rw [h₁.depth_root, h₂.depth_root])⟩
  depth p := D₁.depth p.1.1 + D₂.depth p.1.2

@[simp] lemma rtimes_root_val {α β : Type*} (D₁ : DecisionGraph α) (D₂ : DecisionGraph β)
    [IsDecisionGraph D₁] [IsDecisionGraph D₂] :
    ((rtimes D₁ D₂).root : RtimesVert D₁ D₂).1 = (D₁.root, D₂.root) := rfl

@[simp] lemma rtimes_depth {α β : Type*} (D₁ : DecisionGraph α) (D₂ : DecisionGraph β)
    [IsDecisionGraph D₁] [IsDecisionGraph D₂] (p : RtimesVert D₁ D₂) :
    (rtimes D₁ D₂).depth p = D₁.depth p.1.1 + D₂.depth p.1.2 := rfl

@[simp] lemma rtimes_adj {α β : Type*} (D₁ : DecisionGraph α) (D₂ : DecisionGraph β)
    [IsDecisionGraph D₁] [IsDecisionGraph D₂] (p q : RtimesVert D₁ D₂) :
    (rtimes D₁ D₂).graph.Adj p q ↔
      (D₂.depth p.1.2 = D₁.depth p.1.1 ∧ p.1.1 = q.1.1 ∧ D₂.graph.Adj p.1.2 q.1.2) ∨
      (D₂.depth p.1.2 = D₁.depth p.1.1 + 1 ∧ D₁.graph.Adj p.1.1 q.1.1 ∧ p.1.2 = q.1.2) :=
  Iff.rfl

instance instIsDecisionGraphLtimes {α β : Type*}
    (D₁ : DecisionGraph α) (D₂ : DecisionGraph β)
    [h₁ : IsDecisionGraph D₁] [h₂ : IsDecisionGraph D₂] :
    IsDecisionGraph (ltimes D₁ D₂) where
  reachable w := by
    have hReachAux : ∀ (k : ℕ) (w : LtimesVert D₁ D₂),
        D₁.depth w.1.1 + D₂.depth w.1.2 = k →
        Relation.ReflTransGen (ltimes D₁ D₂).graph.Adj (ltimes D₁ D₂).root w := by
      intro k
      induction k with
      | zero =>
        rintro ⟨⟨a, b⟩, hab⟩ hk
        dsimp only at hk hab
        have ha0 : a = D₁.root := D₁.eq_root_of_depth_eq_zero (by omega)
        have hb0 : b = D₂.root := D₂.eq_root_of_depth_eq_zero (by omega)
        subst ha0 hb0
        exact Relation.ReflTransGen.refl
      | succ m ih =>
        rintro ⟨⟨a, b⟩, hab⟩ hk
        dsimp only at hk hab
        rcases hab with hEq | hSucc
        · have hbPos : 0 < D₂.depth b := by omega
          have hbReach := h₂.reachable b
          rcases Relation.ReflTransGen.cases_tail hbReach with hbR | ⟨b₀, _, hb₀b⟩
          · exfalso; subst hbR; have := h₂.depth_root; omega
          · have hb₀Depth : D₂.depth b₀ + 1 = D₂.depth b := (h₂.depth_adj hb₀b).symm
            let p : LtimesVert D₁ D₂ :=
              ⟨(a, b₀), Or.inr (show D₁.depth a = D₂.depth b₀ + 1 by omega)⟩
            have hpReach := ih p (show D₁.depth a + D₂.depth b₀ = m by omega)
            exact hpReach.tail (Or.inr ⟨show D₁.depth a = D₂.depth b₀ + 1 by omega, rfl, hb₀b⟩)
        · have haPos : 0 < D₁.depth a := by omega
          have haReach := h₁.reachable a
          rcases Relation.ReflTransGen.cases_tail haReach with haR | ⟨a₀, _, ha₀a⟩
          · exfalso; subst haR; have := h₁.depth_root; omega
          · have ha₀Depth : D₁.depth a₀ + 1 = D₁.depth a := (h₁.depth_adj ha₀a).symm
            let p : LtimesVert D₁ D₂ := ⟨(a₀, b), Or.inl (show D₁.depth a₀ = D₂.depth b by omega)⟩
            have hpReach := ih p (show D₁.depth a₀ + D₂.depth b = m by omega)
            exact hpReach.tail (Or.inl ⟨show D₁.depth a₀ = D₂.depth b by omega, ha₀a, rfl⟩)
    exact hReachAux _ w rfl
  depth_root := by simp [ltimes, h₁.depth_root, h₂.depth_root]
  depth_adj := by
    rintro ⟨⟨a, b⟩, _⟩ ⟨⟨a', b'⟩, _⟩ (⟨_, haa', rfl⟩ | ⟨_, rfl, hbb'⟩)
    · simp [ltimes, h₁.depth_adj haa']; omega
    · simp [ltimes, h₂.depth_adj hbb']; omega
  out_nonempty := by
    rintro ⟨⟨a, b⟩, hEq | hSucc⟩
    · obtain ⟨a', ha'⟩ := h₁.out_nonempty a
      exact ⟨⟨(a', b), Or.inr (by rw [h₁.depth_adj ha', hEq])⟩, Or.inl ⟨hEq, ha', rfl⟩⟩
    · obtain ⟨b', hb'⟩ := h₂.out_nonempty b
      exact ⟨⟨(a, b'), Or.inl (by rw [h₂.depth_adj hb', hSucc])⟩, Or.inr ⟨hSucc, rfl, hb'⟩⟩
  out_finite := by
    classical
    rintro ⟨⟨a, b⟩, hEq | hSucc⟩
    · have h1 := (h₁.out_finite a).image
        (fun a' ↦ if h : D₁.depth a' = D₂.depth b ∨ D₁.depth a' = D₂.depth b + 1
          then (⟨(a', b), h⟩ : LtimesVert D₁ D₂)
          else (ltimes D₁ D₂).root)
      refine h1.subset fun ⟨⟨a', b'⟩, hq⟩ hadj ↦ ?_
      dsimp only [ltimes] at hadj hq hEq
      rcases hadj with ⟨_, ha', rfl⟩ | ⟨hS, _, _⟩
      · refine ⟨a', ha', ?_⟩
        simp [hq]
      · omega
    · have h2 := (h₂.out_finite b).image
        (fun b' ↦ if h : D₁.depth a = D₂.depth b' ∨ D₁.depth a = D₂.depth b' + 1
          then (⟨(a, b'), h⟩ : LtimesVert D₁ D₂)
          else (ltimes D₁ D₂).root)
      refine h2.subset fun ⟨⟨a', b'⟩, hq⟩ hadj ↦ ?_
      dsimp only [ltimes] at hadj hq hSucc
      rcases hadj with ⟨hE, _, _⟩ | ⟨_, rfl, hb'⟩
      · omega
      · refine ⟨b', hb', ?_⟩
        simp [hq]

instance instIsDecisionGraphRtimes {α β : Type*}
    (D₁ : DecisionGraph α) (D₂ : DecisionGraph β)
    [h₁ : IsDecisionGraph D₁] [h₂ : IsDecisionGraph D₂] :
    IsDecisionGraph (rtimes D₁ D₂) where
  reachable w := by
    have hReachAux : ∀ (k : ℕ) (w : RtimesVert D₁ D₂),
        D₁.depth w.1.1 + D₂.depth w.1.2 = k →
        Relation.ReflTransGen (rtimes D₁ D₂).graph.Adj (rtimes D₁ D₂).root w := by
      intro k
      induction k with
      | zero =>
        rintro ⟨⟨a, b⟩, hab⟩ hk
        dsimp only at hk hab
        have ha0 : a = D₁.root := D₁.eq_root_of_depth_eq_zero (by omega)
        have hb0 : b = D₂.root := D₂.eq_root_of_depth_eq_zero (by omega)
        subst ha0 hb0
        exact Relation.ReflTransGen.refl
      | succ m ih =>
        rintro ⟨⟨a, b⟩, hab⟩ hk
        dsimp only at hk hab
        rcases hab with hEq | hSucc
        · have haPos : 0 < D₁.depth a := by omega
          have haReach := h₁.reachable a
          rcases Relation.ReflTransGen.cases_tail haReach with haR | ⟨a₀, _, ha₀a⟩
          · exfalso; subst haR; have := h₁.depth_root; omega
          · have ha₀Depth : D₁.depth a₀ + 1 = D₁.depth a := (h₁.depth_adj ha₀a).symm
            let p : RtimesVert D₁ D₂ :=
              ⟨(a₀, b), Or.inr (show D₂.depth b = D₁.depth a₀ + 1 by omega)⟩
            have hpReach := ih p (show D₁.depth a₀ + D₂.depth b = m by omega)
            exact hpReach.tail (Or.inr ⟨show D₂.depth b = D₁.depth a₀ + 1 by omega, ha₀a, rfl⟩)
        · have hbPos : 0 < D₂.depth b := by omega
          have hbReach := h₂.reachable b
          rcases Relation.ReflTransGen.cases_tail hbReach with hbR | ⟨b₀, _, hb₀b⟩
          · exfalso; subst hbR; have := h₂.depth_root; omega
          · have hb₀Depth : D₂.depth b₀ + 1 = D₂.depth b := (h₂.depth_adj hb₀b).symm
            let p : RtimesVert D₁ D₂ := ⟨(a, b₀), Or.inl (show D₂.depth b₀ = D₁.depth a by omega)⟩
            have hpReach := ih p (show D₁.depth a + D₂.depth b₀ = m by omega)
            exact hpReach.tail (Or.inl ⟨show D₂.depth b₀ = D₁.depth a by omega, rfl, hb₀b⟩)
    exact hReachAux _ w rfl
  depth_root := by simp [rtimes, h₁.depth_root, h₂.depth_root]
  depth_adj := by
    rintro ⟨⟨a, b⟩, _⟩ ⟨⟨a', b'⟩, _⟩ (⟨_, rfl, hbb'⟩ | ⟨_, haa', rfl⟩)
    · simp [rtimes, h₂.depth_adj hbb']; omega
    · simp [rtimes, h₁.depth_adj haa']; omega
  out_nonempty := by
    rintro ⟨⟨a, b⟩, hEq | hSucc⟩
    · obtain ⟨b', hb'⟩ := h₂.out_nonempty b
      exact ⟨⟨(a, b'), Or.inr (by rw [h₂.depth_adj hb', hEq])⟩, Or.inl ⟨hEq, rfl, hb'⟩⟩
    · obtain ⟨a', ha'⟩ := h₁.out_nonempty a
      exact ⟨⟨(a', b), Or.inl (by rw [h₁.depth_adj ha', hSucc])⟩, Or.inr ⟨hSucc, ha', rfl⟩⟩
  out_finite := by
    classical
    rintro ⟨⟨a, b⟩, hEq | hSucc⟩
    · have h2 := (h₂.out_finite b).image
        (fun b' ↦ if h : D₂.depth b' = D₁.depth a ∨ D₂.depth b' = D₁.depth a + 1
          then (⟨(a, b'), h⟩ : RtimesVert D₁ D₂)
          else (rtimes D₁ D₂).root)
      refine h2.subset fun ⟨⟨a', b'⟩, hq⟩ hadj ↦ ?_
      dsimp only [rtimes] at hadj hq hEq
      rcases hadj with ⟨_, rfl, hb'⟩ | ⟨hS, _, _⟩
      · refine ⟨b', hb', ?_⟩
        simp [hq]
      · omega
    · have h1 := (h₁.out_finite a).image
        (fun a' ↦ if h : D₂.depth b = D₁.depth a' ∨ D₂.depth b = D₁.depth a' + 1
          then (⟨(a', b), h⟩ : RtimesVert D₁ D₂)
          else (rtimes D₁ D₂).root)
      refine h1.subset fun ⟨⟨a', b'⟩, hq⟩ hadj ↦ ?_
      dsimp only [rtimes] at hadj hq hSucc
      rcases hadj with ⟨hE, _, _⟩ | ⟨_, ha', rfl⟩
      · omega
      · refine ⟨a', ha', ?_⟩
        simp [hq]

/-- Equivalence $\partial_{2n}(D^1 \ltimes D^2) \simeq \partial_n D^1 \times \partial_n D^2$. -/
def layerEvenLtimesEquiv {α β : Type*} (D₁ : DecisionGraph α) (D₂ : DecisionGraph β) (n : ℕ)
    [IsDecisionGraph D₁] [IsDecisionGraph D₂] :
    (ltimes D₁ D₂).Layer (2 * n) ≃ D₁.Layer n × D₂.Layer n where
  toFun p := ⟨⟨p.1.1.1, by have := p.2; have := p.1.2; dsimp [ltimes] at *; omega⟩,
    ⟨p.1.1.2, by have := p.2; have := p.1.2; dsimp [ltimes] at *; omega⟩⟩
  invFun q := ⟨⟨(q.1.1, q.2.1), Or.inl (by rw [q.1.2, q.2.2])⟩,
    by dsimp [ltimes]; rw [q.1.2, q.2.2]; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

end SemidirectProducts

end DecisionGraph

/-! ### Binary Tree $\mathbb{T}$, Lattice $\mathbb{N}^2$, and the Four Random Games -/

/-- Binary-word decision graph $\mathbb{T}$ (`minmax.tex` L520–524): finite words over `{0, 1}`
(representing `{1, 2}`), rooted at `[]`, with moves appending `k : Fin 2`. -/
def binTreeGraph : DecisionGraph (List (Fin 2)) where
  graph := ⟨fun u v ↦ ∃ k : Fin 2, v = u ++ [k]⟩
  root := []
  depth := List.length

@[simp] lemma binTreeGraph_root : binTreeGraph.root = [] := rfl
@[simp] lemma binTreeGraph_depth (w : List (Fin 2)) : binTreeGraph.depth w = w.length := rfl
@[simp] lemma binTreeGraph_adj (u v : List (Fin 2)) :
    binTreeGraph.graph.Adj u v ↔ ∃ k : Fin 2, v = u ++ [k] := Iff.rfl

instance instIsDecisionGraphBinTreeGraph : IsDecisionGraph binTreeGraph where
  reachable w := by
    induction w using List.reverseRecOn with
    | nil => exact Relation.ReflTransGen.refl
    | append_singleton u k ih => exact ih.tail ⟨k, rfl⟩
  depth_root := rfl
  depth_adj := by rintro u v ⟨k, rfl⟩; simp [binTreeGraph]
  out_nonempty w := ⟨w ++ [0], 0, rfl⟩
  out_finite w := by
    have hSet : {u : List (Fin 2) | binTreeGraph.graph.Adj w u} =
        Set.range (fun k : Fin 2 ↦ w ++ [k]) := by
      ext u; simp [binTreeGraph, eq_comm]
    rw [hSet]
    exact Set.finite_range _

/-- Lattice decision graph $\mathbb{N}^2$ (`minmax.tex` L526–530): pairs `(i, j) : ℕ × ℕ` with
edges to `(i + 1, j)` (`k = 0`) and `(i, j + 1)` (`k = 1`). -/
def gridGraph : DecisionGraph (ℕ × ℕ) where
  graph := ⟨fun p q ↦ q = (p.1 + 1, p.2) ∨ q = (p.1, p.2 + 1)⟩
  root := (0, 0)
  depth p := p.1 + p.2

@[simp] lemma gridGraph_root : gridGraph.root = (0, 0) := rfl
@[simp] lemma gridGraph_depth (p : ℕ × ℕ) : gridGraph.depth p = p.1 + p.2 := rfl
@[simp] lemma gridGraph_adj (p q : ℕ × ℕ) :
    gridGraph.graph.Adj p q ↔ q = (p.1 + 1, p.2) ∨ q = (p.1, p.2 + 1) := Iff.rfl

/-- Unified move `(i, j) k` (`\eqref{moves}`, L982) on $\mathbb{N}^2$: `0 ↦ (i + 1, j)` and
`1 ↦ (i, j + 1)`. -/
def gridStep (p : ℕ × ℕ) (k : Fin 2) : ℕ × ℕ :=
  match k with
  | 0 => (p.1 + 1, p.2)
  | 1 => (p.1, p.2 + 1)

@[simp] lemma gridStep_zero (i j : ℕ) : gridStep (i, j) 0 = (i + 1, j) := rfl
@[simp] lemma gridStep_one (i j : ℕ) : gridStep (i, j) 1 = (i, j + 1) := rfl

lemma gridGraph_adj_iff_exists_gridStep {p q : ℕ × ℕ} :
    gridGraph.graph.Adj p q ↔ ∃ k : Fin 2, q = gridStep p k := by
  rcases p with ⟨i, j⟩
  simp [gridGraph, Fin.exists_fin_two]

instance instIsDecisionGraphGridGraph : IsDecisionGraph gridGraph where
  reachable := fun ⟨i, j⟩ ↦ by
    have hi : ∀ i' : ℕ, Relation.ReflTransGen gridGraph.graph.Adj (0, 0) (i', 0) := fun i' ↦ by
      induction i' with
      | zero => exact Relation.ReflTransGen.refl
      | succ n ih => exact ih.tail (Or.inl rfl)
    have hj : ∀ j' : ℕ, Relation.ReflTransGen gridGraph.graph.Adj (i, 0) (i, j') := fun j' ↦ by
      induction j' with
      | zero => exact Relation.ReflTransGen.refl
      | succ n ih => exact ih.tail (Or.inr rfl)
    exact (hi i).trans (hj j)
  depth_root := rfl
  depth_adj := by rintro ⟨i, j⟩ q (rfl | rfl) <;> simp [gridGraph] <;> omega
  out_nonempty p := ⟨(p.1 + 1, p.2), Or.inl rfl⟩
  out_finite p := by
    have hSet : {q : ℕ × ℕ | gridGraph.graph.Adj p q} =
        {(p.1 + 1, p.2), (p.1, p.2 + 1)} := by
      ext q; simp [gridGraph]
    rw [hSet]
    exact (Set.finite_singleton _).insert _

/-- The decision graph $\mathbb{T} \ltimes \mathbb{T}$ for ${\rm AB}_n(p)$. -/
def treeTree : DecisionGraph (DecisionGraph.LtimesVert binTreeGraph binTreeGraph) :=
  DecisionGraph.ltimes binTreeGraph binTreeGraph

lemma treeTree_def : treeTree = DecisionGraph.ltimes binTreeGraph binTreeGraph := rfl

@[simp] lemma treeTree_depth (p : DecisionGraph.LtimesVert binTreeGraph binTreeGraph) :
    treeTree.depth p = p.1.1.length + p.1.2.length := rfl

@[simp] lemma treeTree_root_val :
    (treeTree.root : DecisionGraph.LtimesVert binTreeGraph binTreeGraph).1 = ([], []) := rfl

instance instIsDecisionGraphTreeTree : IsDecisionGraph treeTree :=
  DecisionGraph.instIsDecisionGraphLtimes binTreeGraph binTreeGraph

/-- The decision graph $\mathbb{T} \ltimes \mathbb{N}^2$ for ${\rm Ab}_n(p)$. -/
def treeGrid : DecisionGraph (DecisionGraph.LtimesVert binTreeGraph gridGraph) :=
  DecisionGraph.ltimes binTreeGraph gridGraph

lemma treeGrid_def : treeGrid = DecisionGraph.ltimes binTreeGraph gridGraph := rfl

@[simp] lemma treeGrid_depth (p : DecisionGraph.LtimesVert binTreeGraph gridGraph) :
    treeGrid.depth p = p.1.1.length + (p.1.2.1 + p.1.2.2) := rfl

@[simp] lemma treeGrid_root_val :
    (treeGrid.root : DecisionGraph.LtimesVert binTreeGraph gridGraph).1 = ([], (0, 0)) := rfl

instance instIsDecisionGraphTreeGrid : IsDecisionGraph treeGrid :=
  DecisionGraph.instIsDecisionGraphLtimes binTreeGraph gridGraph

/-- The decision graph $\mathbb{N}^2 \ltimes \mathbb{T}$ for ${\rm aB}_n(p)$. -/
def gridTree : DecisionGraph (DecisionGraph.LtimesVert gridGraph binTreeGraph) :=
  DecisionGraph.ltimes gridGraph binTreeGraph

lemma gridTree_def : gridTree = DecisionGraph.ltimes gridGraph binTreeGraph := rfl

@[simp] lemma gridTree_depth (p : DecisionGraph.LtimesVert gridGraph binTreeGraph) :
    gridTree.depth p = (p.1.1.1 + p.1.1.2) + p.1.2.length := rfl

@[simp] lemma gridTree_root_val :
    (gridTree.root : DecisionGraph.LtimesVert gridGraph binTreeGraph).1 = ((0, 0), []) := rfl

instance instIsDecisionGraphGridTree : IsDecisionGraph gridTree :=
  DecisionGraph.instIsDecisionGraphLtimes gridGraph binTreeGraph

/-- The decision graph $\mathbb{N}^2 \ltimes \mathbb{N}^2$ for ${\rm ab}_n(p)$. -/
def gridGrid : DecisionGraph (DecisionGraph.LtimesVert gridGraph gridGraph) :=
  DecisionGraph.ltimes gridGraph gridGraph

lemma gridGrid_def : gridGrid = DecisionGraph.ltimes gridGraph gridGraph := rfl

@[simp] lemma gridGrid_depth (p : DecisionGraph.LtimesVert gridGraph gridGraph) :
    gridGrid.depth p = (p.1.1.1 + p.1.1.2) + (p.1.2.1 + p.1.2.2) := rfl

@[simp] lemma gridGrid_root_val :
    (gridGrid.root : DecisionGraph.LtimesVert gridGraph gridGraph).1 = ((0, 0), (0, 0)) := rfl

instance instIsDecisionGraphGridGrid : IsDecisionGraph gridGrid :=
  DecisionGraph.instIsDecisionGraphLtimes gridGraph gridGraph

/-- The swapped-turn decision graph $\mathbb{T} \rtimes \mathbb{N}^2$ for ${\rm Ab}'_n(p)$. -/
def treeGridR : DecisionGraph (DecisionGraph.RtimesVert binTreeGraph gridGraph) :=
  DecisionGraph.rtimes binTreeGraph gridGraph

lemma treeGridR_def : treeGridR = DecisionGraph.rtimes binTreeGraph gridGraph := rfl

@[simp] lemma treeGridR_depth (p : DecisionGraph.RtimesVert binTreeGraph gridGraph) :
    treeGridR.depth p = p.1.1.length + (p.1.2.1 + p.1.2.2) := rfl

@[simp] lemma treeGridR_root_val :
    (treeGridR.root : DecisionGraph.RtimesVert binTreeGraph gridGraph).1 = ([], (0, 0)) := rfl

instance instIsDecisionGraphTreeGridR : IsDecisionGraph treeGridR :=
  DecisionGraph.instIsDecisionGraphRtimes binTreeGraph gridGraph

/-- The swapped-turn decision graph $\mathbb{N}^2 \rtimes \mathbb{N}^2$ for ${\rm ab}'_n(p)$. -/
def gridGridR : DecisionGraph (DecisionGraph.RtimesVert gridGraph gridGraph) :=
  DecisionGraph.rtimes gridGraph gridGraph

lemma gridGridR_def : gridGridR = DecisionGraph.rtimes gridGraph gridGraph := rfl

@[simp] lemma gridGridR_depth (p : DecisionGraph.RtimesVert gridGraph gridGraph) :
    gridGridR.depth p = (p.1.1.1 + p.1.1.2) + (p.1.2.1 + p.1.2.2) := rfl

@[simp] lemma gridGridR_root_val :
    (gridGridR.root : DecisionGraph.RtimesVert gridGraph gridGraph).1 = ((0, 0), (0, 0)) := rfl

instance instIsDecisionGraphGridGridR : IsDecisionGraph gridGridR :=
  DecisionGraph.instIsDecisionGraphRtimes gridGraph gridGraph

/-- Game-graph $G_{2n}(\mathbb{T} \ltimes \mathbb{T})$ of ${\rm AB}_n(p)$. -/
def gameAB (n : ℕ) : GameGraph (treeTree.LeDepth (2 * n)) :=
  treeTree.truncateGraph (2 * n)

lemma gameAB_def (n : ℕ) : gameAB n = treeTree.truncateGraph (2 * n) := rfl

instance instIsGameGraphGameAB (n : ℕ) : IsGameGraph (gameAB n) :=
  DecisionGraph.instIsGameGraphTruncateGraph treeTree (2 * n)

/-- Game-graph $G_{2n}(\mathbb{T} \ltimes \mathbb{N}^2)$ of ${\rm Ab}_n(p)$. -/
def gameAb (n : ℕ) : GameGraph (treeGrid.LeDepth (2 * n)) :=
  treeGrid.truncateGraph (2 * n)

lemma gameAb_def (n : ℕ) : gameAb n = treeGrid.truncateGraph (2 * n) := rfl

instance instIsGameGraphGameAb (n : ℕ) : IsGameGraph (gameAb n) :=
  DecisionGraph.instIsGameGraphTruncateGraph treeGrid (2 * n)

/-- Game-graph $G_{2n}(\mathbb{N}^2 \ltimes \mathbb{T})$ of ${\rm aB}_n(p)$. -/
def gameaB (n : ℕ) : GameGraph (gridTree.LeDepth (2 * n)) :=
  gridTree.truncateGraph (2 * n)

lemma gameaB_def (n : ℕ) : gameaB n = gridTree.truncateGraph (2 * n) := rfl

instance instIsGameGraphGameaB (n : ℕ) : IsGameGraph (gameaB n) :=
  DecisionGraph.instIsGameGraphTruncateGraph gridTree (2 * n)

/-- Game-graph $G_{2n}(\mathbb{N}^2 \ltimes \mathbb{N}^2)$ of ${\rm ab}_n(p)$. -/
def gameab (n : ℕ) : GameGraph (gridGrid.LeDepth (2 * n)) :=
  gridGrid.truncateGraph (2 * n)

lemma gameab_def (n : ℕ) : gameab n = gridGrid.truncateGraph (2 * n) := rfl

instance instIsGameGraphGameab (n : ℕ) : IsGameGraph (gameab n) :=
  DecisionGraph.instIsGameGraphTruncateGraph gridGrid (2 * n)

/-- Game-graph $G'_{2n}(\mathbb{T} \rtimes \mathbb{N}^2)$ of ${\rm Ab}'_n(p)$. -/
def gameAb' (n : ℕ) : GameGraph (treeGridR.LeDepth (2 * n)) :=
  treeGridR.truncateGraph' (2 * n)

lemma gameAb'_def (n : ℕ) : gameAb' n = treeGridR.truncateGraph' (2 * n) := rfl

instance instIsGameGraphGameAb' (n : ℕ) : IsGameGraph (gameAb' n) :=
  DecisionGraph.instIsGameGraphTruncateGraph' treeGridR (2 * n)

/-- Game-graph $G'_{2n}(\mathbb{N}^2 \rtimes \mathbb{N}^2)$ of ${\rm ab}'_n(p)$. -/
def gameab' (n : ℕ) : GameGraph (gridGridR.LeDepth (2 * n)) :=
  gridGridR.truncateGraph' (2 * n)

lemma gameab'_def (n : ℕ) : gameab' n = gridGridR.truncateGraph' (2 * n) := rfl

instance instIsGameGraphGameab' (n : ℕ) : IsGameGraph (gameab' n) :=
  DecisionGraph.instIsGameGraphTruncateGraph' gridGridR (2 * n)

/-- Probability $P^{\rm AB}_n(p) = \mathbb{P}_p[L^{\rm AB}_{2n}(X^p) = 1]$ that Bob has a winning
strategy in ${\rm AB}_n(p)$ (`\eqref{Pminmax}`). -/
def probAB (n : ℕ) (p : ℝ) : ℝ :=
  (bernoulliHomMeasure (gameAB n).boundary (Set.projIcc 0 1 zero_le_one p)).real
    {x | (gameAB n).booleanFn x = true}

lemma probAB_def (n : ℕ) (p : ℝ) :
    probAB n p =
      (bernoulliHomMeasure (gameAB n).boundary (Set.projIcc 0 1 zero_le_one p)).real
        {x | (gameAB n).booleanFn x = true} := rfl

/-- Probability $P^{\rm Ab}_n(p) = \mathbb{P}_p[L^{\rm Ab}_{2n}(X^p) = 1]$ that Bob has a winning
strategy in ${\rm Ab}_n(p)$. -/
def probAb (n : ℕ) (p : ℝ) : ℝ :=
  (bernoulliHomMeasure (gameAb n).boundary (Set.projIcc 0 1 zero_le_one p)).real
    {x | (gameAb n).booleanFn x = true}

lemma probAb_def (n : ℕ) (p : ℝ) :
    probAb n p =
      (bernoulliHomMeasure (gameAb n).boundary (Set.projIcc 0 1 zero_le_one p)).real
        {x | (gameAb n).booleanFn x = true} := rfl

/-- Probability $P^{\rm aB}_n(p) = \mathbb{P}_p[L^{\rm aB}_{2n}(X^p) = 1]$ that Bob has a winning
strategy in ${\rm aB}_n(p)$. -/
def probaB (n : ℕ) (p : ℝ) : ℝ :=
  (bernoulliHomMeasure (gameaB n).boundary (Set.projIcc 0 1 zero_le_one p)).real
    {x | (gameaB n).booleanFn x = true}

lemma probaB_def (n : ℕ) (p : ℝ) :
    probaB n p =
      (bernoulliHomMeasure (gameaB n).boundary (Set.projIcc 0 1 zero_le_one p)).real
        {x | (gameaB n).booleanFn x = true} := rfl

/-- Probability $P^{\rm ab}_n(p) = \mathbb{P}_p[L^{\rm ab}_{2n}(X^p) = 1]$ that Bob has a winning
strategy in ${\rm ab}_n(p)$. -/
def probab (n : ℕ) (p : ℝ) : ℝ :=
  (bernoulliHomMeasure (gameab n).boundary (Set.projIcc 0 1 zero_le_one p)).real
    {x | (gameab n).booleanFn x = true}

lemma probab_def (n : ℕ) (p : ℝ) :
    probab n p =
      (bernoulliHomMeasure (gameab n).boundary (Set.projIcc 0 1 zero_le_one p)).real
        {x | (gameab n).booleanFn x = true} := rfl

/-- Probability that Alice has a winning strategy in ${\rm Ab}'_n(p)$
(`G'_{2n}(\mathbb{T} \rtimes \mathbb{N}^2)` where Bob moves first). -/
def aliceWinProbAb' (n : ℕ) (p : ℝ) : ℝ :=
  (bernoulliHomMeasure (gameAb' n).boundary (Set.projIcc 0 1 zero_le_one p)).real
    {x | (gameAb' n).booleanFn x = false}

lemma aliceWinProbAb'_def (n : ℕ) (p : ℝ) :
    aliceWinProbAb' n p =
      (bernoulliHomMeasure (gameAb' n).boundary (Set.projIcc 0 1 zero_le_one p)).real
        {x | (gameAb' n).booleanFn x = false} := rfl

/-- Probability that Alice has a winning strategy in ${\rm ab}'_n(p)$
(`G'_{2n}(\mathbb{N}^2 \rtimes \mathbb{N}^2)` where Bob moves first). -/
def aliceWinProbab' (n : ℕ) (p : ℝ) : ℝ :=
  (bernoulliHomMeasure (gameab' n).boundary (Set.projIcc 0 1 zero_le_one p)).real
    {x | (gameab' n).booleanFn x = false}

lemma aliceWinProbab'_def (n : ℕ) (p : ℝ) :
    aliceWinProbab' n p =
      (bernoulliHomMeasure (gameab' n).boundary (Set.projIcc 0 1 zero_le_one p)).real
        {x | (gameab' n).booleanFn x = false} := rfl

end Papers.arxiv_2409_02660
