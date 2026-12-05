module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Shokry, Amr Elmasry, Ayman
   Khalafallah, Amr Aly, "Verifying Shortest Paths in Linear Time", arXiv:2412.06121,
   https://arxiv.org/abs/2412.06121. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.BellmanFord.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Verifying Shortest Paths in Linear Time: Definitions and Algorithm

Core definitions, certification constraints, and the stack-based certifying algorithm
`Certify(G, s, D[v])` from Shokry, Elmasry, Khalafallah, and Aly,
*Verifying Shortest Paths in Linear Time* (`arXiv:2412.06121`,
`main.tex`).

Graphs are represented via adjacency lists `adj : V → List (V × W)` reusing the canonical
`Cslib.Algorithms.Lean.BellmanFord` quiver, `Walk`, `walkWeight`, `NegCycleReachable`, and
`IsShortestDist` infrastructure over any linearly ordered cancellative additive commutative
monoid `W` (including `ℝ`, `ℚ`, and `ℤ`).

## Main definitions

* `Papers.arxiv_2412_06121.Reachable`: vertex reachability from `s` via a directed walk.
* `Papers.arxiv_2412_06121.HasNegativeCycle`: existence of a negative-weight closed walk
  anywhere in the graph (`main.tex:104`, `main.tex:211-214`).
* `Papers.arxiv_2412_06121.Walk.HasArc`: predicate that an arc `(u, v, w)` appears along a walk.
* `Papers.arxiv_2412_06121.IsTightWalk` and `Papers.arxiv_2412_06121.TightReachable`: walks
  and simple paths whose every arc satisfies `D v = D u + w` (`main.tex:156-159`).
* `Papers.arxiv_2412_06121.SatisfiesConstraints`: the four certification constraints
  (Equations (1)–(4), `main.tex:126-170`), with Equation (3) scoped to vertices reachable from `s`.
* `Papers.arxiv_2412_06121.LiteralReachabilityConstraint`: literal unscoped Equation (3)
  (`main.tex:156-159`), recorded for formalization-note comparison.
* `Papers.arxiv_2412_06121.certifyWithCost`, `Papers.arxiv_2412_06121.certify`,
  `Papers.arxiv_2412_06121.certifySteps`: faithful implementation of Algorithm 1
  (`Certify(G, s, D[v])`, `main.tex:174-206`) and its elementary operation count.

## Main results

* `Papers.arxiv_2412_06121.isTightWalk_iff_forall_hasArc`: equivalence between inductive
  tightness and arc-wise tightness.
* `Papers.arxiv_2412_06121.IsTightWalk.eq_add_walkWeight`: telescoping identity along tight walks.
* `Papers.arxiv_2412_06121.tightReachable_iff_exists_walk`: any tight walk can be shortened to
  a simple (vertex-disjoint) tight path.
* `Papers.arxiv_2412_06121.scanEdges_spec` and `Papers.arxiv_2412_06121.checkUnreachable_spec`:
  exact functional and step-count specifications of Algorithm 1's inner and final loops.
-/

public section

namespace Papers.arxiv_2412_06121

open Cslib.Algorithms.Lean.BellmanFord

variable {V : Type*} {W : Type*}

/-! ### Reachability, negative cycles, and walk arcs -/

/-- Vertex `v` is reachable from `s` in `adj` if there exists a directed walk from `s` to `v`. -/
def Reachable (adj : V → List (V × W)) (s v : V) : Prop :=
  Nonempty (Walk adj s v)

/-- Characterization of `Reachable` as nonemptiness of `Walk adj s v`. -/
theorem reachable_iff_nonempty_walk {adj : V → List (V × W)} {s v : V} :
    Reachable adj s v ↔ Nonempty (Walk adj s v) := by
  rfl

/-- Any walk from `s` to `v` witnesses `Reachable adj s v`. -/
theorem Reachable.of_walk {adj : V → List (V × W)} {s v : V} (p : Walk adj s v) :
    Reachable adj s v :=
  ⟨p⟩

/-- Every vertex is reachable from itself via the empty walk. -/
theorem Reachable.refl (adj : V → List (V × W)) (s : V) : Reachable adj s s :=
  ⟨Quiver.Path.nil⟩

/-- Extending a reachable vertex along an outgoing arc preserves reachability. -/
theorem Reachable.snoc {adj : V → List (V × W)} {s u v : V} {w : W}
    (h : Reachable adj s u) (huv : (v, w) ∈ adj u) : Reachable adj s v :=
  let ⟨p⟩ := h
  ⟨p.snoc huv⟩

/-- Reachability is transitive via walk composition. -/
theorem Reachable.trans {adj : V → List (V × W)} {s u v : V}
    (h₁ : Reachable adj s u) (h₂ : Reachable adj u v) : Reachable adj s v :=
  let ⟨p⟩ := h₁
  let ⟨q⟩ := h₂
  ⟨p.comp q⟩

/-- The graph `adj` contains a closed walk of strictly negative total weight (`main.tex:104`,
Lemma 1 at `main.tex:211-214`). -/
def HasNegativeCycle [AddMonoid W] [Preorder W] (adj : V → List (V × W)) : Prop :=
  ∃ v : V, ∃ c : Walk adj v v, walkWeight c < 0

/-- Characterization of `HasNegativeCycle` via existence of a negative-weight closed walk. -/
theorem hasNegativeCycle_iff [AddMonoid W] [Preorder W] {adj : V → List (V × W)} :
    HasNegativeCycle adj ↔ ∃ v : V, ∃ c : Walk adj v v, walkWeight c < 0 := by
  rfl

/-- A negative cycle reachable from `s` is in particular a negative cycle in the graph. -/
theorem negCycleReachable_implies_hasNegativeCycle [AddMonoid W] [Preorder W]
    {adj : V → List (V × W)} {s : V} (h : NegCycleReachable adj s) :
    HasNegativeCycle adj :=
  let ⟨v, _, c, hc⟩ := h
  ⟨v, c, hc⟩

/-- The directed arc `(u, v)` with weight `w` appears along the walk `p`. -/
def Walk.HasArc {adj : V → List (V × W)} {a : V} :
    ∀ {b : V}, Walk adj a b → V → V → W → Prop
  | _, .nil, _, _, _ => False
  | _, @Quiver.Path.cons _ _ _ x y p e, u, v, w =>
    Walk.HasArc p u v w ∨ (u = x ∧ v = y ∧ w = e.1)

/-- The empty walk contains no arcs. -/
@[simp]
theorem Walk.hasArc_nil {adj : V → List (V × W)} {a u v : V} {w : W} :
    Walk.HasArc (Quiver.Path.nil : Walk adj a a) u v w ↔ False := by
  rfl

/-- Arcs appearing on `p.snoc h` are either arcs of `p` or the appended arc. -/
theorem Walk.hasArc_snoc {adj : V → List (V × W)} {a x y u v : V} {w₀ w : W}
    (p : Walk adj a x) (h : (y, w₀) ∈ adj x) :
    Walk.HasArc (p.snoc h) u v w ↔ Walk.HasArc p u v w ∨ (u = x ∧ v = y ∧ w = w₀) := by
  rfl

/-- Arcs appearing on a composite walk `p.comp q` are those of `p` or `q`. -/
theorem Walk.hasArc_comp {adj : V → List (V × W)} {a b c u v : V} {w : W}
    (p : Walk adj a b) (q : Walk adj b c) :
    Walk.HasArc (p.comp q) u v w ↔ Walk.HasArc p u v w ∨ Walk.HasArc q u v w := by
  induction q using Walk.induction with
  | nil => simp [Quiver.Path.comp]
  | snoc q h ih =>
    change Walk.HasArc (Walk.snoc (p.comp q) h) u v w ↔ _
    rw [Walk.hasArc_snoc, Walk.hasArc_snoc, ih, or_assoc]

/-- Every arc appearing on a walk belongs to the graph's adjacency lists. -/
theorem Walk.HasArc.mem_adj {adj : V → List (V × W)} {a b u v : V} {w : W}
    {p : Walk adj a b} (h : Walk.HasArc p u v w) : (v, w) ∈ adj u := by
  induction p using Walk.induction with
  | nil => exact False.elim ((Walk.hasArc_nil).1 h)
  | snoc p hxy ih =>
    rcases (Walk.hasArc_snoc p hxy).1 h with hp | ⟨rfl, rfl, rfl⟩
    · exact ih hp
    · exact hxy

/-- Both endpoints of every arc appearing on a walk belong to its vertex support. -/
theorem Walk.HasArc.mem_support {adj : V → List (V × W)} {a b u v : V} {w : W}
    {p : Walk adj a b} (h : Walk.HasArc p u v w) : u ∈ p.support ∧ v ∈ p.support := by
  induction p using Walk.induction with
  | nil => exact False.elim ((Walk.hasArc_nil).1 h)
  | snoc p hxy ih =>
    rw [Walk.support_snoc, List.concat_eq_append]
    rcases (Walk.hasArc_snoc p hxy).1 h with hp | ⟨rfl, rfl, rfl⟩
    · obtain ⟨hu, hv⟩ := ih hp
      exact ⟨List.mem_append_left _ hu, List.mem_append_left _ hv⟩
    · have htail : u ∈ p.support := by
        rw [← Walk.dropLast_support_append p]
        exact List.mem_append_right _ List.mem_cons_self
      exact ⟨List.mem_append_left _ htail, List.mem_append_right _ List.mem_cons_self⟩

/-! ### Tight walks and the four certification constraints -/

/-- Every arc `(x, y)` of weight `w` along the walk `p` satisfies the tightness equation
`D y = D x + w` (Equation (3), `main.tex:156-159`). -/
def IsTightWalk [AddMonoid W] (adj : V → List (V × W)) (D : V → WithTop W) {a : V} :
    ∀ {b : V}, Walk adj a b → Prop
  | _, .nil => True
  | _, @Quiver.Path.cons _ _ _ x y p e => IsTightWalk adj D p ∧ D y = D x + e.1

/-- The empty walk is vacuously tight. -/
@[simp]
theorem isTightWalk_nil [AddMonoid W] (adj : V → List (V × W)) (D : V → WithTop W) (a : V) :
    IsTightWalk adj D (Quiver.Path.nil : Walk adj a a) := by
  trivial

/-- Extending a walk by one arc preserves tightness iff the prefix and the new arc are tight. -/
theorem isTightWalk_snoc [AddMonoid W] {adj : V → List (V × W)} {D : V → WithTop W}
    {a x y : V} {w : W} (p : Walk adj a x) (h : (y, w) ∈ adj x) :
    IsTightWalk adj D (p.snoc h) ↔ IsTightWalk adj D p ∧ D y = D x + w := by
  rfl

/-- A composite walk is tight iff both segments are tight. -/
theorem isTightWalk_comp [AddMonoid W] {adj : V → List (V × W)} {D : V → WithTop W}
    {a b c : V} (p : Walk adj a b) (q : Walk adj b c) :
    IsTightWalk adj D (p.comp q) ↔ IsTightWalk adj D p ∧ IsTightWalk adj D q := by
  induction q using Walk.induction with
  | nil => simp [Quiver.Path.comp]
  | snoc q h ih =>
    change IsTightWalk adj D (Walk.snoc (p.comp q) h) ↔ _
    rw [isTightWalk_snoc, isTightWalk_snoc, ih, and_assoc]

/-- A walk is tight if and only if every arc appearing on it satisfies `D v = D u + w`. -/
theorem isTightWalk_iff_forall_hasArc [AddMonoid W] {adj : V → List (V × W)} {D : V → WithTop W}
    {a b : V} (p : Walk adj a b) :
    IsTightWalk adj D p ↔ ∀ u v w, Walk.HasArc p u v w → D v = D u + w := by
  induction p using Walk.induction with
  | nil => simp [Walk.hasArc_nil]
  | snoc p h ih =>
    rw [isTightWalk_snoc, ih]
    constructor
    · rintro ⟨hp, hxy⟩ u v w ha
      rcases (Walk.hasArc_snoc p h).1 ha with hpa | ⟨rfl, rfl, rfl⟩
      · exact hp u v w hpa
      · exact hxy
    · intro hall
      refine ⟨fun u v w ha => hall u v w ((Walk.hasArc_snoc p h).2 (Or.inl ha)), ?_⟩
      exact hall _ _ _ ((Walk.hasArc_snoc p h).2 (Or.inr ⟨rfl, rfl, rfl⟩))

/-- Along any tight walk `p` from `a` to `b`, `D b = D a + walkWeight p`. -/
theorem IsTightWalk.eq_add_walkWeight [AddMonoid W] {adj : V → List (V × W)} {D : V → WithTop W}
    {a b : V} {p : Walk adj a b} (hp : IsTightWalk adj D p) :
    D b = D a + walkWeight p := by
  induction p using Walk.induction with
  | nil => simp [walkWeight_nil]
  | snoc p h ih =>
    obtain ⟨hp', hxy⟩ := (isTightWalk_snoc p h).1 hp
    rw [walkWeight_snoc, WithTop.coe_add, ← add_assoc, ← ih hp', hxy]

/-- Any tight walk can be shortened to a simple (vertex-disjoint) tight path with the same
endpoints. -/
theorem IsTightWalk.exists_nodup [AddMonoid W] {adj : V → List (V × W)} {D : V → WithTop W}
    {a b : V} {p : Walk adj a b} (hp : IsTightWalk adj D p) :
    ∃ q : Walk adj a b, q.support.Nodup ∧ IsTightWalk adj D q := by
  induction p using Walk.induction with
  | nil =>
    exact ⟨.nil, by rw [Walk.support_nil]; exact List.nodup_singleton _, isTightWalk_nil adj D a⟩
  | @snoc x y w p h ih =>
    obtain ⟨hp', hxy⟩ := (isTightWalk_snoc p h).1 hp
    obtain ⟨q, hq_nodup, hq_tight⟩ := ih hp'
    classical
    by_cases hy : y ∈ q.support
    · obtain ⟨q₁, q₂, rfl⟩ := Walk.exists_eq_comp_of_mem_support q hy
      refine ⟨q₁, ?_, ((isTightWalk_comp q₁ q₂).1 hq_tight).1⟩
      rw [Walk.support_comp] at hq_nodup
      refine hq_nodup.sublist ?_
      rw [← Walk.dropLast_support_append q₁]
      exact List.Sublist.append (by rw [Walk.dropLast_support_append])
        (List.singleton_sublist.2 (Walk.start_mem_support q₂))
    · refine ⟨q.snoc h, ?_, (isTightWalk_snoc q h).2 ⟨hq_tight, hxy⟩⟩
      rw [Walk.support_snoc]
      exact hq_nodup.concat hy

/-- Vertex `v` is reachable from `s` via a simple tight path (Equation (3), `main.tex:156-159`). -/
def TightReachable [AddMonoid W] (adj : V → List (V × W)) (D : V → WithTop W) (s v : V) : Prop :=
  ∃ p : Walk adj s v, p.support.Nodup ∧ IsTightWalk adj D p

/-- Characterization of `TightReachable` via existence of a simple tight path. -/
theorem tightReachable_iff [AddMonoid W] {adj : V → List (V × W)}
    {D : V → WithTop W} {s v : V} :
    TightReachable adj D s v ↔ ∃ p : Walk adj s v, p.support.Nodup ∧ IsTightWalk adj D p := by
  rfl

/-- `TightReachable` is equivalent to the existence of any (not necessarily simple) tight walk. -/
theorem tightReachable_iff_exists_walk [AddMonoid W] {adj : V → List (V × W)}
    {D : V → WithTop W} {s v : V} :
    TightReachable adj D s v ↔ ∃ p : Walk adj s v, IsTightWalk adj D p :=
  ⟨fun ⟨p, _, hp⟩ => ⟨p, hp⟩, fun ⟨_, hp⟩ => hp.exists_nodup⟩

/-- Every vertex is tight-reachable from itself via the empty path. -/
theorem TightReachable.refl [AddMonoid W] (adj : V → List (V × W)) (D : V → WithTop W) (s : V) :
    TightReachable adj D s s :=
  ⟨.nil, by rw [Walk.support_nil]; exact List.nodup_singleton _, isTightWalk_nil adj D s⟩

/-- Tight reachability is preserved by traversing a tight arc. -/
theorem TightReachable.snoc [AddMonoid W] {adj : V → List (V × W)} {D : V → WithTop W}
    {s u v : V} {w : W} (hu : TightReachable adj D s u) (huv : (v, w) ∈ adj u)
    (htight : D v = D u + w) : TightReachable adj D s v := by
  obtain ⟨p, _, hp⟩ := hu
  exact tightReachable_iff_exists_walk.2 ⟨p.snoc huv, (isTightWalk_snoc p huv).2 ⟨hp, htight⟩⟩

/-- Tight reachability implies ordinary reachability. -/
theorem TightReachable.reachable [AddMonoid W] {adj : V → List (V × W)} {D : V → WithTop W}
    {s v : V} (h : TightReachable adj D s v) : Reachable adj s v :=
  let ⟨p, _, _⟩ := h
  ⟨p⟩

/-- The four certification constraints (Equations (1)–(4) of `main.tex:126-170`), with
Equation (3) scoped to vertices reachable from `s` (matching Algorithm 1 and the proof of
Lemma 2 at `main.tex:234`). -/
structure SatisfiesConstraints [AddMonoid W] [Preorder W]
    (adj : V → List (V × W)) (s : V) (D : V → WithTop W) : Prop where
  /-- Equation (1) (`\label{start_ct}`, `main.tex:126-128`): `D[s] = 0`. -/
  start : D s = 0
  /-- Equation (2) (`\label{relax_ct}`, `main.tex:139-141`): `D[v] ≤ D[u] + l(u, v)` on all arcs. -/
  relax : ∀ u v w, (v, w) ∈ adj u → D v ≤ D u + w
  /-- Equation (3) (`\label{reachability_ct}`, `main.tex:156-159`), scoped to vertices reachable
  from `s`: every reachable vertex has a simple tight path from `s`. -/
  tight_reach : ∀ v, Reachable adj s v → TightReachable adj D s v
  /-- Equation (4) (`\label{unreachable}`, `main.tex:168-170`): every vertex not reachable from
  `s` has `D[v] = ∞`. -/
  unreachable_top : ∀ v, ¬ Reachable adj s v → D v = ⊤

/-- The literal unscoped reading of Equation (3) (`\label{reachability_ct}`, `main.tex:156-159`),
quantifying over all vertices `x ∈ V` without restricting to vertices reachable from `s`. -/
def LiteralReachabilityConstraint [AddMonoid W]
    (adj : V → List (V × W)) (s : V) (D : V → WithTop W) : Prop :=
  ∀ x : V, TightReachable adj D s x

/-- Characterization of `LiteralReachabilityConstraint` by universal tight reachability. -/
theorem literalReachabilityConstraint_iff [AddMonoid W] {adj : V → List (V × W)}
    {s : V} {D : V → WithTop W} :
    LiteralReachabilityConstraint adj s D ↔ ∀ x : V, TightReachable adj D s x := by
  rfl

/-! ### Algorithm 1: `Certify(G, s, D[v])` (`main.tex:174-206`) -/

section CheckUnreachable

variable [DecidableEq V] [LinearOrder W]

/-- Final `for` loop of Algorithm 1 (`main.tex:198-202`): verifies that every vertex `v ∈ vs`
not marked reachable has `D[v] = ∞`, counting each vertex check. -/
def checkUnreachable (D : V → WithTop W) (reachable : Finset V) :
    List V → ℕ → Bool × ℕ
  | [], steps => (true, steps)
  | v :: rest, steps =>
    if v ∉ reachable ∧ D v ≠ ⊤ then
      (false, steps + 1)
    else
      checkUnreachable D reachable rest (steps + 1)

/-- `checkUnreachable` accepts an empty vertex list without adding steps. -/
@[simp]
theorem checkUnreachable_nil (D : V → WithTop W) (reachable : Finset V) (steps : ℕ) :
    checkUnreachable D reachable [] steps = (true, steps) := by
  rfl

/-- Specification of `checkUnreachable`: returns `true` iff every unmarked vertex in `vs` has
`D[v] = ⊤`, and performs at most `vs.length` checks. -/
theorem checkUnreachable_spec (D : V → WithTop W) (reachable : Finset V) (vs : List V)
    (steps : ℕ) :
    ((checkUnreachable D reachable vs steps).1 = true ↔
      ∀ v ∈ vs, v ∉ reachable → D v = ⊤) ∧
    (checkUnreachable D reachable vs steps).2 ≤ steps + vs.length := by
  induction vs generalizing steps with
  | nil => simp [checkUnreachable]
  | cons v rest ih =>
    unfold checkUnreachable
    split_ifs with h
    · refine ⟨?_, by simp⟩
      constructor
      · intro hfalse; simp at hfalse
      · intro hall
        exact absurd (hall v List.mem_cons_self h.1) h.2
    · obtain ⟨hiff, hle⟩ := ih (steps + 1)
      refine ⟨?_, by simp only [List.length_cons]; omega⟩
      rw [hiff]
      constructor
      · intro hall x hx hxnot
        rcases List.mem_cons.1 hx with rfl | hxrest
        · by_contra hne
          exact h ⟨hxnot, hne⟩
        · exact hall x hxrest hxnot
      · intro hall x hx hxnot
        exact hall x (List.mem_cons_of_mem v hx) hxnot

end CheckUnreachable

section Algorithm

variable [DecidableEq V] [AddCommMonoid W] [LinearOrder W]

/-- Inner `for` loop of Algorithm 1 (`main.tex:186-195`): scans outgoing arcs `(v, w)` of vertex
`u`, returning `none` if any arc violates `D[v] ≤ D[u] + l(u, v)`, or `some (stack', reachable')`
after marking and pushing each previously unmarked tight neighbor `v`. Also returns the updated
elementary operation counter. -/
def scanEdges (D : V → WithTop W) (u : V) :
    List (V × W) → List V → Finset V → ℕ → Option (List V × Finset V) × ℕ
  | [], stack, reachable, steps => (some (stack, reachable), steps)
  | (v, w) :: rest, stack, reachable, steps =>
    let steps' := steps + 1
    if D u + w < D v then
      (none, steps')
    else if v ∉ reachable ∧ D v = D u + w then
      scanEdges D u rest (v :: stack) (insert v reachable) steps'
    else
      scanEdges D u rest stack reachable steps'

/-- `scanEdges` leaves state and step count unchanged on an empty adjacency list. -/
@[simp]
theorem scanEdges_nil (D : V → WithTop W) (u : V) (stack : List V) (reachable : Finset V)
    (steps : ℕ) :
    scanEdges D u [] stack reachable steps = (some (stack, reachable), steps) := by
  rfl

/-- One arc step of `scanEdges`. -/
theorem scanEdges_cons (D : V → WithTop W) (u v : V) (w : W) (rest : List (V × W))
    (stack : List V) (reachable : Finset V) (steps : ℕ) :
    scanEdges D u ((v, w) :: rest) stack reachable steps =
      if D u + w < D v then
        (none, steps + 1)
      else if v ∉ reachable ∧ D v = D u + w then
        scanEdges D u rest (v :: stack) (insert v reachable) (steps + 1)
      else
        scanEdges D u rest stack reachable (steps + 1) := by
  rfl

/-- The state result of `scanEdges` is independent of the initial step counter. -/
theorem scanEdges_fst_step_indep (D : V → WithTop W) (u : V) (es : List (V × W)) :
    ∀ (stack : List V) (reachable : Finset V) (s₁ s₂ : ℕ),
      (scanEdges D u es stack reachable s₁).1 = (scanEdges D u es stack reachable s₂).1 := by
  induction es with
  | nil => intros; rfl
  | cons e rest ih =>
    rcases e with ⟨v, w⟩
    intro stack reachable s₁ s₂
    rw [scanEdges_cons, scanEdges_cons]
    split_ifs <;> first | rfl | exact ih _ _ _ _

/-- `while` loop of Algorithm 1 (`main.tex:184-196`): repeatedly pops a vertex `u` from `stack`
and scans `adj u` via `scanEdges`. Fuel is initialized to `vs.length`; as proved in
`Correctness.lean`, fuel is never exhausted when `∀ v, v ∈ vs`. Also accumulates the count of
stack pops and arc inspections. -/
def dfsLoop (adj : V → List (V × W)) (D : V → WithTop W) :
    ℕ → List V → Finset V → ℕ → Option (Finset V) × ℕ
  | _, [], reachable, steps => (some reachable, steps)
  | 0, _ :: _, _, steps => (none, steps)
  | fuel + 1, u :: stack, reachable, steps =>
    match scanEdges D u (adj u) stack reachable (steps + 1) with
    | (none, steps') => (none, steps')
    | (some (stack', reachable'), steps') =>
      dfsLoop adj D fuel stack' reachable' steps'

/-- `dfsLoop` terminates immediately when the stack is empty. -/
@[simp]
theorem dfsLoop_nil (adj : V → List (V × W)) (D : V → WithTop W) (fuel : ℕ)
    (reachable : Finset V) (steps : ℕ) :
    dfsLoop adj D fuel [] reachable steps = (some reachable, steps) := by
  cases fuel <;> rfl

/-- One pop step of `dfsLoop` with nonzero fuel. -/
theorem dfsLoop_cons_succ (adj : V → List (V × W)) (D : V → WithTop W) (fuel : ℕ)
    (u : V) (stack : List V) (reachable : Finset V) (steps : ℕ) :
    dfsLoop adj D (fuel + 1) (u :: stack) reachable steps =
      match scanEdges D u (adj u) stack reachable (steps + 1) with
      | (none, steps') => (none, steps')
      | (some (stack', reachable'), steps') =>
        dfsLoop adj D fuel stack' reachable' steps' := by
  rfl

/-- The state result of `dfsLoop` is independent of the initial step counter. -/
theorem dfsLoop_fst_step_indep (adj : V → List (V × W)) (D : V → WithTop W) :
    ∀ (fuel : ℕ) (stack : List V) (reachable : Finset V) (s₁ s₂ : ℕ),
      (dfsLoop adj D fuel stack reachable s₁).1 = (dfsLoop adj D fuel stack reachable s₂).1
  | 0, [], _, _, _ => by simp [dfsLoop_nil]
  | 0, _ :: _, _, _, _ => by rfl
  | fuel + 1, [], _, _, _ => by simp [dfsLoop_nil]
  | fuel + 1, u :: stack, reachable, s₁, s₂ => by
    rw [dfsLoop_cons_succ, dfsLoop_cons_succ]
    have h1 := scanEdges_fst_step_indep D u (adj u) stack reachable (s₁ + 1) (s₂ + 1)
    cases hA : scanEdges D u (adj u) stack reachable (s₁ + 1) with
    | mk oA tA =>
      cases hB : scanEdges D u (adj u) stack reachable (s₂ + 1) with
      | mk oB tB =>
        rw [hA, hB] at h1
        dsimp only at h1 ⊢
        subst h1
        cases oA with
        | none => rfl
        | some p => exact dfsLoop_fst_step_indep adj D fuel p.1 p.2 tA tB

/-- Algorithm 1 (`Certify(G, s, D[v])`, `main.tex:174-206`) returning both its
acceptance decision (`Bool`) and its exact elementary operation count (`ℕ`: source check, stack
pops, arc scans, and final unreachability checks). -/
def certifyWithCost (adj : V → List (V × W)) (vs : List V) (s : V)
    (D : V → WithTop W) : Bool × ℕ :=
  if D s ≠ 0 then
    (false, 1)
  else
    match dfsLoop adj D vs.length [s] {s} 1 with
    | (none, steps) => (false, steps)
    | (some reachable, steps) => checkUnreachable D reachable vs steps

/-- Boolean decision returned by Algorithm 1 (`Certify(G, s, D[v])`, `main.tex:174-206`). -/
def certify (adj : V → List (V × W)) (vs : List V) (s : V) (D : V → WithTop W) : Bool :=
  (certifyWithCost adj vs s D).1

/-- Elementary operation count incurred by Algorithm 1 (`Certify(G, s, D[v])`,
`main.tex:174-206`). -/
def certifySteps (adj : V → List (V × W)) (vs : List V) (s : V) (D : V → WithTop W) : ℕ :=
  (certifyWithCost adj vs s D).2

/-- First projection of `certifyWithCost` is `certify`. -/
theorem certifyWithCost_fst (adj : V → List (V × W)) (vs : List V) (s : V)
    (D : V → WithTop W) : (certifyWithCost adj vs s D).1 = certify adj vs s D := by
  rfl

/-- Second projection of `certifyWithCost` is `certifySteps`. -/
theorem certifyWithCost_snd (adj : V → List (V × W)) (vs : List V) (s : V)
    (D : V → WithTop W) : (certifyWithCost adj vs s D).2 = certifySteps adj vs s D := by
  rfl

/-- Unfolding `certifyWithCost` when `D s = 0`. -/
theorem certifyWithCost_of_start_eq_zero {adj : V → List (V × W)} {vs : List V} {s : V}
    {D : V → WithTop W} (h : D s = 0) :
    certifyWithCost adj vs s D =
      match dfsLoop adj D vs.length [s] {s} 1 with
      | (none, steps) => (false, steps)
      | (some reachable, steps) => checkUnreachable D reachable vs steps := by
  unfold certifyWithCost
  simp only [h, ne_eq, not_true_eq_false, ↓reduceIte]
  cases dfsLoop adj D vs.length [s] {s} 1 with
  | mk o steps => cases o <;> rfl

/-- Unfolding `certify` when `D s ≠ 0` (lines 178–180 of `main.tex`). -/
theorem certify_eq_false_of_start_ne_zero {adj : V → List (V × W)} {vs : List V} {s : V}
    {D : V → WithTop W} (h : D s ≠ 0) : certify adj vs s D = false := by
  simp [certify, certifyWithCost, h]

/-- Unfolding `certifySteps` when `D s ≠ 0`. -/
theorem certifySteps_of_start_ne_zero {adj : V → List (V × W)} {vs : List V} {s : V}
    {D : V → WithTop W} (h : D s ≠ 0) : certifySteps adj vs s D = 1 := by
  simp [certifySteps, certifyWithCost, h]

/-- Semantic characterization of `scanEdges` on a list of outgoing arcs from `u`. -/
theorem scanEdges_spec (D : V → WithTop W) (u : V) (es : List (V × W)) :
    ∀ (stack : List V) (reachable : Finset V) (steps : ℕ),
      (scanEdges D u es stack reachable steps).2 ≤ steps + es.length ∧
      match (scanEdges D u es stack reachable steps).1 with
      | none => ∃ v w, (v, w) ∈ es ∧ D u + w < D v
      | some (stack', reachable') =>
        (∀ v w, (v, w) ∈ es → D v ≤ D u + w) ∧
        reachable ⊆ reachable' ∧
        (∀ v ∈ reachable', v ∈ reachable ∨ ∃ w, (v, w) ∈ es ∧ D v = D u + w) ∧
        (∀ v w, (v, w) ∈ es → D v = D u + w → v ∈ reachable') ∧
        (∀ x, x ∈ stack' ↔ x ∈ stack ∨ (x ∈ reachable' ∧ x ∉ reachable)) ∧
        ((∀ x ∈ stack, x ∈ reachable) →
          stack'.length + reachable.card = stack.length + reachable'.card ∧
          (stack.Nodup → stack'.Nodup)) := by
  induction es with
  | nil =>
    intro stack reachable steps
    unfold scanEdges
    dsimp only
    refine ⟨by simp, by simp, Finset.Subset.rfl, fun _ hv => Or.inl hv, by simp, ?_, ?_⟩
    · intro x
      simp
    · intro _
      exact ⟨rfl, id⟩
  | cons e rest ih =>
    rcases e with ⟨v, w⟩
    intro stack reachable steps
    unfold scanEdges
    dsimp only
    split_ifs with hlt htight
    · refine ⟨by simp only [List.length_cons]; omega, ⟨v, w, List.mem_cons_self, hlt⟩⟩
    · obtain ⟨hsteps, hrest⟩ := ih (v :: stack) (insert v reachable) (steps + 1)
      refine ⟨by simp only [List.length_cons]; omega, ?_⟩
      cases hres : (scanEdges D u rest (v :: stack) (insert v reachable) (steps + 1)).1 with
      | none =>
        rw [hres] at hrest
        obtain ⟨v', w', hmem, hlt'⟩ := hrest
        exact ⟨v', w', List.mem_cons_of_mem _ hmem, hlt'⟩
      | some p =>
        rcases p with ⟨stack', reachable'⟩
        rw [hres] at hrest
        obtain ⟨hrelax, hsub, hmem_r, htight_r, hmem_s, hcard⟩ := hrest
        refine ⟨?_, (Finset.subset_insert v reachable).trans hsub, ?_, ?_, ?_, ?_⟩
        · intro v' w' hmem
          rcases List.mem_cons.1 hmem with heq | hmem'
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact not_lt.1 hlt
          · exact hrelax v' w' hmem'
        · intro x hx
          rcases hmem_r x hx with hxins | ⟨w', hmem', heq⟩
          · rcases Finset.mem_insert.1 hxins with rfl | hxr
            · exact Or.inr ⟨w, List.mem_cons_self, htight.2⟩
            · exact Or.inl hxr
          · exact Or.inr ⟨w', List.mem_cons_of_mem _ hmem', heq⟩
        · intro v' w' hmem heq
          rcases List.mem_cons.1 hmem with heq' | hmem'
          · rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩
            exact hsub (Finset.mem_insert_self v' reachable)
          · exact htight_r v' w' hmem' heq
        · intro x
          rw [hmem_s x, List.mem_cons, Finset.mem_insert]
          constructor
          · rintro ((rfl | hxs) | ⟨hxr', hxnot⟩)
            · exact Or.inr ⟨hsub (Finset.mem_insert_self x reachable), htight.1⟩
            · exact Or.inl hxs
            · exact Or.inr ⟨hxr', fun hxr => hxnot (Or.inr hxr)⟩
          · rintro (hxs | ⟨hxr', hxnot⟩)
            · exact Or.inl (Or.inr hxs)
            · by_cases hxv : x = v
              · exact Or.inl (Or.inl hxv)
              · exact Or.inr ⟨hxr', fun h => h.elim hxv hxnot⟩
        · intro hstack_sub
          have hstack_sub' : ∀ x ∈ v :: stack, x ∈ insert v reachable := by
            intro x hx
            rcases List.mem_cons.1 hx with rfl | hxs
            · exact Finset.mem_insert_self x reachable
            · exact Finset.mem_insert_of_mem (hstack_sub x hxs)
          obtain ⟨hlen, hnodup⟩ := hcard hstack_sub'
          have hcard_ins : (insert v reachable).card = reachable.card + 1 :=
            Finset.card_insert_of_notMem htight.1
          refine ⟨?_, ?_⟩
          · simp only [List.length_cons, hcard_ins] at hlen
            omega
          · intro hnd
            exact hnodup (List.nodup_cons.2 ⟨fun hvs => htight.1 (hstack_sub v hvs), hnd⟩)
    · obtain ⟨hsteps, hrest⟩ := ih stack reachable (steps + 1)
      refine ⟨by simp only [List.length_cons]; omega, ?_⟩
      cases hres : (scanEdges D u rest stack reachable (steps + 1)).1 with
      | none =>
        rw [hres] at hrest
        obtain ⟨v', w', hmem, hlt'⟩ := hrest
        exact ⟨v', w', List.mem_cons_of_mem _ hmem, hlt'⟩
      | some p =>
        rcases p with ⟨stack', reachable'⟩
        rw [hres] at hrest
        obtain ⟨hrelax, hsub, hmem_r, htight_r, hmem_s, hcard⟩ := hrest
        refine ⟨?_, hsub, ?_, ?_, hmem_s, hcard⟩
        · intro v' w' hmem
          rcases List.mem_cons.1 hmem with heq | hmem'
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact not_lt.1 hlt
          · exact hrelax v' w' hmem'
        · intro x hx
          rcases hmem_r x hx with hxr | ⟨w', hmem', heq⟩
          · exact Or.inl hxr
          · exact Or.inr ⟨w', List.mem_cons_of_mem _ hmem', heq⟩
        · intro v' w' hmem heq
          rcases List.mem_cons.1 hmem with heq' | hmem'
          · rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩
            have hvr : v' ∈ reachable := by
              by_contra hnot
              exact htight ⟨hnot, heq⟩
            exact hsub hvr
          · exact htight_r v' w' hmem' heq

end Algorithm

end Papers.arxiv_2412_06121
