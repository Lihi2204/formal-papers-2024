module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Van-Giang Trinh, Belaid Benhamou, "Static
   Analysis of Logic Programs via Boolean Networks", arXiv:2407.09015,
   https://arxiv.org/abs/2407.09015. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sublists
import Mathlib.Logic.Relation

/-!
# Signed Directed Graphs

This module defines signed directed graphs on Mathlib's `Digraph`, together with signed walks,
simple cycles, positive and negative cycles, strong connectivity, sign-definiteness, positive
feedback vertex sets (PFVS), source strongly connected components, and the balance partition
theorem for strongly connected signed digraphs without negative cycles.

## Main definitions

* `Papers.arxiv_2407_09015.Sign`: arc signs (`pos` for $\oplus$, `neg` for $\ominus$).
* `Papers.arxiv_2407_09015.SignedDigraph`: signed directed graph built from two `Digraph`s.
* `Papers.arxiv_2407_09015.SignedDigraph.SignedWalk`: directed walks carrying arc signs.
* `Papers.arxiv_2407_09015.SignedDigraph.IsSimpleCycle`, `HasCycle`, `HasPosCycle`,
  `HasNegCycle`, `HasNegArcCycle`, `PosHasCycle`: cycle predicates.
* `Papers.arxiv_2407_09015.SignedDigraph.IsStronglyConnected`, `IsSignDefinite`,
  `IsCycleGraph`, `IsPosCycleGraph`, `IsNegCycleGraph`, `IsPFVS`.

## Main results

* `Papers.arxiv_2407_09015.SignedDigraph.lemma_sign_definite_graph_scc`:
  Lemma `lemma:sign-definite-graph-scc` of `arXiv:2407.09015`.
* `Papers.arxiv_2407_09015.SignedDigraph.exists_balance_partition`:
  Harary / Akutsu et al. (2012) balance bipartition of strongly connected signed digraphs with
  no negative cycle.
* `Papers.arxiv_2407_09015.SignedDigraph.exists_source_scc`:
  existence of a source strongly connected component in a finite nonempty signed digraph.
-/

public section

namespace Papers.arxiv_2407_09015

/-- Sign of an arc in a signed directed graph: positive ($\oplus$) or negative ($\ominus$). -/
inductive Sign : Type
  | pos : Sign
  | neg : Sign
  deriving DecidableEq, Repr, Inhabited

namespace Sign

/-- Product of two signs ($\oplus \cdot \oplus = \ominus \cdot \ominus = \oplus$,
$\oplus \cdot \ominus = \ominus \cdot \oplus = \ominus$). -/
@[expose] def mul : Sign → Sign → Sign
  | .pos, s => s
  | .neg, .pos => .neg
  | .neg, .neg => .pos

/-- Flipping a sign ($\oplus \leftrightarrow \ominus$). -/
@[expose] def flip : Sign → Sign
  | .pos => .neg
  | .neg => .pos

/-- Whether a sign is negative ($\ominus$). -/
@[expose] def isNeg : Sign → Bool
  | .pos => false
  | .neg => true

/-- Sign determined by a Boolean (`false` gives `.pos`, `true` gives `.neg`). -/
@[expose] def ofBool : Bool → Sign
  | false => .pos
  | true => .neg

@[simp] theorem mul_pos (s : Sign) : s.mul .pos = s := by cases s <;> rfl
@[simp] theorem pos_mul (s : Sign) : Sign.pos.mul s = s := by cases s <;> rfl
@[simp] theorem mul_neg (s : Sign) : s.mul .neg = s.flip := by cases s <;> rfl
@[simp] theorem neg_mul (s : Sign) : Sign.neg.mul s = s.flip := by cases s <;> rfl
@[simp] theorem mul_self (s : Sign) : s.mul s = .pos := by cases s <;> rfl
@[simp] theorem flip_flip (s : Sign) : s.flip.flip = s := by cases s <;> rfl

theorem mul_comm (a b : Sign) : a.mul b = b.mul a := by cases a <;> cases b <;> rfl
theorem mul_assoc (a b c : Sign) : (a.mul b).mul c = a.mul (b.mul c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem flip_ne (s : Sign) : s.flip ≠ s := by cases s <;> decide

theorem mul_eq_neg_iff (a b : Sign) :
    a.mul b = .neg ↔ (a = .neg ∧ b = .pos) ∨ (a = .pos ∧ b = .neg) := by
  cases a <;> cases b <;> decide

theorem mul_eq_pos_iff (a b : Sign) : a.mul b = .pos ↔ a = b := by
  cases a <;> cases b <;> decide

@[simp] theorem isNeg_pos : Sign.pos.isNeg = false := rfl

@[simp] theorem isNeg_neg : Sign.neg.isNeg = true := rfl

@[simp] theorem isNeg_mul (a b : Sign) : (a.mul b).isNeg = xor a.isNeg b.isNeg := by
  cases a <;> cases b <;> rfl

@[simp] theorem isNeg_ofBool (b : Bool) : (ofBool b).isNeg = b := by
  cases b <;> rfl

@[simp] theorem ofBool_isNeg (s : Sign) : ofBool s.isNeg = s := by
  cases s <;> rfl

theorem ofBool_xor (a b : Bool) : ofBool (xor a b) = (ofBool a).mul (ofBool b) := by
  cases a <;> cases b <;> rfl

/-- Product of a list of signs via right fold is `.pos` iff the count of `.neg` is even. -/
theorem foldr_mul_eq_pos_iff (l : List Sign) :
    l.foldr Sign.mul .pos = .pos ↔ Even (l.count .neg) := by
  induction l with
  | nil => simp
  | cons s t ih =>
    cases s with
    | pos => simpa [List.count_cons] using ih
    | neg =>
      simp only [List.foldr_cons, Sign.neg_mul, List.count_cons, beq_self_eq_true, ↓reduceIte,
        Nat.even_add_one]
      cases ht : t.foldr Sign.mul .pos with
      | pos =>
        simp only [Sign.flip, reduceCtorEq, false_iff, not_not]
        exact ih.mp ht
      | neg =>
        simp only [Sign.flip, true_iff]
        intro he
        have := ih.mpr he
        simp [ht] at this

end Sign

/-- A signed directed graph on vertex type `V`, represented by a positive `Digraph V` and a
negative `Digraph V`. Parallel arcs of opposite signs between the same ordered pair of vertices
are allowed. -/
@[ext]
structure SignedDigraph (V : Type*) where
  /-- Positive ($\oplus$) arcs of the signed digraph. -/
  pos : Digraph V
  /-- Negative ($\ominus$) arcs of the signed digraph. -/
  neg : Digraph V

namespace SignedDigraph

variable {V : Type*}

/-- Signed adjacency: `G.Adj u v s` holds when `(u, v, s)` is an arc of `G`. -/
@[expose] def Adj (G : SignedDigraph V) (u v : V) : Sign → Prop
  | .pos => G.pos.Adj u v
  | .neg => G.neg.Adj u v

@[simp] theorem adj_pos (G : SignedDigraph V) (u v : V) : G.Adj u v .pos ↔ G.pos.Adj u v := by rfl

@[simp] theorem adj_neg (G : SignedDigraph V) (u v : V) : G.Adj u v .neg ↔ G.neg.Adj u v := by rfl

/-- Underlying unsigned directed graph `G.pos ⊔ G.neg`. -/
@[expose] def underlying (G : SignedDigraph V) : Digraph V := G.pos ⊔ G.neg

theorem underlying_adj (G : SignedDigraph V) (u v : V) :
    G.underlying.Adj u v ↔ ∃ s : Sign, G.Adj u v s := by
  simp only [underlying, Digraph.sup_adj]
  constructor
  · rintro (h | h)
    · exact ⟨.pos, h⟩
    · exact ⟨.neg, h⟩
  · rintro ⟨s, hs⟩
    cases s with
    | pos => exact Or.inl hs
    | neg => exact Or.inr hs

/-- Subgraph order on signed digraphs: `G ≤ H` iff every signed arc of `G` is in `H`. -/
instance instLE : LE (SignedDigraph V) where
  le G H := G.pos ≤ H.pos ∧ G.neg ≤ H.neg

instance instPartialOrder : PartialOrder (SignedDigraph V) where
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h1 h2 := ⟨le_trans h1.1 h2.1, le_trans h1.2 h2.2⟩
  le_antisymm _ _ h1 h2 := SignedDigraph.ext (le_antisymm h1.1 h2.1) (le_antisymm h1.2 h2.2)

theorem le_iff {G H : SignedDigraph V} :
    G ≤ H ↔ ∀ u v s, G.Adj u v s → H.Adj u v s := by
  constructor
  · intro ⟨hpos, hneg⟩ u v s h
    cases s with
    | pos => exact hpos h
    | neg => exact hneg h
  · intro h
    exact ⟨fun _ _ ha ↦ h _ _ .pos ha, fun _ _ ha ↦ h _ _ .neg ha⟩

/-- The induced signed digraph on a subtype `S : Set V`. -/
@[expose] def induce (G : SignedDigraph V) (S : Set V) : SignedDigraph S where
  pos := ⟨fun u v ↦ G.pos.Adj u.1 v.1⟩
  neg := ⟨fun u v ↦ G.neg.Adj u.1 v.1⟩

@[simp] theorem induce_adj (G : SignedDigraph V) (S : Set V) (u v : S) (s : Sign) :
    (G.induce S).Adj u v s ↔ G.Adj u.1 v.1 s := by
  cases G; cases s <;> rfl

/-- The signed digraph retaining only the positive arcs of `G`. -/
@[expose] def onlyPos (G : SignedDigraph V) : SignedDigraph V where
  pos := G.pos
  neg := ⊥

theorem onlyPos_le (G : SignedDigraph V) : G.onlyPos ≤ G :=
  ⟨le_rfl, bot_le⟩

/-- A directed walk in a signed digraph `G` from `u` to `v`, recording each signed arc. -/
inductive SignedWalk (G : SignedDigraph V) : V → V → Type _
  | nil {u : V} : SignedWalk G u u
  | cons {u v w : V} {s : Sign} (h : G.Adj u v s) (p : SignedWalk G v w) : SignedWalk G u w

namespace SignedWalk

variable {G H : SignedDigraph V}

/-- Number of arcs in a signed walk. -/
@[expose] def length : ∀ {u v : V}, G.SignedWalk u v → ℕ
  | _, _, .nil => 0
  | _, _, .cons _ p => p.length + 1

/-- List of vertices visited by a signed walk, starting with the start vertex and ending with the
end vertex. -/
@[expose] def support : ∀ {u v : V}, G.SignedWalk u v → List V
  | u, _, .nil => [u]
  | u, _, .cons _ p => u :: p.support

/-- Number of negative ($\ominus$) arcs in a signed walk. -/
@[expose] def negCount : ∀ {u v : V}, G.SignedWalk u v → ℕ
  | _, _, .nil => 0
  | _, _, .cons (s := .pos) _ p => p.negCount
  | _, _, .cons (s := .neg) _ p => p.negCount + 1

/-- Total sign of a signed walk (product of arc signs). -/
@[expose] def sign : ∀ {u v : V}, G.SignedWalk u v → Sign
  | _, _, .nil => .pos
  | _, _, .cons (s := s) _ p => s.mul p.sign

/-- Concatenation of signed walks. -/
@[expose] def append : ∀ {u v w : V}, G.SignedWalk u v → G.SignedWalk v w → G.SignedWalk u w
  | _, _, _, .nil, q => q
  | _, _, _, .cons h p, q => .cons h (p.append q)

/-- Lift a signed walk along a subgraph inclusion `G ≤ H`. -/
@[expose] def mapLe (hle : G ≤ H) : ∀ {u v : V}, G.SignedWalk u v → H.SignedWalk u v
  | _, _, .nil => .nil
  | _, _, .cons h p => .cons (SignedDigraph.le_iff.mp hle _ _ _ h) (p.mapLe hle)

/-- Map a signed walk along a function `f : V → W` preserving signed adjacency. -/
@[expose] def map {W : Type*} {G' : SignedDigraph W} (f : V → W)
    (hf : ∀ u v s, G.Adj u v s → G'.Adj (f u) (f v) s) :
    ∀ {u v : V}, G.SignedWalk u v → G'.SignedWalk (f u) (f v)
  | _, _, .nil => .nil
  | _, _, .cons h p => .cons (hf _ _ _ h) (p.map f hf)

@[simp] theorem length_nil {u : V} : (SignedWalk.nil (G := G) (u := u)).length = 0 := rfl
@[simp] theorem length_cons {u v w : V} {s : Sign} (h : G.Adj u v s) (p : G.SignedWalk v w) :
    (SignedWalk.cons h p).length = p.length + 1 := rfl
@[simp] theorem length_append {u v w : V} (p : G.SignedWalk u v) (q : G.SignedWalk v w) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil => simp [append]
  | cons _ _ ih => simp [append, ih]; omega

@[simp] theorem support_nil {u : V} : (SignedWalk.nil (G := G) (u := u)).support = [u] := rfl
@[simp] theorem support_cons {u v w : V} {s : Sign} (h : G.Adj u v s) (p : G.SignedWalk v w) :
    (SignedWalk.cons h p).support = u :: p.support := rfl

theorem start_mem_support {u v : V} (p : G.SignedWalk u v) : u ∈ p.support := by
  cases p <;> simp

theorem end_mem_support {u v : V} (p : G.SignedWalk u v) : v ∈ p.support := by
  induction p with
  | nil => simp
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

theorem length_support {u v : V} (p : G.SignedWalk u v) : p.support.length = p.length + 1 := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Cast the endpoints of a signed walk along equalities without dependent-elimination issues. -/
@[expose] def copy {u v u' v' : V} (p : G.SignedWalk u v) (hu : u = u') (hv : v = v') :
    G.SignedWalk u' v' :=
  hu ▸ hv ▸ p

@[simp] theorem length_copy {u v u' v' : V} (p : G.SignedWalk u v) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).length = p.length := by subst hu; subst hv; rfl

@[simp] theorem support_copy {u v u' v' : V} (p : G.SignedWalk u v) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).support = p.support := by subst hu; subst hv; rfl

@[simp] theorem sign_copy {u v u' v' : V} (p : G.SignedWalk u v) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).sign = p.sign := by subst hu; subst hv; rfl

@[simp] theorem negCount_copy {u v u' v' : V} (p : G.SignedWalk u v) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).negCount = p.negCount := by subst hu; subst hv; rfl

theorem support_eq_cons_tail {u v : V} (p : G.SignedWalk u v) :
    p.support = u :: p.support.tail := by
  cases p <;> rfl

theorem length_support_tail {u v : V} (p : G.SignedWalk u v) :
    p.support.tail.length = p.length := by
  cases p with
  | nil => rfl
  | cons _ q => exact q.length_support

theorem mem_support_append_iff {u v w : V} (p : G.SignedWalk u v) (q : G.SignedWalk v w) (x : V) :
    x ∈ (p.append q).support ↔ x ∈ p.support ∨ x ∈ q.support := by
  induction p with
  | nil =>
    simp only [append, support_nil, List.mem_singleton]
    exact ⟨Or.inr, fun h ↦ h.elim (fun h1 ↦ h1 ▸ q.start_mem_support) id⟩
  | cons _ _ ih =>
    simp only [append, support_cons, List.mem_cons, ih, or_assoc]

@[simp] theorem negCount_nil {u : V} : (SignedWalk.nil (G := G) (u := u)).negCount = 0 := rfl
@[simp] theorem negCount_cons_pos {u v w : V} (h : G.Adj u v .pos) (p : G.SignedWalk v w) :
    (SignedWalk.cons h p).negCount = p.negCount := rfl
@[simp] theorem negCount_cons_neg {u v w : V} (h : G.Adj u v .neg) (p : G.SignedWalk v w) :
    (SignedWalk.cons h p).negCount = p.negCount + 1 := rfl
@[simp] theorem negCount_append {u v w : V} (p : G.SignedWalk u v) (q : G.SignedWalk v w) :
    (p.append q).negCount = p.negCount + q.negCount := by
  induction p with
  | nil => simp [append]
  | @cons _ _ _ s _ _ ih =>
    cases s with
    | pos => simp [append, negCount, ih]
    | neg => simp [append, negCount, ih]; omega

@[simp] theorem sign_nil {u : V} : (SignedWalk.nil (G := G) (u := u)).sign = .pos := rfl
@[simp] theorem sign_cons {u v w : V} {s : Sign} (h : G.Adj u v s) (p : G.SignedWalk v w) :
    (SignedWalk.cons h p).sign = s.mul p.sign := rfl
@[simp] theorem sign_append {u v w : V} (p : G.SignedWalk u v) (q : G.SignedWalk v w) :
    (p.append q).sign = p.sign.mul q.sign := by
  induction p with
  | nil => simp [append]
  | cons _ _ ih => simp [append, ih, Sign.mul_assoc]

theorem sign_eq_pos_iff_even_negCount {u v : V} (p : G.SignedWalk u v) :
    p.sign = .pos ↔ Even p.negCount := by
  induction p with
  | nil => simp
  | @cons _ _ _ s _ p ih =>
    cases s with
    | pos => simpa [negCount] using ih
    | neg =>
      simp only [sign_cons, Sign.neg_mul, negCount, Nat.even_add_one]
      cases hs : p.sign with
      | pos =>
        simp only [Sign.flip, reduceCtorEq, false_iff, not_not]
        exact ih.mp hs
      | neg =>
        simp only [Sign.flip, true_iff]
        intro he
        have := ih.mpr he
        simp [hs] at this

theorem sign_eq_neg_iff_odd_negCount {u v : V} (p : G.SignedWalk u v) :
    p.sign = .neg ↔ Odd p.negCount := by
  rw [← Nat.not_even_iff_odd, ← sign_eq_pos_iff_even_negCount]
  cases p.sign <;> simp

theorem length_pos_of_sign_neg {u v : V} {p : G.SignedWalk u v} (h : p.sign = .neg) :
    0 < p.length := by
  cases p with
  | nil => simp at h
  | cons _ _ => exact Nat.succ_pos _

theorem length_pos_of_negCount_pos {u v : V} {p : G.SignedWalk u v} (h : 0 < p.negCount) :
    0 < p.length := by
  cases p with
  | nil => simp at h
  | cons _ _ => exact Nat.succ_pos _

@[simp] theorem length_mapLe (hle : G ≤ H) {u v : V} (p : G.SignedWalk u v) :
    (p.mapLe hle).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [mapLe, ih]

@[simp] theorem support_mapLe (hle : G ≤ H) {u v : V} (p : G.SignedWalk u v) :
    (p.mapLe hle).support = p.support := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [mapLe, ih]

@[simp] theorem sign_mapLe (hle : G ≤ H) {u v : V} (p : G.SignedWalk u v) :
    (p.mapLe hle).sign = p.sign := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [mapLe, ih]

@[simp] theorem negCount_mapLe (hle : G ≤ H) {u v : V} (p : G.SignedWalk u v) :
    (p.mapLe hle).negCount = p.negCount := by
  induction p with
  | nil => rfl
  | @cons _ _ _ s _ _ ih => cases s <;> simp [mapLe, negCount, ih]

@[simp] theorem length_map {W : Type*} {G' : SignedDigraph W} (f : V → W)
    (hf : ∀ u v s, G.Adj u v s → G'.Adj (f u) (f v) s) {u v : V} (p : G.SignedWalk u v) :
    (p.map f hf).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [map, ih]

@[simp] theorem support_map {W : Type*} {G' : SignedDigraph W} (f : V → W)
    (hf : ∀ u v s, G.Adj u v s → G'.Adj (f u) (f v) s) {u v : V} (p : G.SignedWalk u v) :
    (p.map f hf).support = p.support.map f := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [map, ih]

@[simp] theorem sign_map {W : Type*} {G' : SignedDigraph W} (f : V → W)
    (hf : ∀ u v s, G.Adj u v s → G'.Adj (f u) (f v) s) {u v : V} (p : G.SignedWalk u v) :
    (p.map f hf).sign = p.sign := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [map, ih]

@[simp] theorem negCount_map {W : Type*} {G' : SignedDigraph W} (f : V → W)
    (hf : ∀ u v s, G.Adj u v s → G'.Adj (f u) (f v) s) {u v : V} (p : G.SignedWalk u v) :
    (p.map f hf).negCount = p.negCount := by
  induction p with
  | nil => rfl
  | @cons _ _ _ s _ _ ih => cases s <;> simp [map, negCount, ih]

/-- A closed walk `w` is a simple directed cycle if it has positive length and its non-initial
vertices (`w.support.tail`) are pairwise distinct. -/
def IsSimpleCycle {u : V} (w : G.SignedWalk u u) : Prop :=
  0 < w.length ∧ w.support.tail.Nodup

theorem isSimpleCycle_iff {u : V} {w : G.SignedWalk u u} :
    w.IsSimpleCycle ↔ 0 < w.length ∧ w.support.tail.Nodup := Iff.rfl

theorem IsSimpleCycle.mapLe {u : V} {w : G.SignedWalk u u} (hw : w.IsSimpleCycle) (hle : G ≤ H) :
    (w.mapLe hle).IsSimpleCycle :=
  ⟨by simpa using hw.1, by simpa using hw.2⟩

theorem IsSimpleCycle.map_injective {W : Type*} {G' : SignedDigraph W} (f : V → W)
    (hf : ∀ u v s, G.Adj u v s → G'.Adj (f u) (f v) s) (hinj : Function.Injective f)
    {u : V} {w : G.SignedWalk u u} (hw : w.IsSimpleCycle) :
    (w.map f hf).IsSimpleCycle := by
  refine ⟨by simpa using hw.1, ?_⟩
  rw [support_map]
  have htail : (w.support.map f).tail = w.support.tail.map f := by cases w.support <;> rfl
  rw [htail]
  exact hw.2.map hinj

/-- Split a walk at an arbitrary vertex `x` appearing in its support. -/
theorem split_at {u v x : V} (p : G.SignedWalk u v) (hx : x ∈ p.support) :
    ∃ (p1 : G.SignedWalk u x) (p2 : G.SignedWalk x v),
      p1.length + p2.length = p.length ∧
      p1.sign.mul p2.sign = p.sign ∧
      p1.negCount + p2.negCount = p.negCount ∧
      p1.support.Sublist p.support ∧
      p2.support.Sublist p.support := by
  classical
  induction p with
  | nil =>
    simp only [support_nil, List.mem_singleton] at hx
    subst hx
    exact ⟨.nil, .nil, rfl, rfl, rfl, List.Sublist.refl _, List.Sublist.refl _⟩
  | @cons a b c s h p ih =>
    by_cases hax : x = a
    · subst hax
      exact ⟨.nil, .cons h p, by simp, by simp, by simp,
        List.Sublist.cons_cons x (List.nil_sublist _), List.Sublist.refl _⟩
    · have hxp : x ∈ p.support := by
        simp only [support_cons, List.mem_cons] at hx
        exact hx.resolve_left hax
      obtain ⟨p1, p2, hlen, hsign, hneg, hsub1, hsub2⟩ := ih hxp
      refine ⟨.cons h p1, p2, by simp [← hlen]; omega, by simp [Sign.mul_assoc, hsign], ?_,
        List.Sublist.cons_cons a hsub1, List.Sublist.cons a hsub2⟩
      cases s with
      | pos => simp [negCount, ← hneg]
      | neg => simp [negCount, ← hneg]; omega

/-- Split a walk `cons h p` at a vertex `x` occurring in `p.support` so that the prefix has positive
length. -/
theorem split_at_tail {u v w x : V} {s : Sign} (h : G.Adj u v s) (p : G.SignedWalk v w)
    (hx : x ∈ p.support) :
    ∃ (p1 : G.SignedWalk u x) (p2 : G.SignedWalk x w),
      0 < p1.length ∧
      p1.length + p2.length = (SignedWalk.cons h p).length ∧
      p1.sign.mul p2.sign = (SignedWalk.cons h p).sign ∧
      p1.negCount + p2.negCount = (SignedWalk.cons h p).negCount ∧
      p1.support.Sublist (SignedWalk.cons h p).support ∧
      p2.support.Sublist (SignedWalk.cons h p).support := by
  obtain ⟨q1, q2, hlen, hsign, hneg, hsub1, hsub2⟩ := split_at p hx
  refine ⟨.cons h q1, q2, Nat.succ_pos _, by simp [← hlen]; omega,
    by simp [Sign.mul_assoc, hsign], ?_,
    List.Sublist.cons_cons u hsub1, List.Sublist.cons u hsub2⟩
  cases s with
  | pos => simp [negCount, ← hneg]
  | neg => simp [negCount, ← hneg]; omega

/-- Shorten any walk `p : G.SignedWalk u v` to a simple walk (with `Nodup` support) whose support
is a sublist of `p.support`. -/
theorem exists_simple_path {u v : V} (p : G.SignedWalk u v) :
    ∃ q : G.SignedWalk u v, q.support.Nodup ∧ q.support.Sublist p.support := by
  classical
  induction p with
  | nil => exact ⟨.nil, List.nodup_singleton _, List.Sublist.refl _⟩
  | @cons a b c s h p ih =>
    obtain ⟨q, hq_nodup, hq_sub⟩ := ih
    by_cases ha : a ∈ q.support
    · obtain ⟨_, q2, _, _, _, _, hq2_sub⟩ := split_at q ha
      exact ⟨q2, hq_nodup.sublist hq2_sub, List.Sublist.cons a (hq2_sub.trans hq_sub)⟩
    · exact ⟨.cons h q, List.nodup_cons.mpr ⟨ha, hq_nodup⟩, List.Sublist.cons_cons a hq_sub⟩

/-- A walk whose support is not `Nodup` splits into a prefix, a nonempty closed subwalk, and a
suffix. -/
private theorem split_at_repeat {u v : V} (p : G.SignedWalk u v) (hnd : ¬p.support.Nodup) :
    ∃ (x : V) (p1 : G.SignedWalk u x) (c : G.SignedWalk x x) (p2 : G.SignedWalk x v),
      0 < c.length ∧
      p1.length + c.length + p2.length = p.length ∧
      p1.sign.mul (c.sign.mul p2.sign) = p.sign ∧
      p1.negCount + c.negCount + p2.negCount = p.negCount ∧
      p1.support.Sublist p.support ∧
      c.support.Sublist p.support ∧
      p2.support.Sublist p.support := by
  classical
  induction p with
  | nil => exact (hnd (List.nodup_singleton _)).elim
  | @cons a b d s h q ih =>
    by_cases ha : a ∈ q.support
    · obtain ⟨c, p2, hclen, hlen, hsign, hneg, hcsub, hp2sub⟩ := split_at_tail h q ha
      exact ⟨a, .nil, c, p2, hclen, by simpa using hlen, by simpa using hsign, by simpa using hneg,
        List.Sublist.cons_cons a (List.nil_sublist _), hcsub, hp2sub⟩
    · have hqnd : ¬q.support.Nodup := fun hq ↦ hnd (List.nodup_cons.mpr ⟨ha, hq⟩)
      obtain ⟨x, p1, c, p2, hclen, hlen, hsign, hneg, hp1sub, hcsub, hp2sub⟩ := ih hqnd
      refine ⟨x, .cons h p1, c, p2, hclen, by simp [← hlen]; omega,
        by simp [← hsign, Sign.mul_assoc], ?_,
        List.Sublist.cons_cons a hp1sub, List.Sublist.cons a hcsub, List.Sublist.cons a hp2sub⟩
      cases s with
      | pos => simp [negCount, ← hneg]
      | neg => simp [negCount, ← hneg]; omega

/-- A nonempty closed walk that is not a simple cycle splits into two strictly shorter nonempty
closed walks preserving total length, product of signs, and negative-arc count. -/
private theorem split_closed_walk_of_not_simple {u : V} (w : G.SignedWalk u u)
    (hlen : 0 < w.length) (hnot : ¬w.IsSimpleCycle) :
    ∃ (x : V) (w1 : G.SignedWalk x x) (w2 : G.SignedWalk u u),
      0 < w1.length ∧ 0 < w2.length ∧
      w1.length + w2.length = w.length ∧
      w1.sign.mul w2.sign = w.sign ∧
      w1.negCount + w2.negCount = w.negCount ∧
      (∀ z ∈ w1.support, z ∈ w.support) ∧
      (∀ z ∈ w2.support, z ∈ w.support) := by
  cases w with
  | nil => simp at hlen
  | @cons _ v _ s h p =>
    have hnd : ¬p.support.Nodup := fun hp ↦ hnot ⟨Nat.succ_pos _, hp⟩
    obtain ⟨x, p1, c, p2, hclen, hlen', hsign, hneg, hp1sub, hcsub, hp2sub⟩ :=
      split_at_repeat p hnd
    let w2 : G.SignedWalk u u := (SignedWalk.cons h p1).append p2
    refine ⟨x, c, w2, hclen, by simp only [w2, length_append, length_cons]; omega,
      ?_, ?_, ?_, ?_, ?_⟩
    · simp only [w2, length_append, length_cons]; omega
    · simp only [w2, sign_append, sign_cons]
      rw [← hsign]
      cases c.sign <;> cases s <;> cases p1.sign <;> cases p2.sign <;> rfl
    · cases s with
      | pos => simp [w2, negCount, ← hneg]; omega
      | neg => simp [w2, negCount, ← hneg]; omega
    · intro z hz
      exact List.mem_cons_of_mem _ (hcsub.subset hz)
    · intro z hz
      rw [mem_support_append_iff] at hz
      rcases hz with hz | hz
      · simp only [support_cons, List.mem_cons] at hz ⊢
        exact hz.imp_right (fun h ↦ hp1sub.subset h)
      · exact List.mem_cons_of_mem _ (hp2sub.subset hz)

/-- Every nonempty closed walk contains a simple cycle whose vertices lie in its support. -/
theorem exists_simpleCycle_of_closed_walk {u : V} (w : G.SignedWalk u u) (hlen : 0 < w.length) :
    ∃ (x : V) (c : G.SignedWalk x x),
      c.IsSimpleCycle ∧ ∀ z ∈ c.support, z ∈ w.support := by
  suffices ∀ n, ∀ {u : V} (w : G.SignedWalk u u), w.length ≤ n → 0 < w.length →
      ∃ (x : V) (c : G.SignedWalk x x),
        c.IsSimpleCycle ∧ ∀ z ∈ c.support, z ∈ w.support from
    this w.length w le_rfl hlen
  intro n
  induction n with
  | zero => intro _ w hw hpos; omega
  | succ n ih =>
    intro u w hw hpos
    by_cases hsimp : w.IsSimpleCycle
    · exact ⟨u, w, hsimp, fun _ hz ↦ hz⟩
    · obtain ⟨x, w1, _, h1pos, _, hsum, _, _, hsub1, _⟩ :=
        split_closed_walk_of_not_simple w hpos hsimp
      obtain ⟨y, c, hc, hsubc⟩ := ih w1 (by omega) h1pos
      exact ⟨y, c, hc, fun z hz ↦ hsub1 z (hsubc z hz)⟩

/-- Every negative closed walk contains a simple negative cycle whose vertices lie in its
support. -/
theorem exists_neg_simpleCycle_of_closed_walk {u : V} (w : G.SignedWalk u u)
    (hsign : w.sign = .neg) :
    ∃ (x : V) (c : G.SignedWalk x x),
      c.IsSimpleCycle ∧ c.sign = .neg ∧ ∀ z ∈ c.support, z ∈ w.support := by
  suffices ∀ n, ∀ {u : V} (w : G.SignedWalk u u), w.length ≤ n → w.sign = .neg →
      ∃ (x : V) (c : G.SignedWalk x x),
        c.IsSimpleCycle ∧ c.sign = .neg ∧ ∀ z ∈ c.support, z ∈ w.support from
    this w.length w le_rfl hsign
  intro n
  induction n with
  | zero =>
    intro _ w hw hneg
    have := length_pos_of_sign_neg hneg
    omega
  | succ n ih =>
    intro u w hw hneg
    have hpos : 0 < w.length := length_pos_of_sign_neg hneg
    by_cases hsimp : w.IsSimpleCycle
    · exact ⟨u, w, hsimp, hneg, fun _ hz ↦ hz⟩
    · obtain ⟨x, w1, w2, _, _, hsum, hmul, _, hsub1, hsub2⟩ :=
        split_closed_walk_of_not_simple w hpos hsimp
      rw [hneg] at hmul
      rcases (Sign.mul_eq_neg_iff _ _).mp hmul with ⟨h1neg, _⟩ | ⟨_, h2neg⟩
      · obtain ⟨y, c, hc, hcneg, hsubc⟩ := ih w1 (by omega) h1neg
        exact ⟨y, c, hc, hcneg, fun z hz ↦ hsub1 z (hsubc z hz)⟩
      · obtain ⟨y, c, hc, hcneg, hsubc⟩ := ih w2 (by omega) h2neg
        exact ⟨y, c, hc, hcneg, fun z hz ↦ hsub2 z (hsubc z hz)⟩

/-- Every closed walk containing at least one negative arc contains a simple cycle with at least
one negative arc whose vertices lie in its support. -/
theorem exists_negArc_simpleCycle_of_closed_walk {u : V} (w : G.SignedWalk u u)
    (hneg : 0 < w.negCount) :
    ∃ (x : V) (c : G.SignedWalk x x),
      c.IsSimpleCycle ∧ 0 < c.negCount ∧ ∀ z ∈ c.support, z ∈ w.support := by
  suffices ∀ n, ∀ {u : V} (w : G.SignedWalk u u), w.length ≤ n → 0 < w.negCount →
      ∃ (x : V) (c : G.SignedWalk x x),
        c.IsSimpleCycle ∧ 0 < c.negCount ∧ ∀ z ∈ c.support, z ∈ w.support from
    this w.length w le_rfl hneg
  intro n
  induction n with
  | zero =>
    intro _ w hw hneg
    have := length_pos_of_negCount_pos hneg
    omega
  | succ n ih =>
    intro u w hw hneg
    have hpos : 0 < w.length := length_pos_of_negCount_pos hneg
    by_cases hsimp : w.IsSimpleCycle
    · exact ⟨u, w, hsimp, hneg, fun _ hz ↦ hz⟩
    · obtain ⟨x, w1, w2, _, _, hsum, _, hnegsum, hsub1, hsub2⟩ :=
        split_closed_walk_of_not_simple w hpos hsimp
      by_cases h1 : 0 < w1.negCount
      · obtain ⟨y, c, hc, hcneg, hsubc⟩ := ih w1 (by omega) h1
        exact ⟨y, c, hc, hcneg, fun z hz ↦ hsub1 z (hsubc z hz)⟩
      · have h2 : 0 < w2.negCount := by omega
        obtain ⟨y, c, hc, hcneg, hsubc⟩ := ih w2 (by omega) h2
        exact ⟨y, c, hc, hcneg, fun z hz ↦ hsub2 z (hsubc z hz)⟩

end SignedWalk

/-! ### Cycle, connectivity, and structural predicates -/

/-- `G` has a directed cycle. -/
def HasCycle (G : SignedDigraph V) : Prop :=
  ∃ (u : V) (w : G.SignedWalk u u), w.IsSimpleCycle

theorem hasCycle_iff {G : SignedDigraph V} :
    G.HasCycle ↔ ∃ (u : V) (w : G.SignedWalk u u), w.IsSimpleCycle := Iff.rfl

/-- `G` has a positive directed cycle (even number of negative arcs). -/
def HasPosCycle (G : SignedDigraph V) : Prop :=
  ∃ (u : V) (w : G.SignedWalk u u), w.IsSimpleCycle ∧ w.sign = .pos

theorem hasPosCycle_iff {G : SignedDigraph V} :
    G.HasPosCycle ↔ ∃ (u : V) (w : G.SignedWalk u u), w.IsSimpleCycle ∧ w.sign = .pos := Iff.rfl

/-- `G` has a negative directed cycle (odd number of negative arcs). -/
def HasNegCycle (G : SignedDigraph V) : Prop :=
  ∃ (u : V) (w : G.SignedWalk u u), w.IsSimpleCycle ∧ w.sign = .neg

theorem hasNegCycle_iff {G : SignedDigraph V} :
    G.HasNegCycle ↔ ∃ (u : V) (w : G.SignedWalk u u), w.IsSimpleCycle ∧ w.sign = .neg := Iff.rfl

/-- `G` has a directed cycle containing at least one negative arc. -/
def HasNegArcCycle (G : SignedDigraph V) : Prop :=
  ∃ (u : V) (w : G.SignedWalk u u), w.IsSimpleCycle ∧ 0 < w.negCount

theorem hasNegArcCycle_iff {G : SignedDigraph V} :
    G.HasNegArcCycle ↔ ∃ (u : V) (w : G.SignedWalk u u), w.IsSimpleCycle ∧ 0 < w.negCount :=
  Iff.rfl

/-- The positive subgraph of `G` (`G.onlyPos`) has a directed cycle. -/
def PosHasCycle (G : SignedDigraph V) : Prop :=
  G.onlyPos.HasCycle

theorem posHasCycle_iff {G : SignedDigraph V} :
    G.PosHasCycle ↔ G.onlyPos.HasCycle := Iff.rfl

/-- `G` has at least one arc. -/
def HasArc (G : SignedDigraph V) : Prop :=
  ∃ u v s, G.Adj u v s

theorem hasArc_iff {G : SignedDigraph V} :
    G.HasArc ↔ ∃ u v s, G.Adj u v s := Iff.rfl

/-- `G` has at least one negative arc. -/
def HasNegArc (G : SignedDigraph V) : Prop :=
  ∃ u v, G.neg.Adj u v

theorem hasNegArc_iff {G : SignedDigraph V} :
    G.HasNegArc ↔ ∃ u v, G.neg.Adj u v := Iff.rfl

/-- `G` is strongly connected: for every pair of vertices `u, v`, there is a directed walk from
`u` to `v`. -/
def IsStronglyConnected (G : SignedDigraph V) : Prop :=
  ∀ u v : V, Nonempty (G.SignedWalk u v)

theorem isStronglyConnected_iff {G : SignedDigraph V} :
    G.IsStronglyConnected ↔ ∀ u v : V, Nonempty (G.SignedWalk u v) := Iff.rfl

/-- `G` is sign-definite: no ordered pair `(u, v)` has both a positive and a negative arc. -/
def IsSignDefinite (G : SignedDigraph V) : Prop :=
  ∀ u v : V, ¬(G.pos.Adj u v ∧ G.neg.Adj u v)

theorem isSignDefinite_iff {G : SignedDigraph V} :
    G.IsSignDefinite ↔ ∀ u v : V, ¬(G.pos.Adj u v ∧ G.neg.Adj u v) := Iff.rfl

/-- `U : Set V` is a Positive Feedback Vertex Set (PFVS) of `G`: every positive cycle of `G`
contains at least one vertex in `U`. -/
def IsPFVS (G : SignedDigraph V) (U : Set V) : Prop :=
  ∀ (u : V) (w : G.SignedWalk u u), w.IsSimpleCycle → w.sign = .pos → ∃ v ∈ w.support, v ∈ U

theorem isPFVS_iff {G : SignedDigraph V} {U : Set V} :
    G.IsPFVS U ↔
      ∀ (u : V) (w : G.SignedWalk u u), w.IsSimpleCycle → w.sign = .pos →
        ∃ v ∈ w.support, v ∈ U := Iff.rfl

/-- `G` is a single directed cycle graph: nonempty, strongly connected, and every vertex has a
unique incoming signed arc. -/
def IsCycleGraph (G : SignedDigraph V) : Prop :=
  Nonempty V ∧ G.IsStronglyConnected ∧ ∀ v : V, ∃! p : V × Sign, G.Adj p.1 v p.2

theorem isCycleGraph_iff {G : SignedDigraph V} :
    G.IsCycleGraph ↔
      Nonempty V ∧ G.IsStronglyConnected ∧ ∀ v : V, ∃! p : V × Sign, G.Adj p.1 v p.2 := Iff.rfl

/-- `G` is a positive cycle graph: a directed cycle graph whose cycle is positive. -/
def IsPosCycleGraph (G : SignedDigraph V) : Prop :=
  G.IsCycleGraph ∧ G.HasPosCycle

theorem isPosCycleGraph_iff {G : SignedDigraph V} :
    G.IsPosCycleGraph ↔ G.IsCycleGraph ∧ G.HasPosCycle := Iff.rfl

/-- `G` is a negative cycle graph: a directed cycle graph whose cycle is negative. -/
def IsNegCycleGraph (G : SignedDigraph V) : Prop :=
  G.IsCycleGraph ∧ G.HasNegCycle

theorem isNegCycleGraph_iff {G : SignedDigraph V} :
    G.IsNegCycleGraph ↔ G.IsCycleGraph ∧ G.HasNegCycle := Iff.rfl

/-! ### Monotonicity of cycle predicates under subgraph inclusion -/

theorem HasCycle.mono {G H : SignedDigraph V} (hle : G ≤ H) (h : G.HasCycle) : H.HasCycle := by
  obtain ⟨u, w, hw⟩ := h
  exact ⟨u, w.mapLe hle, hw.mapLe hle⟩

theorem HasPosCycle.mono {G H : SignedDigraph V} (hle : G ≤ H) (h : G.HasPosCycle) :
    H.HasPosCycle := by
  obtain ⟨u, w, hw, hsign⟩ := h
  exact ⟨u, w.mapLe hle, hw.mapLe hle, by simpa using hsign⟩

theorem HasNegCycle.mono {G H : SignedDigraph V} (hle : G ≤ H) (h : G.HasNegCycle) :
    H.HasNegCycle := by
  obtain ⟨u, w, hw, hsign⟩ := h
  exact ⟨u, w.mapLe hle, hw.mapLe hle, by simpa using hsign⟩

theorem HasNegArcCycle.mono {G H : SignedDigraph V} (hle : G ≤ H) (h : G.HasNegArcCycle) :
    H.HasNegArcCycle := by
  obtain ⟨u, w, hw, hneg⟩ := h
  exact ⟨u, w.mapLe hle, hw.mapLe hle, by simpa using hneg⟩

theorem PosHasCycle.toHasCycle {G : SignedDigraph V} (h : G.PosHasCycle) : G.HasCycle :=
  h.mono G.onlyPos_le

private theorem sign_onlyPos {G : SignedDigraph V} {a b : V} (w : G.onlyPos.SignedWalk a b) :
    w.sign = .pos := by
  induction w with
  | nil => rfl
  | @cons _ _ _ s hadj _ ih =>
    cases s with
    | pos => simpa using ih
    | neg => exact (hadj : False).elim

theorem PosHasCycle.toHasPosCycle {G : SignedDigraph V} (h : G.PosHasCycle) : G.HasPosCycle := by
  obtain ⟨u, w, hw⟩ := h
  exact ⟨u, w.mapLe G.onlyPos_le, hw.mapLe G.onlyPos_le, by simpa using sign_onlyPos w⟩

theorem HasPosCycle.toHasCycle {G : SignedDigraph V} (h : G.HasPosCycle) : G.HasCycle := by
  obtain ⟨u, w, hw, _⟩ := h
  exact ⟨u, w, hw⟩

theorem HasNegCycle.toHasCycle {G : SignedDigraph V} (h : G.HasNegCycle) : G.HasCycle := by
  obtain ⟨u, w, hw, _⟩ := h
  exact ⟨u, w, hw⟩

theorem HasNegCycle.toHasNegArcCycle {G : SignedDigraph V} (h : G.HasNegCycle) :
    G.HasNegArcCycle := by
  obtain ⟨u, w, hw, hsign⟩ := h
  have hodd : Odd w.negCount := (SignedWalk.sign_eq_neg_iff_odd_negCount w).mp hsign
  have hpos : 0 < w.negCount := by obtain ⟨k, hk⟩ := hodd; omega
  exact ⟨u, w, hw, hpos⟩

theorem IsPFVS.anti {G H : SignedDigraph V} {U : Set V} (hle : G ≤ H) (hU : H.IsPFVS U) :
    G.IsPFVS U := by
  intro u w hw hsign
  have hmem := hU u (w.mapLe hle) (hw.mapLe hle) (by simpa using hsign)
  simpa using hmem

theorem IsSignDefinite.mono {G H : SignedDigraph V} (hle : G ≤ H) (hH : H.IsSignDefinite) :
    G.IsSignDefinite :=
  fun u v ⟨hp, hn⟩ ↦ hH u v ⟨hle.1 hp, hle.2 hn⟩

theorem HasPosCycle.of_induce {G : SignedDigraph V} {S : Set V} (h : (G.induce S).HasPosCycle) :
    G.HasPosCycle := by
  obtain ⟨u, w, hw, hsign⟩ := h
  refine ⟨u.1, w.map Subtype.val (fun _ _ _ ha ↦ (G.induce_adj S _ _ _).mp ha), ?_,
    by simpa using hsign⟩
  exact hw.map_injective Subtype.val (fun _ _ _ ha ↦ (G.induce_adj S _ _ _).mp ha)
    Subtype.val_injective

theorem HasNegCycle.of_induce {G : SignedDigraph V} {S : Set V} (h : (G.induce S).HasNegCycle) :
    G.HasNegCycle := by
  obtain ⟨u, w, hw, hsign⟩ := h
  refine ⟨u.1, w.map Subtype.val (fun _ _ _ ha ↦ (G.induce_adj S _ _ _).mp ha), ?_,
    by simpa using hsign⟩
  exact hw.map_injective Subtype.val (fun _ _ _ ha ↦ (G.induce_adj S _ _ _).mp ha)
    Subtype.val_injective

/-! ### Modular arithmetic helper for finite cycles -/

/-- Shift an index in `Fin (k + 1)` forward by `m` modulo `k + 1`. -/
private def finAdd {k : ℕ} (i : Fin (k + 1)) (m : ℕ) : Fin (k + 1) :=
  ⟨(i.1 + m) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩

private theorem finAdd_zero {k : ℕ} (i : Fin (k + 1)) : finAdd i 0 = i := by
  ext; simp [finAdd, Nat.mod_eq_of_lt i.2]

private theorem finAdd_add {k : ℕ} (i : Fin (k + 1)) (m n : ℕ) :
    finAdd (finAdd i m) n = finAdd i (m + n) := by
  ext; dsimp [finAdd]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

private theorem finAdd_self {k : ℕ} (i : Fin (k + 1)) : finAdd i (k + 1) = i := by
  ext; simp [finAdd, Nat.mod_eq_of_lt i.2]

private theorem finAdd_inj {k : ℕ} (m : ℕ) :
    Function.Injective (fun i : Fin (k + 1) ↦ finAdd i m) := by
  intro a b hab
  have h1 : finAdd (finAdd a m) ((k + 1) - m % (k + 1)) =
      finAdd (finAdd b m) ((k + 1) - m % (k + 1)) := congrArg (fun x ↦ finAdd x _) hab
  rw [finAdd_add, finAdd_add] at h1
  have hdiv : m / (k + 1) * (k + 1) + m % (k + 1) = m := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod m (k + 1)
  have hmod : m % (k + 1) < k + 1 := Nat.mod_lt m (by omega)
  have hcancel : ∀ x : Fin (k + 1), finAdd x (m + (k + 1 - m % (k + 1))) = x := by
    intro x
    ext; dsimp [finAdd]
    have hEq : x.1 + (m + (k + 1 - m % (k + 1))) = x.1 + (m / (k + 1) + 1) * (k + 1) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.2]
  rw [hcancel, hcancel] at h1
  exact h1

/-! ### Acyclicity, well-foundedness, and pigeonhole cycle extraction -/

/-- Reachability via `SignedWalk` matches `Relation.ReflTransGen G.underlying.Adj`. -/
theorem nonempty_signedWalk_iff_reflTransGen (G : SignedDigraph V) (u v : V) :
    Nonempty (G.SignedWalk u v) ↔ Relation.ReflTransGen G.underlying.Adj u v := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact Relation.ReflTransGen.refl
    | cons h _ ih =>
      exact Relation.ReflTransGen.head ((G.underlying_adj _ _).mpr ⟨_, h⟩) ih
  · intro h
    induction h with
    | refl => exact ⟨.nil⟩
    | tail _ hstep ih =>
      obtain ⟨p⟩ := ih
      obtain ⟨s, hs⟩ := (G.underlying_adj _ _).mp hstep
      exact ⟨p.append (.cons hs .nil)⟩

/-- Positive-length reachability via `SignedWalk` matches `Relation.TransGen G.underlying.Adj`. -/
theorem exists_pos_signedWalk_iff_transGen (G : SignedDigraph V) (u v : V) :
    (∃ p : G.SignedWalk u v, 0 < p.length) ↔ Relation.TransGen G.underlying.Adj u v := by
  constructor
  · rintro ⟨p, hp⟩
    cases p with
    | nil => simp at hp
    | cons h q =>
      have h1 : G.underlying.Adj _ _ := (G.underlying_adj _ _).mpr ⟨_, h⟩
      have h2 : Relation.ReflTransGen G.underlying.Adj _ _ :=
        (G.nonempty_signedWalk_iff_reflTransGen _ _).mp ⟨q⟩
      exact Relation.TransGen.head' h1 h2
  · intro h
    induction h with
    | single hstep =>
      obtain ⟨s, hs⟩ := (G.underlying_adj _ _).mp hstep
      exact ⟨.cons hs .nil, Nat.succ_pos _⟩
    | tail _ hstep ih =>
      obtain ⟨p, _⟩ := ih
      obtain ⟨s, hs⟩ := (G.underlying_adj _ _).mp hstep
      exact ⟨p.append (.cons hs .nil), by simp⟩

/-- On a finite vertex set, if every vertex has an incoming arc chosen by `pred`, then `G` has a
simple cycle whose arcs are all of the form `(pred v, v, signOf v)`. -/
theorem exists_simpleCycle_of_pred [Finite V] [Nonempty V] (G : SignedDigraph V)
    (pred : V → V) (signOf : V → Sign) (hpred : ∀ v, G.Adj (pred v) v (signOf v)) :
    ∃ (u : V) (w : G.SignedWalk u u), w.IsSimpleCycle ∧
      ∃ (k : ℕ) (seq : Fin (k + 1) → V),
        Function.Injective seq ∧
        (∀ i : Fin (k + 1), pred (seq ⟨(i.1 + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩) =
          seq i) ∧
        (∀ z ∈ w.support, ∃ i, seq i = z) ∧
        w.sign = (List.ofFn (fun i : Fin (k + 1) ↦
          signOf (seq ⟨(i.1 + 1) % (k + 1),
            Nat.mod_lt _ (Nat.succ_pos k)⟩))).foldr Sign.mul .pos := by
  classical
  let v0 : V := Classical.arbitrary V
  obtain ⟨i, j, hlt, heq⟩ : ∃ i j : ℕ, i < j ∧ pred^[i] v0 = pred^[j] v0 := by
    obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ pred^[n] v0)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i, j, h, heq⟩
    · exact ⟨j, i, h, heq.symm⟩
  have hex : ∃ d : ℕ, 0 < d ∧ ∃ a : V, pred^[d] a = a := by
    refine ⟨j - i, by omega, pred^[i] v0, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt), ← heq]
  let d := Nat.find hex
  have hd_spec : 0 < d ∧ ∃ a : V, pred^[d] a = a := Nat.find_spec hex
  have hd_min : ∀ m < d, ¬(0 < m ∧ ∃ a : V, pred^[m] a = a) := fun m hm ↦ Nat.find_min hex hm
  obtain ⟨a, ha⟩ := hd_spec.2
  have hd_pos : 0 < d := hd_spec.1
  obtain ⟨k, hdk⟩ : ∃ k, d = k + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd_pos)
  rw [hdk] at ha hd_min
  let seq : Fin (k + 1) → V := fun i ↦ pred^[(k + 1 - i.1) % (k + 1)] a
  have hseq_inj : Function.Injective seq := by
    intro i j hij
    by_contra hne
    have key : ∀ r s : ℕ, r < s → s < k + 1 → pred^[r] a = pred^[s] a → False := by
      intro r s hrs hs hEq
      refine hd_min (s - r) (by omega) ⟨by omega, pred^[r] a, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hrs), ← hEq]
    have hmod : ∀ x : Fin (k + 1), (k + 1 - x.1) % (k + 1) < k + 1 := fun _ ↦
      Nat.mod_lt _ (Nat.succ_pos k)
    have hne_mod : (k + 1 - i.1) % (k + 1) ≠ (k + 1 - j.1) % (k + 1) := by
      intro hm
      rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos <;>
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · exact hne (Fin.ext (by omega))
      · rw [hi0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hm; omega
      · rw [hj0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hm; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm
        exact hne (Fin.ext (by omega))
    rcases lt_or_gt_of_ne hne_mod with h | h
    · exact key _ _ h (hmod j) hij
    · exact key _ _ h (hmod i) hij.symm
  have hseq_step : ∀ i : Fin (k + 1), pred (seq (finAdd i 1)) = seq i := by
    intro i
    dsimp only [seq, finAdd]
    by_cases hlast : i.1 = k
    · have h1 : (i.1 + 1) % (k + 1) = 0 := by rw [hlast, Nat.mod_self]
      rw [h1, Nat.sub_zero, Nat.mod_self, Function.iterate_zero_apply]
      by_cases hk0 : k = 0
      · subst hk0; simpa using ha
      · rw [hlast, show k + 1 - k = 1 by omega, Nat.mod_eq_of_lt (by omega), Function.iterate_one]
    · have h1 : (i.1 + 1) % (k + 1) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1, Nat.mod_eq_of_lt (by omega)]
      by_cases hi0 : i.1 = 0
      · rw [hi0, Nat.sub_zero, Nat.mod_self, Function.iterate_zero_apply]
        rw [show k + 1 - (0 + 1) = k by omega, ← Function.iterate_succ_apply' pred k a]
        exact ha
      · rw [Nat.mod_eq_of_lt (by omega), ← Function.iterate_succ_apply' pred]
        congr 1; omega
  have hadj : ∀ i : Fin (k + 1), G.Adj (seq i) (seq (finAdd i 1)) (signOf (seq (finAdd i 1))) := by
    intro i; rw [← hseq_step i]; exact hpred _
  -- Build walk of length `m` starting at `seq i` along `finAdd`.
  have build : ∀ m (i : Fin (k + 1)),
      ∃ p : G.SignedWalk (seq i) (seq (finAdd i m)),
        p.length = m ∧
        p.support.tail = List.ofFn (fun t : Fin m ↦ seq (finAdd i (t.1 + 1))) ∧
        p.sign = (List.ofFn (fun t : Fin m ↦ signOf (seq (finAdd i (t.1 + 1))))).foldr
          Sign.mul .pos := by
    intro m
    induction m with
    | zero =>
      intro i
      refine ⟨SignedWalk.nil.copy rfl (congrArg seq (finAdd_zero i).symm),
        by simp, by simp, by simp⟩
    | succ m ih =>
      intro i
      obtain ⟨q, hqlen, hqtail, hqsign⟩ := ih (finAdd i 1)
      have hcast : seq (finAdd (finAdd i 1) m) = seq (finAdd i (m + 1)) := by
        congr 1; rw [finAdd_add]; congr 1; omega
      let q' : G.SignedWalk (seq (finAdd i 1)) (seq (finAdd i (m + 1))) := q.copy rfl hcast
      have hq'sup : q'.support = seq (finAdd i 1) ::
          List.ofFn (fun t : Fin m ↦ seq (finAdd i (t.1 + 2))) := by
        rw [SignedWalk.support_copy, q.support_eq_cons_tail, hqtail]
        congr 1; congr 1; funext t; rw [finAdd_add]; congr 2; omega
      have hq'sign : q'.sign =
          (List.ofFn (fun t : Fin m ↦ signOf (seq (finAdd i (t.1 + 2))))).foldr Sign.mul .pos := by
        rw [SignedWalk.sign_copy, hqsign]
        congr 1; congr 1; funext t; rw [finAdd_add]; congr 3; omega
      refine ⟨.cons (hadj i) q', by simp [q', hqlen], ?_, ?_⟩
      · change q'.support = _
        rw [hq'sup, List.ofFn_succ]
        rfl
      · simp only [SignedWalk.sign_cons, hq'sign, List.ofFn_succ, List.foldr_cons]
        rfl
  let i0 : Fin (k + 1) := ⟨0, Nat.succ_pos k⟩
  obtain ⟨w, hwlen, hwtail, hwsign⟩ := build (k + 1) i0
  let w' : G.SignedWalk (seq i0) (seq i0) := w.copy rfl (congrArg seq (finAdd_self i0))
  have hw'len : w'.length = k + 1 := by simp [w', hwlen]
  have hw'tail : w'.support.tail = List.ofFn (fun t : Fin (k + 1) ↦ seq (finAdd t 1)) := by
    rw [SignedWalk.support_copy, hwtail]
    congr 1; funext t; congr 1; ext; simp [finAdd, i0]
  have hw'sign : w'.sign =
      (List.ofFn (fun t : Fin (k + 1) ↦ signOf (seq (finAdd t 1)))).foldr Sign.mul .pos := by
    rw [SignedWalk.sign_copy, hwsign]
    congr 1; congr 1; funext t; congr 2; ext; simp [finAdd, i0]
  have hw'nodup : w'.support.tail.Nodup := by
    rw [hw'tail]
    exact List.nodup_ofFn.mpr (hseq_inj.comp (finAdd_inj 1))
  refine ⟨seq i0, w', ⟨by omega, hw'nodup⟩, k, seq, hseq_inj, hseq_step, ?_, hw'sign⟩
  intro z hz
  rw [w'.support_eq_cons_tail, List.mem_cons] at hz
  rcases hz with rfl | hz
  · exact ⟨i0, rfl⟩
  · rw [hw'tail, List.mem_ofFn] at hz
    obtain ⟨t, rfl⟩ := hz
    exact ⟨finAdd t 1, rfl⟩

/-- If every vertex in a finite nonempty signed digraph has a positive incoming arc, then `G` has
a positive simple cycle. -/
theorem hasPosCycle_of_forall_pos_pred [Finite V] [Nonempty V] (G : SignedDigraph V)
    (hpred : ∀ v : V, ∃ u : V, G.pos.Adj u v) : G.HasPosCycle := by
  classical
  choose pred hpred using hpred
  obtain ⟨u, w, hw, k, seq, _, _, _, hwsign⟩ :=
    G.exists_simpleCycle_of_pred pred (fun _ ↦ .pos) hpred
  refine ⟨u, w, hw, ?_⟩
  rw [hwsign]
  suffices ∀ l : List Sign, (∀ s ∈ l, s = .pos) → l.foldr Sign.mul .pos = .pos by
    refine this _ ?_
    intro s hs
    rw [List.mem_ofFn] at hs
    obtain ⟨_, rfl⟩ := hs
    rfl
  intro l hl
  induction l with
  | nil => rfl
  | cons s t ih =>
    have hs : s = .pos := hl s List.mem_cons_self
    subst hs
    simpa using ih (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))

/-- In an acyclic finite signed digraph, the underlying adjacency relation is well-founded. -/
theorem wellFounded_underlying_of_not_hasCycle [Finite V] {G : SignedDigraph V}
    (hacyc : ¬G.HasCycle) : WellFounded G.underlying.Adj := by
  have hirrefl : Std.Irrefl (Relation.TransGen G.underlying.Adj) := by
    refine ⟨fun u hu ↦ ?_⟩
    obtain ⟨w, hw⟩ := (G.exists_pos_signedWalk_iff_transGen u u).mpr hu
    obtain ⟨x, c, hc, _⟩ := w.exists_simpleCycle_of_closed_walk hw
    exact hacyc ⟨x, c, hc⟩
  have htrans : IsTrans V (Relation.TransGen G.underlying.Adj) :=
    ⟨fun _ _ _ ↦ Relation.TransGen.trans⟩
  exact (Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen G.underlying.Adj)).mono
    (fun _ _ h ↦ Relation.TransGen.single h)

/-- If the positive subgraph of a finite signed digraph has no cycle, then `G.pos.Adj` is
well-founded. -/
theorem wellFounded_pos_of_not_posHasCycle [Finite V] {G : SignedDigraph V}
    (hacyc : ¬G.PosHasCycle) : WellFounded G.pos.Adj := by
  have hwf := wellFounded_underlying_of_not_hasCycle (G := G.onlyPos) hacyc
  refine hwf.mono (fun u v h ↦ ?_)
  exact (G.onlyPos.underlying_adj u v).mpr ⟨.pos, h⟩

/-! ### Source strongly connected components -/

/-- Every finite nonempty signed digraph contains a nonempty source strongly connected component:
a nonempty subset `S` closed under incoming arcs whose induced subgraph is strongly connected. -/
theorem exists_source_scc [Finite V] [Nonempty V] (G : SignedDigraph V) :
    ∃ S : Set V, S.Nonempty ∧
      (G.induce S).IsStronglyConnected ∧
      ∀ u v s, v ∈ S → G.Adj u v s → u ∈ S := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let anc : V → Finset V := fun v ↦ Finset.univ.filter (fun u ↦ Nonempty (G.SignedWalk u v))
  obtain ⟨v0, _, hv0_min⟩ :=
    Finset.exists_min_image Finset.univ (fun v ↦ (anc v).card) Finset.univ_nonempty
  let S : Set V := {u | Nonempty (G.SignedWalk u v0)}
  have hv0_mem : v0 ∈ S := ⟨.nil⟩
  have hclosed : ∀ u v s, v ∈ S → G.Adj u v s → u ∈ S := by
    intro u v s ⟨pv⟩ huv
    exact ⟨.cons huv pv⟩
  have hanc_eq : ∀ u ∈ S, anc u = anc v0 := by
    intro u ⟨pu⟩
    refine Finset.eq_of_subset_of_card_le ?_ (hv0_min u (Finset.mem_univ u))
    intro w hw
    simp only [anc, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    obtain ⟨pw⟩ := hw
    exact ⟨pw.append pu⟩
  have liftWalk : ∀ {a b : V} (p : G.SignedWalk a b) (hb : b ∈ S),
      ∃ (ha : a ∈ S), Nonempty ((G.induce S).SignedWalk ⟨a, ha⟩ ⟨b, hb⟩) := by
    intro a b p
    induction p with
    | nil => intro hb; exact ⟨hb, ⟨.nil⟩⟩
    | cons h _ ih =>
      intro hb
      obtain ⟨hmid, ⟨q'⟩⟩ := ih hb
      have ha : _ ∈ S := hclosed _ _ _ hmid h
      exact ⟨ha, ⟨.cons ((G.induce_adj S ⟨_, ha⟩ ⟨_, hmid⟩ _).mpr h) q'⟩⟩
  refine ⟨S, ⟨v0, hv0_mem⟩, ?_, hclosed⟩
  intro ⟨u, hu⟩ ⟨w, hw⟩
  have hv0_in_anc_w : v0 ∈ anc w := by
    rw [hanc_eq w hw]
    simp only [anc, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨.nil⟩
  simp only [anc, Finset.mem_filter, Finset.mem_univ, true_and] at hv0_in_anc_w
  obtain ⟨pu⟩ := hu
  obtain ⟨pw⟩ := hv0_in_anc_w
  obtain ⟨_, hwalk⟩ := liftWalk (pu.append pw) hw
  exact hwalk

/-! ### Lemma `lemma:sign-definite-graph-scc` and Harary/Akutsu balance partition -/

/-- **Lemma `lemma:sign-definite-graph-scc`** (`arXiv:2407.09015`, Section 3.2):
If a signed directed graph `G` is strongly connected and has either no negative cycle or no
positive cycle, then `G` is sign-definite (no ordered pair `(u, v)`, including `u = v`, carries
both a positive and a negative arc). -/
theorem lemma_sign_definite_graph_scc {G : SignedDigraph V}
    (hsc : G.IsStronglyConnected) (hno : ¬G.HasNegCycle ∨ ¬G.HasPosCycle) :
    G.IsSignDefinite := by
  intro u v ⟨hpos, hneg⟩
  by_cases huv : u = v
  · subst huv
    have hcPos : G.HasPosCycle :=
      ⟨u, .cons (s := .pos) hpos .nil, ⟨Nat.succ_pos 0, List.nodup_singleton u⟩, rfl⟩
    have hcNeg : G.HasNegCycle :=
      ⟨u, .cons (s := .neg) hneg .nil, ⟨Nat.succ_pos 0, List.nodup_singleton u⟩, rfl⟩
    exact hno.elim (· hcNeg) (· hcPos)
  · obtain ⟨p⟩ := hsc v u
    obtain ⟨q, hq_nodup, _⟩ := p.exists_simple_path
    let wPos : G.SignedWalk u u := .cons (s := .pos) hpos q
    let wNeg : G.SignedWalk u u := .cons (s := .neg) hneg q
    have hsimpPos : wPos.IsSimpleCycle := ⟨Nat.succ_pos _, hq_nodup⟩
    have hsimpNeg : wNeg.IsSimpleCycle := ⟨Nat.succ_pos _, hq_nodup⟩
    cases hqs : q.sign with
    | pos =>
      have hcPos : G.HasPosCycle := ⟨u, wPos, hsimpPos, by simp [wPos, SignedWalk.sign, hqs]⟩
      have hcNeg : G.HasNegCycle := ⟨u, wNeg, hsimpNeg, by simp [wNeg, SignedWalk.sign, hqs]⟩
      exact hno.elim (· hcNeg) (· hcPos)
    | neg =>
      have hcPos : G.HasPosCycle := ⟨u, wNeg, hsimpNeg, by simp [wNeg, SignedWalk.sign, hqs]⟩
      have hcNeg : G.HasNegCycle :=
        ⟨u, wPos, hsimpPos, by simp [wPos, SignedWalk.sign, hqs, Sign.flip]⟩
      exact hno.elim (· hcNeg) (· hcPos)

/-- Balance bipartition (Harary; Akutsu et al., 2012, Theorem 1): if a signed directed graph `G`
is strongly connected and has no negative cycle, then its vertices admit a 2-coloring
`c : V → Bool` such that every positive arc connects vertices of the same color and every
negative arc connects vertices of opposite colors. -/
theorem exists_balance_partition {G : SignedDigraph V}
    (hsc : G.IsStronglyConnected) (hnoNeg : ¬G.HasNegCycle) :
    ∃ c : V → Bool,
      (∀ u v, G.pos.Adj u v → c u = c v) ∧
      (∀ u v, G.neg.Adj u v → c u = !c v) := by
  classical
  by_cases hne : Nonempty V
  · obtain ⟨r0⟩ := hne
    have hsign_unique : ∀ (v : V) (p1 p2 : G.SignedWalk r0 v), p1.sign = p2.sign := by
      intro v p1 p2
      obtain ⟨q⟩ := hsc v r0
      have h1 : (p1.append q).sign = .pos := by
        cases h : (p1.append q).sign with
        | pos => rfl
        | neg =>
          obtain ⟨x, c, hc, hcneg, _⟩ := (p1.append q).exists_neg_simpleCycle_of_closed_walk h
          exact (hnoNeg ⟨x, c, hc, hcneg⟩).elim
      have h2 : (p2.append q).sign = .pos := by
        cases h : (p2.append q).sign with
        | pos => rfl
        | neg =>
          obtain ⟨x, c, hc, hcneg, _⟩ := (p2.append q).exists_neg_simpleCycle_of_closed_walk h
          exact (hnoNeg ⟨x, c, hc, hcneg⟩).elim
      rw [SignedWalk.sign_append, Sign.mul_eq_pos_iff] at h1 h2
      exact h1.trans h2.symm
    let c : V → Bool := fun v ↦ !(Classical.choice (hsc r0 v)).sign.isNeg
    refine ⟨c, ?_, ?_⟩
    · intro u v huv
      let pu := Classical.choice (hsc r0 u)
      let pv := Classical.choice (hsc r0 v)
      have heq := hsign_unique v (pu.append (.cons (s := .pos) huv .nil)) pv
      have hstep : (pu.append (.cons (s := .pos) huv .nil)).sign = pu.sign := by
        rw [SignedWalk.sign_append]; change pu.sign.mul (Sign.pos.mul .pos) = _; simp
      rw [hstep] at heq
      dsimp only [c]
      rw [← heq]
    · intro u v huv
      let pu := Classical.choice (hsc r0 u)
      let pv := Classical.choice (hsc r0 v)
      have heq := hsign_unique v (pu.append (.cons (s := .neg) huv .nil)) pv
      have hstep : (pu.append (.cons (s := .neg) huv .nil)).sign = pu.sign.flip := by
        rw [SignedWalk.sign_append]; change pu.sign.mul (Sign.neg.mul .pos) = _; simp
      rw [hstep] at heq
      dsimp only [c]
      rw [← heq]
      cases pu.sign <;> rfl
  · refine ⟨fun v ↦ (hne ⟨v⟩).elim, ?_, ?_⟩
    · intro u; exact (hne ⟨u⟩).elim
    · intro u; exact (hne ⟨u⟩).elim

end SignedDigraph

end Papers.arxiv_2407_09015
