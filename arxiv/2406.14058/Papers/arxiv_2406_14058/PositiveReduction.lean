module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Koshkin, "Is Peirce's reduction
   thesis gerrymandered?", arXiv:2406.14058v1, https://arxiv.org/abs/2406.14058v1, DOI:
   https://doi.org/10.2979/csp.2022.a886447. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_2406_14058.Relations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Invariant Positive Reduction Thesis and Positive Ternarity

This module formalizes Sections 5 and 6 of Sergiy Koshkin's
*"Is Peirce's reduction thesis gerrymandered?"* (`arXiv:2406.14058v1`):

1. **Positive explicated existential graphs (`PositiveExplicatedEG`)**: finite incidence
   pseudographs whose vertices are predicate occurrences `v : V` of arity `arity v`, whose
   external pendants `Fin n` have incidence degree at most `1` (no unexplicated free-variable
   branch points), and whose internal bonding edges `e : E` have incidence degree `2` (no
   unexplicated triple junctions or single-place dots).
2. **Disconnection implies multiplicative degeneracy (`isDegenerate_of_not_connected`)**: if the
   `n` external pendants do not lie in a single connected component of the underlying graph,
   then the represented relation factors as a Cartesian product over a nontrivial bipartition.
3. **Invariant positive irreducibility (`positive_irreducibility`,
   `triad_positively_reducible_iff_isDegenerate`)**: by the connected-graph edge bound
   `|V| ≤ |E| + 1` and the handshake degree sum, no non-degenerate triad can be represented by
   any positive explicated existential graph using only monads and dyads.
4. **Positive ternarity `ter⁺` (`positiveTernarity`, Definition `\ref{ter+}`)**: minimal triad
   count over subtrivalent positive explicated representations, proving `ter⁺(R) = n - 2` for
   every small non-degenerate `n`-ad (`n ≥ 3`), `ter⁺(I_n) = n - 2`, `ter⁺(R) = 0` for monads
   and dyads, and consolidation lemmas (Figure `\ref{Terop}`).

## Main declarations

- `Papers.arxiv_2406_14058.PositiveExplicatedEG`: positive explicated existential graph.
- `Papers.arxiv_2406_14058.PositiveExplicatedEG.eval`: relation represented by an existential
  graph.
- `Papers.arxiv_2406_14058.IsPositivelyReducibleTo`: representability by predicates of bounded
  arity.
- `Papers.arxiv_2406_14058.positive_irreducibility`: invariant positive irreducibility of
  non-degenerate triads.
- `Papers.arxiv_2406_14058.triad_positively_reducible_iff_isDegenerate`: characterization of
  positively reducible triads as multiplicatively degenerate triads.
- `Papers.arxiv_2406_14058.positiveTernarity`: positive ternarity invariant `ter⁺(R)`.
- `Papers.arxiv_2406_14058.positiveTernarity_eq_sub_two`: `ter⁺(R) = n - 2` for small
  non-degenerate `n`-ads (`n ≥ 3`).
- `Papers.arxiv_2406_14058.positiveTernarity_pluridentity`: `ter⁺(I_n) = n - 2` (`n ≥ 3`).

## Source correspondence

- `main.tex` (`arXiv:2406.14058v1`):
  - Section 5 (`\label{PRT+}`, Definitions 1–2): `PositiveExplicatedEG`,
    `IsPositivelyReducibleTo`, `PositiveExplicatedEG.isDegenerate_of_not_connected`,
    `positive_irreducibility`, `triad_positively_reducible_iff_isDegenerate`.
  - Section 6 (`\label{meas}`, Definition `\ref{ter+}`, Figure `\ref{Terop}`):
    `PositiveExplicatedEG.IsSubtrivalent`, `PositiveExplicatedEG.ternarity`, `positiveTernarity`,
    `le_positiveTernarity_of_not_isDegenerate`, `positiveTernarity_eq_sub_two`,
    `positiveTernarity_pluridentity`, `positiveTernarity_le_two_eq_zero`,
    `consolidate_triple_junction_monad`, `single_place_quantification_triad`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_14058

universe u

/-- A positive explicated existential graph representing an `n`-ary relation on `D`: predicate
vertices `v : V` of arity `arity v` have their places attached either to external loose-end ports
`Fin n` (each with at most one incident place) or to internal bonding edges `E` (each connecting
two distinct predicate places). -/
structure PositiveExplicatedEG (D : Type u) (n : ℕ) where
  /-- Type of predicate vertices. -/
  V : Type
  /-- Finiteness of predicate vertices. -/
  [instFintypeV : Fintype V]
  /-- Decidable equality on predicate vertices. -/
  [instDecidableEqV : DecidableEq V]
  /-- Arity (valency) of each predicate vertex. -/
  arity : V → ℕ
  /-- Predicate relation assigned to each vertex. -/
  pred : ∀ v : V, Relation D (arity v)
  /-- Type of internal bonding edges. -/
  E : Type
  /-- Finiteness of internal bonding edges. -/
  [instFintypeE : Fintype E]
  /-- Decidable equality on internal bonding edges. -/
  [instDecidableEqE : DecidableEq E]
  /-- Attachment of every predicate place to an external loose end or an internal bond. -/
  port : (Σ v : V, Fin (arity v)) → Fin n ⊕ E
  /-- Explication of free variables: no two predicate places share a loose end. -/
  port_inj_inl : ∀ u₁ u₂ p, port u₁ = Sum.inl p → port u₂ = Sum.inl p → u₁ = u₂
  /-- Explication of bound variables: each internal bond connects two distinct places. -/
  edge_endpoints : ∀ e : E, ∃ u₁ u₂ : Σ v : V, Fin (arity v),
    u₁ ≠ u₂ ∧ ∀ u, port u = Sum.inr e ↔ u = u₁ ∨ u = u₂

attribute [local instance] PositiveExplicatedEG.instFintypeV PositiveExplicatedEG.instDecidableEqV
  PositiveExplicatedEG.instFintypeE PositiveExplicatedEG.instDecidableEqE

namespace PositiveExplicatedEG

variable {D : Type u} {n : ℕ}

/-- Semantic evaluation of a positive explicated existential graph as an `n`-ary relation on `D`. -/
def eval (G : PositiveExplicatedEG D n) : Relation D n :=
  fun x ↦ ∃ y : G.E → D, ∀ v : G.V, G.pred v (fun j ↦ Sum.elim x y (G.port ⟨v, j⟩))

theorem eval_def (G : PositiveExplicatedEG D n) (x : Fin n → D) :
    G.eval x ↔ ∃ y : G.E → D, ∀ v : G.V, G.pred v (fun j ↦ Sum.elim x y (G.port ⟨v, j⟩)) :=
  Iff.rfl

/-- An existential graph is *subtrivalent* if every predicate vertex has arity at most `3`. -/
def IsSubtrivalent (G : PositiveExplicatedEG D n) : Prop :=
  ∀ v : G.V, G.arity v ≤ 3

theorem isSubtrivalent_def (G : PositiveExplicatedEG D n) :
    G.IsSubtrivalent ↔ ∀ v : G.V, G.arity v ≤ 3 :=
  Iff.rfl

/-- The *ternarity* of a positive explicated existential graph is the number of triadic
(`arity = 3`) predicate vertices in it. -/
def ternarity (G : PositiveExplicatedEG D n) : ℕ :=
  (Finset.univ.filter (fun v : G.V ↦ G.arity v = 3)).card

theorem ternarity_def (G : PositiveExplicatedEG D n) :
    G.ternarity = (Finset.univ.filter (fun v : G.V ↦ G.arity v = 3)).card :=
  rfl

/-- Underlying simple incidence graph on `G.V ⊕ Fin n` obtained by collapsing predicates into
vertices and placing pendant vertices at the `n` loose ends. -/
def graph (G : PositiveExplicatedEG D n) : SimpleGraph (G.V ⊕ Fin n) where
  Adj a b := match a, b with
    | Sum.inl v₁, Sum.inl v₂ =>
      v₁ ≠ v₂ ∧ ∃ (j₁ : Fin (G.arity v₁)) (j₂ : Fin (G.arity v₂)) (e : G.E),
        G.port ⟨v₁, j₁⟩ = Sum.inr e ∧ G.port ⟨v₂, j₂⟩ = Sum.inr e
    | Sum.inl v, Sum.inr p => ∃ j : Fin (G.arity v), G.port ⟨v, j⟩ = Sum.inl p
    | Sum.inr p, Sum.inl v => ∃ j : Fin (G.arity v), G.port ⟨v, j⟩ = Sum.inl p
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    rintro (v₁ | p₁) (v₂ | p₂) h
    · exact ⟨h.1.symm, let ⟨j₁, j₂, e, h₁, h₂⟩ := h.2; ⟨j₂, j₁, e, h₂, h₁⟩⟩
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun a ↦ by
    cases a <;> simp⟩

@[simp]
theorem graph_adj_inl_inl (G : PositiveExplicatedEG D n) (v₁ v₂ : G.V) :
    G.graph.Adj (Sum.inl v₁) (Sum.inl v₂) ↔
      v₁ ≠ v₂ ∧ ∃ (j₁ : Fin (G.arity v₁)) (j₂ : Fin (G.arity v₂)) (e : G.E),
        G.port ⟨v₁, j₁⟩ = Sum.inr e ∧ G.port ⟨v₂, j₂⟩ = Sum.inr e :=
  Iff.rfl

@[simp]
theorem graph_adj_inl_inr (G : PositiveExplicatedEG D n) (v : G.V) (p : Fin n) :
    G.graph.Adj (Sum.inl v) (Sum.inr p) ↔ ∃ j : Fin (G.arity v), G.port ⟨v, j⟩ = Sum.inl p :=
  Iff.rfl

@[simp]
theorem graph_adj_inr_inl (G : PositiveExplicatedEG D n) (p : Fin n) (v : G.V) :
    G.graph.Adj (Sum.inr p) (Sum.inl v) ↔ ∃ j : Fin (G.arity v), G.port ⟨v, j⟩ = Sum.inl p :=
  Iff.rfl

@[simp]
theorem graph_adj_inr_inr (G : PositiveExplicatedEG D n) (p₁ p₂ : Fin n) :
    G.graph.Adj (Sum.inr p₁) (Sum.inr p₂) ↔ False := by
  simp [graph]

private def elimSum {α : Type*} {β : Type*} {γ : Sort*} (s : α ⊕ β)
    (fl : ∀ a, s = Sum.inl a → γ) (fr : ∀ b, s = Sum.inr b → γ) : γ :=
  match s with
  | Sum.inl a => fl a rfl
  | Sum.inr b => fr b rfl

private lemma elimSum_inl {α β γ : Type*} {s : α ⊕ β} {a : α} (hs : s = Sum.inl a)
    (fl : ∀ a', s = Sum.inl a' → γ) (fr : ∀ b', s = Sum.inr b' → γ) :
    elimSum s fl fr = fl a hs := by
  subst hs; rfl

private lemma elimSum_inr {α β γ : Type*} {s : α ⊕ β} {b : β} (hs : s = Sum.inr b)
    (fl : ∀ a', s = Sum.inl a' → γ) (fr : ∀ b', s = Sum.inr b' → γ) :
    elimSum s fl fr = fr b hs := by
  subst hs; rfl

private lemma elimSum_eq_sum_elim {α β γ : Type*} (s : α ⊕ β)
    (fl : ∀ a, s = Sum.inl a → γ) (fr : ∀ b, s = Sum.inr b → γ)
    (gl : α → γ) (gr : β → γ)
    (hfl : ∀ a (h : s = Sum.inl a), fl a h = gl a)
    (hfr : ∀ b (h : s = Sum.inr b), fr b h = gr b) :
    elimSum s fl fr = Sum.elim gl gr s := by
  cases s with
  | inl a => exact hfl a rfl
  | inr b => exact hfr b rfl

/-- If an external loose end `p₀` has no incident predicate place, `G.eval` is independent of
`x p₀` and hence multiplicatively degenerate whenever `2 ≤ n`. -/
theorem isDegenerate_of_unattached_port (G : PositiveExplicatedEG D n) (hn : 2 ≤ n)
    (p₀ : Fin n) (hunatt : ∀ u, G.port u ≠ Sum.inl p₀) :
    IsDegenerate G.eval := by
  have hne : (Finset.univ.erase p₀).Nonempty := by
    have hcard : 1 ≤ (Finset.univ.erase p₀).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ, Fintype.card_fin]
      omega
    exact Finset.card_pos.mp hcard
  obtain ⟨q₀, hq₀⟩ := hne
  refine ⟨⟨{p₀}, Finset.univ.erase p₀, ⟨p₀, by simp⟩, ⟨q₀, hq₀⟩,
    by simp, by ext q; by_cases hq : q = p₀ <;> simp [hq]⟩,
    fun _ ↦ True,
    fun xR ↦ G.eval (fun q ↦ if hq : q = p₀ then xR ⟨q₀, hq₀⟩ else xR ⟨q, by simp [hq]⟩),
    fun x ↦ ?_⟩
  simp only [true_and, eval_def]
  constructor <;> rintro ⟨y, hy⟩ <;> refine ⟨y, fun v ↦ ?_⟩ <;>
    have hv := hy v <;> convert hv using 1 <;> ext j <;>
    cases hport : G.port ⟨v, j⟩ with
    | inr e => rfl
    | inl q =>
      have hqp : q ≠ p₀ := fun h ↦ hunatt ⟨v, j⟩ (h ▸ hport)
      simp [hqp]

/-- If two external loose ends `p₀` and `p₁` lie in different connected components of `G.graph`,
then `G.eval` factors as a Cartesian product and is multiplicatively degenerate. -/
theorem isDegenerate_of_not_connected (G : PositiveExplicatedEG D n)
    (p₀ p₁ : Fin n) (hnot : ¬ G.graph.Reachable (Sum.inr p₀) (Sum.inr p₁)) :
    IsDegenerate G.eval := by
  classical
  let leftSet : Finset (Fin n) :=
    Finset.univ.filter (fun p : Fin n ↦ G.graph.Reachable (Sum.inr p₀) (Sum.inr p))
  let rightSet : Finset (Fin n) :=
    Finset.univ.filter (fun p : Fin n ↦ ¬ G.graph.Reachable (Sum.inr p₀) (Sum.inr p))
  have hp₀L : p₀ ∈ leftSet := by simp [leftSet]
  have hp₁R : p₁ ∈ rightSet := by simp [rightSet, hnot]
  have hdisj : Disjoint leftSet rightSet := by
    rw [Finset.disjoint_left]
    intro p hpL hpR
    simp only [leftSet, rightSet, Finset.mem_filter, Finset.mem_univ, true_and] at hpL hpR
    exact hpR hpL
  have hunion : leftSet ∪ rightSet = Finset.univ := by
    ext p
    simp only [leftSet, rightSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ em _⟩
  let bp : NontrivialBipartition n :=
    ⟨leftSet, rightSet, ⟨p₀, hp₀L⟩, ⟨p₁, hp₁R⟩, hdisj, hunion⟩
  let VL : G.V → Prop := fun v ↦ G.graph.Reachable (Sum.inr p₀) (Sum.inl v)
  let EL : G.E → Prop := fun e ↦ ∀ u, G.port u = Sum.inr e → VL u.1
  have hedge_coh : ∀ (e : G.E) (u : Σ v : G.V, Fin (G.arity v)),
      G.port u = Sum.inr e → (EL e ↔ VL u.1) := by
    intro e u hu
    refine ⟨fun hEL ↦ hEL u hu, fun hVL w hw ↦ ?_⟩
    by_cases hvw : u.1 = w.1
    · exact hvw ▸ hVL
    · exact hVL.trans (SimpleGraph.Adj.reachable ((G.graph_adj_inl_inl u.1 w.1).mpr
        ⟨hvw, u.2, w.2, e, hu, hw⟩))
  have hportL : ∀ {v : G.V} {j : Fin (G.arity v)} {p : Fin n},
      VL v → G.port ⟨v, j⟩ = Sum.inl p → p ∈ bp.left := by
    intro v j p hVL hp
    simp only [bp, leftSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hVL.trans (SimpleGraph.Adj.reachable ((G.graph_adj_inl_inr v p).mpr ⟨j, hp⟩))
  have hportR : ∀ {v : G.V} {j : Fin (G.arity v)} {p : Fin n},
      ¬ VL v → G.port ⟨v, j⟩ = Sum.inl p → p ∈ bp.right := by
    intro v j p hnVL hp
    simp only [bp, rightSet, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hreach
    exact hnVL (hreach.trans (SimpleGraph.Adj.reachable ((G.graph_adj_inr_inl p v).mpr ⟨j, hp⟩)))
  let P : (bp.left → D) → Prop := fun xL ↦
    ∃ yL : {e : G.E // EL e} → D, ∀ (v : G.V) (hv : VL v),
      G.pred v (fun j ↦
        elimSum (G.port ⟨v, j⟩)
          (fun p h ↦ xL ⟨p, hportL hv h⟩)
          (fun e h ↦ yL ⟨e, (hedge_coh e ⟨v, j⟩ h).mpr hv⟩))
  let Q : (bp.right → D) → Prop := fun xR ↦
    ∃ yR : {e : G.E // ¬ EL e} → D, ∀ (v : G.V) (hv : ¬ VL v),
      G.pred v (fun j ↦
        elimSum (G.port ⟨v, j⟩)
          (fun p h ↦ xR ⟨p, hportR hv h⟩)
          (fun e h ↦ yR ⟨e, fun hEL ↦ hv ((hedge_coh e ⟨v, j⟩ h).mp hEL)⟩))
  refine ⟨bp, P, Q, fun x ↦ ?_⟩
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨⟨fun e ↦ y e.1, fun v hv ↦ ?_⟩, ⟨fun e ↦ y e.1, fun v hv ↦ ?_⟩⟩
    · convert hy v using 1
      ext j
      exact elimSum_eq_sum_elim (G.port ⟨v, j⟩) _ _ x y (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    · convert hy v using 1
      ext j
      exact elimSum_eq_sum_elim (G.port ⟨v, j⟩) _ _ x y (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · rintro ⟨⟨yL, hyL⟩, ⟨yR, hyR⟩⟩
    refine ⟨fun e ↦ if h : EL e then yL ⟨e, h⟩ else yR ⟨e, h⟩, fun v ↦ ?_⟩
    by_cases hv : VL v
    · convert hyL v hv using 1
      ext j
      refine (elimSum_eq_sum_elim (G.port ⟨v, j⟩) _ _ x
        (fun e ↦ if h : EL e then yL ⟨e, h⟩ else yR ⟨e, h⟩)
        (fun _ _ ↦ rfl) (fun e h ↦ ?_)).symm
      have he : EL e := (hedge_coh e ⟨v, j⟩ h).mpr hv
      simp [he]
    · convert hyR v hv using 1
      ext j
      refine (elimSum_eq_sum_elim (G.port ⟨v, j⟩) _ _ x
        (fun e ↦ if h : EL e then yL ⟨e, h⟩ else yR ⟨e, h⟩)
        (fun _ _ ↦ rfl) (fun e h ↦ ?_)).symm
      have he : ¬ EL e := fun hEL ↦ hv ((hedge_coh e ⟨v, j⟩ h).mp hEL)
      simp [he]

/-- Connected-component handshake and spanning-tree degree-sum inequality: if `G` is
non-degenerate and `3 ≤ n`, then the connected component `V_C` of the loose ends contains at least
one predicate vertex and satisfies `2 * V_C.card + n - 2 ≤ ∑ v ∈ V_C, G.arity v`. -/
theorem connected_component_degree_bound (G : PositiveExplicatedEG D n) (hn : 3 ≤ n)
    (hnd : ¬ IsDegenerate G.eval) :
    ∃ VC : Finset G.V, 1 ≤ VC.card ∧ 2 * VC.card + n - 2 ≤ ∑ v ∈ VC, G.arity v := by
  classical
  have hatt : ∀ p : Fin n, ∃ u, G.port u = Sum.inl p := by
    intro p
    by_contra hno
    push Not at hno
    exact hnd (G.isDegenerate_of_unattached_port (by omega) p hno)
  let p₀ : Fin n := ⟨0, by omega⟩
  have hreach_all : ∀ p : Fin n, G.graph.Reachable (Sum.inr p₀) (Sum.inr p) := by
    intro p
    by_contra hnot
    exact hnd (G.isDegenerate_of_not_connected p₀ p hnot)
  let WSet : Set (G.V ⊕ Fin n) := {w | G.graph.Reachable (Sum.inr p₀) w}
  have : Nonempty WSet := ⟨⟨Sum.inr p₀, SimpleGraph.Reachable.refl _⟩⟩
  let C : SimpleGraph WSet := G.graph.induce WSet
  have hC_conn : C.Connected := by
    refine ⟨fun a b ↦ ?_⟩
    suffices h0 : ∀ (x y : G.V ⊕ Fin n) (hx : x ∈ WSet) (hy : y ∈ WSet),
        G.graph.Reachable x y → C.Reachable ⟨x, hx⟩ ⟨y, hy⟩ from
      (h0 _ _ (SimpleGraph.Reachable.refl _) a.2 a.2).symm.trans
        (h0 _ _ (SimpleGraph.Reachable.refl _) b.2 b.2)
    rintro x y hx hy ⟨walk⟩
    induction walk with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hadj hwalk ih =>
      have hy' : y ∈ WSet := hx.trans (SimpleGraph.Adj.reachable hadj)
      have hstep : C.Adj ⟨x, hx⟩ ⟨y, hy'⟩ := hadj
      exact (SimpleGraph.Adj.reachable hstep).trans (ih hy' hy)
  let VC : Finset G.V :=
    Finset.univ.filter (fun v : G.V ↦ G.graph.Reachable (Sum.inr p₀) (Sum.inl v))
  let EC : Finset G.E :=
    Finset.univ.filter (fun e : G.E ↦ ∀ u, G.port u = Sum.inr e → u.1 ∈ VC)
  have hW_card : Nat.card WSet = VC.card + n := by
    rw [Nat.card_eq_fintype_card]
    have heq : Fintype.card WSet = Fintype.card (VC ⊕ Fin n) := by
      refine Fintype.card_congr ⟨fun w ↦ match w with
        | ⟨Sum.inl v, hv⟩ => Sum.inl ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
        | ⟨Sum.inr p, _⟩ => Sum.inr p,
        fun s ↦ match s with
        | Sum.inl v => ⟨Sum.inl v.1, (Finset.mem_filter.mp v.2).2⟩
        | Sum.inr p => ⟨Sum.inr p, hreach_all p⟩,
        fun w ↦ by rcases w with ⟨v | p, hv⟩ <;> rfl,
        fun s ↦ by rcases s with v | p <;> rfl⟩
    rw [heq, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
  -- Map each edge of `C` injectively into `Fin n ⊕ EC`
  have hC_edge_le : Nat.card C.edgeSet ≤ n + EC.card := by
    rw [Nat.card_eq_fintype_card]
    let f : C.edgeSet → Fin n ⊕ EC := fun s ↦
      match (Quot.out s.1).1.1, (Quot.out s.1).2.1 with
      | Sum.inl _, Sum.inr p => Sum.inl p
      | Sum.inr p, Sum.inl _ => Sum.inl p
      | Sum.inl v₁, Sum.inl v₂ =>
        if h : ∃ e : G.E, e ∈ EC ∧
            ∃ (u₁ u₂ : Σ v : G.V, Fin (G.arity v)),
              u₁.1 = v₁ ∧ u₂.1 = v₂ ∧ G.port u₁ = Sum.inr e ∧ G.port u₂ = Sum.inr e then
          Sum.inr ⟨Classical.choose h, (Classical.choose_spec h).1⟩
        else
          Sum.inl p₀
      | Sum.inr _, Sum.inr _ => Sum.inl p₀
    have hf_inj : Function.Injective f := by
      intro s₁ s₂ hfeq
      have hq₁ := s₁.2; rw [← Quot.out_eq s₁.1] at hq₁
      have hq₂ := s₂.2; rw [← Quot.out_eq s₂.1] at hq₂
      dsimp only [f] at hfeq
      set a₁ := (Quot.out s₁.1).1
      set b₁ := (Quot.out s₁.1).2
      set a₂ := (Quot.out s₂.1).1
      set b₂ := (Quot.out s₂.1).2
      have mk_hex : ∀ {x y : WSet} {vx wy : G.V},
          x.1 = Sum.inl vx → y.1 = Sum.inl wy → G.graph.Adj (Sum.inl vx) (Sum.inl wy) →
          ∃ e : G.E, e ∈ EC ∧
            ∃ (u₁ u₂ : Σ v : G.V, Fin (G.arity v)),
              u₁.1 = vx ∧ u₂.1 = wy ∧ G.port u₁ = Sum.inr e ∧ G.port u₂ = Sum.inr e := by
        intro x y vx wy hx hy hadj
        obtain ⟨hvw, j₁, j₂, e, hp₁, hp₂⟩ := (G.graph_adj_inl_inl vx wy).mp hadj
        refine ⟨e, ?_, ⟨vx, j₁⟩, ⟨wy, j₂⟩, rfl, rfl, hp₁, hp₂⟩
        simp only [EC, Finset.mem_filter, Finset.mem_univ, true_and]
        intro u hu
        obtain ⟨u₁, u₂, _, h12⟩ := G.edge_endpoints e
        have hv₁_mem : vx ∈ VC :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx ▸ x.2⟩
        have hv₂_mem : wy ∈ VC :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy ▸ y.2⟩
        rcases (h12 u).mp hu with rfl | rfl
        · rcases (h12 ⟨vx, j₁⟩).mp hp₁ with h1 | h1
          · exact (congrArg Sigma.fst h1) ▸ hv₁_mem
          · rcases (h12 ⟨wy, j₂⟩).mp hp₂ with h2 | h2
            · exact (congrArg Sigma.fst h2) ▸ hv₂_mem
            · exact False.elim (hvw (congrArg Sigma.fst (h1.trans h2.symm)))
        · rcases (h12 ⟨vx, j₁⟩).mp hp₁ with h1 | h1
          · rcases (h12 ⟨wy, j₂⟩).mp hp₂ with h2 | h2
            · exact False.elim (hvw (congrArg Sigma.fst (h1.trans h2.symm)))
            · exact (congrArg Sigma.fst h2) ▸ hv₂_mem
          · exact (congrArg Sigma.fst h1) ▸ hv₁_mem
      cases ha₁ : a₁.1 with
      | inr p₁ =>
        cases hb₁ : b₁.1 with
        | inr q₁ =>
          have hadj' : G.graph.Adj (Sum.inr p₁) (Sum.inr q₁) := ha₁ ▸ hb₁ ▸ hq₁
          exact False.elim ((G.graph_adj_inr_inr p₁ q₁).mp hadj')
        | inl v₁ =>
          have hadj₁ : G.graph.Adj (Sum.inr p₁) (Sum.inl v₁) := ha₁ ▸ hb₁ ▸ hq₁
          obtain ⟨j₁, hj₁⟩ := (G.graph_adj_inr_inl p₁ v₁).mp hadj₁
          cases ha₂ : a₂.1 with
          | inr p₂ =>
            cases hb₂ : b₂.1 with
            | inr q₂ =>
              have hadj' : G.graph.Adj (Sum.inr p₂) (Sum.inr q₂) := ha₂ ▸ hb₂ ▸ hq₂
              exact False.elim ((G.graph_adj_inr_inr p₂ q₂).mp hadj')
            | inl v₂ =>
              rw [ha₁, hb₁, ha₂, hb₂] at hfeq
              simp only [Sum.inl.injEq] at hfeq
              subst hfeq
              have hadj₂ : G.graph.Adj (Sum.inr p₁) (Sum.inl v₂) := ha₂ ▸ hb₂ ▸ hq₂
              obtain ⟨j₂, hj₂⟩ := (G.graph_adj_inr_inl p₁ v₂).mp hadj₂
              have hv12 : v₁ = v₂ :=
                congrArg Sigma.fst (G.port_inj_inl ⟨v₁, j₁⟩ ⟨v₂, j₂⟩ p₁ hj₁ hj₂)
              subst hv12
              apply Subtype.ext
              rw [← Quot.out_eq s₁.1, ← Quot.out_eq s₂.1]
              have haeq : a₁ = a₂ := Subtype.ext (ha₁.trans ha₂.symm)
              have hbeq : b₁ = b₂ := Subtype.ext (hb₁.trans hb₂.symm)
              exact congrArg₂ Sym2.mk haeq hbeq
          | inl v₂ =>
            cases hb₂ : b₂.1 with
            | inl w₂ =>
              have hadj₂ : G.graph.Adj (Sum.inl v₂) (Sum.inl w₂) := ha₂ ▸ hb₂ ▸ hq₂
              have hex₂ := mk_hex ha₂ hb₂ hadj₂
              rw [ha₁, hb₁, ha₂, hb₂] at hfeq
              dsimp only at hfeq
              rw [dite_eq_left hex₂] at hfeq
              cases hfeq
            | inr p₂ =>
              rw [ha₁, hb₁, ha₂, hb₂] at hfeq
              simp only [Sum.inl.injEq] at hfeq
              subst hfeq
              have hadj₂ : G.graph.Adj (Sum.inl v₂) (Sum.inr p₁) := ha₂ ▸ hb₂ ▸ hq₂
              obtain ⟨j₂, hj₂⟩ := (G.graph_adj_inl_inr v₂ p₁).mp hadj₂
              have hv12 : v₁ = v₂ :=
                congrArg Sigma.fst (G.port_inj_inl ⟨v₁, j₁⟩ ⟨v₂, j₂⟩ p₁ hj₁ hj₂)
              subst hv12
              apply Subtype.ext
              rw [← Quot.out_eq s₁.1, ← Quot.out_eq s₂.1]
              have haeq : a₁ = b₂ := Subtype.ext (ha₁.trans hb₂.symm)
              have hbeq : b₁ = a₂ := Subtype.ext (hb₁.trans ha₂.symm)
              exact (congrArg₂ Sym2.mk haeq hbeq).trans Sym2.eq_swap
      | inl v₁ =>
        cases hb₁ : b₁.1 with
        | inr p₁ =>
          have hadj₁ : G.graph.Adj (Sum.inl v₁) (Sum.inr p₁) := ha₁ ▸ hb₁ ▸ hq₁
          obtain ⟨j₁, hj₁⟩ := (G.graph_adj_inl_inr v₁ p₁).mp hadj₁
          cases ha₂ : a₂.1 with
          | inr p₂ =>
            cases hb₂ : b₂.1 with
            | inr q₂ =>
              have hadj' : G.graph.Adj (Sum.inr p₂) (Sum.inr q₂) := ha₂ ▸ hb₂ ▸ hq₂
              exact False.elim ((G.graph_adj_inr_inr p₂ q₂).mp hadj')
            | inl v₂ =>
              rw [ha₁, hb₁, ha₂, hb₂] at hfeq
              simp only [Sum.inl.injEq] at hfeq
              subst hfeq
              have hadj₂ : G.graph.Adj (Sum.inr p₁) (Sum.inl v₂) := ha₂ ▸ hb₂ ▸ hq₂
              obtain ⟨j₂, hj₂⟩ := (G.graph_adj_inr_inl p₁ v₂).mp hadj₂
              have hv12 : v₁ = v₂ :=
                congrArg Sigma.fst (G.port_inj_inl ⟨v₁, j₁⟩ ⟨v₂, j₂⟩ p₁ hj₁ hj₂)
              subst hv12
              apply Subtype.ext
              rw [← Quot.out_eq s₁.1, ← Quot.out_eq s₂.1]
              have haeq : a₁ = b₂ := Subtype.ext (ha₁.trans hb₂.symm)
              have hbeq : b₁ = a₂ := Subtype.ext (hb₁.trans ha₂.symm)
              exact (congrArg₂ Sym2.mk haeq hbeq).trans Sym2.eq_swap
          | inl v₂ =>
            cases hb₂ : b₂.1 with
            | inl w₂ =>
              have hadj₂ : G.graph.Adj (Sum.inl v₂) (Sum.inl w₂) := ha₂ ▸ hb₂ ▸ hq₂
              have hex₂ := mk_hex ha₂ hb₂ hadj₂
              rw [ha₁, hb₁, ha₂, hb₂] at hfeq
              dsimp only at hfeq
              rw [dite_eq_left hex₂] at hfeq
              cases hfeq
            | inr p₂ =>
              rw [ha₁, hb₁, ha₂, hb₂] at hfeq
              simp only [Sum.inl.injEq] at hfeq
              subst hfeq
              have hadj₂ : G.graph.Adj (Sum.inl v₂) (Sum.inr p₁) := ha₂ ▸ hb₂ ▸ hq₂
              obtain ⟨j₂, hj₂⟩ := (G.graph_adj_inl_inr v₂ p₁).mp hadj₂
              have hv12 : v₁ = v₂ :=
                congrArg Sigma.fst (G.port_inj_inl ⟨v₁, j₁⟩ ⟨v₂, j₂⟩ p₁ hj₁ hj₂)
              subst hv12
              apply Subtype.ext
              rw [← Quot.out_eq s₁.1, ← Quot.out_eq s₂.1]
              have haeq : a₁ = a₂ := Subtype.ext (ha₁.trans ha₂.symm)
              have hbeq : b₁ = b₂ := Subtype.ext (hb₁.trans hb₂.symm)
              exact congrArg₂ Sym2.mk haeq hbeq
        | inl w₁ =>
          have hadj₁ : G.graph.Adj (Sum.inl v₁) (Sum.inl w₁) := ha₁ ▸ hb₁ ▸ hq₁
          have hex₁ := mk_hex ha₁ hb₁ hadj₁
          cases ha₂ : a₂.1 with
          | inr p₂ =>
            cases hb₂ : b₂.1 with
            | inr q₂ =>
              have hadj' : G.graph.Adj (Sum.inr p₂) (Sum.inr q₂) := ha₂ ▸ hb₂ ▸ hq₂
              exact False.elim ((G.graph_adj_inr_inr p₂ q₂).mp hadj')
            | inl v₂ =>
              rw [ha₁, hb₁, ha₂, hb₂] at hfeq
              dsimp only at hfeq
              rw [dite_eq_left hex₁] at hfeq
              cases hfeq
          | inl v₂ =>
            cases hb₂ : b₂.1 with
            | inr p₂ =>
              rw [ha₁, hb₁, ha₂, hb₂] at hfeq
              dsimp only at hfeq
              rw [dite_eq_left hex₁] at hfeq
              cases hfeq
            | inl w₂ =>
              have hadj₂ : G.graph.Adj (Sum.inl v₂) (Sum.inl w₂) := ha₂ ▸ hb₂ ▸ hq₂
              have hex₂ := mk_hex ha₂ hb₂ hadj₂
              rw [ha₁, hb₁, ha₂, hb₂] at hfeq
              dsimp only at hfeq
              rw [dite_eq_left hex₁, dite_eq_left hex₂] at hfeq
              simp only [Sum.inr.injEq, Subtype.mk.injEq] at hfeq
              set e₁ := Classical.choose hex₁
              obtain ⟨u₁', w₁', hu₁'_eq, hw₁'_eq, he₁_1, he₁_2⟩ := (Classical.choose_spec hex₁).2
              obtain ⟨u₂', w₂', hu₂'_eq, hw₂'_eq, he₂_1, he₂_2⟩ := (Classical.choose_spec hex₂).2
              rw [← hfeq] at he₂_1 he₂_2
              obtain ⟨u₁, u₂, _, h12⟩ := G.edge_endpoints e₁
              have hvw₁ : v₁ ≠ w₁ := ((G.graph_adj_inl_inl v₁ w₁).mp hadj₁).1
              have hvw₂ : v₂ ≠ w₂ := ((G.graph_adj_inl_inl v₂ w₂).mp hadj₂).1
              have hset₁ : ({v₁, w₁} : Finset G.V) = {u₁.1, u₂.1} := by
                rcases (h12 u₁').mp he₁_1 with h1 | h1 <;>
                  rcases (h12 w₁').mp he₁_2 with h2 | h2
                · exact False.elim (hvw₁ (hu₁'_eq.symm.trans
                    ((congrArg Sigma.fst (h1.trans h2.symm)).trans hw₁'_eq)))
                · rw [← hu₁'_eq, ← hw₁'_eq, congrArg Sigma.fst h1, congrArg Sigma.fst h2]
                · rw [← hu₁'_eq, ← hw₁'_eq, congrArg Sigma.fst h1, congrArg Sigma.fst h2,
                    Finset.pair_comm]
                · exact False.elim (hvw₁ (hu₁'_eq.symm.trans
                    ((congrArg Sigma.fst (h1.trans h2.symm)).trans hw₁'_eq)))
              have hset₂ : ({v₂, w₂} : Finset G.V) = {u₁.1, u₂.1} := by
                rcases (h12 u₂').mp he₂_1 with h1 | h1 <;>
                  rcases (h12 w₂').mp he₂_2 with h2 | h2
                · exact False.elim (hvw₂ (hu₂'_eq.symm.trans
                    ((congrArg Sigma.fst (h1.trans h2.symm)).trans hw₂'_eq)))
                · rw [← hu₂'_eq, ← hw₂'_eq, congrArg Sigma.fst h1, congrArg Sigma.fst h2]
                · rw [← hu₂'_eq, ← hw₂'_eq, congrArg Sigma.fst h1, congrArg Sigma.fst h2,
                    Finset.pair_comm]
                · exact False.elim (hvw₂ (hu₂'_eq.symm.trans
                    ((congrArg Sigma.fst (h1.trans h2.symm)).trans hw₂'_eq)))
              have hpair : ({v₁, w₁} : Finset G.V) = {v₂, w₂} := hset₁.trans hset₂.symm
              apply Subtype.ext
              rw [← Quot.out_eq s₁.1, ← Quot.out_eq s₂.1]
              rcases Finset.Subset.antisymm_iff.mp hpair with ⟨hsub, _⟩
              have hv₁_mem : v₁ ∈ ({v₂, w₂} : Finset G.V) := hsub (by simp)
              have hw₁_mem : w₁ ∈ ({v₂, w₂} : Finset G.V) := hsub (by simp)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv₁_mem hw₁_mem
              rcases hv₁_mem with rfl | rfl <;> rcases hw₁_mem with hww | hww
              · exact False.elim (hvw₁ hww.symm)
              · subst hww
                have haeq : a₁ = a₂ := Subtype.ext (ha₁.trans ha₂.symm)
                have hbeq : b₁ = b₂ := Subtype.ext (hb₁.trans hb₂.symm)
                exact congrArg₂ Sym2.mk haeq hbeq
              · subst hww
                have haeq : a₁ = b₂ := Subtype.ext (ha₁.trans hb₂.symm)
                have hbeq : b₁ = a₂ := Subtype.ext (hb₁.trans ha₂.symm)
                exact (congrArg₂ Sym2.mk haeq hbeq).trans Sym2.eq_swap
              · exact False.elim (hvw₁ hww.symm)
    calc
      Fintype.card C.edgeSet ≤ Fintype.card (Fin n ⊕ EC) := Fintype.card_le_of_injective f hf_inj
      _ = n + EC.card := by simp
  have htree := hC_conn.card_vert_le_card_edgeSet_add_one
  rw [hW_card] at htree
  have hVC_le_EC : VC.card ≤ EC.card + 1 := by omega
  -- Handshake identity restricted to `VC`: `∑ v ∈ VC, G.arity v = n + 2 * EC.card`
  have hhandshake : ∑ v ∈ VC, G.arity v = n + 2 * EC.card := by
    have hsum_card : ∑ v ∈ VC, G.arity v = Fintype.card (Σ v : VC, Fin (G.arity v.1)) := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin, Finset.sum_coe_sort]
    rw [hsum_card]
    have hbij : (Σ v : VC, Fin (G.arity v.1)) ≃ Fin n ⊕ (EC × Bool) := by
      refine
        { toFun := fun u ↦
            elimSum (G.port ⟨u.1.1, u.2⟩)
              (fun p _ ↦ Sum.inl p)
              (fun e h ↦
                have heC : e ∈ EC := by
                  simp only [EC, Finset.mem_filter, Finset.mem_univ, true_and]
                  intro w hw
                  obtain ⟨u₁, u₂, _, h12⟩ := G.edge_endpoints e
                  have hv₁ : u₁.1 ∈ VC := by
                    rcases (h12 ⟨u.1.1, u.2⟩).mp h with h1 | h2
                    · exact (congrArg Sigma.fst h1) ▸ u.1.2
                    · by_cases hsame : u₁.1 = u.1.1
                      · exact hsame ▸ u.1.2
                      · have hv := (Finset.mem_filter.mp u.1.2).2
                        have hadj' : G.graph.Adj (Sum.inl u.1.1) (Sum.inl u₁.1) :=
                          (G.graph_adj_inl_inl u.1.1 u₁.1).mpr
                            ⟨Ne.symm hsame, u.2, u₁.2, e, h, (h12 u₁).mpr (Or.inl rfl)⟩
                        exact Finset.mem_filter.mpr
                          ⟨Finset.mem_univ _, hv.trans (SimpleGraph.Adj.reachable hadj')⟩
                  have hv₂ : u₂.1 ∈ VC := by
                    rcases (h12 ⟨u.1.1, u.2⟩).mp h with h1 | h2
                    · by_cases hsame : u₂.1 = u.1.1
                      · exact hsame ▸ u.1.2
                      · have hv := (Finset.mem_filter.mp u.1.2).2
                        have hadj' : G.graph.Adj (Sum.inl u.1.1) (Sum.inl u₂.1) :=
                          (G.graph_adj_inl_inl u.1.1 u₂.1).mpr
                            ⟨Ne.symm hsame, u.2, u₂.2, e, h, (h12 u₂).mpr (Or.inr rfl)⟩
                        exact Finset.mem_filter.mpr
                          ⟨Finset.mem_univ _, hv.trans (SimpleGraph.Adj.reachable hadj')⟩
                    · exact (congrArg Sigma.fst h2) ▸ u.1.2
                  rcases (h12 w).mp hw with rfl | rfl
                  · exact hv₁
                  · exact hv₂
                let u₁ := Classical.choose (G.edge_endpoints e)
                Sum.inr (⟨e, heC⟩, decide (⟨u.1.1, u.2⟩ = u₁)))
          invFun := fun s ↦
            match s with
            | Sum.inl p =>
              let u := Classical.choose (hatt p)
              have hu := Classical.choose_spec (hatt p)
              have hadj' : G.graph.Adj (Sum.inr p) (Sum.inl u.1) :=
                (G.graph_adj_inr_inl p u.1).mpr ⟨u.2, hu⟩
              have hv : u.1 ∈ VC :=
                Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, (hreach_all p).trans (SimpleGraph.Adj.reachable hadj')⟩
              ⟨⟨u.1, hv⟩, u.2⟩
            | Sum.inr eb =>
              let u₁ := Classical.choose (G.edge_endpoints eb.1.1)
              let u₂ := Classical.choose (Classical.choose_spec (G.edge_endpoints eb.1.1))
              have he12 := Classical.choose_spec (Classical.choose_spec (G.edge_endpoints eb.1.1))
              have heC := (Finset.mem_filter.mp eb.1.2).2
              if hb : eb.2 then
                ⟨⟨u₁.1, heC u₁ ((he12.2 u₁).mpr (Or.inl rfl))⟩, u₁.2⟩
              else
                ⟨⟨u₂.1, heC u₂ ((he12.2 u₂).mpr (Or.inr rfl))⟩, u₂.2⟩
          left_inv := by
            intro u
            dsimp only
            have hcases : (∃ p, G.port ⟨u.1.1, u.2⟩ = Sum.inl p) ∨
                (∃ e, G.port ⟨u.1.1, u.2⟩ = Sum.inr e) := by
              cases G.port ⟨u.1.1, u.2⟩ with
              | inl p => exact Or.inl ⟨p, rfl⟩
              | inr e => exact Or.inr ⟨e, rfl⟩
            rcases hcases with ⟨p, hs⟩ | ⟨e, hs⟩
            · rw [elimSum_inl hs]
              dsimp only
              have hu := Classical.choose_spec (hatt p)
              have heq := G.port_inj_inl (Classical.choose (hatt p)) ⟨u.1.1, u.2⟩ p hu hs
              ext
              · exact congrArg Sigma.fst heq
              · have : (⟨(Classical.choose (hatt p)).1, (Classical.choose (hatt p)).2⟩ :
                    Σ v : G.V, Fin (G.arity v)) = ⟨u.1.1, u.2⟩ := heq
                exact (Sigma.mk.inj_iff.mp this).2
            · rw [elimSum_inr hs]
              dsimp only
              set u₁ := Classical.choose (G.edge_endpoints e)
              set u₂ := Classical.choose (Classical.choose_spec (G.edge_endpoints e))
              have he12 := Classical.choose_spec (Classical.choose_spec (G.edge_endpoints e))
              by_cases hb : (⟨u.1.1, u.2⟩ : Σ v : G.V, Fin (G.arity v)) = u₁
              · rw [dite_eq_left (decide_eq_true hb)]
                ext
                · exact (congrArg Sigma.fst hb).symm
                · exact (Sigma.mk.inj_iff.mp hb).2.symm
              · rw [dite_eq_right (fun hyes ↦ False.elim (hb (of_decide_eq_true hyes)))]
                have hb₂ : (⟨u.1.1, u.2⟩ : Σ v : G.V, Fin (G.arity v)) = u₂ :=
                  Or.resolve_left ((he12.2 ⟨u.1.1, u.2⟩).mp hs) hb
                ext
                · exact (congrArg Sigma.fst hb₂).symm
                · exact (Sigma.mk.inj_iff.mp hb₂).2.symm
          right_inv := by
            intro s
            cases s with
            | inl p =>
              dsimp only
              rw [elimSum_inl (Classical.choose_spec (hatt p))]
            | inr eb =>
              rcases eb with ⟨e, b⟩
              dsimp only
              set u₁ := Classical.choose (G.edge_endpoints e.1)
              set u₂ := Classical.choose (Classical.choose_spec (G.edge_endpoints e.1))
              have he12 := Classical.choose_spec (Classical.choose_spec (G.edge_endpoints e.1))
              cases b
              · rw [dite_eq_right (fun h ↦ by cases h)]
                rw [elimSum_inr ((he12.2 u₂).mpr (Or.inr rfl))]
                simp only [Sum.inr.injEq, Prod.mk.injEq, true_and, decide_eq_false_iff_not]
                exact he12.1.symm
              · rw [dite_eq_left rfl]
                rw [elimSum_inr ((he12.2 u₁).mpr (Or.inl rfl))]
                simp only [Sum.inr.injEq, Prod.mk.injEq, true_and, decide_eq_true_eq] }
    rw [Fintype.card_congr hbij, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, Fintype.card_coe]
    omega
  obtain ⟨u₀, hu₀⟩ := hatt p₀
  have hVC_pos : 1 ≤ VC.card := by
    refine Finset.card_pos.mpr ⟨u₀.1, ?_⟩
    have hadj₀ : G.graph.Adj (Sum.inr p₀) (Sum.inl u₀.1) :=
      (G.graph_adj_inr_inl p₀ u₀.1).mpr ⟨u₀.2, hu₀⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Adj.reachable hadj₀⟩
  refine ⟨VC, hVC_pos, ?_⟩
  omega

end PositiveExplicatedEG

/-! ### Invariant Positive Irreducibility and Positive Ternarity (`ter⁺`) -/

/-- A relation `R : Relation D n` is *positively reducible to arity at most `k`* if it is
represented by a positive explicated existential graph whose predicate vertices all have arity at
most `k`. -/
def IsPositivelyReducibleTo {D : Type u} (k : ℕ) {n : ℕ} (R : Relation D n) : Prop :=
  ∃ G : PositiveExplicatedEG D n, (∀ v : G.V, G.arity v ≤ k) ∧ G.eval = R

/-- **Invariant Positive Irreducibility**: any triad represented by a positive explicated
existential graph using only monads and dyads (`arity ≤ 2`) is multiplicatively degenerate. -/
theorem positive_irreducibility {D : Type u} (G : PositiveExplicatedEG D 3)
    (harity : ∀ v : G.V, G.arity v ≤ 2) :
    IsDegenerate G.eval := by
  by_contra hnd
  obtain ⟨VC, _, hdeg⟩ := G.connected_component_degree_bound (le_refl 3) hnd
  have hsum_le : ∑ v ∈ VC, G.arity v ≤ 2 * VC.card := by
    calc
      ∑ v ∈ VC, G.arity v ≤ ∑ _v ∈ VC, 2 := Finset.sum_le_sum (fun v _ ↦ harity v)
      _ = 2 * VC.card := by simp [mul_comm]
  omega

/-- No non-degenerate triad is positively reducible to monads and dyads. -/
theorem not_isPositivelyReducibleTo_two_of_not_isDegenerate {D : Type u} {R : Relation D 3}
    (hnd : ¬ IsDegenerate R) :
    ¬ IsPositivelyReducibleTo 2 R := by
  rintro ⟨G, harity, rfl⟩
  exact hnd (positive_irreducibility G harity)

/-- In particular, teridentity `I_3` is positively irreducible on any domain with at least two
elements. -/
theorem not_isPositivelyReducibleTo_two_teridentity (D : Type u) [Nontrivial D] :
    ¬ IsPositivelyReducibleTo 2 (pluridentity D 3) :=
  not_isPositivelyReducibleTo_two_of_not_isDegenerate not_isDegenerate_pluridentity

/-- Characterization of positively reducible triads: a triad is positively reducible to monads and
dyads if and only if it is multiplicatively degenerate. -/
theorem triad_positively_reducible_iff_isDegenerate {D : Type u} (R : Relation D 3) :
    IsPositivelyReducibleTo 2 R ↔ IsDegenerate R := by
  constructor
  · rintro ⟨G, harity, rfl⟩
    exact positive_irreducibility G harity
  · rintro ⟨bp, P, Q, hPQ⟩
    classical
    obtain ⟨i₀, hi₀⟩ := bp.left_nonempty
    obtain ⟨j₀, hj₀⟩ := bp.right_nonempty
    have hj₀' : j₀ ∉ bp.left := Finset.disjoint_right.mp bp.disjoint hj₀
    have hcard_sum : bp.left.card + bp.right.card = 3 := by
      rw [← Finset.card_union_of_disjoint bp.disjoint, bp.union_eq, Finset.card_univ,
        Fintype.card_fin]
    have hleft_pos : 1 ≤ bp.left.card := bp.left_nonempty.card_pos
    have hright_pos : 1 ≤ bp.right.card := bp.right_nonempty.card_pos
    have hleft_le : bp.left.card ≤ 2 := by omega
    have hright_le : bp.right.card ≤ 2 := by omega
    let eL : Fin bp.left.card ≃ bp.left := bp.left.equivFin.symm
    let eR : Fin bp.right.card ≃ bp.right := bp.right.equivFin.symm
    refine ⟨
      { V := Bool
        arity := fun b ↦ if b then bp.left.card else bp.right.card
        pred := fun b ↦ match b with
          | true => fun u ↦ P (fun i ↦ u (eL.symm i))
          | false => fun u ↦ Q (fun j ↦ u (eR.symm j))
        E := Empty
        port := fun u ↦ match u with
          | ⟨true, j⟩ => Sum.inl (eL j).1
          | ⟨false, j⟩ => Sum.inl (eR j).1
        port_inj_inl := by
          rintro ⟨b₁, j₁⟩ ⟨b₂, j₂⟩ p h₁ h₂
          cases b₁ <;> cases b₂ <;> simp only [Sum.inl.injEq] at h₁ h₂
          · have hsub : eR j₁ = eR j₂ := Subtype.ext (h₁.trans h₂.symm)
            rw [eR.injective hsub]
          · exfalso
            have hmL := (eL j₂).2
            have hmR := (eR j₁).2
            rw [h₁.trans h₂.symm] at hmR
            exact Finset.disjoint_left.mp bp.disjoint hmL hmR
          · exfalso
            have hmL := (eL j₁).2
            have hmR := (eR j₂).2
            rw [h₁.trans h₂.symm] at hmL
            exact Finset.disjoint_left.mp bp.disjoint hmL hmR
          · have hsub : eL j₁ = eL j₂ := Subtype.ext (h₁.trans h₂.symm)
            rw [eL.injective hsub]
        edge_endpoints := fun e ↦ Empty.elim e },
      fun b ↦ by cases b <;> simp [hleft_le, hright_le],
      funext fun x ↦ propext ?_⟩
    rw [hPQ x]
    simp only [PositiveExplicatedEG.eval_def]
    constructor
    · rintro ⟨_, hPQ'⟩
      refine ⟨?_, ?_⟩
      · have h := hPQ' true; dsimp only at h; convert h using 1; ext i; simp
      · have h := hPQ' false; dsimp only at h; convert h using 1; ext j; simp
    · rintro ⟨hP, hQ⟩
      refine ⟨Empty.elim, fun b ↦ ?_⟩
      cases b
      · dsimp only; convert hQ using 1; ext j; simp
      · dsimp only; convert hP using 1; ext i; simp

/-- **Positive ternarity `ter⁺(R)`**: the minimal number of triadic (`arity = 3`) predicate
vertices in any subtrivalent positive explicated existential graph representing `R`. -/
noncomputable def positiveTernarity {D : Type u} {n : ℕ} (R : Relation D n) : ℕ :=
  sInf {t : ℕ | ∃ G : PositiveExplicatedEG D n, G.IsSubtrivalent ∧ G.eval = R ∧ G.ternarity = t}

theorem positiveTernarity_def {D : Type u} {n : ℕ} (R : Relation D n) :
    positiveTernarity R =
      sInf {t : ℕ | ∃ G : PositiveExplicatedEG D n,
        G.IsSubtrivalent ∧ G.eval = R ∧ G.ternarity = t} :=
  rfl

/-- Lower bound on positive ternarity: for any non-degenerate `n`-ad (`n ≥ 3`) that is positively
reducible to triads, every subtrivalent positive explicated representation uses at least `n - 2`
triads, so `n - 2 ≤ ter⁺(R)`. -/
theorem le_positiveTernarity_of_not_isDegenerate {D : Type u} {n : ℕ} {R : Relation D n}
    (hn : 3 ≤ n) (hnd : ¬ IsDegenerate R)
    (hred : ∃ G : PositiveExplicatedEG D n, G.IsSubtrivalent ∧ G.eval = R) :
    n - 2 ≤ positiveTernarity R := by
  classical
  rw [positiveTernarity]
  refine le_csInf ?_ ?_
  · obtain ⟨G, hsub, heval⟩ := hred
    exact ⟨G.ternarity, G, hsub, heval, rfl⟩
  · rintro t ⟨G, hsub, rfl, rfl⟩
    obtain ⟨VC, _, hdeg⟩ := G.connected_component_degree_bound hn hnd
    let TC := VC.filter (fun v : G.V ↦ G.arity v = 3)
    let MC := VC.filter (fun v : G.V ↦ G.arity v ≠ 3)
    have hsplit : VC.card = TC.card + MC.card :=
      (Finset.card_filter_add_card_filter_not (fun v ↦ G.arity v = 3)).symm
    have hsum_split : ∑ v ∈ VC, G.arity v = (∑ v ∈ TC, G.arity v) + (∑ v ∈ MC, G.arity v) :=
      (Finset.sum_filter_add_sum_filter_not VC (fun v ↦ G.arity v = 3) G.arity).symm
    have hTC_sum : ∑ v ∈ TC, G.arity v = 3 * TC.card := by
      calc
        ∑ v ∈ TC, G.arity v = ∑ _v ∈ TC, 3 :=
          Finset.sum_congr rfl (fun v hv ↦ (Finset.mem_filter.mp hv).2)
        _ = 3 * TC.card := by simp [mul_comm]
    have hMC_sum : ∑ v ∈ MC, G.arity v ≤ 2 * MC.card := by
      calc
        ∑ v ∈ MC, G.arity v ≤ ∑ _v ∈ MC, 2 := by
          refine Finset.sum_le_sum (fun v hv ↦ ?_)
          have h3 := hsub v
          have hne := (Finset.mem_filter.mp hv).2
          omega
        _ = 2 * MC.card := by simp [mul_comm]
    have hTC_le : TC.card ≤ G.ternarity := by
      refine Finset.card_le_card (fun v hv ↦ ?_)
      simp only [TC, Finset.mem_filter] at hv
      simp [hv.2]
    omega

/-- Small-triad hypostatic existential graph with `1` teridentity triad and `3` dyads. -/
private noncomputable def smallTriadEG {D : Type u} {R : Relation D 3}
    (hsmall : IsSmallRelation R) : PositiveExplicatedEG D 3 :=
  let R' : Fin 3 → Relation D 2 := Classical.choose (hypostatic_abstraction_exists hsmall)
  { V := Unit ⊕ Fin 3
    arity := fun v ↦ match v with | Sum.inl _ => 3 | Sum.inr _ => 2
    pred := fun v ↦ match v with | Sum.inl _ => pluridentity D 3 | Sum.inr j => R' j
    E := Fin 3
    port := fun u ↦ match u with
      | ⟨Sum.inl _, j⟩ => Sum.inr j
      | ⟨Sum.inr j, p⟩ => if p = 0 then Sum.inr j else Sum.inl j
    port_inj_inl := by
      rintro ⟨v₁, p₁⟩ ⟨v₂, p₂⟩ q h₁ h₂
      cases v₁ <;> cases v₂ <;> dsimp only at h₁ h₂
      · simp at h₁
      · simp at h₁
      · simp at h₂
      · fin_cases p₁ <;> fin_cases p₂ <;> simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte,
          Fin.mk_one, one_ne_zero, reduceCtorEq, Sum.inl.injEq] at h₁ h₂
        subst h₁; subst h₂; rfl
    edge_endpoints := by
      intro j
      refine ⟨⟨Sum.inl (), j⟩, ⟨Sum.inr j, 0⟩, by simp, ?_⟩
      rintro ⟨v, p⟩
      cases v with
      | inl _ =>
        fin_cases p <;> fin_cases j <;> simp
      | inr j' =>
        fin_cases p <;> simp }

private theorem smallTriadEG_spec {D : Type u} {R : Relation D 3} (hsmall : IsSmallRelation R) :
    (smallTriadEG hsmall).IsSubtrivalent ∧
    (smallTriadEG hsmall).ternarity = 1 ∧
    (smallTriadEG hsmall).eval = R := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | _) <;> simp [smallTriadEG]
  · dsimp only [PositiveExplicatedEG.ternarity, smallTriadEG]
    have hfilt : (Finset.univ.filter (fun v : Unit ⊕ Fin 3 ↦
        (match v with | Sum.inl _ => 3 | Sum.inr _ => 2) = 3)) = {Sum.inl ()} := by
      ext (_ | j) <;> simp
    rw [hfilt, Finset.card_singleton]
  · ext x
    rw [(Classical.choose_spec (hypostatic_abstraction_exists hsmall)).2 x]
    simp only [PositiveExplicatedEG.eval_def, smallTriadEG]
    constructor
    · rintro ⟨y, hall⟩
      refine ⟨y, hall (Sum.inl ()), fun j ↦ ?_⟩
      have hd := hall (Sum.inr j)
      dsimp only at hd
      convert hd using 1
      ext p
      fin_cases p <;> simp
    · rintro ⟨y, hy, hdyads⟩
      refine ⟨y, fun v ↦ ?_⟩
      cases v with
      | inl _ => exact hy
      | inr j =>
        have hd := hdyads j
        dsimp only
        convert hd using 1
        ext p
        fin_cases p <;> simp

private theorem sigma_inl_fin3_eq {k : ℕ} (i₁ i₂ : Fin (k + 2)) (p₁ p₂ : Fin 3) :
    (⟨Sum.inl i₁, p₁⟩ : Σ v : Fin (k + 2) ⊕ Fin (k + 4),
      Fin (match v with | Sum.inl _ => 3 | Sum.inr _ => 2)) = ⟨Sum.inl i₂, p₂⟩ ↔
      i₁.1 = i₂.1 ∧ p₁ = p₂ := by
  simp only [Sigma.mk.injEq, Sum.inl.injEq, heq_eq_eq, Fin.ext_iff]

private theorem sigma_inr_fin2_eq {k : ℕ} (j₁ j₂ : Fin (k + 4)) (p₁ p₂ : Fin 2) :
    (⟨Sum.inr j₁, p₁⟩ : Σ v : Fin (k + 2) ⊕ Fin (k + 4),
      Fin (match v with | Sum.inl _ => 3 | Sum.inr _ => 2)) = ⟨Sum.inr j₂, p₂⟩ ↔
      j₁ = j₂ ∧ p₁ = p₂ := by
  simp only [Sigma.mk.injEq, Sum.inr.injEq, heq_eq_eq]

private theorem sigma_inl_ne_inr {k : ℕ} (i : Fin (k + 2)) (p : Fin 3)
    (j : Fin (k + 4)) (q : Fin 2) :
    (⟨Sum.inl i, p⟩ : Σ v : Fin (k + 2) ⊕ Fin (k + 4),
      Fin (match v with | Sum.inl _ => 3 | Sum.inr _ => 2)) ≠ ⟨Sum.inr j, q⟩ := by
  rintro ⟨⟩

/-- Explicit hypostatic abstraction existential graph with `k + 2 = (k + 4) - 2` teridentity
triads and `k + 4` dyads representing any small `(k + 4)`-ary relation `R`. -/
private noncomputable def smallPolyadEG {D : Type u} {k : ℕ} {R : Relation D (k + 4)}
    (hsmall : IsSmallRelation R) : PositiveExplicatedEG D (k + 4) :=
  let R' : Fin (k + 4) → Relation D 2 := Classical.choose (hypostatic_abstraction_exists hsmall)
  { V := Fin (k + 2) ⊕ Fin (k + 4)
    arity := fun v ↦ match v with | Sum.inl _ => 3 | Sum.inr _ => 2
    pred := fun v ↦ match v with | Sum.inl _ => pluridentity D 3 | Sum.inr j => R' j
    E := Fin (k + 1) ⊕ Fin (k + 4)
    port := fun u ↦
      match u with
      | ⟨Sum.inl i, p⟩ =>
        match p.1 with
        | 0 =>
          if i.1 = 0 then Sum.inr (Sum.inr ⟨0, by omega⟩)
          else Sum.inr (Sum.inl ⟨i.1 - 1, by omega⟩)
        | 1 => Sum.inr (Sum.inr ⟨i.1 + 1, by omega⟩)
        | _ =>
          if hik : i.1 = k + 1 then Sum.inr (Sum.inr ⟨k + 3, by omega⟩)
          else Sum.inr (Sum.inl ⟨i.1, by have hi : i.1 < k + 2 := i.2; omega⟩)
      | ⟨Sum.inr j, p⟩ =>
        match p.1 with
        | 0 => Sum.inr (Sum.inr j)
        | _ => Sum.inl j
    port_inj_inl := by
      rintro ⟨v₁, p₁⟩ ⟨v₂, p₂⟩ q h₁ h₂
      cases v₁ <;> cases v₂ <;> simp only at h₁ h₂
      · fin_cases p₁ <;> simp only at h₁ <;> (try split_ifs at h₁) ; cases h₁
      · fin_cases p₁ <;> simp only at h₁ <;> (try split_ifs at h₁) ; cases h₁
      · fin_cases p₂ <;> simp only at h₂ <;> (try split_ifs at h₂) ; cases h₂
      · fin_cases p₁ <;> fin_cases p₂ <;>
          simp only [reduceCtorEq, Sum.inl.injEq] at h₁ h₂
        subst h₁; subst h₂; rfl
    edge_endpoints := by
      rintro (c | j)
      · have hc := c.2
        refine ⟨⟨Sum.inl ⟨c.1, by omega⟩, 2⟩, ⟨Sum.inl ⟨c.1 + 1, by omega⟩, 0⟩, by simp, ?_⟩
        rintro ⟨v, p⟩
        cases v with
        | inr j => fin_cases p <;> simp
        | inl i =>
          have hi := i.2
          fin_cases p
          · simp only
            split_ifs with hi0
            · rw [sigma_inl_fin3_eq, sigma_inl_fin3_eq]
              constructor
              · rintro ⟨⟩
              · rintro (⟨_, hp⟩ | ⟨hi', _⟩)
                · cases hp
                · dsimp only at *; omega
            · rw [sigma_inl_fin3_eq, sigma_inl_fin3_eq]
              constructor
              · intro h
                simp only [Sum.inr.injEq, Sum.inl.injEq] at h
                have hv := congrArg Fin.val h
                dsimp only at hv
                exact Or.inr ⟨by dsimp only; omega, rfl⟩
              · rintro (⟨_, hp⟩ | ⟨hi', _⟩)
                · cases hp
                · dsimp only at *; congr 1; congr 1; exact Fin.ext (by dsimp only; omega)
          · simp only
            rw [sigma_inl_fin3_eq, sigma_inl_fin3_eq]
            constructor
            · rintro ⟨⟩
            · rintro (⟨_, hp⟩ | ⟨_, hp⟩) <;> cases hp
          · simp only
            split_ifs with hik
            · rw [sigma_inl_fin3_eq, sigma_inl_fin3_eq]
              constructor
              · rintro ⟨⟩
              · rintro (⟨hi', _⟩ | ⟨_, hp⟩)
                · dsimp only at *; omega
                · cases hp
            · rw [sigma_inl_fin3_eq, sigma_inl_fin3_eq]
              constructor
              · intro h
                simp only [Sum.inr.injEq, Sum.inl.injEq] at h
                have hv := congrArg Fin.val h
                dsimp only at hv
                exact Or.inl ⟨by omega, rfl⟩
              · rintro (⟨hi', _⟩ | ⟨_, hp⟩)
                · dsimp only at *; congr 1; congr 1; ext; omega
                · cases hp
      · have hj := j.2
        by_cases hj0 : j.1 = 0
        · refine ⟨⟨Sum.inl ⟨0, by omega⟩, 0⟩, ⟨Sum.inr j, 0⟩, by simp, ?_⟩
          rintro ⟨v, p⟩
          cases v with
          | inr j' =>
            fin_cases p
            · simp only [Sum.inr.injEq]
              rw [sigma_inr_fin2_eq]
              constructor
              · intro h; exact Or.inr ⟨h, rfl⟩
              · rintro (h | ⟨rfl, _⟩)
                · exact False.elim (sigma_inl_ne_inr _ _ _ _ h.symm)
                · rfl
            · simp only
              constructor
              · rintro ⟨⟩
              · rintro (h | h)
                · exact False.elim (sigma_inl_ne_inr _ _ _ _ h.symm)
                · rw [sigma_inr_fin2_eq] at h; rcases h with ⟨_, hp⟩; cases hp
          | inl i =>
            have hi := i.2
            fin_cases p
            · simp only
              split_ifs with hi0
              · rw [sigma_inl_fin3_eq]
                constructor
                · rintro _; exact Or.inl ⟨by dsimp only; omega, rfl⟩
                · rintro (⟨hi', _⟩ | h)
                  · dsimp only at *; congr 1; congr 1; ext; omega
                  · exact False.elim (sigma_inl_ne_inr _ _ _ _ h)
              · constructor
                · rintro ⟨⟩
                · rintro (h | h)
                  · rw [sigma_inl_fin3_eq] at h; dsimp only at *; omega
                  · exact False.elim (sigma_inl_ne_inr _ _ _ _ h)
            · simp only [Sum.inr.injEq]
              rw [sigma_inl_fin3_eq]
              constructor
              · intro h
                have hv := congrArg Fin.val h
                dsimp only at hv
                omega
              · rintro (⟨_, hp⟩ | h)
                · cases hp
                · exact False.elim (sigma_inl_ne_inr _ _ _ _ h)
            · simp only
              split_ifs with hik
              · simp only [Sum.inr.injEq]
                constructor
                · intro h
                  have hv := congrArg Fin.val h
                  dsimp only at hv
                  omega
                · rintro (h | h)
                  · rw [sigma_inl_fin3_eq] at h; rcases h with ⟨_, hp⟩; cases hp
                  · exact False.elim (sigma_inl_ne_inr _ _ _ _ h)
              · constructor
                · rintro ⟨⟩
                · rintro (h | h)
                  · rw [sigma_inl_fin3_eq] at h; rcases h with ⟨_, hp⟩; cases hp
                  · exact False.elim (sigma_inl_ne_inr _ _ _ _ h)
        · by_cases hjk : j.1 = k + 3
          · refine ⟨⟨Sum.inl ⟨k + 1, by omega⟩, 2⟩, ⟨Sum.inr j, 0⟩, by simp, ?_⟩
            rintro ⟨v, p⟩
            cases v with
            | inr j' =>
              fin_cases p
              · simp only [Sum.inr.injEq]
                rw [sigma_inr_fin2_eq]
                constructor
                · intro h; exact Or.inr ⟨h, rfl⟩
                · rintro (h | ⟨rfl, _⟩)
                  · exact False.elim (sigma_inl_ne_inr _ _ _ _ h.symm)
                  · rfl
              · simp only
                constructor
                · rintro ⟨⟩
                · rintro (h | h)
                  · exact False.elim (sigma_inl_ne_inr _ _ _ _ h.symm)
                  · rw [sigma_inr_fin2_eq] at h; rcases h with ⟨_, hp⟩; cases hp
            | inl i =>
              have hi := i.2
              fin_cases p
              · simp only
                split_ifs with hi0
                · simp only [Sum.inr.injEq]
                  constructor
                  · intro h
                    have hv := congrArg Fin.val h
                    dsimp only at hv
                    omega
                  · rintro (h | h)
                    · rw [sigma_inl_fin3_eq] at h; rcases h with ⟨_, hp⟩; cases hp
                    · exact False.elim (sigma_inl_ne_inr _ _ _ _ h)
                · constructor
                  · rintro ⟨⟩
                  · rintro (h | h)
                    · rw [sigma_inl_fin3_eq] at h; rcases h with ⟨_, hp⟩; cases hp
                    · exact False.elim (sigma_inl_ne_inr _ _ _ _ h)
              · simp only [Sum.inr.injEq]
                rw [sigma_inl_fin3_eq]
                constructor
                · intro h
                  have hv := congrArg Fin.val h
                  dsimp only at hv
                  omega
                · rintro (⟨_, hp⟩ | h)
                  · cases hp
                  · exact False.elim (sigma_inl_ne_inr _ _ _ _ h)
              · simp only
                split_ifs with hik
                · rw [sigma_inl_fin3_eq]
                  constructor
                  · rintro _; exact Or.inl ⟨by dsimp only; omega, rfl⟩
                  · rintro (⟨hi', _⟩ | h)
                    · dsimp only at *; congr 1; congr 1; exact Fin.ext (by dsimp only; omega)
                    · exact False.elim (sigma_inl_ne_inr _ _ _ _ h)
                · constructor
                  · rintro ⟨⟩
                  · rintro (h | h)
                    · rw [sigma_inl_fin3_eq] at h; dsimp only at *; omega
                    · exact False.elim (sigma_inl_ne_inr _ _ _ _ h)
          · refine ⟨⟨Sum.inl ⟨j.1 - 1, by omega⟩, 1⟩, ⟨Sum.inr j, 0⟩, by simp, ?_⟩
            rintro ⟨v, p⟩
            cases v with
            | inr j' =>
              fin_cases p
              · simp only [Sum.inr.injEq]
                rw [sigma_inr_fin2_eq]
                constructor
                · intro h; exact Or.inr ⟨h, rfl⟩
                · rintro (h | ⟨rfl, _⟩)
                  · exact False.elim (sigma_inl_ne_inr _ _ _ _ h.symm)
                  · rfl
              · simp only
                constructor
                · rintro ⟨⟩
                · rintro (h | h)
                  · exact False.elim (sigma_inl_ne_inr _ _ _ _ h.symm)
                  · rw [sigma_inr_fin2_eq] at h; rcases h with ⟨_, hp⟩; cases hp
            | inl i =>
              have hi := i.2
              fin_cases p
              · simp only
                split_ifs with hi0
                · simp only [Sum.inr.injEq]
                  constructor
                  · intro h
                    have hv := congrArg Fin.val h
                    dsimp only at hv
                    omega
                  · rintro (h | h)
                    · rw [sigma_inl_fin3_eq] at h; rcases h with ⟨_, hp⟩; cases hp
                    · exact False.elim (sigma_inl_ne_inr _ _ _ _ h)
                · constructor
                  · rintro ⟨⟩
                  · rintro (h | h)
                    · rw [sigma_inl_fin3_eq] at h; rcases h with ⟨_, hp⟩; cases hp
                    · exact False.elim (sigma_inl_ne_inr _ _ _ _ h)
              · simp only [Sum.inr.injEq]
                rw [sigma_inl_fin3_eq]
                constructor
                · intro h
                  have hv := congrArg Fin.val h
                  dsimp only at hv
                  exact Or.inl ⟨by dsimp only; omega, rfl⟩
                · rintro (⟨hi', _⟩ | h)
                  · dsimp only at *; congr 1; omega
                  · exact False.elim (sigma_inl_ne_inr _ _ _ _ h)
              · simp only
                split_ifs with hik
                · simp only [Sum.inr.injEq]
                  constructor
                  · intro h
                    have hv := congrArg Fin.val h
                    dsimp only at hv
                    omega
                  · rintro (h | h)
                    · rw [sigma_inl_fin3_eq] at h; rcases h with ⟨_, hp⟩; cases hp
                    · exact False.elim (sigma_inl_ne_inr _ _ _ _ h)
                · constructor
                  · rintro ⟨⟩
                  · rintro (h | h)
                    · rw [sigma_inl_fin3_eq] at h; rcases h with ⟨_, hp⟩; cases hp
                    · exact False.elim (sigma_inl_ne_inr _ _ _ _ h) }

private theorem smallPolyadEG_spec {D : Type u} {k : ℕ} {R : Relation D (k + 4)}
    (hsmall : IsSmallRelation R) :
    (smallPolyadEG hsmall).IsSubtrivalent ∧
    (smallPolyadEG hsmall).ternarity = k + 2 ∧
    (smallPolyadEG hsmall).eval = R := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | _) <;> simp [smallPolyadEG]
  · dsimp only [PositiveExplicatedEG.ternarity, smallPolyadEG]
    have hfilt : (Finset.univ.filter (fun v : Fin (k + 2) ⊕ Fin (k + 4) ↦
        (match v with | Sum.inl _ => 3 | Sum.inr _ => 2) = 3)) =
        Finset.univ.image Sum.inl := by
      ext (_ | _) <;> simp
    rw [hfilt, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
      Fintype.card_fin]
  · ext x
    rw [(Classical.choose_spec (hypostatic_abstraction_exists hsmall)).2 x]
    simp only [PositiveExplicatedEG.eval_def, smallPolyadEG]
    constructor
    · rintro ⟨y, hall⟩
      have hchain : ∀ (a : ℕ) (ha : a ≤ k),
          y (Sum.inl ⟨a, by omega⟩) = y (Sum.inr ⟨0, by omega⟩) ∧
          y (Sum.inr ⟨a + 1, by omega⟩) = y (Sum.inr ⟨0, by omega⟩) := by
        intro a
        induction a with
        | zero =>
          intro _
          have h01 := hall (Sum.inl ⟨0, by omega⟩) 0 1
          have h02 := hall (Sum.inl ⟨0, by omega⟩) 0 2
          dsimp only at h01 h02
          simp only [↓reduceIte] at h01 h02
          exact ⟨h02.symm, h01.symm⟩
        | succ m ih =>
          intro hm
          obtain ⟨hprev, _⟩ := ih (by omega)
          have h01 := hall (Sum.inl ⟨m + 1, by omega⟩) 0 1
          have h02 := hall (Sum.inl ⟨m + 1, by omega⟩) 0 2
          dsimp only at h01 h02
          have hm1_ne0 : m + 1 ≠ 0 := by omega
          have hm1_nek : m + 1 ≠ k + 1 := by omega
          simp only [↓reduceIte, hm1_ne0, hm1_nek, Nat.add_sub_cancel] at h01 h02
          exact ⟨h02.symm.trans hprev, h01.symm.trans hprev⟩
      have hlast01 := hall (Sum.inl ⟨k + 1, by omega⟩) 0 1
      have hlast02 := hall (Sum.inl ⟨k + 1, by omega⟩) 0 2
      dsimp only at hlast01 hlast02
      have hk1_ne0 : k + 1 ≠ 0 := by omega
      simp only [↓reduceIte, hk1_ne0, Nat.add_sub_cancel] at hlast01 hlast02
      obtain ⟨hk_eq, _⟩ := hchain k (le_refl k)
      refine ⟨fun j ↦ y (Sum.inr j), fun i j ↦ ?_, fun j ↦ ?_⟩
      · dsimp only
        suffices hall_eq : ∀ r : Fin (k + 4),
            y (Sum.inr r) = y (Sum.inr ⟨0, by omega⟩) by
          rw [hall_eq i, hall_eq j]
        intro r
        rcases eq_or_ne r.1 0 with hr0 | hr0
        · have : r = ⟨0, by omega⟩ := by ext; exact hr0
          rw [this]
        · by_cases hrk : r.1 ≤ k + 1
          · obtain ⟨a, ha⟩ : ∃ a, r.1 = a + 1 := ⟨r.1 - 1, by omega⟩
            have hr_eq : r = ⟨a + 1, by omega⟩ := by ext; exact ha
            rw [hr_eq]
            exact (hchain a (by omega)).2
          · by_cases hrk2 : r.1 = k + 2
            · have hr_eq : r = ⟨k + 2, by omega⟩ := by ext; exact hrk2
              rw [hr_eq]
              exact hlast01.symm.trans hk_eq
            · have hr_eq : r = ⟨k + 3, by omega⟩ := by
                ext; have hrlt := r.2; simp only; omega
              rw [hr_eq]
              exact hlast02.symm.trans hk_eq
      · have hd := hall (Sum.inr j)
        dsimp only at hd
        convert hd using 1
        ext p
        fin_cases p <;> rfl
    · rintro ⟨w, hw, hdyads⟩
      refine ⟨Sum.elim (fun c : Fin (k + 1) ↦ w ⟨c.1 + 1, by omega⟩) w, fun v ↦ ?_⟩
      cases v with
      | inr j =>
        have hd := hdyads j
        dsimp only
        convert hd using 1
        ext p
        fin_cases p <;> rfl
      | inl i =>
        intro p q
        fin_cases p <;> fin_cases q <;> dsimp only <;> split_ifs <;> exact hw _ _

/-- **Positive Reducibility of Small Polyads**: any small relation `R` of adicity `n ≥ 3` is
represented by a subtrivalent positive explicated existential graph (using at most `n - 2`
triads). -/
theorem exists_subtrivalent_eg_of_isSmallRelation {D : Type u} {n : ℕ} {R : Relation D n}
    (hn : 3 ≤ n) (hsmall : IsSmallRelation R) :
    ∃ G : PositiveExplicatedEG D n, G.IsSubtrivalent ∧ G.eval = R := by
  rcases eq_or_ne n 3 with rfl | hne3
  · obtain ⟨hsub, _, heval⟩ := smallTriadEG_spec hsmall
    exact ⟨smallTriadEG hsmall, hsub, heval⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    obtain ⟨hsub, _, heval⟩ := smallPolyadEG_spec hsmall
    exact ⟨smallPolyadEG hsmall, hsub, heval⟩

/-- **Exact Positive Ternarity Formula**: for any small non-degenerate `n`-ad (`n ≥ 3`), its
positive ternarity equals `n - 2`. -/
theorem positiveTernarity_eq_sub_two {D : Type u} {n : ℕ} {R : Relation D n}
    (hn : 3 ≤ n) (hsmall : IsSmallRelation R) (hnd : ¬ IsDegenerate R) :
    positiveTernarity R = n - 2 := by
  rcases eq_or_ne n 3 with rfl | hne3
  · obtain ⟨hsub, htern, heval⟩ := smallTriadEG_spec hsmall
    have hle : positiveTernarity R ≤ 1 := by
      rw [positiveTernarity, ← htern]
      exact csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ ⟨smallTriadEG hsmall, hsub, heval, rfl⟩
    have hge : 1 ≤ positiveTernarity R :=
      le_positiveTernarity_of_not_isDegenerate (le_refl 3) hnd
        ⟨smallTriadEG hsmall, hsub, heval⟩
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    obtain ⟨hsub, htern, heval⟩ := smallPolyadEG_spec hsmall
    have hle : positiveTernarity R ≤ k + 2 := by
      rw [positiveTernarity, ← htern]
      exact csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ ⟨smallPolyadEG hsmall, hsub, heval, rfl⟩
    have hge : k + 2 ≤ positiveTernarity R := by
      have h := le_positiveTernarity_of_not_isDegenerate hn hnd
        ⟨smallPolyadEG hsmall, hsub, heval⟩
      omega
    omega

/-- On any domain with at least two elements, `ter⁺(I_n) = n - 2` for all `n ≥ 3`. -/
theorem positiveTernarity_pluridentity {D : Type u} [Nontrivial D] {n : ℕ} (hn : 3 ≤ n) :
    positiveTernarity (pluridentity D n) = n - 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact positiveTernarity_eq_sub_two hn (isSmallRelation_pluridentity D m)
    not_isDegenerate_pluridentity

/-- For any monad or dyad (`n ≤ 2`), `ter⁺(R) = 0`. -/
theorem positiveTernarity_le_two_eq_zero {D : Type u} {n : ℕ} (hn : n ≤ 2) (R : Relation D n) :
    positiveTernarity R = 0 := by
  rw [positiveTernarity]
  refine le_antisymm ?_ (Nat.zero_le _)
  refine csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ ?_
  refine ⟨
    { V := Unit
      arity := fun _ ↦ n
      pred := fun _ ↦ R
      E := Empty
      port := fun u ↦ Sum.inl u.2
      port_inj_inl := by
        rintro ⟨⟨⟩, j₁⟩ ⟨⟨⟩, j₂⟩ p h₁ h₂
        simp only [Sum.inl.injEq] at h₁ h₂
        rw [h₁, h₂]
      edge_endpoints := fun e ↦ Empty.elim e },
    fun _ ↦ by dsimp only; omega,
    funext fun x ↦ propext ⟨fun ⟨_, h⟩ ↦ h (), fun h ↦ ⟨Empty.elim, fun _ ↦ h⟩⟩,
    ?_⟩
  dsimp only [PositiveExplicatedEG.ternarity]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro _ _
  omega

/-- Consolidating a triple junction with a monad `Q(t)` into a dyad
`Q̃(t₁, t₂) := ∃ t, I_3(t₁, t, t₂) ∧ Q(t)` eliminates the triad. -/
theorem consolidate_triple_junction_monad {D : Type u} (Q : D → Prop) (t₁ t₂ : D) :
    (∃ t : D, pluridentity D 3 ![t₁, t, t₂] ∧ Q t) ↔ t₁ = t₂ ∧ Q t₁ := by
  simp only [pluridentity_three_iff]
  constructor
  · rintro ⟨t, ⟨rfl, rfl⟩, hQ⟩
    exact ⟨rfl, hQ⟩
  · rintro ⟨rfl, hQ⟩
    exact ⟨t₁, ⟨rfl, rfl⟩, hQ⟩

/-- Single-place quantification of a triad `P̃(y, z) := ∃ x, P(x, y, z)` yields a dyad of
positive ternarity `0`. -/
theorem single_place_quantification_triad {D : Type u} (P : Relation D 3) :
    positiveTernarity (fun u : Fin 2 → D ↦ ∃ x : D, P ![x, u 0, u 1]) = 0 :=
  positiveTernarity_le_two_eq_zero (le_refl 2) _

end Papers.arxiv_2406_14058
