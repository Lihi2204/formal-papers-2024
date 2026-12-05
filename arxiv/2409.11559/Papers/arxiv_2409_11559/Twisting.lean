module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierrette Cassou-Noguès, Daniel Daigle,
   "Decorated trees", arXiv:2409.11559v1, https://arxiv.org/abs/2409.11559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2409_11559.Basic
public import Papers.arxiv_2409_11559.Defs
public import Papers.arxiv_2409_11559.OutPairs
public import Papers.arxiv_2409_11559.RootedTrees

import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

/-!
# Decorated Trees: Twisting at a Central `0`-Cell

This module formalizes the twisting construction $\mathcal{T}^{(\eta)}$ of a decorated tree at a
central `0`-cell $\eta \in \mathrm{Cent}(\mathcal{T})$, proving existence, uniqueness, and the
divisibility property $Q(e, v) \mid (q(e, v) + q^*(e, v))$ under standard Lean axioms, following
Cassou-Noguès and Daigle (`arXiv:2409.11559v1`).

## Main declarations

* `Papers.arxiv_2409_11559.DecoratedTree.twistAdjDec`, `DecoratedTree.twistTree`: explicit
  construction of $\mathcal{T}^{(\eta)} \in \mathbf{DT}$ for $\eta \in \mathrm{Cent}(\mathcal{T})$.
* `Papers.arxiv_2409_11559.DecoratedTree.IsTwistedBy`, `DecoratedTree.isTwistedBy_twistTree`:
  defining conditions (i--v) for $\mathcal{T}^{(\eta)}$ and verification for `twistTree`.
* `Papers.arxiv_2409_11559.DecoratedTree.twistTree_bigQ_dvd_incDec_add`: divisibility property
  (vi) $Q(e, v) \mid (q(e, v) + q^*(e, v))$.
* `Papers.arxiv_2409_11559.DecoratedTree.twistTree_unique`,
  `Papers.arxiv_2409_11559.DecoratedTree.existsUnique_twistTree`: uniqueness and `∃!` packaging
  of $\mathcal{T}^{(\eta)}$.

## Source correspondence

* Existence, uniqueness, and divisibility of the twisted tree $\mathcal{T}^{(\eta)}$ —
  `DecoratedTree.twistTree`, `DecoratedTree.IsTwistedBy`, `DecoratedTree.isTwistedBy_twistTree`,
  `DecoratedTree.twistTree_bigQ_dvd_incDec_add`, `DecoratedTree.twistTree_unique`,
  `DecoratedTree.existsUnique_twistTree`

## Formalization Notes

None.
-/
public section

namespace Papers.arxiv_2409_11559

universe u

section Helpers

private theorem sym2_other_mk_left {X : Type*} (x y : X) :
    Sym2.Mem.other (Sym2.mem_mk_left x y) = y := by
  rcases Sym2.eq_iff.mp (Sym2.other_spec (Sym2.mem_mk_left x y)) with ⟨_, h2⟩ | ⟨h1, h2⟩
  · exact h2
  · exact h2.trans h1

private theorem eq_firstEdge_of_mem_edges {X : Type*} {G : SimpleGraph X} {x y : X}
    {p : G.Walk x y} (hp : p.IsPath) (hnil : ¬p.Nil) {e : Sym2 X}
    (he : e ∈ p.edges) (hx : x ∈ e) : e = s(x, p.snd) := by
  cases p with
  | nil => exact (hnil .nil).elim
  | cons hadj q =>
    rcases List.mem_cons.mp he with rfl | hq
    · simp
    · rw [← Sym2.other_spec hx] at hq
      exact (((SimpleGraph.Walk.cons_isPath_iff hadj q).mp hp).2
        (q.fst_mem_support_of_mem_edges hq)).elim

private theorem fst_edge_mem_edges {X : Type*} {G : SimpleGraph X} {x y : X}
    (p : G.Walk x y) (hnil : ¬p.Nil) : s(x, p.snd) ∈ p.edges :=
  p.edge_firstDart hnil ▸ List.mem_map_of_mem (p.firstDart_mem_darts hnil)

private theorem last_edge_mem_edges {X : Type*} {G : SimpleGraph X} {x y : X}
    (p : G.Walk x y) (hnil : ¬p.Nil) : s(p.penultimate, y) ∈ p.edges :=
  p.edge_lastDart hnil ▸ List.mem_map_of_mem (p.lastDart_mem_darts hnil)

private theorem mem_edges_iff_eq_lastEdge_of_isPath {X : Type*} {G : SimpleGraph X} {x y : X}
    {p : G.Walk x y} (hp : p.IsPath) (hnil : ¬p.Nil) {e : Sym2 X} (hy : y ∈ e) :
    e ∈ p.edges ↔ e = s(p.penultimate, y) := by
  refine ⟨fun he ↦ ?_, fun h ↦ h ▸ last_edge_mem_edges p hnil⟩
  have heq := eq_firstEdge_of_mem_edges hp.reverse (by simp [hnil]) (by simpa using he) hy
  rwa [p.snd_reverse, Sym2.eq_swap] at heq

private theorem mem_edges_cons_iff_of_mem_snd {X : Type*} {G : SimpleGraph X} {x₀ x₁ xₙ : X}
    (h₁ : G.Adj x₀ x₁) {γ' : G.Walk x₁ xₙ} (hp : (SimpleGraph.Walk.cons h₁ γ').IsPath)
    (hnil' : ¬γ'.Nil) {ε : Sym2 X} (hx₁ : x₁ ∈ ε) :
    ε ∈ (SimpleGraph.Walk.cons h₁ γ').edges ↔ ε = s(x₀, x₁) ∨ ε = s(x₁, γ'.snd) := by
  obtain ⟨hp', _⟩ := (SimpleGraph.Walk.cons_isPath_iff h₁ γ').mp hp
  exact (List.mem_cons).trans (or_congr_right
    ⟨fun hm ↦ eq_firstEdge_of_mem_edges hp' hnil' hm hx₁,
    fun h ↦ h ▸ fst_edge_mem_edges γ' hnil'⟩)

private theorem penultimate_append_cons_nil {X : Type*} {G : SimpleGraph X} {x y z : X}
    (p : G.Walk x y) (h : G.Adj y z) : (p.append (.cons h .nil)).penultimate = y := by
  induction p with
  | nil => simp
  | cons h₁ q ih =>
    cases q with
    | nil => simp
    | cons h₂ r =>
      rw [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.cons_append,
        SimpleGraph.Walk.penultimate_cons_cons, ← SimpleGraph.Walk.cons_append]
      exact ih h

end Helpers


/-! ### Twisting a decorated tree at a central `0`-cell -/

namespace DecoratedTree

section Twisting

variable {V A : Type u} [Fintype V] [Fintype A]

/-- Adjacency-indexed twisted edge decoration $q^*(\{x, y\}, x)$ of `T` with respect to `η`. -/
noncomputable def twistAdjDec (T : DecoratedTree V A) (η : V ⊕ A)
    {x y : V ⊕ A} (h : T.graph.Adj x y) : ℤ :=
  match x with
  | .inr _ => T.adjDec h
  | .inl v =>
    @ite ℤ (Sum.inl v ≠ η ∧ y = (T.uniquePath η (.inl v)).penultimate)
      (Classical.propDecidable _)
      (T.pathQStar (T.uniquePath η (.inl v)) ^ 2 * T.adjBigQ h - T.adjDec h)
      (T.adjDec h)

theorem twistAdjDec_inr (T : DecoratedTree V A) (η : V ⊕ A) {α : A} {y : V ⊕ A}
    (h : T.graph.Adj (.inr α) y) :
    T.twistAdjDec η h = 1 := by
  exact T.adjDec_inr h

theorem twistAdjDec_self (T : DecoratedTree V A) (η : V ⊕ A) {y : V ⊕ A}
    (h : T.graph.Adj η y) :
    T.twistAdjDec η h = T.adjDec h := by
  cases η with
  | inr _ => rfl
  | inl v =>
    dsimp only [twistAdjDec]
    exact @ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun hc ↦ (hc.1 rfl).elim

theorem twistAdjDec_inl_of_eq_penultimate (T : DecoratedTree V A) (η : V ⊕ A) {v : V}
    {y : V ⊕ A} (hv : Sum.inl v ≠ η) (hy : y = (T.uniquePath η (.inl v)).penultimate)
    (h : T.graph.Adj (.inl v) y) :
    T.twistAdjDec η h =
      T.pathQStar (T.uniquePath η (.inl v)) ^ 2 * T.adjBigQ h - T.adjDec h := by
  dsimp only [twistAdjDec]
  exact @ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun hn ↦ (hn ⟨hv, hy⟩).elim

theorem twistAdjDec_inl_of_ne_penultimate (T : DecoratedTree V A) (η : V ⊕ A) {v : V}
    {y : V ⊕ A} (hy : y ≠ (T.uniquePath η (.inl v)).penultimate)
    (h : T.graph.Adj (.inl v) y) :
    T.twistAdjDec η h = T.adjDec h := by
  dsimp only [twistAdjDec]
  exact @ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun hc ↦ (hy hc.2).elim

private theorem adjDec_dvd_adjBigQ_of_ne (T : DecoratedTree V A) {x y z : V ⊕ A}
    (hy : T.graph.Adj x y) (hz : T.graph.Adj x z) (hne : z ≠ y) :
    T.adjDec hz ∣ T.adjBigQ hy := by
  classical
  rw [T.adjBigQ_def]
  let S := (Set.toFinite { w : { w : V ⊕ A // T.graph.Adj x w } | w.1 ≠ y }).toFinset
  have hmem : (⟨z, hz⟩ : { w : V ⊕ A // T.graph.Adj x w }) ∈ S := by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact hne
  exact Finset.dvd_prod_of_mem (s := S) (fun w ↦ T.adjDec w.2) hmem

private theorem twistAdjDec_coprime (T : DecoratedTree V A) (η : V ⊕ A) (v : V)
    (y z : V ⊕ A) (hy : T.graph.Adj (.inl v) y) (hz : T.graph.Adj (.inl v) z) (hne : y ≠ z) :
    Int.gcd (T.twistAdjDec η hy) (T.twistAdjDec η hz) = 1 := by
  have hcop_aux : ∀ {a b : V ⊕ A} (ha : T.graph.Adj (.inl v) a) (hb : T.graph.Adj (.inl v) b),
      a ≠ b → ∀ c : ℤ, Int.gcd (c * T.adjBigQ ha - T.adjDec ha) (T.adjDec hb) = 1 := by
    intro a b ha hb hab c
    obtain ⟨k, hk⟩ := T.adjDec_dvd_adjBigQ_of_ne ha hb hab.symm
    have hcop : IsCoprime (-T.adjDec ha) (T.adjDec hb) :=
      (Int.isCoprime_iff_gcd_eq_one.mpr (T.gcd_adjDec_eq_one ha hb hab)).neg_left
    have heq : c * T.adjBigQ ha - T.adjDec ha = -T.adjDec ha + T.adjDec hb * (c * k) := by
      rw [hk]; ring
    rw [heq, ← Int.isCoprime_iff_gcd_eq_one]
    exact hcop.add_mul_left_left (c * k)
  by_cases hv : (Sum.inl v : V ⊕ A) = η
  · subst hv
    rw [T.twistAdjDec_self (.inl v) hy, T.twistAdjDec_self (.inl v) hz]
    exact T.gcd_adjDec_eq_one hy hz hne
  · let p := T.uniquePath η (.inl v)
    by_cases hy_pen : y = p.penultimate
    · have hz_pen : z ≠ p.penultimate := fun hz_eq ↦ hne (hy_pen.trans hz_eq.symm)
      rw [T.twistAdjDec_inl_of_eq_penultimate η hv hy_pen hy,
        T.twistAdjDec_inl_of_ne_penultimate η hz_pen hz]
      exact hcop_aux hy hz hne _
    · by_cases hz_pen : z = p.penultimate
      · rw [T.twistAdjDec_inl_of_ne_penultimate η hy_pen hy,
          T.twistAdjDec_inl_of_eq_penultimate η hv hz_pen hz, Int.gcd_comm]
        exact hcop_aux hz hy hne.symm _
      · rw [T.twistAdjDec_inl_of_ne_penultimate η hy_pen hy,
          T.twistAdjDec_inl_of_ne_penultimate η hz_pen hz]
        exact T.gcd_adjDec_eq_one hy hz hne

/-- The twisted decorated tree $\mathcal{T}^{(\eta)} \in \mathbf{DT}$ associated to a decorated
tree `T` and a central `0`-cell `η`. -/
noncomputable def twistTree (T : DecoratedTree V A) (η : V ⊕ A)
    (_hη : T.IsCentral η) : DecoratedTree V A :=
  DecoratedTree.ofAdjDec T.graph T.is_tree T.arrow_valency_one T.f
    (fun _ _ h ↦ T.twistAdjDec η h)
    (fun _ _ h ↦ T.twistAdjDec_inr η h)
    (fun v y z hy hz hne ↦ T.twistAdjDec_coprime η v y z hy hz hne)

/-- Defining conditions characterizing the twisted decorated tree $\mathcal{T}^{(\eta)}$:
preserved underlying graph and arrow decoration, unchanged decorations at $\eta$ and on edges
incident to $v \in \mathcal{V} \setminus \{\eta\}$ outside $\gamma_{\eta, v}$, reflected
decoration $Q(e, v) - q(e, v)$ on edges $\{\eta, v\}$, and negated determinants on edges between
vertices in $\mathcal{V} \setminus \{\eta\}$. -/
def IsTwistedBy (T : DecoratedTree V A) (η : V ⊕ A) (T' : DecoratedTree V A) : Prop :=
  (T'.graph = T.graph ∧ T'.f = T.f) ∧
  (∀ (e : Sym2 (V ⊕ A)) (he : e ∈ T.graph.edgeSet) (he' : e ∈ T'.graph.edgeSet)
    (hη_mem : η ∈ e), T'.incDec he' hη_mem = T.incDec he hη_mem) ∧
  (∀ (v : V), Sum.inl v ≠ η →
    ∀ (e : Sym2 (V ⊕ A)) (he : e ∈ T.graph.edgeSet) (he' : e ∈ T'.graph.edgeSet)
      (hv : Sum.inl v ∈ e),
      e ∉ (T.uniquePath η (.inl v)).edges → T'.incDec he' hv = T.incDec he hv) ∧
  (∀ (v : V) (e : Sym2 (V ⊕ A)) (he : e ∈ T.graph.edgeSet) (he' : e ∈ T'.graph.edgeSet)
    (hv : Sum.inl v ∈ e),
    e = s(η, .inl v) → T'.incDec he' hv = T.bigQ he hv - T.incDec he hv) ∧
  (∀ (u v : V), Sum.inl u ≠ η → Sum.inl v ≠ η →
    ∀ (e : Sym2 (V ⊕ A)) (he : e ∈ T.graph.edgeSet) (he' : e ∈ T'.graph.edgeSet),
      e = s(.inl u, .inl v) → T'.edgeDet he' = -T.edgeDet he)

theorem isTwistedBy_iff (T : DecoratedTree V A) (η : V ⊕ A) (T' : DecoratedTree V A) :
    T.IsTwistedBy η T' ↔
      (T'.graph = T.graph ∧ T'.f = T.f) ∧
      (∀ (e : Sym2 (V ⊕ A)) (he : e ∈ T.graph.edgeSet) (he' : e ∈ T'.graph.edgeSet)
        (hη_mem : η ∈ e), T'.incDec he' hη_mem = T.incDec he hη_mem) ∧
      (∀ (v : V), Sum.inl v ≠ η →
        ∀ (e : Sym2 (V ⊕ A)) (he : e ∈ T.graph.edgeSet) (he' : e ∈ T'.graph.edgeSet)
          (hv : Sum.inl v ∈ e),
          e ∉ (T.uniquePath η (.inl v)).edges → T'.incDec he' hv = T.incDec he hv) ∧
      (∀ (v : V) (e : Sym2 (V ⊕ A)) (he : e ∈ T.graph.edgeSet) (he' : e ∈ T'.graph.edgeSet)
        (hv : Sum.inl v ∈ e),
        e = s(η, .inl v) → T'.incDec he' hv = T.bigQ he hv - T.incDec he hv) ∧
      (∀ (u v : V), Sum.inl u ≠ η → Sum.inl v ≠ η →
        ∀ (e : Sym2 (V ⊕ A)) (he : e ∈ T.graph.edgeSet) (he' : e ∈ T'.graph.edgeSet),
          e = s(.inl u, .inl v) → T'.edgeDet he' = -T.edgeDet he) := by
  rfl

@[simp, grind =]
theorem twistTree_graph (T : DecoratedTree V A) (η : V ⊕ A) (hη : T.IsCentral η) :
    (T.twistTree η hη).graph = T.graph := by
  rfl

@[simp, grind =]
theorem twistTree_f (T : DecoratedTree V A) (η : V ⊕ A) (hη : T.IsCentral η) :
    (T.twistTree η hη).f = T.f := by
  rfl

theorem twistTree_adj_iff (T : DecoratedTree V A) (η : V ⊕ A) (hη : T.IsCentral η)
    {x y : V ⊕ A} :
    (T.twistTree η hη).graph.Adj x y ↔ T.graph.Adj x y := by
  rfl

theorem twistTree_mem_edgeSet_iff (T : DecoratedTree V A) (η : V ⊕ A) (hη : T.IsCentral η)
    {e : Sym2 (V ⊕ A)} :
    e ∈ (T.twistTree η hη).graph.edgeSet ↔ e ∈ T.graph.edgeSet := by
  rfl

theorem twistTree_adjDec_eq_twistAdjDec (T : DecoratedTree V A) (η : V ⊕ A)
    (hη : T.IsCentral η) {x y : V ⊕ A} (h : T.graph.Adj x y)
    (h' : (T.twistTree η hη).graph.Adj x y) :
    (T.twistTree η hη).adjDec h' = T.twistAdjDec η h := by
  exact ofAdjDec_adjDec _ _ _ _ _ _ _ h

@[simp]
theorem twistTree_valency (T : DecoratedTree V A) (η : V ⊕ A) (hη : T.IsCentral η)
    (x : V ⊕ A) :
    (T.twistTree η hη).valency x = T.valency x := by
  rfl

@[simp]
theorem twistTree_zeroArrows (T : DecoratedTree V A) (η : V ⊕ A) (hη : T.IsCentral η) :
    (T.twistTree η hη).zeroArrows = T.zeroArrows := by
  rfl

@[simp]
theorem twistTree_nonZeroArrows (T : DecoratedTree V A) (η : V ⊕ A) (hη : T.IsCentral η) :
    (T.twistTree η hη).nonZeroArrows = T.nonZeroArrows := by
  rfl

@[simp]
theorem twistTree_isZeroCell (T : DecoratedTree V A) (η : V ⊕ A) (hη : T.IsCentral η)
    (x : V ⊕ A) :
    (T.twistTree η hη).IsZeroCell x ↔ T.IsZeroCell x := by
  rfl

@[simp]
theorem twistTree_zeroCells (T : DecoratedTree V A) (η : V ⊕ A) (hη : T.IsCentral η) :
    (T.twistTree η hη).zeroCells = T.zeroCells := by
  rfl

@[simp]
theorem twistTree_uniquePath_edges (T : DecoratedTree V A) (η : V ⊕ A) (hη : T.IsCentral η)
    (x y : V ⊕ A) :
    ((T.twistTree η hη).uniquePath x y).edges = (T.uniquePath x y).edges := by
  rfl

@[simp]
theorem twistTree_uniquePath_support (T : DecoratedTree V A) (η : V ⊕ A) (hη : T.IsCentral η)
    (x y : V ⊕ A) :
    ((T.twistTree η hη).uniquePath x y).support = (T.uniquePath x y).support := by
  rfl

@[simp]
theorem twistTree_arrowDir (T : DecoratedTree V A) (η : V ⊕ A) (hη : T.IsCentral η)
    (u : V ⊕ A) (e : Sym2 (V ⊕ A)) :
    (T.twistTree η hη).arrowDir u e = T.arrowDir u e := by
  rfl

@[simp]
theorem twistTree_outCells (T : DecoratedTree V A) (η : V ⊕ A) (hη : T.IsCentral η)
    (x : V ⊕ A) (e : Sym2 (V ⊕ A)) :
    (T.twistTree η hη).outCells x e = T.outCells x e := by
  ext y
  simp [mem_outCells, twistTree_isZeroCell]

private theorem mem_uniquePath_edges_iff_eq_penultimate (T : DecoratedTree V A)
    {η : V ⊕ A} {v : V} {y : V ⊕ A} (hv : Sum.inl v ≠ η) (_h : T.graph.Adj (.inl v) y) :
    s(.inl v, y) ∈ (T.uniquePath η (.inl v)).edges ↔
      y = (T.uniquePath η (.inl v)).penultimate := by
  have hnil : ¬(T.uniquePath η (.inl v)).Nil := SimpleGraph.Walk.not_nil_of_ne hv.symm
  rw [mem_edges_iff_eq_lastEdge_of_isPath (T.uniquePath_isPath η (.inl v)) hnil
    (Sym2.mem_mk_left (.inl v) y)]
  refine ⟨fun heq ↦ ?_, fun hy ↦ hy ▸ Sym2.eq_swap⟩
  rcases Sym2.eq_iff.mp heq with ⟨hv_pen, _⟩ | ⟨_, hy_pen⟩
  · exact (((T.uniquePath η (.inl v)).adj_penultimate hnil).ne hv_pen.symm).elim
  · exact hy_pen

/-- Decorations near `η` are preserved under twisting in adjacency form:
$q^*(\{\eta, y\}, \eta) = q(\{\eta, y\}, \eta)$. -/
theorem twistTree_adjDec_self (T : DecoratedTree V A) (η : V ⊕ A) (hη : T.IsCentral η)
    {y : V ⊕ A} (h : T.graph.Adj η y) (h' : (T.twistTree η hη).graph.Adj η y) :
    (T.twistTree η hη).adjDec h' = T.adjDec h := by
  rw [T.twistTree_adjDec_eq_twistAdjDec η hη h h', T.twistAdjDec_self]

/-- Decorations near `η` are preserved under twisting: $q^*(e, \eta) = q(e, \eta)$ for all
edges $e$ incident to $\eta$. -/
theorem twistTree_incDec_self (T : DecoratedTree V A) (η : V ⊕ A) (hη : T.IsCentral η)
    {e : Sym2 (V ⊕ A)} (he : e ∈ T.graph.edgeSet)
    (he' : e ∈ (T.twistTree η hη).graph.edgeSet) (hη_mem : η ∈ e) :
    (T.twistTree η hη).incDec he' hη_mem = T.incDec he hη_mem := by
  rw [(T.twistTree η hη).incDec_eq_adjDec_other he' hη_mem, T.incDec_eq_adjDec_other he hη_mem]
  exact T.twistTree_adjDec_self η hη _ _

/-- For $v \in \mathcal{V} \setminus \{\eta\}$ and $\{v, y\} \notin \gamma_{\eta, v}$,
$q^*(\{v, y\}, v) = q(\{v, y\}, v)$. -/
theorem twistTree_adjDec_of_notMem_edges (T : DecoratedTree V A) (η : V ⊕ A)
    (hη : T.IsCentral η) {v : V} {y : V ⊕ A} (hv : Sum.inl v ≠ η)
    (h : T.graph.Adj (.inl v) y) (h' : (T.twistTree η hη).graph.Adj (.inl v) y)
    (hnot : s(.inl v, y) ∉ (T.uniquePath η (.inl v)).edges) :
    (T.twistTree η hη).adjDec h' = T.adjDec h := by
  have hy_ne : y ≠ (T.uniquePath η (.inl v)).penultimate :=
    fun hy ↦ hnot ((T.mem_uniquePath_edges_iff_eq_penultimate hv h).mpr hy)
  rw [T.twistTree_adjDec_eq_twistAdjDec η hη h h',
    T.twistAdjDec_inl_of_ne_penultimate η hy_ne h]

/-- For $v \in \mathcal{V} \setminus \{\eta\}$ and any edge $e \notin \gamma_{\eta, v}$ incident
to $v$, $q^*(e, v) = q(e, v)$. -/
theorem twistTree_incDec_of_notMem_edges (T : DecoratedTree V A) (η : V ⊕ A)
    (hη : T.IsCentral η) {v : V} (hv_ne : Sum.inl v ≠ η)
    {e : Sym2 (V ⊕ A)} (he : e ∈ T.graph.edgeSet)
    (he' : e ∈ (T.twistTree η hη).graph.edgeSet) (hv : Sum.inl v ∈ e)
    (hnot : e ∉ (T.uniquePath η (.inl v)).edges) :
    (T.twistTree η hη).incDec he' hv = T.incDec he hv := by
  rw [(T.twistTree η hη).incDec_eq_adjDec_other he' hv, T.incDec_eq_adjDec_other he hv]
  exact T.twistTree_adjDec_of_notMem_edges η hη hv_ne _ _ ((Sym2.other_spec hv).symm ▸ hnot)

/-- Explicit formula for $q^*(e_v, v)$ along the incoming edge $e_v \in \gamma_{\eta, v}$:
$q^*(e_v, v) = Q^*(\gamma_{\eta, v})^2 Q(e_v, v) - q(e_v, v)$. -/
theorem twistTree_adjDec_of_mem_edges (T : DecoratedTree V A) (η : V ⊕ A)
    (hη : T.IsCentral η) {v : V} {y : V ⊕ A} (hv : Sum.inl v ≠ η)
    (h : T.graph.Adj (.inl v) y) (h' : (T.twistTree η hη).graph.Adj (.inl v) y)
    (hmem : s(.inl v, y) ∈ (T.uniquePath η (.inl v)).edges) :
    (T.twistTree η hη).adjDec h' =
      T.pathQStar (T.uniquePath η (.inl v)) ^ 2 * T.adjBigQ h - T.adjDec h := by
  have hy_eq : y = (T.uniquePath η (.inl v)).penultimate :=
    (T.mem_uniquePath_edges_iff_eq_penultimate hv h).mp hmem
  rw [T.twistTree_adjDec_eq_twistAdjDec η hη h h',
    T.twistAdjDec_inl_of_eq_penultimate η hv hy_eq h]

theorem twistTree_incDec_of_mem_edges (T : DecoratedTree V A) (η : V ⊕ A)
    (hη : T.IsCentral η) {v : V} (hv_ne : Sum.inl v ≠ η)
    {e : Sym2 (V ⊕ A)} (he : e ∈ T.graph.edgeSet)
    (he' : e ∈ (T.twistTree η hη).graph.edgeSet) (hv : Sum.inl v ∈ e)
    (hmem : e ∈ (T.uniquePath η (.inl v)).edges) :
    (T.twistTree η hη).incDec he' hv =
      T.pathQStar (T.uniquePath η (.inl v)) ^ 2 * T.bigQ he hv - T.incDec he hv := by
  rw [(T.twistTree η hη).incDec_eq_adjDec_other he' hv, T.incDec_eq_adjDec_other he hv,
    T.bigQ_eq_adjBigQ_other he hv]
  exact T.twistTree_adjDec_of_mem_edges η hη hv_ne _ _ ((Sym2.other_spec hv).symm ▸ hmem)

/-- Along an edge $e = \{\eta, v\}$ with $v \in \mathcal{V}$, $q^*(e, v) = Q(e, v) - q(e, v)$
in adjacency form. -/
theorem twistTree_adjDec_of_adj_self (T : DecoratedTree V A) (η : V ⊕ A)
    (hη : T.IsCentral η) {v : V} (h : T.graph.Adj (.inl v) η)
    (h' : (T.twistTree η hη).graph.Adj (.inl v) η) :
    (T.twistTree η hη).adjDec h' = T.adjBigQ h - T.adjDec h := by
  have hmem : s(.inl v, η) ∈ (T.uniquePath η (.inl v)).edges := by
    rw [T.uniquePath_adj h.symm, SimpleGraph.Walk.edges_cons, Sym2.eq_swap]
    exact List.mem_cons_self
  rw [T.twistTree_adjDec_of_mem_edges η hη h.ne h h' hmem, T.uniquePath_adj h.symm,
    T.pathQStar_adj, one_pow, one_mul]

/-- Along an edge $e = \{\eta, v\}$ with $v \in \mathcal{V}$, $q^*(e, v) = Q(e, v) - q(e, v)$. -/
theorem twistTree_incDec_of_adj_self (T : DecoratedTree V A) (η : V ⊕ A)
    (hη : T.IsCentral η) {v : V} {e : Sym2 (V ⊕ A)}
    (he : e ∈ T.graph.edgeSet) (he' : e ∈ (T.twistTree η hη).graph.edgeSet)
    (hv : Sum.inl v ∈ e) (heq : e = s(η, .inl v)) :
    (T.twistTree η hη).incDec he' hv = T.bigQ he hv - T.incDec he hv := by
  subst heq
  have hadj : T.graph.Adj (.inl v) η := (T.graph.mem_edgeSet.mp he).symm
  have hadj' : (T.twistTree η hη).graph.Adj (.inl v) η :=
    ((T.twistTree_adj_iff η hη).mpr hadj)
  have hmem_r : hv = Sym2.mem_mk_right η (.inl v) := Subsingleton.elim _ _
  rw [hmem_r, (T.twistTree η hη).incDec_mk_right hadj'.symm, T.incDec_mk_right hadj.symm,
    T.bigQ_mk_right hadj.symm]
  exact T.twistTree_adjDec_of_adj_self η hη hadj hadj'

/-- Divisibility property of $\mathcal{T}^{(\eta)}$: for $v \in \mathcal{V} \setminus \{\eta\}$
and the unique edge $e \in \gamma_{\eta, v}$ incident to $v$,
$Q(e, v) \mid (q(e, v) + q^*(e, v))$. -/
theorem twistTree_bigQ_dvd_incDec_add (T : DecoratedTree V A) (η : V ⊕ A)
    (hη : T.IsCentral η) {v : V} (hv_ne : Sum.inl v ≠ η)
    {e : Sym2 (V ⊕ A)} (he : e ∈ T.graph.edgeSet)
    (he' : e ∈ (T.twistTree η hη).graph.edgeSet) (hv : Sum.inl v ∈ e)
    (hmem : e ∈ (T.uniquePath η (.inl v)).edges) :
    T.bigQ he hv ∣ T.incDec he hv + (T.twistTree η hη).incDec he' hv := by
  rw [T.twistTree_incDec_of_mem_edges η hη hv_ne he he' hv hmem]
  exact ⟨T.pathQStar (T.uniquePath η (.inl v)) ^ 2, by ring⟩

theorem twistTree_adjBigQ_dvd_adjDec_add (T : DecoratedTree V A) (η : V ⊕ A)
    (hη : T.IsCentral η) {v : V} {y : V ⊕ A} (hv_ne : Sum.inl v ≠ η)
    (h : T.graph.Adj (.inl v) y) (h' : (T.twistTree η hη).graph.Adj (.inl v) y)
    (hmem : s(.inl v, y) ∈ (T.uniquePath η (.inl v)).edges) :
    T.adjBigQ h ∣ T.adjDec h + (T.twistTree η hη).adjDec h' := by
  rw [T.twistTree_adjDec_of_mem_edges η hη hv_ne h h' hmem]
  exact ⟨T.pathQStar (T.uniquePath η (.inl v)) ^ 2, by ring⟩

/-- Complementary decorations near `η` are unchanged in `twistTree`. -/
theorem twistTree_adjBigQ_self (T : DecoratedTree V A) (η : V ⊕ A) (hη : T.IsCentral η)
    {y : V ⊕ A} (h : T.graph.Adj η y) (h' : (T.twistTree η hη).graph.Adj η y) :
    (T.twistTree η hη).adjBigQ h' = T.adjBigQ h := by
  classical
  rw [(T.twistTree η hη).adjBigQ_def, T.adjBigQ_def]
  exact Finset.prod_bij (fun z _ ↦ ⟨z.1, (T.twistTree_adj_iff η hη).mp z.2⟩)
    (fun z hz ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz ⊢; exact hz)
    (fun _ _ _ _ heq ↦ Subtype.ext (congrArg Subtype.val heq))
    (fun z hz ↦ ⟨⟨z.1, (T.twistTree_adj_iff η hη).mpr z.2⟩,
      by rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz ⊢; exact hz, Subtype.ext rfl⟩)
    (fun z _ ↦ T.twistTree_adjDec_self η hη _ z.2)

theorem twistTree_bigQ_self (T : DecoratedTree V A) (η : V ⊕ A) (hη : T.IsCentral η)
    {e : Sym2 (V ⊕ A)} (he : e ∈ T.graph.edgeSet)
    (he' : e ∈ (T.twistTree η hη).graph.edgeSet) (hη_mem : η ∈ e) :
    (T.twistTree η hη).bigQ he' hη_mem = T.bigQ he hη_mem := by
  rw [(T.twistTree η hη).bigQ_eq_adjBigQ_other he' hη_mem, T.bigQ_eq_adjBigQ_other he hη_mem]
  exact T.twistTree_adjBigQ_self η hη _ _

private theorem adjBigQ_step_of_outside_eq (T T' : DecoratedTree V A) (η : V ⊕ A)
    (hgraph : T'.graph = T.graph)
    (hiii : ∀ (w : V), Sum.inl w ≠ η →
      ∀ (e : Sym2 (V ⊕ A)) (he : e ∈ T.graph.edgeSet) (he' : e ∈ T'.graph.edgeSet)
        (hw : Sum.inl w ∈ e),
        e ∉ (T.uniquePath η (.inl w)).edges → T'.incDec he' hw = T.incDec he hw)
    {u v : V} (hu_ne : Sum.inl u ≠ η) (hadj : T.graph.Adj (.inl u) (.inl v))
    (hadj' : T'.graph.Adj (.inl u) (.inl v))
    (hnot_u : s(.inl u, .inl v) ∉ (T.uniquePath η (.inl u)).edges) :
    have hnil_u : ¬(T.uniquePath η (.inl u)).Nil := SimpleGraph.Walk.not_nil_of_ne hu_ne.symm
    let w_u := (T.uniquePath η (.inl u)).penultimate
    have hw_u : T.graph.Adj (.inl u) w_u := ((T.uniquePath η (.inl u)).adj_penultimate hnil_u).symm
    have hw_u' : T'.graph.Adj (.inl u) w_u := hgraph.symm ▸ hw_u
    T'.adjBigQ hadj'.symm = T.adjBigQ hadj.symm ∧
      T'.adjBigQ hadj' = T'.adjDec hw_u' * T.pathBigQ (T.uniquePath η (.inl v)) (.inl u) := by
  classical
  intro hnil_u w_u hw_u hw_u'
  have hv_not : Sum.inl v ∉ (T.uniquePath η (.inl u)).support := fun hv_mem ↦ by
    have hv_pen := T.isAcyclic.eq_penultimate_of_adj_end (T.uniquePath_isPath η (.inl u))
      hadj hv_mem
    have hlast := last_edge_mem_edges (T.uniquePath η (.inl u)) hnil_u
    rw [← hv_pen] at hlast
    exact hnot_u (Sym2.eq_swap ▸ hlast)
  obtain ⟨hp_v_path, _, _⟩ :=
    T.append_cons_nil_identities (T.uniquePath_isPath η (.inl u)) hnil_u hadj hnot_u
  have hp_v : T.uniquePath η (.inl v) = (T.uniquePath η (.inl u)).append (.cons hadj .nil) :=
    T.uniquePath_eq_of_isPath hp_v_path
  have hv_ne : (Sum.inl v : V ⊕ A) ≠ η := fun heq ↦
    hv_not (heq ▸ SimpleGraph.Walk.start_mem_support _)
  have hpen_v : (T.uniquePath η (.inl v)).penultimate = .inl u :=
    hp_v ▸ penultimate_append_cons_nil _ hadj
  have hQ_v : T'.adjBigQ hadj'.symm = T.adjBigQ hadj.symm := by
    rw [T'.adjBigQ_def, T.adjBigQ_def]
    refine Finset.prod_bij
      (fun z _ ↦ (⟨z.1, by rw [← hgraph]; exact z.2⟩ :
        { z : V ⊕ A // T.graph.Adj (.inl v) z }))
      (fun z hz ↦ by rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz ⊢; exact hz)
      (fun _ _ _ _ heq ↦
        Subtype.ext (congrArg (Subtype.val : { z : V ⊕ A // T.graph.Adj (.inl v) z } → V ⊕ A) heq))
      (fun z hz ↦ ⟨⟨z.1, by rw [hgraph]; exact z.2⟩,
        by rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz ⊢; exact hz, Subtype.ext rfl⟩)
      (fun z hz ↦ ?_)
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz
    have hz_T : T.graph.Adj (.inl v) z.1 := by rw [← hgraph]; exact z.2
    have hnot_z : s(.inl v, z.1) ∉ (T.uniquePath η (.inl v)).edges := fun hm ↦
      hz (((T.mem_uniquePath_edges_iff_eq_penultimate hv_ne hz_T).mp hm).trans hpen_v)
    rw [← T'.incDec_mk z.2, ← T.incDec_mk hz_T]
    exact hiii v hv_ne s(.inl v, z.1) (T.graph.mem_edgeSet.mpr hz_T)
      (T'.graph.mem_edgeSet.mpr z.2) (Sym2.mem_mk_left _ _) hnot_z
  have hrev_v : (T.uniquePath η (.inl v)).reverse =
      .cons hadj.symm (T.uniquePath η (.inl u)).reverse := by
    simp [hp_v, SimpleGraph.Walk.reverse_append]
  have hp_rev : (SimpleGraph.Walk.cons hadj.symm (T.uniquePath η (.inl u)).reverse).IsPath :=
    hrev_v ▸ (T.uniquePath_isPath η (.inl v)).reverse
  have hP_eq : T.pathBigQ (T.uniquePath η (.inl v)) (.inl u) =
      ∏ z ∈ (Set.toFinite { z : { z : V ⊕ A // T.graph.Adj (.inl u) z } |
        z.1 ≠ .inl v ∧ z.1 ≠ w_u }).toFinset, T.adjDec z.2 := by
    rw [← T.pathBigQ_reverse (T.uniquePath η (.inl v)) (.inl u), hrev_v,
      T.pathBigQ_cons_snd_eq_prod_adj hadj.symm hp_rev (by simp [hnil_u])]
    exact Finset.prod_congr (by ext z; simp [w_u, SimpleGraph.Walk.snd_reverse]) fun _ _ ↦ rfl
  have hwu_ne_v : w_u ≠ .inl v := fun heq ↦
    hv_not (heq ▸ (T.uniquePath η (.inl u)).getVert_mem_support _)
  refine ⟨hQ_v, ?_⟩
  rw [T'.adjBigQ_def, hP_eq]
  let S := (Set.toFinite { z : { z : V ⊕ A // T'.graph.Adj (.inl u) z } |
    z.1 ≠ .inl v }).toFinset
  let z₀ : { z : V ⊕ A // T'.graph.Adj (.inl u) z } := ⟨w_u, hw_u'⟩
  have hz₀ : z₀ ∈ S := by rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact hwu_ne_v
  rw [← Finset.mul_prod_erase S (fun z ↦ T'.adjDec z.2) hz₀]
  congr 1
  refine Finset.prod_bij
    (fun z _ ↦ (⟨z.1, by rw [← hgraph]; exact z.2⟩ :
      { z : V ⊕ A // T.graph.Adj (.inl u) z }))
    (fun z hz ↦ ?_)
    (fun _ _ _ _ heq ↦
      Subtype.ext (congrArg (Subtype.val : { z : V ⊕ A // T.graph.Adj (.inl u) z } → V ⊕ A) heq))
    (fun z hz ↦ ?_)
    (fun z hz ↦ ?_)
  · obtain ⟨hne_z₀, hz_m⟩ := Finset.mem_erase.mp hz
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz_m ⊢
    exact ⟨hz_m, fun heq ↦ hne_z₀ (Subtype.ext heq)⟩
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz
    refine ⟨⟨z.1, by rw [hgraph]; exact z.2⟩, Finset.mem_erase.mpr ⟨fun heq ↦ hz.2
      (congrArg Subtype.val heq), ?_⟩, Subtype.ext rfl⟩
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact hz.1
  · obtain ⟨hne_z₀, _⟩ := Finset.mem_erase.mp hz
    have hzw : z.1 ≠ w_u := fun heq ↦ hne_z₀ (Subtype.ext heq)
    have hz_T : T.graph.Adj (.inl u) z.1 := by rw [← hgraph]; exact z.2
    have hnot_z : s(.inl u, z.1) ∉ (T.uniquePath η (.inl u)).edges := fun hm ↦
      hzw ((T.mem_uniquePath_edges_iff_eq_penultimate hu_ne hz_T).mp hm)
    rw [← T'.incDec_mk z.2, ← T.incDec_mk hz_T]
    exact hiii u hu_ne s(.inl u, z.1) (T.graph.mem_edgeSet.mpr hz_T)
      (T'.graph.mem_edgeSet.mpr z.2) (Sym2.mem_mk_left _ _) hnot_z

/-- Along the incoming edge $e_v \in \gamma_{\eta, v}$ of $v \in \mathcal{V} \setminus \{\eta\}$,
the complementary decoration $Q^*(e_v, v)$ in $\mathcal{T}^{(\eta)}$ equals $Q(e_v, v)$. -/
theorem twistTree_adjBigQ_of_mem_edges (T : DecoratedTree V A) (η : V ⊕ A)
    (hη : T.IsCentral η) {v : V} {y : V ⊕ A} (hv_ne : Sum.inl v ≠ η)
    (h : T.graph.Adj (.inl v) y) (h' : (T.twistTree η hη).graph.Adj (.inl v) y)
    (hmem : s(.inl v, y) ∈ (T.uniquePath η (.inl v)).edges) :
    (T.twistTree η hη).adjBigQ h' = T.adjBigQ h := by
  classical
  have hy_eq : y = (T.uniquePath η (.inl v)).penultimate :=
    (T.mem_uniquePath_edges_iff_eq_penultimate hv_ne h).mp hmem
  rw [(T.twistTree η hη).adjBigQ_def, T.adjBigQ_def]
  refine Finset.prod_bij (fun z _ ↦ ⟨z.1, (T.twistTree_adj_iff η hη).mp z.2⟩)
    (fun z hz ↦ by rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz ⊢; exact hz)
    (fun _ _ _ _ heq ↦ Subtype.ext (congrArg Subtype.val heq))
    (fun z hz ↦ ⟨⟨z.1, (T.twistTree_adj_iff η hη).mpr z.2⟩,
      by rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz ⊢; exact hz, Subtype.ext rfl⟩)
    (fun z hz ↦ ?_)
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz
  have hz_adj : T.graph.Adj (.inl v) z.1 := (T.twistTree_adj_iff η hη).mp z.2
  have hnot_z : s(.inl v, z.1) ∉ (T.uniquePath η (.inl v)).edges := fun hm ↦
    hz (((T.mem_uniquePath_edges_iff_eq_penultimate hv_ne hz_adj).mp hm).trans hy_eq.symm)
  exact T.twistTree_adjDec_of_notMem_edges η hη hv_ne hz_adj z.2 hnot_z

theorem twistTree_bigQ_of_mem_edges (T : DecoratedTree V A) (η : V ⊕ A)
    (hη : T.IsCentral η) {v : V} (hv_ne : Sum.inl v ≠ η)
    {e : Sym2 (V ⊕ A)} (he : e ∈ T.graph.edgeSet)
    (he' : e ∈ (T.twistTree η hη).graph.edgeSet) (hv : Sum.inl v ∈ e)
    (hmem : e ∈ (T.uniquePath η (.inl v)).edges) :
    (T.twistTree η hη).bigQ he' hv = T.bigQ he hv := by
  rw [(T.twistTree η hη).bigQ_eq_adjBigQ_other he' hv, T.bigQ_eq_adjBigQ_other he hv]
  exact T.twistTree_adjBigQ_of_mem_edges η hη hv_ne _ _ ((Sym2.other_spec hv).symm ▸ hmem)

/-- Determinant negation in $\mathcal{T}^{(\eta)}$: for every edge $\{u, v\}$ with
$u, v \in \mathcal{V} \setminus \{\eta\}$, $\det^*(e) = -\det(e)$ in adjacency form. -/
theorem twistTree_adjDet (T : DecoratedTree V A) (η : V ⊕ A) (hη : T.IsCentral η)
    {u v : V} (hu_ne : Sum.inl u ≠ η) (hv_ne : Sum.inl v ≠ η)
    (h : T.graph.Adj (.inl u) (.inl v)) (h' : (T.twistTree η hη).graph.Adj (.inl u) (.inl v)) :
    (T.twistTree η hη).adjDet h' = -T.adjDet h := by
  have hstep_dir : ∀ {a b : V} (ha : Sum.inl a ≠ η) (hb : Sum.inl b ≠ η)
      (hab : T.graph.Adj (.inl a) (.inl b))
      (hab' : (T.twistTree η hη).graph.Adj (.inl a) (.inl b)),
      s(.inl a, .inl b) ∉ (T.uniquePath η (.inl a)).edges →
      s(.inl a, .inl b) ∈ (T.uniquePath η (.inl b)).edges →
      (T.twistTree η hη).adjDet hab' = -T.adjDet hab := by
    intro a b ha hb hab hab' hnot_a hmem_b
    have hnil_a : ¬(T.uniquePath η (.inl a)).Nil := SimpleGraph.Walk.not_nil_of_ne ha.symm
    let w_a := (T.uniquePath η (.inl a)).penultimate
    have hw_a : T.graph.Adj (.inl a) w_a := ((T.uniquePath η (.inl a)).adj_penultimate hnil_a).symm
    have hw_a' : (T.twistTree η hη).graph.Adj (.inl a) w_a :=
      (T.twistTree_adj_iff η hη).mpr hw_a
    obtain ⟨hQ'_b, hQ'_a⟩ := adjBigQ_step_of_outside_eq T (T.twistTree η hη) η
      (T.twistTree_graph η hη)
      (fun _ hw_ne _ he he' hw hm ↦ T.twistTree_incDec_of_notMem_edges η hη hw_ne he he' hw hm)
      ha hab hab' hnot_a
    obtain ⟨_, hQ_a⟩ := adjBigQ_step_of_outside_eq T T η rfl
      (fun _ _ _ _ _ _ _ ↦ rfl) ha hab hab hnot_a
    obtain ⟨hp_b_path, hQStar_b, hQ_wa⟩ :=
      T.append_cons_nil_identities (T.uniquePath_isPath η (.inl a)) hnil_a hab hnot_a
    have hp_b : T.uniquePath η (.inl b) = (T.uniquePath η (.inl a)).append (.cons hab .nil) :=
      T.uniquePath_eq_of_isPath hp_b_path
    rw [← hp_b] at hQStar_b hQ_wa
    have hmem_wa : s(.inl a, w_a) ∈ (T.uniquePath η (.inl a)).edges :=
      (T.mem_uniquePath_edges_iff_eq_penultimate ha hw_a).mpr rfl
    have hmem_b' : s(.inl b, .inl a) ∈ (T.uniquePath η (.inl b)).edges := Sym2.eq_swap ▸ hmem_b
    have hdec_a := T.twistTree_adjDec_of_notMem_edges η hη ha hab hab' hnot_a
    have hdec_b := T.twistTree_adjDec_of_mem_edges η hη hb hab.symm hab'.symm hmem_b'
    have hdec_wa := T.twistTree_adjDec_of_mem_edges η hη ha hw_a hw_a' hmem_wa
    have hwa_eq : T.adjBigQ ((T.uniquePath η (.inl a)).adj_penultimate hnil_a).symm =
        T.adjBigQ hw_a := rfl
    rw [hwa_eq] at hQ_wa
    have hw_a'_eq : (T.twistTree η hη).adjDec
        ((T.twistTree_graph η hη).symm ▸ hw_a) = (T.twistTree η hη).adjDec hw_a' := rfl
    rw [hw_a'_eq] at hQ'_a
    rw [(T.twistTree η hη).adjDet_def, T.adjDet_def, hdec_a, hdec_b, hQ'_a, hQ'_b, hQ_a,
      hdec_wa, hQStar_b, hQ_wa]
    ring
  rcases T.adj_uniquePath_dichotomy h η with ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩
  · rw [← T.uniquePath_reverse η (.inl u), SimpleGraph.Walk.edges_reverse, List.mem_reverse] at h1
    rw [← T.uniquePath_reverse η (.inl v), SimpleGraph.Walk.edges_reverse, List.mem_reverse] at h2
    rw [← (T.twistTree η hη).adjDet_symm h', ← T.adjDet_symm h]
    exact hstep_dir hv_ne hu_ne h.symm h'.symm (Sym2.eq_swap ▸ h2) (Sym2.eq_swap ▸ h1)
  · rw [← T.uniquePath_reverse η (.inl u), SimpleGraph.Walk.edges_reverse, List.mem_reverse] at h1
    rw [← T.uniquePath_reverse η (.inl v), SimpleGraph.Walk.edges_reverse, List.mem_reverse] at h2
    exact hstep_dir hu_ne hv_ne h h' h1 h2

/-- Determinant negation in $\mathcal{T}^{(\eta)}$: for every edge $e = \{u, v\}$ with
$u, v \in \mathcal{V} \setminus \{\eta\}$, $\det^*(e) = -\det(e)$. -/
theorem twistTree_edgeDet (T : DecoratedTree V A) (η : V ⊕ A) (hη : T.IsCentral η)
    {u v : V} (hu_ne : Sum.inl u ≠ η) (hv_ne : Sum.inl v ≠ η)
    {e : Sym2 (V ⊕ A)} (he : e ∈ T.graph.edgeSet)
    (he' : e ∈ (T.twistTree η hη).graph.edgeSet) (heq : e = s(.inl u, .inl v)) :
    (T.twistTree η hη).edgeDet he' = -T.edgeDet he := by
  subst heq
  have hadj : T.graph.Adj (.inl u) (.inl v) := T.graph.mem_edgeSet.mp he
  have hadj' : (T.twistTree η hη).graph.Adj (.inl u) (.inl v) :=
    (T.twistTree_adj_iff η hη).mpr hadj
  rw [(T.twistTree η hη).edgeDet_mk hadj', T.edgeDet_mk hadj]
  exact T.twistTree_adjDet η hη hu_ne hv_ne hadj hadj'

/-- Directional sums $p(u, e)$ away from $\eta$ (i.e., when $e \notin \gamma_{\eta, u}$) are
unchanged by twisting at $\eta$. -/
theorem twistTree_pVal_of_notMem_edges (T : DecoratedTree V A) (η : V ⊕ A)
    (hη : T.IsCentral η) {u : V ⊕ A} {e : Sym2 (V ⊕ A)}
    (hu : u ∈ e) (hnot : e ∉ (T.uniquePath η u).edges) :
    (T.twistTree η hη).pVal u e = T.pVal u e := by
  classical
  rw [(T.twistTree η hη).pVal_def, T.pVal_def]
  refine Finset.sum_bij
    (fun α _ ↦ (⟨α.1, (Finset.ext_iff.mp (T.twistTree_arrowDir η hη u e) α.1).mp α.2⟩ :
      { a : A // a ∈ T.arrowDir u e }))
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ heq ↦
      Subtype.ext (congrArg (Subtype.val : { a : A // a ∈ T.arrowDir u e } → A) heq))
    (fun α _ ↦ ⟨⟨α.1, (Finset.ext_iff.mp (T.twistTree_arrowDir η hη u e) α.1).mpr α.2⟩,
      Finset.mem_attach _ _, Subtype.ext rfl⟩)
    (fun α _ ↦ ?_)
  have hα_mem : α.1 ∈ T.arrowDir u e :=
    (Finset.ext_iff.mp (T.twistTree_arrowDir η hη u e) α.1).mp α.2
  rw [(T.twistTree η hη).xHatVal_eq_f_mul_pathQStar, T.xHatVal_eq_f_mul_pathQStar,
    T.twistTree_f η hη]
  congr 1
  let p' := (T.twistTree η hη).uniquePath u (.inr α.1)
  let p := T.uniquePath u (.inr α.1)
  have hp : p.IsPath := T.uniquePath_isPath u (.inr α.1)
  have he_p : e ∈ p.edges := (T.mem_arrowDir.mp hα_mem).2
  have hnil_p : ¬p.Nil := SimpleGraph.Walk.not_nil_of_ne (T.ne_inr_of_mem_arrowDir hα_mem)
  have he_fst : e = s(u, p.snd) := eq_firstEdge_of_mem_edges hp hnil_p he_p hu
  have hp_ηα : T.uniquePath η (.inr α.1) = (T.uniquePath η u).append p :=
    T.uniquePath_eq_of_isPath
      (T.append_isPath_of_firstEdge_notMem (T.uniquePath_isPath η u) hp hnil_p (he_fst ▸ hnot))
  have hp'_len : p'.length = p.length := rfl
  have hp'_vert : ∀ j, p'.getVert j = p.getVert j := fun _ ↦ rfl
  have hp'_edges : p'.edges = p.edges := rfl
  rw [(T.twistTree η hη).pathQStar_def, T.pathQStar_def, hp'_len]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  change i ∈ Finset.Ioo 0 p.length at hi
  rw [Finset.mem_Ioo] at hi
  obtain ⟨v, hv⟩ := T.exists_inl_getVert_of_isPath hp hi.1 hi.2
  have hv_supp_p : Sum.inl v ∈ p.support := hv ▸ p.getVert_mem_support i
  have hv_ne_η : (Sum.inl v : V ⊕ A) ≠ η := fun heq ↦ by
    have hn_nodup := (T.uniquePath_isPath η (.inr α.1)).support_nodup
    rw [hp_ηα, SimpleGraph.Walk.support_append] at hn_nodup
    have hv_ne_u : (Sum.inl v : V ⊕ A) ≠ u := fun hvu ↦ by
      have h0 : p.getVert i = p.getVert 0 := hv.trans (hvu.trans p.getVert_zero.symm)
      have hinj := @List.Nodup.getElem_inj_iff _ _ hp.support_nodup i
        (by rw [p.length_support]; omega) 0 (by simp)
      rw [p.support_getElem_eq_getVert, p.support_getElem_eq_getVert] at hinj
      exact hi.1.ne' (hinj.mp h0)
    have htail : Sum.inl v ∈ p.support.tail := by
      cases hps : p.support with
      | nil => exact (List.not_mem_nil (hps ▸ hv_supp_p)).elim
      | cons hd tl =>
        have hhd : hd = u := by
          have h0 : p.support[0]'(by simp) = u := by
            rw [p.support_getElem_eq_getVert]
            exact p.getVert_zero
          simpa [hps] using h0
        rcases List.mem_cons.mp (hps ▸ hv_supp_p) with rfl | htl
        · exact (hv_ne_u hhd).elim
        · exact htl
    exact (List.disjoint_of_nodup_append hn_nodup)
      (heq.symm ▸ (T.uniquePath η u).start_mem_support) htail
  have he_prev : s(p.getVert (i - 1), Sum.inl v) ∈ p.edges := by
    have hm := p.getElem_edges (i := i - 1) (by simp; omega)
    rw [Nat.sub_add_cancel hi.1, hv] at hm
    exact hm ▸ List.getElem_mem _
  have he_prev_ηv : s(p.getVert (i - 1), Sum.inl v) ∈ (T.uniquePath η (.inl v)).edges := by
    obtain ⟨p₁, p₂, _, _, hp_split⟩ := hp.mem_support_iff_exists_append.mp hv_supp_p
    have h_ηv_path : ((T.uniquePath η u).append p₁).IsPath := by
      have hfull : (((T.uniquePath η u).append p₁).append p₂).IsPath := by
        rw [← SimpleGraph.Walk.append_assoc, ← hp_split, ← hp_ηα]
        exact T.uniquePath_isPath η (.inr α.1)
      exact hfull.of_append_left
    have h_ηv_eq : T.uniquePath η (.inl v) = (T.uniquePath η u).append p₁ :=
      T.uniquePath_eq_of_isPath h_ηv_path
    have hp₁_len : p₁.length = i := by
      have hl : p.length = (p₁.append p₂).length := congrArg SimpleGraph.Walk.length hp_split
      have hgv : p.getVert p₁.length = p.getVert i := by
        have hsub := SimpleGraph.Walk.getVert_append p₁ p₂ p₁.length
        simp only [lt_self_iff_false, ↓reduceIte, tsub_self, SimpleGraph.Walk.getVert_zero] at hsub
        exact (hp_split.symm ▸ hsub).trans hv.symm
      have hinj := @List.Nodup.getElem_inj_iff _ _ hp.support_nodup p₁.length
        (by rw [p.length_support, hl, SimpleGraph.Walk.length_append]; omega)
        i (by rw [p.length_support]; omega)
      rw [p.support_getElem_eq_getVert, p.support_getElem_eq_getVert] at hinj
      exact hinj.mp hgv
    have hnil_p₁ : ¬p₁.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega)
    have hpen_p₁ : p₁.penultimate = p.getVert (i - 1) := by
      have hsub := SimpleGraph.Walk.getVert_append p₁ p₂ (p₁.length - 1)
      have hlt : p₁.length - 1 < p₁.length := by omega
      simp only [hlt, ↓reduceIte] at hsub
      exact hsub.symm.trans (by rw [hp_split, hp₁_len])
    rw [h_ηv_eq, SimpleGraph.Walk.edges_append]
    exact List.mem_append_right _ (hpen_p₁ ▸ last_edge_mem_edges p₁ hnil_p₁)
  rw [hp'_vert i, hv, (T.twistTree η hη).pathBigQ_def, T.pathBigQ_def]
  refine Finset.prod_bij
    (fun ε _ ↦ (⟨ε.1, (T.twistTree_mem_edgeSet_iff η hη).mp ε.2.1, ε.2.2⟩ :
      { ε : Sym2 (V ⊕ A) // ε ∈ T.graph.edgeSet ∧ Sum.inl v ∈ ε }))
    (fun ε hε ↦ ?_)
    (fun _ _ _ _ heq ↦ Subtype.ext (congrArg Subtype.val heq))
    (fun ε hε ↦ ?_)
    (fun ε hε ↦ ?_)
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hp'_edges] at hε
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact hε
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hε
    refine ⟨⟨ε.1, (T.twistTree_mem_edgeSet_iff η hη).mpr ε.2.1, ε.2.2⟩, ?_, Subtype.ext rfl⟩
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hp'_edges]
    exact hε
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hp'_edges] at hε
    have hnot_ηv : ε.1 ∉ (T.uniquePath η (.inl v)).edges := fun hm ↦ by
      have hnil_ηv : ¬(T.uniquePath η (.inl v)).Nil := SimpleGraph.Walk.not_nil_of_ne hv_ne_η.symm
      have heq₁ := (mem_edges_iff_eq_lastEdge_of_isPath (T.uniquePath_isPath η (.inl v)) hnil_ηv
        ε.2.2).mp hm
      have heq₂ := (mem_edges_iff_eq_lastEdge_of_isPath (T.uniquePath_isPath η (.inl v)) hnil_ηv
        (Sym2.mem_mk_right (p.getVert (i - 1)) (.inl v))).mp he_prev_ηv
      exact hε (heq₁.trans heq₂.symm ▸ he_prev)
    exact T.twistTree_incDec_of_notMem_edges η hη hv_ne_η
      ((T.twistTree_mem_edgeSet_iff η hη).mp ε.2.1) ε.2.1 ε.2.2 hnot_ηv

/-- Directional sums $p(\eta, e)$ at the twisting center $\eta$ are unchanged in
$\mathcal{T}^{(\eta)}$. -/
@[simp]
theorem twistTree_pVal_self (T : DecoratedTree V A) (η : V ⊕ A) (hη : T.IsCentral η)
    {e : Sym2 (V ⊕ A)} (hη_mem : η ∈ e) :
    (T.twistTree η hη).pVal η e = T.pVal η e :=
  T.twistTree_pVal_of_notMem_edges η hη hη_mem (by simp)

/-- `T.twistTree η hη` satisfies all defining conditions of `IsTwistedBy`. -/
theorem isTwistedBy_twistTree (T : DecoratedTree V A) (η : V ⊕ A) (hη : T.IsCentral η) :
    T.IsTwistedBy η (T.twistTree η hη) :=
  ⟨⟨T.twistTree_graph η hη, T.twistTree_f η hη⟩,
    fun _ he he' hη_mem ↦ T.twistTree_incDec_self η hη he he' hη_mem,
    fun _ hv_ne _ he he' hv hnot ↦
      T.twistTree_incDec_of_notMem_edges η hη hv_ne he he' hv hnot,
    fun _ _ he he' hv heq ↦ T.twistTree_incDec_of_adj_self η hη he he' hv heq,
    fun _ _ hu_ne hv_ne _ he he' heq ↦ T.twistTree_edgeDet η hη hu_ne hv_ne he he' heq⟩

/-- Uniqueness of the twisted decorated tree $\mathcal{T}^{(\eta)}$: any decorated tree `T'`
satisfying `T.IsTwistedBy η T'` equals `T.twistTree η hη`. -/
theorem twistTree_unique (T : DecoratedTree V A) (η : V ⊕ A) (hη : T.IsCentral η)
    {T' : DecoratedTree V A} (hT' : T.IsTwistedBy η T') :
    T' = T.twistTree η hη := by
  obtain ⟨⟨hgraph, hf⟩, hii, hiii, hiv, hv_det⟩ := (T.isTwistedBy_iff η T').mp hT'
  refine DecoratedTree.ext (hgraph.trans (T.twistTree_graph η hη).symm)
    (hf.trans (T.twistTree_f η hη).symm) fun x y h₁ h₂ ↦ ?_
  have h : T.graph.Adj x y := hgraph ▸ h₁
  cases x with
  | inr α =>
    rw [T'.adjDec_inr h₁, (T.twistTree η hη).adjDec_inr h₂]
  | inl v =>
    by_cases hv_η : (Sum.inl v : V ⊕ A) = η
    · subst hv_η
      rw [← T'.incDec_mk h₁, hii _ (T.graph.mem_edgeSet.mpr h) (T'.graph.mem_edgeSet.mpr h₁)
        (Sym2.mem_mk_left _ _), T.incDec_mk h, ← T.twistTree_adjDec_self (.inl v) hη h h₂]
    · by_cases hmem : s(.inl v, y) ∈ (T.uniquePath η (.inl v)).edges
      · suffices hrec : ∀ (k : ℕ) (v : V) (hv_ne : Sum.inl v ≠ η) (y : V ⊕ A)
            (ha₁ : T'.graph.Adj (.inl v) y) (ha₂ : (T.twistTree η hη).graph.Adj (.inl v) y)
            (ha : T.graph.Adj (.inl v) y),
            (T.uniquePath η (.inl v)).length = k →
            s(.inl v, y) ∈ (T.uniquePath η (.inl v)).edges →
            T'.adjDec ha₁ = (T.twistTree η hη).adjDec ha₂ from
          hrec _ v hv_η y h₁ h₂ h rfl hmem
        intro k
        induction k using Nat.strong_induction_on with
        | ind k ih =>
          intro v hv_ne y ha₁ ha₂ ha hlen hm
          have hy_pen : y = (T.uniquePath η (.inl v)).penultimate :=
            (T.mem_uniquePath_edges_iff_eq_penultimate hv_ne ha).mp hm
          have hnil_v : ¬(T.uniquePath η (.inl v)).Nil :=
            SimpleGraph.Walk.not_nil_of_ne hv_ne.symm
          have hk_pos : 0 < k := hlen ▸ SimpleGraph.Walk.not_nil_iff_lt_length.mp hnil_v
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_pos) with hk1 | hk_gt1
          · obtain rfl : η = y := by
              symm; rw [hy_pen, SimpleGraph.Walk.penultimate, hlen, ← hk1]; simp
            rw [← T'.incDec_mk ha₁, hiv v s(.inl v, η) (T.graph.mem_edgeSet.mpr ha)
              (T'.graph.mem_edgeSet.mpr ha₁) (Sym2.mem_mk_left _ _) Sym2.eq_swap,
              T.bigQ_mk ha, T.incDec_mk ha, ← T.twistTree_adjDec_of_adj_self η hη ha ha₂]
          · obtain ⟨u, hu_eq⟩ := T.exists_inl_getVert_of_isPath (T.uniquePath_isPath η (.inl v))
              (i := (T.uniquePath η (.inl v)).length - 1) (by omega) (by omega)
            have hy_u : y = .inl u := hy_pen.trans hu_eq
            subst hy_u
            have hu_ne : (Sum.inl u : V ⊕ A) ≠ η := fun heq ↦ by
              have h0 : (T.uniquePath η (.inl v)).getVert ((T.uniquePath η (.inl v)).length - 1) =
                  (T.uniquePath η (.inl v)).getVert 0 :=
                hu_eq.trans (heq.trans (T.uniquePath η (.inl v)).getVert_zero.symm)
              have hinj := @List.Nodup.getElem_inj_iff _ _
                (T.uniquePath_isPath η (.inl v)).support_nodup
                ((T.uniquePath η (.inl v)).length - 1)
                (by rw [SimpleGraph.Walk.length_support]; omega) 0 (by simp)
              rw [SimpleGraph.Walk.support_getElem_eq_getVert,
                SimpleGraph.Walk.support_getElem_eq_getVert] at hinj
              have := hinj.mp h0; omega
            have hu_supp : Sum.inl u ∈ (T.uniquePath η (.inl v)).support :=
              hy_pen ▸ (T.uniquePath η (.inl v)).getVert_mem_support _
            have hlen_u : (T.uniquePath η (.inl u)).length = k - 1 := by
              have hl := congrArg SimpleGraph.Walk.length
                (T.uniquePath_append_of_mem_support hu_supp)
              rw [SimpleGraph.Walk.length_append, T.uniquePath_adj ha.symm,
                SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil, hlen] at hl
              omega
            have hnot_u : s(.inl u, .inl v) ∉ (T.uniquePath η (.inl u)).edges := fun hm_u ↦ by
              have hl := congrArg SimpleGraph.Walk.length (T.uniquePath_append_of_mem_support
                ((T.uniquePath η (.inl u)).snd_mem_support_of_mem_edges hm_u))
              rw [SimpleGraph.Walk.length_append, hlen_u, hlen] at hl; omega
            have hnil_u : ¬(T.uniquePath η (.inl u)).Nil :=
              SimpleGraph.Walk.not_nil_of_ne hu_ne.symm
            let w_u := (T.uniquePath η (.inl u)).penultimate
            have hw_u : T.graph.Adj (.inl u) w_u :=
              ((T.uniquePath η (.inl u)).adj_penultimate hnil_u).symm
            have hw_u1 : T'.graph.Adj (.inl u) w_u := hgraph.symm ▸ hw_u
            have hw_u2 : (T.twistTree η hη).graph.Adj (.inl u) w_u :=
              (T.twistTree_graph η hη).symm ▸ hw_u
            have hmem_wu : s(.inl u, w_u) ∈ (T.uniquePath η (.inl u)).edges :=
              (T.mem_uniquePath_edges_iff_eq_penultimate hu_ne hw_u).mpr rfl
            have hih_u : T'.adjDec hw_u1 = (T.twistTree η hη).adjDec hw_u2 :=
              ih (k - 1) (by omega) u hu_ne w_u hw_u1 hw_u2 hw_u hlen_u hmem_wu
            obtain ⟨hQ'_v, hQ'_u⟩ :=
              adjBigQ_step_of_outside_eq T T' η hgraph hiii hu_ne ha.symm ha₁.symm hnot_u
            obtain ⟨hQ2_v, hQ2_u⟩ :=
              adjBigQ_step_of_outside_eq T (T.twistTree η hη) η (T.twistTree_graph η hη)
                (fun _ hw_ne _ he he' hw hm' ↦
                  T.twistTree_incDec_of_notMem_edges η hη hw_ne he he' hw hm')
                hu_ne ha.symm ha₂.symm hnot_u
            have hdet1 : T'.adjDet ha₁.symm = -T.adjDet ha.symm := by
              rw [← T'.edgeDet_mk ha₁.symm, ← T.edgeDet_mk ha.symm]
              exact hv_det u v hu_ne hv_ne s(.inl u, .inl v)
                (T.graph.mem_edgeSet.mpr ha.symm) (T'.graph.mem_edgeSet.mpr ha₁.symm) rfl
            have hdet2 : (T.twistTree η hη).adjDet ha₂.symm = -T.adjDet ha.symm :=
              T.twistTree_adjDet η hη hu_ne hv_ne ha.symm ha₂.symm
            have hdet_eq : T'.adjDet ha₁.symm = (T.twistTree η hη).adjDet ha₂.symm :=
              hdet1.trans hdet2.symm
            have hdec1_u : T'.adjDec ha₁.symm = T.adjDec ha.symm := by
              rw [← T'.incDec_mk ha₁.symm, ← T.incDec_mk ha.symm]
              exact hiii u hu_ne s(.inl u, .inl v) (T.graph.mem_edgeSet.mpr ha.symm)
                (T'.graph.mem_edgeSet.mpr ha₁.symm) (Sym2.mem_mk_left _ _) hnot_u
            have hdec2_u : (T.twistTree η hη).adjDec ha₂.symm = T.adjDec ha.symm :=
              T.twistTree_adjDec_of_notMem_edges η hη hu_ne ha.symm ha₂.symm hnot_u
            have ha₁_ss : T'.adjDec ha₁.symm.symm = T'.adjDec ha₁ := rfl
            have ha₂_ss : (T.twistTree η hη).adjDec ha₂.symm.symm =
                (T.twistTree η hη).adjDec ha₂ := rfl
            have hQ1_ss : T'.adjBigQ ha₁.symm.symm = T'.adjBigQ ha₁ := rfl
            have hQ2_ss : (T.twistTree η hη).adjBigQ ha₂.symm.symm =
                (T.twistTree η hη).adjBigQ ha₂ := rfl
            rw [T'.adjDet_def, (T.twistTree η hη).adjDet_def, hdec1_u, hdec2_u,
              ha₁_ss, ha₂_ss, hQ'_u, hQ2_u, hih_u, hQ1_ss, hQ2_ss,
              (show T'.adjBigQ ha₁ = T.adjBigQ ha from hQ'_v),
              (show (T.twistTree η hη).adjBigQ ha₂ = T.adjBigQ ha from hQ2_v)] at hdet_eq
            have hmul_eq : T.adjDec ha.symm * T'.adjDec ha₁ =
                T.adjDec ha.symm * (T.twistTree η hη).adjDec ha₂ := by
              omega
            have hy_pos : 1 ≤ T.adjDec ha.symm := by
              have hplus := (T.isCentral_iff η).mp hη u hu_ne.symm
              have hge := ((T.satisfiesPlus_iff_notMem_edges
                (T.uniquePath_isPath η (.inl u)) hnil_u).mp hplus).1
                s(.inl u, .inl v) (T.graph.mem_edgeSet.mpr ha.symm)
                (Sym2.mem_mk_left _ _) hnot_u
              rwa [T.incDec_mk ha.symm] at hge
            exact mul_left_cancel₀ (by omega) hmul_eq
      · rw [← T'.incDec_mk h₁, hiii v hv_η s(.inl v, y) (T.graph.mem_edgeSet.mpr h)
          (T'.graph.mem_edgeSet.mpr h₁) (Sym2.mem_mk_left _ _) hmem, T.incDec_mk h,
          ← T.twistTree_adjDec_of_notMem_edges η hη hv_η h h₂ hmem]

/-- Existence and uniqueness of the twisted decorated tree $\mathcal{T}^{(\eta)} \in \mathbf{DT}$
at any central `0`-cell $\eta \in \mathrm{Cent}(\mathcal{T})$. -/
theorem existsUnique_twistTree (T : DecoratedTree V A) (η : V ⊕ A) (hη : T.IsCentral η) :
    ∃! T' : DecoratedTree V A, T.IsTwistedBy η T' :=
  ⟨T.twistTree η hη, T.isTwistedBy_twistTree η hη, fun _ hT' ↦ T.twistTree_unique η hη hT'⟩

end Twisting

end DecoratedTree

end Papers.arxiv_2409_11559
