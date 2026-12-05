module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierrette Cassou-Noguès, Daniel Daigle,
   "Decorated trees", arXiv:2409.11559v3, https://arxiv.org/abs/2409.11559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Papers.arxiv_2409_11559.Defs
public import Papers.arxiv_2409_11559.Simplifications

import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Tactic.FinCases
import Papers.arxiv_2409_11559.Basic
import Papers.arxiv_2409_11559.RootedTrees

/-!
# Positive Decorated Trees: GCD Invariants, Rational Function $p(\mathcal{T})$, and Separating Cells

This module formalizes the core Section 5 invariants and structural lemmas for positive decorated
trees under standard Lean axioms, following Cassou-Noguès and Daigle (`arXiv:2409.11559v3`).

## Main declarations

* `Papers.arxiv_2409_11559.DecoratedTree.omega`,
  `Papers.arxiv_2409_11559.DecoratedTree.posMultVerts`,
  `Papers.arxiv_2409_11559.DecoratedTree.posMultEdges`,
  `Papers.arxiv_2409_11559.DecoratedTree.edgeRho`,
  `Papers.arxiv_2409_11559.DecoratedTree.vertRho`,
  `Papers.arxiv_2409_11559.DecoratedTree.posReachVerts`,
  `Papers.arxiv_2409_11559.DecoratedTree.dirRho`: GCD invariants $\omega(\mathcal{T})$,
  $\rho_e$, $\rho_v$, $c(v, e)$ and positive-multiplicity sets $\mathcal{N}(\mathcal{T})$,
  $E(\mathcal{T})$, $\mathcal{N}(v, e)$.
* `Papers.arxiv_2409_11559.DecoratedTree.IsPositive`,
  `Papers.arxiv_2409_11559.DecoratedTree.IsWeaklyPositive`,
  `Papers.arxiv_2409_11559.DecoratedTree.HasPosRho`: positivity predicates for decorated trees.
* `Papers.arxiv_2409_11559.DecoratedTree.pRat`: the rational function $p(\mathcal{T}) \in
  \mathbb{Q}(t)$.
* `Papers.arxiv_2409_11559.DecoratedTree.vertGraph`,
  `Papers.arxiv_2409_11559.DecoratedTree.vertGraph_isTree`,
  `Papers.arxiv_2409_11559.DecoratedTree.card_vertEdges_add_one`: the vertex subtree
  $(\mathcal{V}, E)$ and its edge-count identity.
* `Papers.arxiv_2409_11559.DecoratedTree.IsSeparatingEdge`,
  `Papers.arxiv_2409_11559.DecoratedTree.IsSeparatingVert`,
  `Papers.arxiv_2409_11559.DecoratedTree.edgeRho_eq_vertRho_of_arrowDir_empty`,
  `Papers.arxiv_2409_11559.DecoratedTree.vertRho_dvd_of_arrowDir_empty`: separating edges and
  vertices and divisibility from empty directional arrow sets.
* `Papers.arxiv_2409_11559.DecoratedTree.posBenchmark`: concrete non-vacuity witness for a
  positive decorated tree.

## Source correspondence (`arXiv:2409.11559v3`)

* Definition 5.1 ($\omega(\mathcal{T})$, $\mathcal{N}(\mathcal{T})$, $E(\mathcal{T})$, $\rho_e$,
  $\rho_v$, $\mathcal{N}(v, e)$, $c(v, e)$) — `DecoratedTree.omega`, `DecoratedTree.posMultVerts`,
  `DecoratedTree.posMultEdges`, `DecoratedTree.edgeRho`, `DecoratedTree.vertRho`,
  `DecoratedTree.posReachVerts`, `DecoratedTree.dirRho`, `DecoratedTree.omega_eq_gcd_arrowF`
* Lemma 5.2(a–d) — `DecoratedTree.vertRho_dvd_edgeRho`, `DecoratedTree.edgeRho_dvd_mult`,
  `DecoratedTree.edgeRho_pos_of_mem_posMultVerts`, `DecoratedTree.vertRho_pos_of_mem_posMultVerts`,
  `DecoratedTree.dirRho_pos_of_mem_posMultEdges`,
  `DecoratedTree.dirRho_dvd_vertRho_of_mem_posMultEdges`
* Definition 5.3 & Lemma 5.4 — `DecoratedTree.IsPositive`,
  `DecoratedTree.IsPositive.nonZeroArrows_nonempty`,
  `DecoratedTree.IsPositive.posMultVerts_eq_univ`,
  `DecoratedTree.IsPositive.posMultEdges_eq_vertEdges`,
  `DecoratedTree.IsPositive.omega_eq_gcd_vertRho`, `DecoratedTree.IsPositive.one_le_omega`
* Definition 5.5 & Remark 5.6 — `DecoratedTree.pRat`,
  `DecoratedTree.pRat_eq_one_of_card_vert_eq_one`
* Definition 5.17 & Lemma 5.18 — `DecoratedTree.IsSeparatingEdge`, `DecoratedTree.IsSeparatingVert`,
  `DecoratedTree.edgeRho_eq_vertRho_of_arrowDir_empty`,
  `DecoratedTree.vertRho_dvd_of_arrowDir_empty`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2409_11559

universe u

namespace DecoratedTree

section WalkHelpers

private theorem walk_map_injective {X Y : Type*} {G : SimpleGraph X} {H : SimpleGraph Y}
    (φ : G →g H) (hφ : Function.Injective φ) {x y : X} :
    Function.Injective (SimpleGraph.Walk.map φ : G.Walk x y → H.Walk (φ x) (φ y)) := by
  intro p q hpq
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons _ _ => simp at hpq
  | @cons a b c hp p' ih =>
    cases q with
    | nil => simp at hpq
    | @cons _ b' _ hq q' =>
      simp only [SimpleGraph.Walk.map_cons] at hpq
      obtain ⟨hb, hpq'⟩ := SimpleGraph.Walk.cons.inj hpq
      have hbb' : b = b' := hφ hb
      subst hbb'
      exact congrArg (SimpleGraph.Walk.cons hp) (ih (eq_of_heq hpq'))

private theorem sym2_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro a b h
  induction a with | h a₁ a₂ =>
  induction b with | h b₁ b₂ =>
  simp only [Sym2.map_mk, Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hf h1, hf h2]
  · rw [hf h1, hf h2, Sym2.eq_swap]

private theorem eq_firstEdge_of_mem_edges_of_isPath {X : Type*} {G : SimpleGraph X} {x y : X}
    {p : G.Walk x y} (hp : p.IsPath) (hnil : ¬p.Nil) {e : Sym2 X}
    (he : e ∈ p.edges) (hx : x ∈ e) : e = s(x, p.snd) := by
  cases p with
  | nil => exact (hnil .nil).elim
  | cons hadj q =>
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hq
    · simp
    · exfalso
      have hx_not : x ∉ q.support := ((SimpleGraph.Walk.cons_isPath_iff hadj q).mp hp).2
      rw [← Sym2.other_spec hx] at hq
      exact hx_not (q.fst_mem_support_of_mem_edges hq)

private theorem mem_support_of_mem_edges {X : Type*} {G : SimpleGraph X} {x y u : X}
    {p : G.Walk x y} {e : Sym2 X} (he : e ∈ p.edges) (hu : u ∈ e) : u ∈ p.support := by
  have heq : e = s(u, Sym2.Mem.other hu) := (Sym2.other_spec hu).symm
  rw [heq] at he
  exact p.fst_mem_support_of_mem_edges he

end WalkHelpers

/-! ### GCD invariants and positive-multiplicity loci -/

section BasicInvariants

variable {V A : Type u} [Fintype V] [Fintype A]

/-- The global arrow GCD invariant $\omega(\mathcal{T}) = \gcd_{\alpha \in \mathcal{A} \setminus
\mathcal{A}_0} f(\alpha)$. -/
noncomputable def omega (T : DecoratedTree V A) : ℕ := by
  classical exact T.nonZeroArrows.gcd fun α ↦ (T.f α).natAbs

theorem omega_def (T : DecoratedTree V A) :
    T.omega = by classical exact T.nonZeroArrows.gcd fun α ↦ (T.f α).natAbs := by
  rfl

private theorem omega_dvd_natAbs_f (T : DecoratedTree V A) {α : A}
    (hα : α ∈ T.nonZeroArrows) : T.omega ∣ (T.f α).natAbs := by
  classical exact Finset.gcd_dvd hα

private theorem omega_dvd_f (T : DecoratedTree V A) {α : A} (hα : α ∈ T.nonZeroArrows) :
    (T.omega : ℤ) ∣ T.f α :=
  Int.ofNat_dvd_left.mpr (T.omega_dvd_natAbs_f hα)

private theorem omega_dvd_pVal (T : DecoratedTree V A) (x : V ⊕ A) (e : Sym2 (V ⊕ A)) :
    (T.omega : ℤ) ∣ T.pVal x e := by
  rw [T.pVal_def]
  refine Finset.dvd_sum fun α _ ↦ ?_
  rw [T.xHatVal_eq_f_mul_pathQStar]
  exact dvd_mul_of_dvd_left (T.omega_dvd_f (T.mem_arrowDir.mp α.2).1) _

/-- The global arrow GCD satisfies $\omega(\mathcal{T}) = \gcd_{\alpha \in \mathcal{A} \setminus
\mathcal{A}_0} F(\alpha)$. -/
theorem omega_eq_gcd_arrowF (T : DecoratedTree V A) :
    T.omega = T.nonZeroArrows.gcd T.arrowF := by
  classical
  refine Nat.dvd_antisymm ?_ ?_
  · refine Finset.dvd_gcd fun α hα ↦ ?_
    rw [T.arrowF_def]
    exact Nat.dvd_gcd (T.omega_dvd_natAbs_f hα)
      (Int.ofNat_dvd_left.mp (T.omega_dvd_pVal (.inr α) (T.arrowEdge α)))
  · refine Finset.dvd_gcd fun α hα ↦ ?_
    have hdvd1 : T.nonZeroArrows.gcd T.arrowF ∣ T.arrowF α := Finset.gcd_dvd hα
    have hdvd2 : T.arrowF α ∣ (T.f α).natAbs := by
      rw [T.arrowF_def]
      exact Int.ofNat_dvd_left.mp (Int.gcd_dvd_left _ _)
    exact hdvd1.trans hdvd2

/-- The finite set $\mathcal{N}(\mathcal{T}) = \{v \in \mathcal{V} \mid N_v > 0\}$ of vertices
with strictly positive multiplicity. -/
noncomputable def posMultVerts (T : DecoratedTree V A) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ 0 < T.mult (.inl v)

theorem posMultVerts_def (T : DecoratedTree V A) :
    T.posMultVerts = by classical exact Finset.univ.filter fun v ↦ 0 < T.mult (.inl v) := by
  rfl

@[simp, grind =]
theorem mem_posMultVerts {T : DecoratedTree V A} {v : V} :
    v ∈ T.posMultVerts ↔ 0 < T.mult (.inl v) := by
  classical simp only [posMultVerts, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The finite set $E(\mathcal{T})$ of edges whose endpoints both belong to
$\mathcal{N}(\mathcal{T})$. -/
noncomputable def posMultEdges (T : DecoratedTree V A) : Finset (Sym2 (V ⊕ A)) :=
  (Set.toFinite { e ∈ T.graph.edgeSet | ∀ x ∈ e, ∃ v ∈ T.posMultVerts, x = .inl v }).toFinset

theorem posMultEdges_def (T : DecoratedTree V A) :
    T.posMultEdges =
      (Set.toFinite { e ∈ T.graph.edgeSet | ∀ x ∈ e, ∃ v ∈ T.posMultVerts, x =
        .inl v }).toFinset := by
  rfl

@[simp, grind =]
theorem mem_posMultEdges {T : DecoratedTree V A} {e : Sym2 (V ⊕ A)} :
    e ∈ T.posMultEdges ↔
      e ∈ T.graph.edgeSet ∧ ∀ x ∈ e, ∃ v ∈ T.posMultVerts, x = .inl v := by
  simp only [posMultEdges, Set.Finite.mem_toFinset, Set.mem_sep_iff]

theorem mem_posMultEdges_mk {T : DecoratedTree V A} {x y : V ⊕ A} :
    s(x, y) ∈ T.posMultEdges ↔
      T.graph.Adj x y ∧
        (∃ v ∈ T.posMultVerts, x = .inl v) ∧ (∃ w ∈ T.posMultVerts, y = .inl w) := by
  rw [mem_posMultEdges, SimpleGraph.mem_edgeSet]
  constructor
  · rintro ⟨hadj, hxy⟩
    exact ⟨hadj, hxy x (Sym2.mem_mk_left x y), hxy y (Sym2.mem_mk_right x y)⟩
  · rintro ⟨hadj, hx, hy⟩
    refine ⟨hadj, fun z hz ↦ ?_⟩
    rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption

theorem mem_posMultEdges_inl {T : DecoratedTree V A} {v w : V} :
    s(.inl v, .inl w) ∈ T.posMultEdges ↔
      T.graph.Adj (.inl v) (.inl w) ∧ v ∈ T.posMultVerts ∧ w ∈ T.posMultVerts := by
  rw [mem_posMultEdges_mk]
  constructor
  · rintro ⟨hadj, ⟨v', hv', hv⟩, ⟨w', hw', hw⟩⟩
    exact ⟨hadj, Sum.inl.inj hv ▸ hv', Sum.inl.inj hw ▸ hw'⟩
  · rintro ⟨hadj, hv, hw⟩
    exact ⟨hadj, ⟨v, hv, rfl⟩, ⟨w, hw, rfl⟩⟩

/-- Edge GCD invariant $\rho_e = \gcd(p(x, e), p(y, e))$ for an edge $e = \{x, y\}$. -/
noncomputable def edgeRho (T : DecoratedTree V A) (e : Sym2 (V ⊕ A)) : ℕ :=
  Sym2.lift ⟨fun x y ↦ Int.gcd (T.pVal x s(x, y)) (T.pVal y s(x, y)),
    fun x y ↦ by dsimp only; rw [Sym2.eq_swap, Int.gcd_comm]⟩ e

@[simp, grind =]
theorem edgeRho_mk (T : DecoratedTree V A) (x y : V ⊕ A) :
    T.edgeRho s(x, y) = Int.gcd (T.pVal x s(x, y)) (T.pVal y s(x, y)) := by
  rfl

/-- Vertex GCD invariant $\rho_v = \gcd_{e \in \mathcal{E}_v} \rho_e$. -/
noncomputable def vertRho (T : DecoratedTree V A) (v : V) : ℕ := by
  classical exact (T.incidentEdges (.inl v)).gcd T.edgeRho

theorem vertRho_def (T : DecoratedTree V A) (v : V) :
    T.vertRho v = by classical exact (T.incidentEdges (.inl v)).gcd T.edgeRho := by
  rfl

/-- Directional positive-multiplicity vertex set
$\mathcal{N}(v, e) = \{w \in \mathcal{N}(\mathcal{T}) \mid e \in \gamma_{v, w}\}$. -/
noncomputable def posReachVerts (T : DecoratedTree V A) (v : V) (e : Sym2 (V ⊕ A)) : Finset V := by
  classical exact T.posMultVerts.filter fun w ↦ e ∈ (T.uniquePath (.inl v) (.inl w)).edges

theorem posReachVerts_def (T : DecoratedTree V A) (v : V) (e : Sym2 (V ⊕ A)) :
    T.posReachVerts v e = by
      classical exact T.posMultVerts.filter fun w ↦ e ∈ (T.uniquePath (.inl v) (.inl w)).edges := by
  rfl

@[simp, grind =]
theorem mem_posReachVerts {T : DecoratedTree V A} {v : V} {e : Sym2 (V ⊕ A)} {w : V} :
    w ∈ T.posReachVerts v e ↔
      w ∈ T.posMultVerts ∧ e ∈ (T.uniquePath (.inl v) (.inl w)).edges := by
  classical simp only [posReachVerts, Finset.mem_filter]

/-- Directional vertex GCD invariant $c(v, e) = \gcd_{w \in \mathcal{N}(v, e)} \rho_w$. -/
noncomputable def dirRho (T : DecoratedTree V A) (v : V) (e : Sym2 (V ⊕ A)) : ℕ := by
  classical exact (T.posReachVerts v e).gcd T.vertRho

theorem dirRho_def (T : DecoratedTree V A) (v : V) (e : Sym2 (V ⊕ A)) :
    T.dirRho v e = by classical exact (T.posReachVerts v e).gcd T.vertRho := by
  rfl

end BasicInvariants

/-! ### Divisibility and positivity of $\rho_e$, $\rho_v$, and $c(v, e)$ -/

section DivisibilityAndPositivity

variable {V A : Type u} [Fintype V] [Fintype A]

private theorem nonZeroArrows_nonempty_of_mult_ne_zero (T : DecoratedTree V A) {x : V ⊕ A}
    (hx : T.mult x ≠ 0) : T.nonZeroArrows.Nonempty := by
  classical
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  apply hx
  rw [T.mult_def]
  apply Finset.sum_eq_zero
  intro α hα
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hemp] at hα
  exact (Finset.notMem_empty α.1 hα).elim

/-- For any vertex $v$ and edge $e$ incident to $v$, $\rho_v \mid \rho_e$. -/
theorem vertRho_dvd_edgeRho (T : DecoratedTree V A) {v : V} {e : Sym2 (V ⊕ A)}
    (he : e ∈ T.graph.edgeSet) (hv : Sum.inl v ∈ e) :
    T.vertRho v ∣ T.edgeRho e := by
  classical
  rw [T.vertRho_def]
  exact Finset.gcd_dvd (f := T.edgeRho) (T.mem_incidentEdges.mpr ⟨he, hv⟩)

/-- For any vertex $v$ and adjacent `0`-cell $y$, $\rho_v \mid \rho_{\{v, y\}}$. -/
theorem vertRho_dvd_edgeRho_adj (T : DecoratedTree V A) {v : V} {y : V ⊕ A}
    (hadj : T.graph.Adj (.inl v) y) :
    T.vertRho v ∣ T.edgeRho s(.inl v, y) :=
  T.vertRho_dvd_edgeRho (T.graph.mem_edgeSet.mpr hadj) (Sym2.mem_mk_left _ _)

/-- For any vertex $v$ and edge $e$ incident to $v$, $\rho_e \mid N_v$. -/
theorem edgeRho_dvd_mult (T : DecoratedTree V A) {v : V} {e : Sym2 (V ⊕ A)}
    (he : e ∈ T.graph.edgeSet) (hv : Sum.inl v ∈ e) :
    (T.edgeRho e : ℤ) ∣ T.mult (.inl v) := by
  have heq : e = s(.inl v, Sym2.Mem.other hv) := (Sym2.other_spec hv).symm
  rw [T.mult_eq_bigQ_mul_pVal_add_incDec_mul_pStarVal he hv (T.isZeroCell_inl v),
    T.pStarVal_def he hv]
  have hrho : T.edgeRho e =
      Int.gcd (T.pVal (.inl v) e) (T.pVal (Sym2.Mem.other hv) e) := by
    conv_lhs => rw [heq]
    rw [T.edgeRho_mk, ← heq]
  rw [hrho]
  exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
    (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)

/-- If an edge $e$ is incident to a vertex $v \in \mathcal{N}(\mathcal{T})$, then $\rho_e > 0$. -/
theorem edgeRho_pos_of_mem_posMultVerts (T : DecoratedTree V A) {v : V} {e : Sym2 (V ⊕ A)}
    (hv_pos : v ∈ T.posMultVerts) (he : e ∈ T.graph.edgeSet) (hv : Sum.inl v ∈ e) :
    0 < T.edgeRho e := by
  have hmult : 0 < T.mult (.inl v) := T.mem_posMultVerts.mp hv_pos
  have hdvd : (T.edgeRho e : ℤ) ∣ T.mult (.inl v) := T.edgeRho_dvd_mult he hv
  have hne : (T.edgeRho e : ℤ) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_dvd_iff] at hdvd
    omega
  exact Nat.pos_of_ne_zero (fun h0 ↦ hne (by simp [h0]))

/-- For every vertex $v \in \mathcal{N}(\mathcal{T})$, $\rho_v > 0$. -/
theorem vertRho_pos_of_mem_posMultVerts (T : DecoratedTree V A) {v : V}
    (hv_pos : v ∈ T.posMultVerts) : 0 < T.vertRho v := by
  have hmult : 0 < T.mult (.inl v) := T.mem_posMultVerts.mp hv_pos
  obtain ⟨α, _⟩ := T.nonZeroArrows_nonempty_of_mult_ne_zero hmult.ne'
  let p := T.uniquePath (.inl v) (.inr α)
  have hnil : ¬p.Nil := SimpleGraph.Walk.not_nil_of_ne Sum.inl_ne_inr
  have hadj : T.graph.Adj (.inl v) p.snd := p.adj_snd hnil
  let e := s(.inl v, p.snd)
  have he : e ∈ T.graph.edgeSet := T.graph.mem_edgeSet.mpr hadj
  have hv : Sum.inl v ∈ e := Sym2.mem_mk_left _ _
  have hdvd : T.vertRho v ∣ T.edgeRho e := T.vertRho_dvd_edgeRho he hv
  have hpos : 0 < T.edgeRho e := T.edgeRho_pos_of_mem_posMultVerts hv_pos he hv
  exact Nat.pos_of_ne_zero (fun h0 ↦ by rw [h0, zero_dvd_iff] at hdvd; omega)

/-- Along an edge `{v, w}` with $w \in \mathcal{N}(\mathcal{T})$, $c(v, \{v, w\}) \mid \rho_w$. -/
theorem dirRho_dvd_vertRho_of_adj (T : DecoratedTree V A) {v w : V}
    (hadj : T.graph.Adj (.inl v) (.inl w)) (hw : w ∈ T.posMultVerts) :
    T.dirRho v s(.inl v, .inl w) ∣ T.vertRho w := by
  classical
  rw [T.dirRho_def]
  refine Finset.gcd_dvd (f := T.vertRho) (T.mem_posReachVerts.mpr ⟨hw, ?_⟩)
  rw [T.uniquePath_adj hadj, SimpleGraph.Walk.edges_cons]
  exact List.mem_cons_self

/-- Along an edge `{v, w}` with $w \in \mathcal{N}(\mathcal{T})$, $c(v, \{v, w\}) > 0$. -/
theorem dirRho_pos_of_adj (T : DecoratedTree V A) {v w : V}
    (hadj : T.graph.Adj (.inl v) (.inl w)) (hw : w ∈ T.posMultVerts) :
    0 < T.dirRho v s(.inl v, .inl w) := by
  have hdvd : T.dirRho v s(.inl v, .inl w) ∣ T.vertRho w :=
    T.dirRho_dvd_vertRho_of_adj hadj hw
  have hpos : 0 < T.vertRho w := T.vertRho_pos_of_mem_posMultVerts hw
  exact Nat.pos_of_ne_zero (fun h0 ↦ by rw [h0, zero_dvd_iff] at hdvd; omega)

/-- For an edge $e = \{v, w\} \in E(\mathcal{T})$, $c(v, e) \mid \rho_w$ and $c(w, e) \mid
\rho_v$. -/
theorem dirRho_dvd_vertRho_of_mem_posMultEdges (T : DecoratedTree V A) {v w : V}
    (he : s(.inl v, .inl w) ∈ T.posMultEdges) :
    T.dirRho v s(.inl v, .inl w) ∣ T.vertRho w ∧
      T.dirRho w s(.inl v, .inl w) ∣ T.vertRho v := by
  obtain ⟨hadj, hv, hw⟩ := T.mem_posMultEdges_inl.mp he
  refine ⟨T.dirRho_dvd_vertRho_of_adj hadj hw, ?_⟩
  rw [Sym2.eq_swap]
  exact T.dirRho_dvd_vertRho_of_adj hadj.symm hv

/-- For an edge $e = \{v, w\} \in E(\mathcal{T})$, $c(v, e) > 0$ and $c(w, e) > 0$. -/
theorem dirRho_pos_of_mem_posMultEdges (T : DecoratedTree V A) {v w : V}
    (he : s(.inl v, .inl w) ∈ T.posMultEdges) :
    0 < T.dirRho v s(.inl v, .inl w) ∧ 0 < T.dirRho w s(.inl v, .inl w) := by
  obtain ⟨hadj, hv, hw⟩ := T.mem_posMultEdges_inl.mp he
  refine ⟨T.dirRho_pos_of_adj hadj hw, ?_⟩
  rw [Sym2.eq_swap]
  exact T.dirRho_pos_of_adj hadj.symm hv

end DivisibilityAndPositivity

/-! ### Positive trees, helper predicates, and vertex edges -/

section Positivity

variable {V A : Type u} [Fintype V] [Fintype A]

/-- A decorated tree $\mathcal{T}$ is *positive* if $\mathcal{V} \neq \varnothing$ and $N_x > 0$
for all $x \in \mathcal{V} \cup \mathcal{A}_0$. -/
def IsPositive (T : DecoratedTree V A) : Prop :=
  Nonempty V ∧ ∀ x : V ⊕ A, T.IsZeroCell x → 0 < T.mult x

theorem isPositive_iff (T : DecoratedTree V A) :
    T.IsPositive ↔ Nonempty V ∧ ∀ x : V ⊕ A, T.IsZeroCell x → 0 < T.mult x :=
  Iff.rfl

theorem IsPositive.nonempty_vert {T : DecoratedTree V A} (h : T.IsPositive) : Nonempty V :=
  h.1

theorem IsPositive.mult_pos {T : DecoratedTree V A} (h : T.IsPositive) {x : V ⊕ A}
    (hx : T.IsZeroCell x) : 0 < T.mult x :=
  h.2 x hx

theorem IsPositive.mult_inl_pos {T : DecoratedTree V A} (h : T.IsPositive) (v : V) :
    0 < T.mult (.inl v) :=
  h.2 (.inl v) (T.isZeroCell_inl v)

/-- The finite set of vertex-vertex edges of $\mathcal{T}$. -/
noncomputable def vertEdges (T : DecoratedTree V A) : Finset (Sym2 (V ⊕ A)) :=
  (Set.toFinite { e ∈ T.graph.edgeSet | ∀ x ∈ e, ∃ v : V, x = .inl v }).toFinset

theorem vertEdges_def (T : DecoratedTree V A) :
    T.vertEdges =
      (Set.toFinite { e ∈ T.graph.edgeSet | ∀ x ∈ e, ∃ v : V, x = .inl v }).toFinset := by
  rfl

@[simp, grind =]
theorem mem_vertEdges {T : DecoratedTree V A} {e : Sym2 (V ⊕ A)} :
    e ∈ T.vertEdges ↔ e ∈ T.graph.edgeSet ∧ ∀ x ∈ e, ∃ v : V, x = .inl v := by
  simp only [vertEdges, Set.Finite.mem_toFinset, Set.mem_sep_iff]

theorem mem_vertEdges_inl {T : DecoratedTree V A} {v w : V} :
    s(.inl v, .inl w) ∈ T.vertEdges ↔ T.graph.Adj (.inl v) (.inl w) := by
  rw [mem_vertEdges, SimpleGraph.mem_edgeSet]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun x hx ↦ ?_⟩⟩
  rcases Sym2.mem_iff.mp hx with rfl | rfl
  · exact ⟨v, rfl⟩
  · exact ⟨w, rfl⟩

/-- Weak positivity predicate: $\mathcal{V} \neq \varnothing$, $N_v > 0$ for all
$v \in \mathcal{V}$, and $N_\alpha \neq 0$ for all $\alpha \in \mathcal{A}_0$. -/
def IsWeaklyPositive (T : DecoratedTree V A) : Prop :=
  Nonempty V ∧ (∀ v : V, 0 < T.mult (.inl v)) ∧ ∀ α ∈ T.zeroArrows, T.mult (.inr α) ≠ 0

theorem isWeaklyPositive_iff (T : DecoratedTree V A) :
    T.IsWeaklyPositive ↔
      Nonempty V ∧ (∀ v : V, 0 < T.mult (.inl v)) ∧
        ∀ α ∈ T.zeroArrows, T.mult (.inr α) ≠ 0 :=
  Iff.rfl

/-- Positivity of the GCD invariants $\rho_v$, $\rho_e$, and the identity $\omega(\mathcal{T}) =
\gcd_{v \in \mathcal{V}} \rho_v$. -/
def HasPosRho (T : DecoratedTree V A) : Prop :=
  Nonempty V ∧ T.nonZeroArrows.Nonempty ∧ (∀ v : V, 0 < T.vertRho v) ∧
    (∀ e ∈ T.vertEdges, 0 < T.edgeRho e) ∧
    T.omega = by classical exact Finset.univ.gcd T.vertRho

theorem hasPosRho_iff (T : DecoratedTree V A) :
    T.HasPosRho ↔
      Nonempty V ∧ T.nonZeroArrows.Nonempty ∧ (∀ v : V, 0 < T.vertRho v) ∧
        (∀ e ∈ T.vertEdges, 0 < T.edgeRho e) ∧
        T.omega = by classical exact Finset.univ.gcd T.vertRho :=
  Iff.rfl

theorem IsPositive.isWeaklyPositive {T : DecoratedTree V A} (h : T.IsPositive) :
    T.IsWeaklyPositive :=
  ⟨h.nonempty_vert, h.mult_inl_pos,
    fun _ hα ↦ (h.mult_pos (T.isZeroCell_inr.mpr hα)).ne'⟩

private theorem omega_dvd_edgeRho (T : DecoratedTree V A) (e : Sym2 (V ⊕ A)) :
    T.omega ∣ T.edgeRho e := by
  induction e with | h x y =>
  rw [T.edgeRho_mk]
  exact Nat.dvd_gcd (Int.ofNat_dvd_left.mp (T.omega_dvd_pVal x s(x, y)))
    (Int.ofNat_dvd_left.mp (T.omega_dvd_pVal y s(x, y)))

private theorem omega_dvd_vertRho (T : DecoratedTree V A) (v : V) :
    T.omega ∣ T.vertRho v := by
  classical
  rw [T.vertRho_def]
  exact Finset.dvd_gcd fun e _ ↦ T.omega_dvd_edgeRho e

private theorem getVert_one_eq_snd {X : Type*} {G : SimpleGraph X} {x y : X} :
    ∀ (p : G.Walk x y), ¬p.Nil → p.getVert 1 = p.snd
  | .nil, h => (h .nil).elim
  | .cons _ _, _ => rfl

private theorem exists_inl_arrowNeighbor_of_nonempty (T : DecoratedTree V A) [Nonempty V]
    (α : A) : ∃ v : V, T.arrowNeighbor α = .inl v := by
  let v₀ : V := Classical.arbitrary V
  let p := T.uniquePath (.inr α) (.inl v₀)
  have hp : p.IsPath := T.uniquePath_isPath (.inr α) (.inl v₀)
  have hnil : ¬p.Nil := SimpleGraph.Walk.not_nil_of_ne Sum.inr_ne_inl
  have hsnd : p.snd = T.arrowNeighbor α := T.adj_inr_iff.mp (p.adj_snd hnil)
  have hget1 : p.getVert 1 = p.snd := getVert_one_eq_snd p hnil
  rcases Nat.lt_or_ge 1 p.length with hlt | hle
  · obtain ⟨v, hv⟩ := T.exists_inl_getVert_of_isPath hp Nat.zero_lt_one hlt
    exact ⟨v, hsnd.symm.trans (hget1.symm.trans hv)⟩
  · have hlen_pos : 0 < p.length := SimpleGraph.Walk.not_nil_iff_lt_length.mp hnil
    have hlen1 : p.length = 1 := by omega
    have hv₀ : p.getVert 1 = .inl v₀ := by
      have hg := p.getVert_length
      rwa [hlen1] at hg
    exact ⟨v₀, hsnd.symm.trans (hget1.symm.trans hv₀)⟩

private theorem pVal_arrowNeighbor_arrowEdge (T : DecoratedTree V A) {v : V} {α : A}
    (hv : T.arrowNeighbor α = .inl v) (hα : α ∈ T.nonZeroArrows) :
    T.pVal (.inl v) (T.arrowEdge α) = T.f α := by
  classical
  have hadj : T.graph.Adj (.inl v) (.inr α) := (hv ▸ T.arrowNeighbor_adj α).symm
  have hedge : T.arrowEdge α = s(.inl v, .inr α) := by
    rw [T.arrowEdge_def, hv, Sym2.eq_swap]
  have hdir : T.arrowDir (.inl v) s(.inl v, .inr α) = {α} := by
    ext β
    simp only [T.mem_arrowDir, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hm⟩
      have hsupp := (T.uniquePath (.inl v) (.inr β)).snd_mem_support_of_mem_edges hm
      rcases T.eq_endpoints_of_inr_mem_support (T.uniquePath_isPath (.inl v) (.inr β)) hsupp with
        h1 | h2
      · exact (Sum.inl_ne_inr h1.symm).elim
      · exact Sum.inr_injective h2.symm
    · rintro rfl
      refine ⟨hα, ?_⟩
      rw [T.uniquePath_adj hadj, SimpleGraph.Walk.edges_cons]
      exact List.mem_cons_self
  rw [hedge, T.pVal_def]
  have hattach : (T.arrowDir (.inl v) s(.inl v, .inr α)).attach =
      {⟨α, hdir ▸ Finset.mem_singleton_self α⟩} := by
    ext ⟨β, hβ⟩
    simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    rw [hdir, Finset.mem_singleton] at hβ
    exact hβ
  rw [hattach, Finset.sum_singleton, T.xHatVal_eq_f_mul_pathQStar, T.uniquePath_adj hadj,
    T.pathQStar_adj hadj, mul_one]

private theorem edgeRho_arrowEdge_eq_arrowF (T : DecoratedTree V A) [Nonempty V] {α : A}
    (hα : α ∈ T.nonZeroArrows) :
    T.edgeRho (T.arrowEdge α) = T.arrowF α := by
  obtain ⟨v, hv⟩ := T.exists_inl_arrowNeighbor_of_nonempty α
  have hedge : T.arrowEdge α = s(.inr α, .inl v) := by rw [T.arrowEdge_def, hv]
  rw [hedge, T.edgeRho_mk, ← hedge, T.pVal_arrowNeighbor_arrowEdge hv hα, T.arrowF_def,
    Int.gcd_comm]

/-- For any decorated tree with at least one vertex,
$\omega(\mathcal{T}) = \gcd_{v \in \mathcal{V}} \rho_v$. -/
theorem omega_eq_gcd_vertRho_of_nonempty (T : DecoratedTree V A) [Nonempty V] :
    T.omega = by classical exact Finset.univ.gcd T.vertRho := by
  classical
  refine Nat.dvd_antisymm ?_ ?_
  · exact Finset.dvd_gcd fun v _ ↦ T.omega_dvd_vertRho v
  · rw [T.omega_def]
    refine Finset.dvd_gcd fun α hα ↦ ?_
    obtain ⟨v, hv⟩ := T.exists_inl_arrowNeighbor_of_nonempty α
    have h1 : Finset.univ.gcd T.vertRho ∣ T.vertRho v := Finset.gcd_dvd (Finset.mem_univ v)
    have hv_mem : Sum.inl v ∈ T.arrowEdge α := hv ▸ T.arrowNeighbor_mem_arrowEdge α
    have h2 : T.vertRho v ∣ T.edgeRho (T.arrowEdge α) :=
      T.vertRho_dvd_edgeRho (T.arrowEdge_mem_edgeSet α) hv_mem
    have h3 : T.edgeRho (T.arrowEdge α) ∣ (T.f α).natAbs := by
      rw [T.edgeRho_arrowEdge_eq_arrowF hα, T.arrowF_def]
      exact Int.ofNat_dvd_left.mp (Int.gcd_dvd_left _ _)
    exact h1.trans (h2.trans h3)

/-- If $\mathcal{A} \setminus \mathcal{A}_0 \neq \varnothing$, then $1 \le \omega(\mathcal{T})$. -/
theorem one_le_omega_of_nonZeroArrows_nonempty (T : DecoratedTree V A)
    (hne : T.nonZeroArrows.Nonempty) : 1 ≤ T.omega := by
  obtain ⟨α, hα⟩ := hne
  have hf_ne : (T.f α).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (T.mem_nonZeroArrows.mp hα)
  have hdvd : T.omega ∣ (T.f α).natAbs := T.omega_dvd_natAbs_f hα
  exact Nat.pos_of_ne_zero (fun h0 ↦ hf_ne (by rw [h0, zero_dvd_iff] at hdvd; exact hdvd))

/-- In a positive tree, $\mathcal{A} \setminus \mathcal{A}_0 \neq \varnothing$. -/
theorem IsPositive.nonZeroArrows_nonempty {T : DecoratedTree V A} (h : T.IsPositive) :
    T.nonZeroArrows.Nonempty := by
  obtain ⟨v₀⟩ := h.nonempty_vert
  exact T.nonZeroArrows_nonempty_of_mult_ne_zero (h.mult_inl_pos v₀).ne'

/-- In a positive tree, $\mathcal{N}(\mathcal{T}) = \mathcal{V}$. -/
theorem IsPositive.posMultVerts_eq_univ {T : DecoratedTree V A} (h : T.IsPositive) :
    T.posMultVerts = Finset.univ := by
  ext v
  rw [T.mem_posMultVerts]
  exact iff_of_true (h.mult_inl_pos v) (Finset.mem_univ v)

/-- In a positive tree, $E(\mathcal{T})$ consists of all edges with both endpoints in
$\mathcal{V}$. -/
theorem IsPositive.posMultEdges_eq_vertEdges {T : DecoratedTree V A} (h : T.IsPositive) :
    T.posMultEdges = T.vertEdges := by
  ext e
  rw [T.mem_posMultEdges, T.mem_vertEdges, h.posMultVerts_eq_univ]
  simp only [Finset.mem_univ, true_and]

/-- In a positive tree, $\omega(\mathcal{T}) = \gcd_{v \in \mathcal{V}} \rho_v$. -/
theorem IsPositive.omega_eq_gcd_vertRho {T : DecoratedTree V A} (h : T.IsPositive) :
    T.omega = by classical exact Finset.univ.gcd T.vertRho :=
  let _ : Nonempty V := h.nonempty_vert
  T.omega_eq_gcd_vertRho_of_nonempty

/-- In a positive tree, $\omega(\mathcal{T}) \ge 1$. -/
theorem IsPositive.one_le_omega {T : DecoratedTree V A} (h : T.IsPositive) : 1 ≤ T.omega :=
  T.one_le_omega_of_nonZeroArrows_nonempty h.nonZeroArrows_nonempty

theorem IsPositive.hasPosRho {T : DecoratedTree V A} (h : T.IsPositive) : T.HasPosRho := by
  refine ⟨h.nonempty_vert, h.nonZeroArrows_nonempty, fun v ↦ ?_, fun e he ↦ ?_,
    h.omega_eq_gcd_vertRho⟩
  · exact T.vertRho_pos_of_mem_posMultVerts
      (by rw [h.posMultVerts_eq_univ]; exact Finset.mem_univ v)
  · rw [T.mem_vertEdges] at he
    obtain ⟨v, hv⟩ := he.2 e.out.1 (Sym2.out_fst_mem e)
    have hmem : Sum.inl v ∈ e := hv ▸ Sym2.out_fst_mem e
    exact T.edgeRho_pos_of_mem_posMultVerts
      (by rw [h.posMultVerts_eq_univ]; exact Finset.mem_univ v) he.1 hmem

end Positivity

/-! ### Rational function $p(\mathcal{T})$ -/

section PRat

variable {V A : Type u} [Fintype V] [Fintype A]

/-- The rational function
$p(\mathcal{T}) = \frac{(t^{\omega(\mathcal{T})} - 1) \prod_{e \in E(\mathcal{T})}
(t^{\rho_e} - 1)}{\prod_{v \in \mathcal{V}} (t^{\rho_v} - 1)}$ in $\mathbb{Q}(t)$. -/
noncomputable def pRat (T : DecoratedTree V A) : RatFunc ℚ :=
  ((RatFunc.X ^ T.omega - 1) * ∏ e ∈ T.posMultEdges, (RatFunc.X ^ T.edgeRho e - 1)) /
    ∏ v : V, (RatFunc.X ^ T.vertRho v - 1)

theorem pRat_def (T : DecoratedTree V A) :
    T.pRat =
      ((RatFunc.X ^ T.omega - 1) * ∏ e ∈ T.posMultEdges, (RatFunc.X ^ T.edgeRho e - 1)) /
        ∏ v : V, (RatFunc.X ^ T.vertRho v - 1) := by
  rfl

private theorem ratFunc_X_pow_sub_one_ne_zero {n : ℕ} (hn : 0 < n) :
    (RatFunc.X : RatFunc ℚ) ^ n - 1 ≠ 0 := by
  have hpoly : (Polynomial.X ^ n - 1 : Polynomial ℚ) ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff n) h0
    have hite : (if n = 0 then (1 : ℚ) else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hn.ne'
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_one, hite,
      sub_zero, Polynomial.coeff_zero] at hc
    exact one_ne_zero hc
  have halg : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ n - 1) =
      (RatFunc.X : RatFunc ℚ) ^ n - 1 := by
    rw [map_sub, map_pow, map_one, RatFunc.algebraMap_X]
  rw [← halg]
  intro h0
  exact hpoly ((map_eq_zero_iff _ (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ))).mp h0)

theorem prod_vertRho_sub_one_ne_zero_of_pos (T : DecoratedTree V A)
    (hpos : ∀ v : V, 0 < T.vertRho v) :
    (∏ v : V, ((RatFunc.X : RatFunc ℚ) ^ T.vertRho v - 1)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun v _ ↦ ratFunc_X_pow_sub_one_ne_zero (hpos v)

theorem prod_vertRho_sub_one_ne_zero {T : DecoratedTree V A} (h : T.IsPositive) :
    (∏ v : V, ((RatFunc.X : RatFunc ℚ) ^ T.vertRho v - 1)) ≠ 0 :=
  T.prod_vertRho_sub_one_ne_zero_of_pos h.hasPosRho.2.2.1

theorem HasPosRho.prod_vertRho_sub_one_ne_zero {T : DecoratedTree V A} (h : T.HasPosRho) :
    (∏ v : V, ((RatFunc.X : RatFunc ℚ) ^ T.vertRho v - 1)) ≠ 0 :=
  T.prod_vertRho_sub_one_ne_zero_of_pos h.2.2.1

private theorem posMultEdges_eq_empty_of_subsingleton (T : DecoratedTree V A) [Subsingleton V] :
    T.posMultEdges = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  rw [T.mem_posMultEdges] at he
  have hx := Sym2.out_fst_mem e
  have hy : Sym2.Mem.other hx ∈ e :=
    Eq.mp (congrArg (Sym2.Mem.other hx ∈ ·) (Sym2.other_spec hx)) (Sym2.mem_mk_right _ _)
  have hne : e.out.1 ≠ Sym2.Mem.other hx := by
    have hadj : T.graph.Adj e.out.1 (Sym2.Mem.other hx) :=
      T.graph.mem_edgeSet.mp ((Sym2.other_spec hx).symm ▸ he.1)
    exact hadj.ne
  obtain ⟨v, _, hv⟩ := he.2 e.out.1 hx
  obtain ⟨w, _, hw⟩ := he.2 (Sym2.Mem.other hx) hy
  exact hne (hv.trans ((congrArg Sum.inl (Subsingleton.elim v w)).trans hw.symm))

/-- If $\mathcal{T}$ satisfies `HasPosRho` and $|\mathcal{V}| = 1$, then $p(\mathcal{T}) = 1$. -/
theorem HasPosRho.pRat_eq_one_of_card_vert_eq_one {T : DecoratedTree V A} (h : T.HasPosRho)
    (hcard : Fintype.card V = 1) : T.pRat = 1 := by
  classical
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  obtain ⟨v₀, hv₀⟩ := Fintype.card_eq_one_iff.mp hcard
  have huniv : (Finset.univ : Finset V) = {v₀} := by
    ext v
    simp [hv₀ v]
  have homega : T.omega = T.vertRho v₀ := by
    rw [h.2.2.2.2, huniv, Finset.gcd_singleton, normalize_eq]
  have hprod_v : (∏ v : V, ((RatFunc.X : RatFunc ℚ) ^ T.vertRho v - 1)) =
      RatFunc.X ^ T.vertRho v₀ - 1 := by
    rw [huniv, Finset.prod_singleton]
  have hemp : T.posMultEdges = ∅ := T.posMultEdges_eq_empty_of_subsingleton
  rw [T.pRat_def, homega, hemp, Finset.prod_empty, mul_one, hprod_v]
  exact div_self (ratFunc_X_pow_sub_one_ne_zero (h.2.2.1 v₀))

/-- If $\mathcal{T}$ is positive and $|\mathcal{V}| = 1$, then $p(\mathcal{T}) = 1$. -/
theorem pRat_eq_one_of_card_vert_eq_one (T : DecoratedTree V A) (hpos : T.IsPositive)
    (hcard : Fintype.card V = 1) : T.pRat = 1 :=
  hpos.hasPosRho.pRat_eq_one_of_card_vert_eq_one hcard

end PRat

/-! ### Vertex subtree $(\mathcal{V}, E)$ -/

section VertexTree

variable {V A : Type u} [Fintype V] [Fintype A]

/-- The induced graph on the vertex set $\mathcal{V}$. -/
@[expose] def vertGraph (T : DecoratedTree V A) : SimpleGraph V :=
  T.graph.comap Sum.inl

@[simp, grind =]
theorem vertGraph_adj (T : DecoratedTree V A) (v w : V) :
    T.vertGraph.Adj v w ↔ T.graph.Adj (.inl v) (.inl w) :=
  Iff.rfl

private theorem walk_vertGraph_nonempty_of_support_inl (T : DecoratedTree V A) :
    ∀ {a b : V ⊕ A} (q : T.graph.Walk a b),
      (∀ z ∈ q.support, ∃ u : V, z = .inl u) →
      ∀ (v w : V), a = .inl v → b = .inl w → Nonempty (T.vertGraph.Walk v w) := by
  intro a b q
  induction q with
  | nil =>
    intro _ v w ha hb
    cases Sum.inl.inj (ha.symm.trans hb)
    exact ⟨.nil⟩
  | @cons x z y hadj q ih =>
    intro hsupp v w hx hy
    subst hx
    obtain ⟨u, hu⟩ := hsupp z (by simp [q.start_mem_support])
    subst hu
    have hq_supp : ∀ r ∈ q.support, ∃ s : V, r = .inl s :=
      fun r hr ↦ hsupp r (by simp [hr])
    obtain ⟨w'⟩ := ih hq_supp u w rfl hy
    exact ⟨.cons hadj w'⟩

/-- The induced graph on a nonempty vertex set $\mathcal{V}$ is a tree. -/
theorem vertGraph_isTree (T : DecoratedTree V A) [Nonempty V] : T.vertGraph.IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_existsUnique_path]
  refine ⟨inferInstance, fun v w ↦ ?_⟩
  let q := T.uniquePath (.inl v) (.inl w)
  have hq : q.IsPath := T.uniquePath_isPath (.inl v) (.inl w)
  have hsupp : ∀ z ∈ q.support, ∃ u : V, z = .inl u := by
    intro z hz
    obtain ⟨i, hi_len, hi_eq⟩ := List.mem_iff_getElem.mp hz
    rw [q.support_getElem_eq_getVert] at hi_eq
    rw [q.length_support] at hi_len
    subst hi_eq
    rcases eq_or_ne i 0 with rfl | hi0
    · exact ⟨v, by simp [q]⟩
    · rcases eq_or_ne i q.length with rfl | hil
      · exact ⟨w, by simp [q]⟩
      · exact T.exists_inl_getVert_of_isPath hq (Nat.pos_of_ne_zero hi0) (by omega)
  obtain ⟨w'⟩ := T.walk_vertGraph_nonempty_of_support_inl q hsupp v w rfl rfl
  refine ⟨w'.toPath.1, w'.toPath.2, fun p hp ↦ ?_⟩
  let emb := SimpleGraph.Embedding.comap ⟨Sum.inl, Sum.inl_injective⟩ T.graph
  apply walk_map_injective emb.toHom Sum.inl_injective
  exact (T.uniquePath_eq_of_isPath (hp.map (f := emb.toHom) Sum.inl_injective)).symm.trans
    (T.uniquePath_eq_of_isPath (w'.toPath.2.map (f := emb.toHom) Sum.inl_injective))

/-- In any decorated tree with $\mathcal{V} \neq \varnothing$, $|E| + 1 = |\mathcal{V}|$. -/
theorem card_vertEdges_add_one (T : DecoratedTree V A) [Nonempty V] :
    T.vertEdges.card + 1 = Fintype.card V := by
  classical
  have hcard : T.vertGraph.edgeFinset.card = T.vertEdges.card := by
    refine Finset.card_bij (fun e _ ↦ Sym2.map Sum.inl e) ?_ ?_ ?_
    · intro e he
      induction e with | h v w =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      rw [Sym2.map_mk, T.mem_vertEdges_inl]
      exact he
    · intro e₁ _ e₂ _ heq
      exact sym2_map_injective Sum.inl_injective heq
    · intro e he
      rw [T.mem_vertEdges] at he
      have hx := Sym2.out_fst_mem e
      have hy : Sym2.Mem.other hx ∈ e :=
        Eq.mp (congrArg (Sym2.Mem.other hx ∈ ·) (Sym2.other_spec hx)) (Sym2.mem_mk_right _ _)
      obtain ⟨v, hv⟩ := he.2 e.out.1 hx
      obtain ⟨w, hw⟩ := he.2 (Sym2.Mem.other hx) hy
      have hmk : s(e.out.1, Sym2.Mem.other hx) = s(.inl v, .inl w) :=
        (congrArg (fun a ↦ s(a, Sym2.Mem.other hx)) hv).trans
          (congrArg (fun b ↦ s(.inl v, b)) hw)
      have he_eq : e = s(.inl v, .inl w) :=
        (Sym2.other_spec hx).symm.trans hmk
      have hadj : T.vertGraph.Adj v w := by
        rw [vertGraph_adj, ← SimpleGraph.mem_edgeSet, ← he_eq]
        exact he.1
      refine ⟨s(v, w), SimpleGraph.mem_edgeFinset.mpr hadj, ?_⟩
      rw [Sym2.map_mk, ← he_eq]
  rw [← hcard]
  exact T.vertGraph_isTree.card_edgeFinset

end VertexTree

/-! ### Separating edges and vertices -/

section Separating

variable {V A : Type u} [Fintype V] [Fintype A]

/-- An edge $e = \{v, w\}$ between vertices is *separating* if both $\mathcal{A}(v, e)$ and
$\mathcal{A}(w, e)$ are nonempty. -/
def IsSeparatingEdge (T : DecoratedTree V A) (e : Sym2 (V ⊕ A)) : Prop :=
  ∃ v w : V, T.graph.Adj (.inl v) (.inl w) ∧ e = s(.inl v, .inl w) ∧
    (T.arrowDir (.inl v) e).Nonempty ∧ (T.arrowDir (.inl w) e).Nonempty

theorem isSeparatingEdge_iff (T : DecoratedTree V A) (e : Sym2 (V ⊕ A)) :
    T.IsSeparatingEdge e ↔
      ∃ v w : V, T.graph.Adj (.inl v) (.inl w) ∧ e = s(.inl v, .inl w) ∧
        (T.arrowDir (.inl v) e).Nonempty ∧ (T.arrowDir (.inl w) e).Nonempty :=
  Iff.rfl

/-- A vertex $v \in \mathcal{V}$ is *separating* if at least one separating edge is incident to
$v$. -/
def IsSeparatingVert (T : DecoratedTree V A) (v : V) : Prop :=
  ∃ e : Sym2 (V ⊕ A), e ∈ T.graph.edgeSet ∧ Sum.inl v ∈ e ∧ T.IsSeparatingEdge e

theorem isSeparatingVert_iff (T : DecoratedTree V A) (v : V) :
    T.IsSeparatingVert v ↔
      ∃ e : Sym2 (V ⊕ A), e ∈ T.graph.edgeSet ∧ Sum.inl v ∈ e ∧ T.IsSeparatingEdge e :=
  Iff.rfl

private theorem arrowDir_eq_empty_of_arrowDir_empty (T : DecoratedTree V A) {x y : V}
    (hadj : T.graph.Adj (.inl x) (.inl y))
    (hempty : T.arrowDir (.inl x) s(.inl x, .inl y) = ∅)
    {ε : Sym2 (V ⊕ A)} (_hε : ε ∈ T.graph.edgeSet) (hy : Sum.inl y ∈ ε)
    (hne : ε ≠ s(.inl x, .inl y)) :
    T.arrowDir (.inl y) ε = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro α hα
  rw [T.mem_arrowDir] at hα
  rcases T.adj_uniquePath_dichotomy hadj (.inr α) with
      ⟨_, _, hmem, _⟩ | ⟨hwalk, hy_not, _, _⟩
  · have hmem_dir : α ∈ T.arrowDir (.inl x) s(.inl x, .inl y) :=
      T.mem_arrowDir.mpr ⟨hα.1, hmem⟩
    rw [hempty] at hmem_dir
    exact Finset.notMem_empty α hmem_dir
  · have hmem' := hα.2
    rw [hwalk, SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem'
    rcases hmem' with heq | hmem_x
    · exact hne (heq.trans Sym2.eq_swap)
    · exact hy_not (mem_support_of_mem_edges hmem_x hy)

private theorem pVal_eq_zero_of_arrowDir_empty (T : DecoratedTree V A) {u : V ⊕ A}
    {e : Sym2 (V ⊕ A)} (hempty : T.arrowDir u e = ∅) : T.pVal u e = 0 := by
  rw [T.pVal_def]
  apply Finset.sum_eq_zero
  intro α _
  have hm : ∀ a ∈ T.arrowDir u e, False := by
    rw [hempty]
    intro a ha
    exact Finset.notMem_empty a ha
  exact (hm α.1 α.2).elim

private theorem arrowDir_symm_eq_nonZeroArrows (T : DecoratedTree V A) {u v : V ⊕ A}
    (hadj : T.graph.Adj u v) (hempty : T.arrowDir u s(u, v) = ∅) :
    T.arrowDir v s(u, v) = T.nonZeroArrows := by
  ext α
  rw [T.mem_arrowDir]
  refine ⟨fun h ↦ h.1, fun hα ↦ ⟨hα, ?_⟩⟩
  rcases T.adj_uniquePath_dichotomy hadj (.inr α) with ⟨_, _, h1, _⟩ | ⟨_, _, _, h2⟩
  · exfalso
    have hm : α ∈ T.arrowDir u s(u, v) := T.mem_arrowDir.mpr ⟨hα, h1⟩
    rw [hempty] at hm
    exact Finset.notMem_empty α hm
  · exact h2

private theorem pVal_adj_dvd_of_arrowDir_empty (T : DecoratedTree V A) {x y : V}
    (hadj : T.graph.Adj (.inl x) (.inl y))
    (hempty : T.arrowDir (.inl x) s(.inl x, .inl y) = ∅)
    {u : V ⊕ A} (hadj_yu : T.graph.Adj (.inl y) u) (hne : u ≠ .inl x) :
    T.pVal (.inl y) s(.inl x, .inl y) ∣ T.pVal u s(.inl y, u) := by
  classical
  have hne_edge : s(.inl y, u) ≠ s(.inl x, .inl y) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨hyx, _⟩ | ⟨_, hux⟩
    · exact hadj.ne hyx.symm
    · exact hne hux
  have hempty_yu : T.arrowDir (.inl y) s(.inl y, u) = ∅ :=
    T.arrowDir_eq_empty_of_arrowDir_empty hadj hempty (T.graph.mem_edgeSet.mpr hadj_yu)
      (Sym2.mem_mk_left _ _) hne_edge
  have hdir_y : T.arrowDir (.inl y) s(.inl x, .inl y) = T.nonZeroArrows :=
    T.arrowDir_symm_eq_nonZeroArrows hadj hempty
  have hdir_u : T.arrowDir u s(.inl y, u) = T.nonZeroArrows :=
    T.arrowDir_symm_eq_nonZeroArrows hadj_yu hempty_yu
  let a : ℤ := ∏ ε' ∈ (Set.toFinite
      { ε' : { ε' : Sym2 (V ⊕ A) // ε' ∈ T.graph.edgeSet ∧ Sum.inl y ∈ ε' } |
        ε'.1 ≠ s(.inl y, u) ∧ ε'.1 ≠ s(.inl x, .inl y) }).toFinset,
      T.incDec ε'.2.1 ε'.2.2
  have hgen : ∀ (v : V ⊕ A) (e : Sym2 (V ⊕ A)) (S : Finset A)
      (hS : T.arrowDir v e = S) (h1 : ∀ α ∈ T.arrowDir v e, v ≠ .inr α)
      (h2 : ∀ α ∈ S, v ≠ .inr α),
      (∑ α ∈ (T.arrowDir v e).attach, T.xHatVal v α.1 (h1 α.1 α.2)) =
        ∑ α ∈ S.attach, T.xHatVal v α.1 (h2 α.1 α.2) := by
    rintro _ _ _ rfl _ _
    rfl
  have hxHat_eq : ∀ α (hα : α ∈ T.nonZeroArrows) (hu_ne : u ≠ .inr α),
      T.xHatVal u α hu_ne = a * T.xHatVal (.inl y) α Sum.inl_ne_inr := by
    intro α hα hu_ne
    have hnot_yx : s(.inl x, .inl y) ∉ (T.uniquePath (.inl x) (.inr α)).edges := fun hm ↦ by
      have hmem : α ∈ T.arrowDir (.inl x) s(.inl x, .inl y) := T.mem_arrowDir.mpr ⟨hα, hm⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty α hmem
    have hnot_yu : s(.inl y, u) ∉ (T.uniquePath (.inl y) (.inr α)).edges := fun hm ↦ by
      have hmem : α ∈ T.arrowDir (.inl y) s(.inl y, u) := T.mem_arrowDir.mpr ⟨hα, hm⟩
      rw [hempty_yu] at hmem
      exact Finset.notMem_empty α hmem
    have hp_eq : T.uniquePath (.inl y) (.inr α) =
        .cons hadj.symm (T.uniquePath (.inl x) (.inr α)) := by
      rcases T.adj_uniquePath_dichotomy hadj (.inr α) with ⟨_, _, h1, _⟩ | ⟨hwalk, _, _, _⟩
      · exact (hnot_yx h1).elim
      · exact hwalk
    have hq_eq : T.uniquePath u (.inr α) =
        .cons hadj_yu.symm (T.uniquePath (.inl y) (.inr α)) := by
      rcases T.adj_uniquePath_dichotomy hadj_yu (.inr α) with
          ⟨_, _, h1, _⟩ | ⟨hwalk, _, _, _⟩
      · exact (hnot_yu h1).elim
      · exact hwalk
    have hp_nil : ¬(T.uniquePath (.inl y) (.inr α)).Nil :=
      SimpleGraph.Walk.not_nil_of_ne Sum.inl_ne_inr
    have hcons_path :
        (SimpleGraph.Walk.cons hadj_yu.symm (T.uniquePath (.inl y) (.inr α))).IsPath := by
      rw [← hq_eq]
      exact T.uniquePath_isPath u (.inr α)
    have hqstar : T.pathQStar (T.uniquePath u (.inr α)) =
        T.pathBigQ (T.uniquePath u (.inr α)) (.inl y) *
          T.pathQStar (T.uniquePath (.inl y) (.inr α)) := by
      rw [hq_eq]
      exact T.pathQStar_cons_of_isPath hadj_yu.symm hcons_path hp_nil
    have hbigQ : T.pathBigQ (T.uniquePath u (.inr α)) (.inl y) = a := by
      rw [T.pathBigQ_def]
      refine Finset.prod_congr ?_ fun _ _ ↦ rfl
      ext ε'
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      rw [hq_eq, SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
      refine and_congr ?_ ?_
      · rw [Sym2.eq_swap]
      · refine not_congr ⟨fun hm ↦ ?_, fun heq ↦ ?_⟩
        · have hfirst := eq_firstEdge_of_mem_edges_of_isPath
            (T.uniquePath_isPath (.inl y) (.inr α)) hp_nil hm ε'.2.2
          have hsnd : (T.uniquePath (.inl y) (.inr α)).snd = .inl x := by
            rw [hp_eq, SimpleGraph.Walk.snd_cons]
          rw [hsnd, Sym2.eq_swap] at hfirst
          exact hfirst
        · rw [heq, hp_eq, SimpleGraph.Walk.edges_cons, Sym2.eq_swap]
          exact List.mem_cons_self
    rw [T.xHatVal_eq_f_mul_pathQStar, T.xHatVal_eq_f_mul_pathQStar, hqstar, hbigQ]
    ring
  have hne_u : ∀ α ∈ T.nonZeroArrows, u ≠ .inr α := fun α hα ↦ by
    have hm : α ∈ T.arrowDir u s(.inl y, u) := hdir_u ▸ hα
    exact T.ne_inr_of_mem_arrowDir hm
  have hpval_u : T.pVal u s(.inl y, u) = a * T.pVal (.inl y) s(.inl x, .inl y) := by
    rw [T.pVal_def, T.pVal_def,
      hgen u s(.inl y, u) T.nonZeroArrows hdir_u _ hne_u,
      hgen (.inl y) s(.inl x, .inl y) T.nonZeroArrows hdir_y _ (fun _ _ ↦ Sum.inl_ne_inr),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ hxHat_eq α.1 α.2 (hne_u α.1 α.2)
  exact ⟨a, by rw [hpval_u, mul_comm]⟩

/-- If $e = \{x, y\}$ is an edge between vertices with $\mathcal{A}(x, e) = \varnothing$, then
$\rho_e = \rho_y$ and $\rho_x \mid \rho_y$. -/
theorem edgeRho_eq_vertRho_of_arrowDir_empty (T : DecoratedTree V A) {x y : V}
    (hadj : T.graph.Adj (.inl x) (.inl y))
    (hempty : T.arrowDir (.inl x) s(.inl x, .inl y) = ∅) :
    T.edgeRho s(.inl x, .inl y) = T.vertRho y ∧ T.vertRho x ∣ T.vertRho y := by
  classical
  have hdvd_y : T.vertRho y ∣ T.edgeRho s(.inl x, .inl y) :=
    T.vertRho_dvd_edgeRho (T.graph.mem_edgeSet.mpr hadj) (Sym2.mem_mk_right _ _)
  have hdvd_x : T.vertRho x ∣ T.edgeRho s(.inl x, .inl y) :=
    T.vertRho_dvd_edgeRho (T.graph.mem_edgeSet.mpr hadj) (Sym2.mem_mk_left _ _)
  have hdvd_rho : T.edgeRho s(.inl x, .inl y) ∣ T.vertRho y := by
    rw [T.vertRho_def]
    refine Finset.dvd_gcd fun ε hε ↦ ?_
    rw [T.mem_incidentEdges] at hε
    by_cases heq : ε = s(.inl x, .inl y)
    · rw [heq]
    · let u := Sym2.Mem.other hε.2
      have hε_eq : ε = s(.inl y, u) := (Sym2.other_spec hε.2).symm
      have hadj_yu : T.graph.Adj (.inl y) u := T.graph.mem_edgeSet.mp (hε_eq ▸ hε.1)
      have hne_ux : u ≠ .inl x := fun hux ↦ heq (by rw [hε_eq, hux, Sym2.eq_swap])
      have hempty_yu : T.arrowDir (.inl y) s(.inl y, u) = ∅ :=
        hε_eq ▸ T.arrowDir_eq_empty_of_arrowDir_empty hadj hempty hε.1 hε.2 heq
      have hp_y : T.pVal (.inl y) s(.inl y, u) = 0 := T.pVal_eq_zero_of_arrowDir_empty hempty_yu
      have hp_dvd := T.pVal_adj_dvd_of_arrowDir_empty hadj hempty hadj_yu hne_ux
      have hrho_dvd : (T.edgeRho s(.inl x, .inl y) : ℤ) ∣ T.pVal (.inl y) s(.inl x, .inl y) := by
        rw [T.edgeRho_mk]
        exact Int.gcd_dvd_right _ _
      have hdvd_u : (T.edgeRho s(.inl x, .inl y) : ℤ) ∣ T.pVal u s(.inl y, u) :=
        hrho_dvd.trans hp_dvd
      rw [hε_eq, T.edgeRho_mk (.inl y) u, hp_y, Int.gcd_zero_left]
      exact Int.ofNat_dvd_left.mp hdvd_u
  have heq_y : T.edgeRho s(.inl x, .inl y) = T.vertRho y := Nat.dvd_antisymm hdvd_rho hdvd_y
  exact ⟨heq_y, heq_y ▸ hdvd_x⟩

private theorem vertRho_dvd_of_cons_isPath (T : DecoratedTree V A) :
    ∀ (n : ℕ) {a b z : V} (hab : T.graph.Adj (.inl a) (.inl b))
      (q : T.graph.Walk (.inl b) (.inl z)),
      q.length = n → (SimpleGraph.Walk.cons hab q).IsPath →
      T.arrowDir (.inl a) s(.inl a, .inl b) = ∅ →
      T.vertRho b ∣ T.vertRho z
  | 0, _, b, z, _, q, hlen, _, _ => by
    cases q with
    | nil => exact dvd_refl _
    | cons _ _ => simp at hlen
  | n + 1, a, b, z, hab, q, hlen, hp, hempty => by
    cases q with
    | nil => simp at hlen
    | @cons _ w _ hbc q' =>
      have hw_supp : w ∈ (SimpleGraph.Walk.cons hab (.cons hbc q')).support := by
        simp [q'.start_mem_support]
      have hw_inl : ∃ c : V, w = .inl c := by
        rcases w with c | α
        · exact ⟨c, rfl⟩
        · exfalso
          rcases T.eq_endpoints_of_inr_mem_support hp hw_supp with h1 | h2
          · exact Sum.inl_ne_inr h1.symm
          · exact Sum.inl_ne_inr h2.symm
      obtain ⟨c, rfl⟩ := hw_inl
      have hne_ac : a ≠ c := by
        intro rfl
        have hnd := hp.support_nodup
        rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons] at hnd
        have hmem := List.mem_cons_of_mem (.inl b : V ⊕ A) q'.start_mem_support
        exact (List.nodup_cons.mp hnd).1 hmem
      have hne_edge : (s(.inl b, .inl c) : Sym2 (V ⊕ A)) ≠ s(.inl a, .inl b) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨hba, _⟩ | ⟨_, hca⟩
        · exact hab.ne hba.symm
        · exact hne_ac (Sum.inl.inj hca.symm)
      have hempty_bc : T.arrowDir (.inl b) s(.inl b, .inl c) = ∅ :=
        T.arrowDir_eq_empty_of_arrowDir_empty hab hempty (T.graph.mem_edgeSet.mpr hbc)
          (Sym2.mem_mk_left _ _) hne_edge
      have hdvd_bc : T.vertRho b ∣ T.vertRho c :=
        (T.edgeRho_eq_vertRho_of_arrowDir_empty hbc hempty_bc).2
      have hlen' : q'.length = n := by
        simpa [SimpleGraph.Walk.length_cons] using hlen
      have hcons_path : (SimpleGraph.Walk.cons hbc q').IsPath :=
        ((SimpleGraph.Walk.cons_isPath_iff hab (.cons hbc q')).mp hp).1
      have hdvd_cz : T.vertRho c ∣ T.vertRho z :=
        vertRho_dvd_of_cons_isPath T n hbc q' hlen' hcons_path hempty_bc
      exact hdvd_bc.trans hdvd_cz

/-- If $e = \{x, y\}$ is an edge between vertices with $\mathcal{A}(x, e) = \varnothing$ and
$z \in \mathcal{V}$ satisfies $e \in \gamma_{x, z}$, then $\rho_x \mid \rho_e \mid \rho_z$. -/
theorem vertRho_dvd_of_arrowDir_empty (T : DecoratedTree V A) {x y z : V}
    (hadj : T.graph.Adj (.inl x) (.inl y))
    (hempty : T.arrowDir (.inl x) s(.inl x, .inl y) = ∅)
    (hmem : s(.inl x, .inl y) ∈ (T.uniquePath (.inl x) (.inl z)).edges) :
    T.vertRho x ∣ T.edgeRho s(.inl x, .inl y) ∧
      T.edgeRho s(.inl x, .inl y) ∣ T.vertRho z := by
  have hdvd_x : T.vertRho x ∣ T.edgeRho s(.inl x, .inl y) :=
    T.vertRho_dvd_edgeRho (T.graph.mem_edgeSet.mpr hadj) (Sym2.mem_mk_left _ _)
  have heq_y : T.edgeRho s(.inl x, .inl y) = T.vertRho y :=
    (T.edgeRho_eq_vertRho_of_arrowDir_empty hadj hempty).1
  have hp : (T.uniquePath (.inl x) (.inl z)).IsPath := T.uniquePath_isPath (.inl x) (.inl z)
  have hwalk : T.uniquePath (.inl x) (.inl z) =
      .cons hadj (T.uniquePath (.inl y) (.inl z)) := by
    rcases T.adj_uniquePath_dichotomy hadj (.inl z) with ⟨hw, _, _, _⟩ | ⟨_, _, hnot, _⟩
    · exact hw
    · exact (hnot hmem).elim
  have hcons_path : (SimpleGraph.Walk.cons hadj (T.uniquePath (.inl y) (.inl z))).IsPath :=
    hwalk ▸ hp
  refine ⟨hdvd_x, ?_⟩
  rw [heq_y]
  exact T.vertRho_dvd_of_cons_isPath (T.uniquePath (.inl y) (.inl z)).length hadj
    (T.uniquePath (.inl y) (.inl z)) rfl hcons_path hempty

end Separating

/-! ### Positive tree non-vacuity witness -/

section Benchmark

private def posBenchmarkGraph : SimpleGraph (Fin 1 ⊕ Fin 2) :=
  SimpleGraph.fromRel fun x y ↦ x = .inl 0 ∧ (y = .inr 0 ∨ y = .inr 1)

private theorem posBenchmarkGraph_adj_iff (x y : Fin 1 ⊕ Fin 2) :
    posBenchmarkGraph.Adj x y ↔
      ((x = .inl 0 ∧ (y = .inr 0 ∨ y = .inr 1)) ∨
        (y = .inl 0 ∧ (x = .inr 0 ∨ x = .inr 1))) := by
  simp only [posBenchmarkGraph, SimpleGraph.fromRel_adj, ne_eq]
  constructor
  · rintro ⟨_, h | h⟩ <;> tauto
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩) <;> simp

private theorem posBenchmarkGraph_is_tree :
    ∀ x y : Fin 1 ⊕ Fin 2, ∃! p : posBenchmarkGraph.Walk x y, p.IsPath := by
  rw [existsUnique_isPath_iff_preconnected_and_isAcyclic]
  have h00 : posBenchmarkGraph.Adj (.inl 0) (.inr 0) :=
    (posBenchmarkGraph_adj_iff _ _).mpr (Or.inl ⟨rfl, Or.inl rfl⟩)
  have h01 : posBenchmarkGraph.Adj (.inl 0) (.inr 1) :=
    (posBenchmarkGraph_adj_iff _ _).mpr (Or.inl ⟨rfl, Or.inr rfl⟩)
  refine ⟨fun x y ↦ ?_, fun v p hp ↦ ?_⟩
  · have hreach : ∀ z : Fin 1 ⊕ Fin 2, posBenchmarkGraph.Reachable z (.inl 0) := by
      intro z
      rcases z with i | j
      · fin_cases i
        exact SimpleGraph.Reachable.refl _
      · fin_cases j
        · exact h00.symm.reachable
        · exact h01.symm.reachable
    exact (hreach x).trans (hreach y).symm
  · have hlen : 3 ≤ p.length := hp.three_le_length
    have hnodup := hp.support_nodup
    have hnot_inl : ∀ z w : Fin 1 ⊕ Fin 2, posBenchmarkGraph.Adj z w → z ≠ .inl 0 → w = .inl 0 := by
      intro z w hzw hz
      rw [posBenchmarkGraph_adj_iff] at hzw
      rcases hzw with ⟨hz0, _⟩ | ⟨hw0, _⟩
      · exact (hz hz0).elim
      · exact hw0
    rcases p with _ | ⟨hadj₁, q₁⟩
    · simp at hlen
    · rcases q₁ with _ | ⟨hadj₂, q₂⟩
      · simp at hlen
      · rcases q₂ with _ | ⟨hadj₃, q₃⟩
        · simp at hlen
        · rename_i u₁ u₂ u₃
          have hnd_tail : (u₁ :: u₂ :: q₃.support).Nodup := by
            simpa only [SimpleGraph.Walk.support_cons, List.tail_cons] using hnodup
          by_cases hv : v = .inl 0
          · subst hv
            have hu1 : u₁ ≠ .inl 0 := hadj₁.symm.ne
            have hu2 : u₂ = .inl 0 := hnot_inl u₁ u₂ hadj₂ hu1
            have hmem : u₂ ∈ q₃.support := hu2 ▸ q₃.end_mem_support
            exact (List.nodup_cons.mp (List.nodup_cons.mp hnd_tail).2).1 hmem
          · have hu1 : u₁ = .inl 0 := hnot_inl v u₁ hadj₁ hv
            have hu2 : u₂ ≠ .inl 0 := hu1 ▸ hadj₂.symm.ne
            have hu3 : u₃ = .inl 0 := hnot_inl u₂ u₃ hadj₃ hu2
            have hmem_u3 : (.inl 0 : Fin 1 ⊕ Fin 2) ∈ q₃.support := by
              rw [← hu3]
              exact q₃.start_mem_support
            have hmem : u₁ ∈ u₂ :: q₃.support :=
              List.mem_cons_of_mem u₂ (by rw [hu1]; exact hmem_u3)
            exact (List.nodup_cons.mp hnd_tail).1 hmem

private theorem posBenchmarkGraph_arrow_valency_one (α : Fin 2) :
    Set.ncard (posBenchmarkGraph.incidenceSet (.inr α)) = 1 := by
  have helper : posBenchmarkGraph.Adj (.inr α) (.inl 0) ∧
      ∀ w, posBenchmarkGraph.Adj (.inr α) w → w = .inl 0 := by
    refine ⟨(posBenchmarkGraph_adj_iff _ _).mpr (Or.inr ⟨rfl, by fin_cases α <;> simp⟩),
      fun w hw ↦ ?_⟩
    rw [posBenchmarkGraph_adj_iff] at hw
    rcases hw with ⟨h0, _⟩ | ⟨hw0, _⟩
    · exact (Sum.inr_ne_inl h0).elim
    · exact hw0
  have hs : posBenchmarkGraph.incidenceSet (.inr α) = {s(.inr α, .inl 0)} := by
    ext e
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨he, hα⟩
      have hadj : posBenchmarkGraph.Adj (.inr α) (Sym2.Mem.other hα) :=
        posBenchmarkGraph.mem_edgeSet.mp ((Sym2.other_spec hα).symm ▸ he)
      rw [← Sym2.other_spec hα, helper.2 _ hadj]
    · rintro rfl
      exact ⟨posBenchmarkGraph.mem_edgeSet.mpr helper.1, Sym2.mem_mk_left _ _⟩
  change Set.ncard (posBenchmarkGraph.incidenceSet (.inr α)) = 1
  rw [hs, Set.ncard_singleton]

private def posBenchmarkF (_ : Fin 2) : ℤ := 1

private def posBenchmarkD (x y : Fin 1 ⊕ Fin 2) (_ : posBenchmarkGraph.Adj x y) : ℤ := 1

private theorem posBenchmarkD_arrow (α : Fin 2) (y : Fin 1 ⊕ Fin 2)
    (h : posBenchmarkGraph.Adj (.inr α) y) :
    posBenchmarkD (.inr α) y h = 1 :=
  rfl

private theorem posBenchmarkD_coprime (v : Fin 1) (y z : Fin 1 ⊕ Fin 2)
    (hy : posBenchmarkGraph.Adj (.inl v) y) (hz : posBenchmarkGraph.Adj (.inl v) z)
    (_ : y ≠ z) :
    Int.gcd (posBenchmarkD (.inl v) y hy) (posBenchmarkD (.inl v) z hz) = 1 := by
  simp [posBenchmarkD]

/-- Concrete positive decorated tree with one vertex and two arrows decorated by `1`, with all
edge decorations equal to `1`. -/
noncomputable def posBenchmark : DecoratedTree (Fin 1) (Fin 2) :=
  DecoratedTree.ofAdjDec posBenchmarkGraph posBenchmarkGraph_is_tree
    posBenchmarkGraph_arrow_valency_one posBenchmarkF posBenchmarkD
    posBenchmarkD_arrow posBenchmarkD_coprime

@[simp]
theorem posBenchmark_f (α : Fin 2) : posBenchmark.f α = 1 := by
  rfl

@[simp]
theorem posBenchmark_adjDec {x y : Fin 1 ⊕ Fin 2} (h : posBenchmark.graph.Adj x y) :
    posBenchmark.adjDec h = 1 := by
  dsimp only [posBenchmark]
  exact (DecoratedTree.ofAdjDec_adjDec posBenchmarkGraph posBenchmarkGraph_is_tree
    posBenchmarkGraph_arrow_valency_one posBenchmarkF posBenchmarkD
    posBenchmarkD_arrow posBenchmarkD_coprime h).trans (by dsimp only [posBenchmarkD])

theorem posBenchmark_isPositive : posBenchmark.IsPositive := by
  refine ⟨⟨0⟩, fun x hx ↦ ?_⟩
  rcases x with v | α
  · obtain rfl : v = 0 := Subsingleton.elim v 0
    have hx_one : ∀ α : Fin 2,
        posBenchmark.xVal (.inl 0) α Sum.inl_ne_inr = 1 := fun α ↦ by
      rw [posBenchmark.xVal_def, posBenchmark_f, one_mul]
      refine Finset.prod_eq_one fun ε _ ↦ ?_
      obtain ⟨w, hw_supp, hw_mem⟩ := ε.2.2.2
      rw [posBenchmark.pathIncidenceDec_eq_of_mem_support _ ε.2 hw_supp hw_mem,
        posBenchmark.incDec_eq_adjDec_other, posBenchmark_adjDec]
    have hnonZero : posBenchmark.nonZeroArrows = Finset.univ := by
      ext α
      simp [posBenchmark.mem_nonZeroArrows]
    rw [posBenchmark.mult_eq_sum_nonZeroArrows (posBenchmark.isZeroCell_inl 0)]
    have hsum : (∑ α ∈ posBenchmark.nonZeroArrows.attach,
        posBenchmark.xVal (.inl 0) α.1
          (posBenchmark.ne_inr_of_isZeroCell_of_mem_nonZeroArrows
            (posBenchmark.isZeroCell_inl 0) α.2)) =
        ∑ _ ∈ posBenchmark.nonZeroArrows.attach, (1 : ℤ) :=
      Finset.sum_congr rfl fun α _ ↦ hx_one α.1
    rw [hsum, Finset.sum_const, hnonZero]
    simp
  · exfalso
    have hf := posBenchmark.isZeroCell_inr.mp hx
    rw [posBenchmark.mem_zeroArrows, posBenchmark_f] at hf
    exact one_ne_zero hf

theorem posBenchmark_omega : posBenchmark.omega = 1 := by
  have hmem : (0 : Fin 2) ∈ posBenchmark.nonZeroArrows := by
    rw [posBenchmark.mem_nonZeroArrows, posBenchmark_f]
    exact one_ne_zero
  have hdvd : posBenchmark.omega ∣ (posBenchmark.f 0).natAbs :=
    posBenchmark.omega_dvd_natAbs_f hmem
  rw [posBenchmark_f] at hdvd
  exact Nat.dvd_one.mp (by simpa using hdvd)

theorem posBenchmark_pRat : posBenchmark.pRat = 1 :=
  posBenchmark.pRat_eq_one_of_card_vert_eq_one posBenchmark_isPositive (Fintype.card_fin 1)

end Benchmark

end DecoratedTree

end Papers.arxiv_2409_11559
