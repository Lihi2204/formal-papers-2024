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
public import Papers.arxiv_2409_11559.RootedTrees

import Mathlib.Tactic.Ring

/-!
# Decorated Trees: Path Products $\phi$, Out-Pairs, and Directional Sums

This module formalizes the path product invariant $\phi(\gamma)$ and $\phi(x, y)$, the directional
cell sets $Y(x, e)$ and $\bar{Y}(x, e)$, out-pairs and in-pairs in decorated rooted trees, and the
valency expansion of $p(x, e)$ when $f(\mathcal{A}) \subseteq \{0, 1\}$ (together with its
converse) under standard Lean axioms, following Cassou-Noguès and Daigle (`arXiv:2409.11559v3`).

## Main declarations

* `Papers.arxiv_2409_11559.DecoratedTree.pathPhi`, `DecoratedTree.phi`,
  `Papers.arxiv_2409_11559.DecoratedTree.outCells`, `DecoratedTree.allOutCells`: path products
  $\phi(\gamma)$, $\phi(x, y)$ and directional cell sets $Y(x, e)$, $\bar{Y}(x, e)$.
* `Papers.arxiv_2409_11559.RootedTree.IsOutPair`, `RootedTree.IsInPair`: out-pairs and in-pairs
  in decorated rooted trees.
* `Papers.arxiv_2409_11559.RootedTree.pVal_eq_one_add_sum_outCells`,
  `Papers.arxiv_2409_11559.RootedTree.f_mem_zero_one_of_pVal_formula`,
  `Papers.arxiv_2409_11559.RootedTree.forall_pVal_eq_one_add_sum_outCells_iff`: valency expansion
  of $p(x, e)$ on out-pairs and equivalence with $f(\mathcal{A}) \subseteq \{0, 1\}$.

## Source correspondence

* Path products $\phi(\gamma)$, $\phi(x, y)$ and directional cell sets $Y(x, e)$ —
  `DecoratedTree.pathPhi`, `DecoratedTree.phi`, `DecoratedTree.outCells`,
  `DecoratedTree.allOutCells`
* Out-pairs and in-pairs — `RootedTree.IsOutPair`, `RootedTree.IsInPair`
* Valency expansion of $p(x, e)$ on out-pairs and converse —
  `RootedTree.pVal_eq_one_add_sum_outCells`, `RootedTree.f_mem_zero_one_of_pVal_formula`,
  `RootedTree.forall_pVal_eq_one_add_sum_outCells_iff`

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

/-! ### Path product $\phi(\gamma)$, $\phi(x, y)$, and directional cell sets $Y(x, e)$ -/

namespace DecoratedTree

section PathPhiAndOutCells

variable {V A : Type u} [Fintype V] [Fintype A]

private theorem snd_eq_of_mem_edges (T : DecoratedTree V A) {x' z y : V ⊕ A}
    (hz : T.graph.Adj x' z) (he : s(x', z) ∈ (T.uniquePath x' y).edges) :
    y ≠ x' ∧ ¬(T.uniquePath x' y).Nil ∧ (T.uniquePath x' y).snd = z := by
  have hy_ne : y ≠ x' := by rintro rfl; rw [T.uniquePath_self] at he; exact List.not_mem_nil he
  have hnil' : ¬(T.uniquePath x' y).Nil := SimpleGraph.Walk.not_nil_of_ne hy_ne.symm
  rcases Sym2.eq_iff.mp (eq_firstEdge_of_mem_edges (T.uniquePath_isPath x' y) hnil' he
    (Sym2.mem_mk_left x' z)) with ⟨_, h2⟩ | ⟨_, h2⟩
  · exact ⟨hy_ne, hnil', h2.symm⟩
  · exact (hz.ne h2.symm).elim

private theorem uniquePath_cons_of_mem_edges (T : DecoratedTree V A) {x x' z y : V ⊕ A}
    (h : T.graph.Adj x x') (hz : T.graph.Adj x' z) (hzx : z ≠ x)
    (he : s(x', z) ∈ (T.uniquePath x' y).edges) :
    y ≠ x' ∧ ¬(T.uniquePath x' y).Nil ∧ (T.uniquePath x' y).snd = z ∧
      x ∉ (T.uniquePath x' y).support ∧
      T.uniquePath x y = .cons h (T.uniquePath x' y) := by
  obtain ⟨hy_ne, hnil', hsnd_eq⟩ := T.snd_eq_of_mem_edges hz he
  have hx_not : x ∉ (T.uniquePath x' y).support := fun hx_mem ↦ hzx (hsnd_eq.symm.trans
    (T.isAcyclic.eq_snd_of_adj_start (T.uniquePath_isPath x' y) h.symm hx_mem).symm)
  exact ⟨hy_ne, hnil', hsnd_eq, hx_not, T.uniquePath_eq_of_isPath
    ((SimpleGraph.Walk.cons_isPath_iff h _).mpr ⟨T.uniquePath_isPath _ _, hx_not⟩)⟩

/-- For a path `(x₀ :: γ')` with non-nil `γ'`, the complementary path product at `x₁` equals the
product of `q({x₁, w}, x₁)` over neighbors `w` of `x₁` distinct from `x₀` and `γ'.snd`. -/
theorem pathBigQ_cons_snd_eq_prod_adj (T : DecoratedTree V A) {x₀ x₁ xₙ : V ⊕ A}
    (h₁ : T.graph.Adj x₀ x₁) {γ' : T.graph.Walk x₁ xₙ}
    (hp : (SimpleGraph.Walk.cons h₁ γ').IsPath) (hnil' : ¬γ'.Nil) :
    T.pathBigQ (.cons h₁ γ') x₁ =
      ∏ w ∈ (Set.toFinite { w : { w : V ⊕ A // T.graph.Adj x₁ w } |
        w.1 ≠ x₀ ∧ w.1 ≠ γ'.snd }).toFinset, T.adjDec w.2 := by
  classical
  rw [T.pathBigQ_def]
  refine Finset.prod_bij
    (fun (ε : { ε : Sym2 (V ⊕ A) // ε ∈ T.graph.edgeSet ∧ x₁ ∈ ε }) _ ↦
      (⟨Sym2.Mem.other ε.2.2, T.graph.mem_edgeSet.mp ((Sym2.other_spec ε.2.2).symm ▸ ε.2.1)⟩ :
        { w : V ⊕ A // T.graph.Adj x₁ w }))
    (fun ε hε ↦ ?_) (fun ε₁ _ ε₂ _ heq ↦ ?_) (fun w hw ↦ ?_)
    (fun ε _ ↦ T.incDec_eq_adjDec_other ε.2.1 ε.2.2)
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hε ⊢
    rw [mem_edges_cons_iff_of_mem_snd h₁ hp hnil' ε.2.2, not_or] at hε
    exact ⟨fun h0 ↦ hε.1 (by
        have h0' : Sym2.Mem.other ε.2.2 = x₀ := h0
        rw [← Sym2.other_spec ε.2.2, h0', Sym2.eq_swap]),
      fun hs ↦ hε.2 (by
        have hs' : Sym2.Mem.other ε.2.2 = γ'.snd := hs
        rw [← Sym2.other_spec ε.2.2, hs'])⟩
  · apply Subtype.ext
    have hval : Sym2.Mem.other ε₁.2.2 = Sym2.Mem.other ε₂.2.2 := congrArg Subtype.val heq
    rw [← Sym2.other_spec ε₁.2.2, ← Sym2.other_spec ε₂.2.2, hval]
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hw
    refine ⟨⟨s(x₁, w.1), T.graph.mem_edgeSet.mpr w.2, Sym2.mem_mk_left x₁ w.1⟩, ?_,
      Subtype.ext (sym2_other_mk_left x₁ w.1)⟩
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      mem_edges_cons_iff_of_mem_snd h₁ hp hnil' (Sym2.mem_mk_left x₁ w.1), not_or]
    refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
    · rcases Sym2.eq_iff.mp heq with ⟨hx₁₀, _⟩ | ⟨_, hw₀⟩
      · exact h₁.ne hx₁₀.symm
      · exact hw.1 hw₀
    · rcases Sym2.eq_iff.mp heq with ⟨_, hws⟩ | ⟨hx₁s, _⟩
      · exact hw.2 hws
      · exact (γ'.adj_snd hnil').ne hx₁s

private theorem adjBigQ_eq_adjDec_mul_prod_two (T : DecoratedTree V A) {x₁ a b : V ⊕ A}
    (ha : T.graph.Adj x₁ a) (hb : T.graph.Adj x₁ b) (hab : b ≠ a) :
    T.adjBigQ ha = T.adjDec hb *
      ∏ w ∈ (Set.toFinite { w : { w : V ⊕ A // T.graph.Adj x₁ w } |
        w.1 ≠ a ∧ w.1 ≠ b }).toFinset, T.adjDec w.2 := by
  classical
  rw [T.adjBigQ_def]
  let S := (Set.toFinite { w : { w : V ⊕ A // T.graph.Adj x₁ w } | w.1 ≠ a }).toFinset
  have hw₀ : (⟨b, hb⟩ : { w : V ⊕ A // T.graph.Adj x₁ w }) ∈ S := by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact hab
  rw [← Finset.mul_prod_erase S (fun w ↦ T.adjDec w.2) hw₀]
  exact congrArg (T.adjDec hb * ·) (Finset.prod_congr
    (by ext ⟨w, hw⟩; simp [S, and_comm]) fun _ _ ↦ rfl)

/-- Splitting `Q({x₀, x₁}, x₁)` along the next step `γ'.snd` of a path `x₀ :: γ'`:
$Q(\{x_0, x_1\}, x_1) = q(\{x_1, x_2\}, x_1)\, Q(x_0 :: \gamma', x_1)$. -/
theorem adjBigQ_symm_eq_adjDec_mul_pathBigQ_cons (T : DecoratedTree V A) {x₀ x₁ xₙ : V ⊕ A}
    (h₁ : T.graph.Adj x₀ x₁) {γ' : T.graph.Walk x₁ xₙ}
    (hp : (SimpleGraph.Walk.cons h₁ γ').IsPath) (hnil' : ¬γ'.Nil) :
    T.adjBigQ h₁.symm = T.adjDec (γ'.adj_snd hnil') * T.pathBigQ (.cons h₁ γ') x₁ := by
  obtain ⟨_, hx₀_not⟩ := (SimpleGraph.Walk.cons_isPath_iff h₁ γ').mp hp
  have hsnd_ne : γ'.snd ≠ x₀ := fun heq ↦
    hx₀_not (heq ▸ List.mem_of_mem_tail (γ'.snd_mem_tail_support hnil'))
  rw [T.adjBigQ_eq_adjDec_mul_prod_two h₁.symm (γ'.adj_snd hnil') hsnd_ne,
    T.pathBigQ_cons_snd_eq_prod_adj h₁ hp hnil']

/-- Symmetrically, $Q(\{x_1, x_2\}, x_1) = q(\{x_0, x_1\}, x_1)\, Q(x_0 :: \gamma', x_1)$. -/
theorem adjBigQ_snd_eq_adjDec_mul_pathBigQ_cons (T : DecoratedTree V A) {x₀ x₁ xₙ : V ⊕ A}
    (h₁ : T.graph.Adj x₀ x₁) {γ' : T.graph.Walk x₁ xₙ}
    (hp : (SimpleGraph.Walk.cons h₁ γ').IsPath) (hnil' : ¬γ'.Nil) :
    T.adjBigQ (γ'.adj_snd hnil') = T.adjDec h₁.symm * T.pathBigQ (.cons h₁ γ') x₁ := by
  obtain ⟨_, hx₀_not⟩ := (SimpleGraph.Walk.cons_isPath_iff h₁ γ').mp hp
  have hsnd_ne : x₀ ≠ γ'.snd := fun heq ↦
    hx₀_not (heq ▸ List.mem_of_mem_tail (γ'.snd_mem_tail_support hnil'))
  rw [T.adjBigQ_eq_adjDec_mul_prod_two (γ'.adj_snd hnil') h₁.symm hsnd_ne,
    T.pathBigQ_cons_snd_eq_prod_adj h₁ hp hnil']
  exact congrArg (T.adjDec h₁.symm * ·)
    (Finset.prod_congr (by ext w; simp [and_comm]) fun _ _ ↦ rfl)

/-- Appending a single non-backtracking edge `hux` to a non-nil path `p₁` yields a path and
factors `pathQStar` and the terminal `adjBigQ`. -/
theorem append_cons_nil_identities (T : DecoratedTree V A) {x₀ u x : V ⊕ A}
    {p₁ : T.graph.Walk x₀ u} (hp₁ : p₁.IsPath) (hnil₁ : ¬p₁.Nil)
    (hux : T.graph.Adj u x) (hnot : s(u, x) ∉ p₁.edges) :
    (p₁.append (.cons hux .nil)).IsPath ∧
      T.pathQStar (p₁.append (.cons hux .nil)) =
        T.pathBigQ (p₁.append (.cons hux .nil)) u * T.pathQStar p₁ ∧
      T.adjBigQ (p₁.adj_penultimate hnil₁).symm =
        T.adjDec hux * T.pathBigQ (p₁.append (.cons hux .nil)) u := by
  let p₂ : T.graph.Walk x₀ x := p₁.append (.cons hux .nil)
  have hp₂ : p₂.IsPath := T.append_isPath_of_firstEdge_notMem hp₁
    (SimpleGraph.Walk.IsPath.cons .nil (by simp [hux.ne])) (by simp) (by simpa using hnot)
  have hrev_eq : p₂.reverse = .cons hux.symm p₁.reverse := by
    simp [p₂, SimpleGraph.Walk.reverse_append]
  have hp_rev : (SimpleGraph.Walk.cons hux.symm p₁.reverse).IsPath := hrev_eq ▸ hp₂.reverse
  have hnil₁_rev : ¬p₁.reverse.Nil := by simp [hnil₁]
  have hQStar : T.pathQStar p₂ = T.pathBigQ p₂ u * T.pathQStar p₁ := by
    rw [← T.pathQStar_reverse p₂, hrev_eq, T.pathQStar_cons_of_isPath hux.symm hp_rev hnil₁_rev,
      ← hrev_eq, T.pathBigQ_reverse, T.pathQStar_reverse]
  have hstep := T.adjBigQ_snd_eq_adjDec_mul_pathBigQ_cons hux.symm hp_rev hnil₁_rev
  have hpen_eq : T.adjBigQ (p₁.reverse.adj_snd hnil₁_rev) =
      T.adjBigQ (p₁.adj_penultimate hnil₁).symm := by
    have hgen : ∀ (z : V ⊕ A) (hz : T.graph.Adj u z), z = p₁.penultimate →
        T.adjBigQ hz = T.adjBigQ (p₁.adj_penultimate hnil₁).symm := by rintro z hz rfl; rfl
    exact hgen _ _ p₁.snd_reverse
  rw [hpen_eq, ← hrev_eq, T.pathBigQ_reverse] at hstep
  exact ⟨hp₂, hQStar, hstep⟩

/-- The path product $\phi(\gamma) = \prod_{0 < i \le n} Q(\gamma, x_i)$ of a walk `p`, equal to
the product of $q(e, u)$ over all $u \in \{x_1, \dots, x_n\}$ and edges $e$ incident to $u$ and
not in `p.edges`. -/
noncomputable def pathPhi (T : DecoratedTree V A) {x y : V ⊕ A} (p : T.graph.Walk x y) : ℤ :=
  ∏ i ∈ Finset.Ioc 0 p.length, T.pathBigQ p (p.getVert i)

theorem pathPhi_def (T : DecoratedTree V A) {x y : V ⊕ A} (p : T.graph.Walk x y) :
    T.pathPhi p = ∏ i ∈ Finset.Ioc 0 p.length, T.pathBigQ p (p.getVert i) := by rfl

@[simp]
theorem pathPhi_nil (T : DecoratedTree V A) (x : V ⊕ A) :
    T.pathPhi (.nil : T.graph.Walk x x) = 1 := by simp [pathPhi_def]

/-- Factorization $\phi(p) = Q^*(p)\, Q(p, y)$ for any non-nil walk `p` ending at `y`. -/
theorem pathPhi_eq_pathQStar_mul_pathBigQ (T : DecoratedTree V A) {x y : V ⊕ A}
    (p : T.graph.Walk x y) (hnil : ¬p.Nil) :
    T.pathPhi p = T.pathQStar p * T.pathBigQ p y := by
  have hlen : 0 < p.length := SimpleGraph.Walk.not_nil_iff_lt_length.mp hnil
  have hIoc : Finset.Ioc 0 p.length = insert p.length (Finset.Ioo 0 p.length) := by
    ext i; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ioo]; omega
  rw [T.pathPhi_def, hIoc, Finset.prod_insert (by simp), p.getVert_length, T.pathQStar_def,
    mul_comm]

@[simp]
theorem pathPhi_adj (T : DecoratedTree V A) {x y : V ⊕ A} (h : T.graph.Adj x y) :
    T.pathPhi (.cons h .nil) = T.adjBigQ h.symm := by
  have hp : (SimpleGraph.Walk.cons h .nil).IsPath :=
    SimpleGraph.Walk.IsPath.cons .nil (by simp [h.ne])
  rw [T.pathPhi_eq_pathQStar_mul_pathBigQ (.cons h .nil) (by simp), T.pathQStar_adj, one_mul,
    T.pathBigQ_end_eq_adjBigQ hp (by simp)]
  simp

/-- Multiplicative step $\phi(x_0 :: \gamma') = Q(x_0 :: \gamma', x_1)\, \phi(\gamma')$ for a path
starting with edge `h₁ : x₀ ~ x₁` followed by a non-nil path `γ'`. -/
theorem pathPhi_cons_of_isPath (T : DecoratedTree V A) {x₀ x₁ xₙ : V ⊕ A}
    (h₁ : T.graph.Adj x₀ x₁) {γ' : T.graph.Walk x₁ xₙ}
    (hp : (SimpleGraph.Walk.cons h₁ γ').IsPath) (hnil' : ¬γ'.Nil) :
    T.pathPhi (.cons h₁ γ') = T.pathBigQ (.cons h₁ γ') x₁ * T.pathPhi γ' := by
  obtain ⟨hp', _⟩ := (SimpleGraph.Walk.cons_isPath_iff h₁ γ').mp hp
  rw [T.pathPhi_eq_pathQStar_mul_pathBigQ (.cons h₁ γ') (by simp),
    T.pathPhi_eq_pathQStar_mul_pathBigQ γ' hnil', T.pathQStar_cons_of_isPath h₁ hp hnil',
    T.pathBigQ_end_eq_adjBigQ hp (by simp), T.pathBigQ_end_eq_adjBigQ hp' hnil']
  have hpen : (SimpleGraph.Walk.cons h₁ γ').penultimate = γ'.penultimate := by
    cases γ' with | nil => exact (hnil' .nil).elim | cons h₂ q => rfl
  have hQ : T.adjBigQ ((SimpleGraph.Walk.cons h₁ γ').adj_penultimate (by simp)).symm =
      T.adjBigQ (γ'.adj_penultimate hnil').symm := by
    have hgen : ∀ (z : V ⊕ A) (hz : T.graph.Adj xₙ z), z = γ'.penultimate →
        T.adjBigQ hz = T.adjBigQ (γ'.adj_penultimate hnil').symm := by rintro z hz rfl; rfl
    exact hgen _ _ hpen
  rw [hQ, mul_assoc]

/-- The path product $\phi(x, y) = \phi(\gamma_{x, y})$ between `0`-cells `x` and `y` in `T`. -/
noncomputable def phi (T : DecoratedTree V A) (x y : V ⊕ A) : ℤ := T.pathPhi (T.uniquePath x y)

theorem phi_def (T : DecoratedTree V A) (x y : V ⊕ A) :
    T.phi x y = T.pathPhi (T.uniquePath x y) := by rfl

@[simp]
theorem phi_self (T : DecoratedTree V A) (x : V ⊕ A) : T.phi x x = 1 := by
  rw [T.phi_def, T.uniquePath_self, T.pathPhi_nil]

theorem phi_adj (T : DecoratedTree V A) {x y : V ⊕ A} (h : T.graph.Adj x y) :
    T.phi x y = T.adjBigQ h.symm := by
  rw [T.phi_def, T.uniquePath_adj h, T.pathPhi_adj]

@[simp]
theorem phi_adj_inr (T : DecoratedTree V A) {x : V ⊕ A} {α : A} (h : T.graph.Adj x (.inr α)) :
    T.phi x (.inr α) = 1 := by
  rw [T.phi_adj h, T.adjBigQ_inr]

/-- Left-step factorization $\phi(x, y) = Q(\gamma_{x, y}, x')\, \phi(x', y)$ when $\{x, x'\}$
lies on $\gamma_{x, y}$ and $y \neq x'$. -/
theorem phi_step_left (T : DecoratedTree V A) {x x' y : V ⊕ A} (h : T.graph.Adj x x')
    (hy : y ≠ x') (he : s(x, x') ∈ (T.uniquePath x y).edges) :
    T.phi x y = T.pathBigQ (T.uniquePath x y) x' * T.phi x' y := by
  rcases T.adj_uniquePath_dichotomy h y with ⟨hwalk, _, _, _⟩ | ⟨_, _, hnot, _⟩
  · rw [T.phi_def, T.phi_def, hwalk, T.pathPhi_cons_of_isPath h
      (hwalk ▸ T.uniquePath_isPath x y) (SimpleGraph.Walk.not_nil_of_ne hy.symm)]
  · exact (hnot he).elim

/-- Left-step multiplicative identity $q(\{x', z\}, x')\, \phi(x, y) = Q(\{x, x'\}, x')\,
\phi(x', y)$ when $\{x', z\}$ ($z \neq x$) lies on $\gamma_{x', y}$. -/
theorem adjDec_mul_phi_step_left (T : DecoratedTree V A) {x x' z y : V ⊕ A}
    (h : T.graph.Adj x x') (hz : T.graph.Adj x' z) (hzx : z ≠ x)
    (he : s(x', z) ∈ (T.uniquePath x' y).edges) :
    T.adjDec hz * T.phi x y = T.adjBigQ h.symm * T.phi x' y := by
  obtain ⟨hy_ne, hnil', hsnd_eq, _, hwalk⟩ := T.uniquePath_cons_of_mem_edges h hz hzx he
  have hQ := T.adjBigQ_symm_eq_adjDec_mul_pathBigQ_cons h (hwalk ▸ T.uniquePath_isPath x y) hnil'
  rw [T.adjDec_congr rfl hsnd_eq ((T.uniquePath x' y).adj_snd hnil') hz] at hQ
  rw [T.phi_step_left h hy_ne (hwalk ▸ List.mem_cons_self), hwalk, ← mul_assoc, ← hQ]

/-- When all neighbors of `x'` distinct from `x` and `z` have unit decoration near `x'`,
$\phi(x, y) = \phi(x', y)$ for every `y` whose path from `x'` begins with `{x', z}`. -/
theorem phi_eq_phi_of_unit_other_neighbors (T : DecoratedTree V A) {x x' z y : V ⊕ A}
    (h : T.graph.Adj x x') (hz : T.graph.Adj x' z) (hzx : z ≠ x)
    (hunit : ∀ (w : V ⊕ A) (hw : T.graph.Adj x' w), w ≠ x → w ≠ z → T.adjDec hw = 1)
    (he : s(x', z) ∈ (T.uniquePath x' y).edges) :
    T.phi x y = T.phi x' y := by
  obtain ⟨hy_ne, hnil', hsnd_eq, _, hwalk⟩ := T.uniquePath_cons_of_mem_edges h hz hzx he
  rw [T.phi_step_left h hy_ne (hwalk ▸ List.mem_cons_self), hwalk,
    T.pathBigQ_cons_snd_eq_prod_adj h (hwalk ▸ T.uniquePath_isPath x y) hnil',
    Finset.prod_eq_one fun w hw ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hsnd_eq] at hw
      exact hunit w.1 w.2 hw.1 hw.2, one_mul]

/-- Right-step multiplicative identity $q(\{u, x\}, u)\, \phi(x_0, x) = Q(\{u, x\}, x)\,
\phi(x_0, u)$ when $x_0 \neq u$, $u \sim x$, and $x \notin \gamma_{x_0, u}.\mathrm{support}$. -/
theorem phi_step_right (T : DecoratedTree V A) {x₀ u x : V ⊕ A} (hx₀u : x₀ ≠ u)
    (hux : T.graph.Adj u x) (hx_not : x ∉ (T.uniquePath x₀ u).support) :
    T.adjDec hux * T.phi x₀ x = T.adjBigQ hux.symm * T.phi x₀ u := by
  let p₁ := T.uniquePath x₀ u
  have hp₁ : p₁.IsPath := T.uniquePath_isPath x₀ u
  have hnil₁ : ¬p₁.Nil := SimpleGraph.Walk.not_nil_of_ne hx₀u
  obtain ⟨hp₂, hQStar, hQ_u⟩ := T.append_cons_nil_identities hp₁ hnil₁ hux
    (fun hm ↦ hx_not (p₁.snd_mem_support_of_mem_edges hm))
  let p₂ : T.graph.Walk x₀ x := p₁.append (.cons hux .nil)
  have hnil₂ : ¬p₂.Nil := SimpleGraph.Walk.not_nil_of_ne fun h0x ↦
    hx_not (h0x ▸ p₁.start_mem_support)
  have hQ_x : T.pathBigQ p₂ x = T.adjBigQ hux.symm := by
    rw [T.pathBigQ_end_eq_adjBigQ hp₂ hnil₂]
    have hgen : ∀ (z : V ⊕ A) (hz : T.graph.Adj x z), z = u →
        T.adjBigQ hz = T.adjBigQ hux.symm := by
      rintro z hz rfl; rfl
    exact hgen _ _ (penultimate_append_cons_nil p₁ hux)
  rw [T.phi_def, T.phi_def, T.uniquePath_eq_of_isPath hp₂,
    T.pathPhi_eq_pathQStar_mul_pathBigQ p₂ hnil₂, T.pathPhi_eq_pathQStar_mul_pathBigQ p₁ hnil₁,
    T.pathBigQ_end_eq_adjBigQ hp₁ hnil₁, hQStar, hQ_x, hQ_u]
  ring

/-- Support-membership formulation of `phi_step_right`: if $u$ lies on $\gamma_{x_0, x}$ as a
neighbor of $x$ with $x_0 \neq u$, then $q(\{u, x\}, u)\, \phi(x_0, x) = Q(\{u, x\}, x)\,
\phi(x_0, u)$. -/
theorem phi_step_right_of_mem_support (T : DecoratedTree V A) {x₀ u x : V ⊕ A}
    (hx₀u : x₀ ≠ u) (hux : T.graph.Adj u x) (hu : u ∈ (T.uniquePath x₀ x).support) :
    T.adjDec hux * T.phi x₀ x = T.adjBigQ hux.symm * T.phi x₀ u := by
  refine T.phi_step_right hx₀u hux fun hx_mem ↦ ?_
  have hlen₁ := congrArg SimpleGraph.Walk.length (T.uniquePath_append_of_mem_support hu)
  have hlen₂ := congrArg SimpleGraph.Walk.length (T.uniquePath_append_of_mem_support hx_mem)
  rw [SimpleGraph.Walk.length_append, T.uniquePath_adj hux] at hlen₁
  rw [SimpleGraph.Walk.length_append, T.uniquePath_adj hux.symm] at hlen₂
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hlen₁ hlen₂; omega

/-- The directional zero-cell set $Y(x, e) = \{y \in \mathcal{V} \cup \mathcal{A}_0 \mid
e \in \gamma_{x, y}.\mathrm{edges}\}$. -/
noncomputable def outCells (T : DecoratedTree V A) (x : V ⊕ A)
    (e : Sym2 (V ⊕ A)) : Finset (V ⊕ A) :=
  (Set.toFinite { y : V ⊕ A | T.IsZeroCell y ∧ e ∈ (T.uniquePath x y).edges }).toFinset

theorem outCells_def (T : DecoratedTree V A) (x : V ⊕ A) (e : Sym2 (V ⊕ A)) :
    T.outCells x e =
      (Set.toFinite { y : V ⊕ A | T.IsZeroCell y ∧ e ∈ (T.uniquePath x y).edges }).toFinset := by
  rfl

@[simp, grind =]
theorem mem_outCells {T : DecoratedTree V A} {x y : V ⊕ A} {e : Sym2 (V ⊕ A)} :
    y ∈ T.outCells x e ↔ T.IsZeroCell y ∧ e ∈ (T.uniquePath x y).edges := by simp [outCells]

theorem outCells_eq_filter [DecidableEq (V ⊕ A)] (T : DecoratedTree V A) (x : V ⊕ A)
    (e : Sym2 (V ⊕ A)) :
    T.outCells x e = T.zeroCells.filter fun y ↦ e ∈ (T.uniquePath x y).edges := by
  ext y; simp [mem_outCells]

theorem ne_of_mem_outCells {T : DecoratedTree V A} {x y : V ⊕ A} {e : Sym2 (V ⊕ A)}
    (hy : y ∈ T.outCells x e) : y ≠ x := by
  rintro rfl; have hmem := (T.mem_outCells.mp hy).2; rw [T.uniquePath_self] at hmem
  exact List.not_mem_nil hmem

/-- The full directional `0`-cell set $\bar{Y}(x, e) = \{y \in \mathcal{V} \cup \mathcal{A} \mid
e \in \gamma_{x, y}.\mathrm{edges}\}$. -/
noncomputable def allOutCells (T : DecoratedTree V A) (x : V ⊕ A)
    (e : Sym2 (V ⊕ A)) : Finset (V ⊕ A) :=
  (Set.toFinite { y : V ⊕ A | e ∈ (T.uniquePath x y).edges }).toFinset

theorem allOutCells_def (T : DecoratedTree V A) (x : V ⊕ A) (e : Sym2 (V ⊕ A)) :
    T.allOutCells x e = (Set.toFinite { y : V ⊕ A | e ∈ (T.uniquePath x y).edges }).toFinset := by
  rfl

@[simp, grind =]
theorem mem_allOutCells {T : DecoratedTree V A} {x y : V ⊕ A} {e : Sym2 (V ⊕ A)} :
    y ∈ T.allOutCells x e ↔ e ∈ (T.uniquePath x y).edges := by simp [allOutCells]

theorem snd_mem_allOutCells (T : DecoratedTree V A) {x x' : V ⊕ A} (h : T.graph.Adj x x') :
    x' ∈ T.allOutCells x s(x, x') := by
  rw [T.mem_allOutCells, T.uniquePath_adj h, SimpleGraph.Walk.edges_cons]; exact List.mem_cons_self

theorem snd_mem_outCells_of_isZeroCell (T : DecoratedTree V A) {x x' : V ⊕ A}
    (h : T.graph.Adj x x') (hx' : T.IsZeroCell x') : x' ∈ T.outCells x s(x, x') :=
  T.mem_outCells.mpr ⟨hx', T.mem_allOutCells.mp (T.snd_mem_allOutCells h)⟩

/-- Pairwise disjointness of $\bar{Y}(x', \{x', z\})$ across distinct neighbors `z` of `x'`. -/
theorem disjoint_allOutCells_of_ne (T : DecoratedTree V A) {x' z₁ z₂ : V ⊕ A}
    (hz₁ : T.graph.Adj x' z₁) (hz₂ : T.graph.Adj x' z₂) (hne : z₁ ≠ z₂) :
    Disjoint (T.allOutCells x' s(x', z₁)) (T.allOutCells x' s(x', z₂)) :=
  Finset.disjoint_left.mpr fun _ hy₁ hy₂ ↦
    hne ((T.snd_eq_of_mem_edges hz₁ (T.mem_allOutCells.mp hy₁)).2.2.symm.trans
      (T.snd_eq_of_mem_edges hz₂ (T.mem_allOutCells.mp hy₂)).2.2)

theorem disjoint_outCells_of_ne (T : DecoratedTree V A) {x' z₁ z₂ : V ⊕ A}
    (hz₁ : T.graph.Adj x' z₁) (hz₂ : T.graph.Adj x' z₂) (hne : z₁ ≠ z₂) :
    Disjoint (T.outCells x' s(x', z₁)) (T.outCells x' s(x', z₂)) :=
  Disjoint.mono (fun _ hy ↦ T.mem_allOutCells.mpr (T.mem_outCells.mp hy).2)
    (fun _ hy ↦ T.mem_allOutCells.mpr (T.mem_outCells.mp hy).2)
    (T.disjoint_allOutCells_of_ne hz₁ hz₂ hne)

/-- Decomposition of $\bar{Y}(x, \{x, x'\})$ into $\{x'\}$ and $\bar{Y}(x', \{x', z\})$ over
neighbors $z \neq x$ of $x'$. -/
theorem mem_allOutCells_iff_eq_or_exists_neighbor (T : DecoratedTree V A) {x x' y : V ⊕ A}
    (h : T.graph.Adj x x') :
    y ∈ T.allOutCells x s(x, x') ↔
      y = x' ∨ ∃ z : V ⊕ A, T.graph.Adj x' z ∧ z ≠ x ∧ y ∈ T.allOutCells x' s(x', z) := by
  rw [T.mem_allOutCells]
  refine ⟨fun hy ↦ ?_, ?_⟩
  · rcases eq_or_ne y x' with rfl | hne
    · exact Or.inl rfl
    · rcases T.adj_uniquePath_dichotomy h y with ⟨_, hx_not, _, _⟩ | ⟨_, _, hnot, _⟩
      · have hnil' : ¬(T.uniquePath x' y).Nil := SimpleGraph.Walk.not_nil_of_ne hne.symm
        exact Or.inr ⟨(T.uniquePath x' y).snd, (T.uniquePath x' y).adj_snd hnil',
          fun heq ↦ hx_not (heq ▸ List.mem_of_mem_tail
            ((T.uniquePath x' y).snd_mem_tail_support hnil')),
          T.mem_allOutCells.mpr (fst_edge_mem_edges _ hnil')⟩
      · exact (hnot hy).elim
  · rintro (rfl | ⟨z, hz, hzx, hyz⟩)
    · exact T.mem_allOutCells.mp (T.snd_mem_allOutCells h)
    · rw [(T.uniquePath_cons_of_mem_edges h hz hzx (T.mem_allOutCells.mp hyz)).2.2.2.2]
      exact List.mem_cons_self

/-- Explicit Finset `biUnion` decomposition of $\bar{Y}(x, \{x, x'\}) \setminus \{x'\}$. -/
theorem allOutCells_erase_eq_biUnion [DecidableEq (V ⊕ A)] (T : DecoratedTree V A)
    {x x' : V ⊕ A} (h : T.graph.Adj x x') :
    (T.allOutCells x s(x, x')).erase x' =
      ((Set.toFinite { z : V ⊕ A | T.graph.Adj x' z ∧ z ≠ x }).toFinset).biUnion
        (fun z ↦ T.allOutCells x' s(x', z)) := by
  ext y
  simp only [Finset.mem_erase, T.mem_allOutCells_iff_eq_or_exists_neighbor h,
    Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨by
      rintro ⟨hne, rfl | ⟨z, hz, hzx, hyz⟩⟩
      · exact (hne rfl).elim
      · exact ⟨z, ⟨hz, hzx⟩, hyz⟩,
    fun ⟨z, ⟨hz, hzx⟩, hyz⟩ ↦ ⟨(T.snd_eq_of_mem_edges hz (T.mem_allOutCells.mp hyz)).1,
      Or.inr ⟨z, hz, hzx, hyz⟩⟩⟩

/-- Explicit Finset `biUnion` decomposition of $Y(x, \{x, x'\}) \setminus \{x'\}$. -/
theorem outCells_erase_eq_biUnion [DecidableEq (V ⊕ A)] (T : DecoratedTree V A)
    {x x' : V ⊕ A} (h : T.graph.Adj x x') :
    (T.outCells x s(x, x')).erase x' =
      ((Set.toFinite { z : V ⊕ A | T.graph.Adj x' z ∧ z ≠ x }).toFinset).biUnion
        (fun z ↦ T.outCells x' s(x', z)) := by
  ext y
  simp only [Finset.mem_erase, T.mem_outCells, ← T.mem_allOutCells, Finset.mem_biUnion,
    Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have heq := Finset.ext_iff.mp (T.allOutCells_erase_eq_biUnion h) y
  simp only [Finset.mem_erase, Finset.mem_biUnion, Set.Finite.mem_toFinset,
    Set.mem_ofPred_eq] at heq
  exact ⟨fun ⟨hne, hy0, hm⟩ ↦ let ⟨z, hz, hyz⟩ := heq.mp ⟨hne, hm⟩; ⟨z, hz, hy0, hyz⟩,
    fun ⟨z, hz, hy0, hyz⟩ ↦ let ⟨hne, hm⟩ := heq.mpr ⟨z, hz, hyz⟩; ⟨hne, hy0, hm⟩⟩

/-- Cardinality recursion $|\bar{Y}(x, \{x, x'\})| = 1 + \sum_{z \sim x', z \neq x}
|\bar{Y}(x', \{x', z\})|$. -/
theorem card_allOutCells_eq_one_add_sum (T : DecoratedTree V A) {x x' : V ⊕ A}
    (h : T.graph.Adj x x') :
    (T.allOutCells x s(x, x')).card =
      1 + ∑ z ∈ (Set.toFinite { z : V ⊕ A | T.graph.Adj x' z ∧ z ≠ x }).toFinset,
        (T.allOutCells x' s(x', z)).card := by
  classical
  have hcard : (T.allOutCells x s(x, x')).card =
      1 + ((T.allOutCells x s(x, x')).erase x').card := by
    have := Finset.card_erase_add_one (T.snd_mem_allOutCells h); omega
  rw [hcard, T.allOutCells_erase_eq_biUnion h, Finset.card_biUnion]
  intro z₁ hz₁ z₂ hz₂ hne
  rw [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz₁ hz₂
  exact T.disjoint_allOutCells_of_ne hz₁.1 hz₂.1 hne

end PathPhiAndOutCells

end DecoratedTree

/-! ### Out-pairs, in-pairs, and the directional sum formula in decorated rooted trees -/

namespace RootedTree

section OutPairsAndPValFormula

variable {V A : Type u} [Fintype V] [Fintype A]

/-- In a decorated rooted tree `R`, `(x, e)` is an *out-pair* if `e` is an edge of `R` incident to
`x` and `x < x'` for `e = {x, x'}`. -/
def IsOutPair (R : RootedTree V A) (x : V ⊕ A) (e : Sym2 (V ⊕ A)) : Prop :=
  e ∈ R.tree.graph.edgeSet ∧ ∃ hx : x ∈ e, R.ancestorLT x (Sym2.Mem.other hx)

/-- In a decorated rooted tree `R`, `(x, e)` is an *in-pair* if `e` is an edge of `R` incident to
`x` and `x' < x` for `e = {x, x'}`. -/
def IsInPair (R : RootedTree V A) (x : V ⊕ A) (e : Sym2 (V ⊕ A)) : Prop :=
  e ∈ R.tree.graph.edgeSet ∧ ∃ hx : x ∈ e, R.ancestorLT (Sym2.Mem.other hx) x

theorem isOutPair_iff (R : RootedTree V A) (x : V ⊕ A) (e : Sym2 (V ⊕ A)) :
    R.IsOutPair x e ↔
      e ∈ R.tree.graph.edgeSet ∧ ∃ hx : x ∈ e, R.ancestorLT x (Sym2.Mem.other hx) := by
  rfl

theorem isInPair_iff (R : RootedTree V A) (x : V ⊕ A) (e : Sym2 (V ⊕ A)) :
    R.IsInPair x e ↔
      e ∈ R.tree.graph.edgeSet ∧ ∃ hx : x ∈ e, R.ancestorLT (Sym2.Mem.other hx) x := by
  rfl

@[simp]
theorem isOutPair_mk {R : RootedTree V A} {x y : V ⊕ A} (h : R.tree.graph.Adj x y) :
    R.IsOutPair x s(x, y) ↔ R.ancestorLT x y := by
  rw [R.isOutPair_iff]
  refine ⟨fun ⟨_, hx, hlt⟩ ↦ ?_, fun hlt ↦ ⟨R.tree.graph.mem_edgeSet.mpr h,
    Sym2.mem_mk_left x y, ?_⟩⟩
  · have heq : hx = Sym2.mem_mk_left x y := Subsingleton.elim _ _
    rwa [heq, sym2_other_mk_left] at hlt
  · rwa [sym2_other_mk_left]

@[simp]
theorem isInPair_mk {R : RootedTree V A} {x y : V ⊕ A} (h : R.tree.graph.Adj x y) :
    R.IsInPair x s(x, y) ↔ R.ancestorLT y x := by
  rw [R.isInPair_iff]
  refine ⟨fun ⟨_, hx, hlt⟩ ↦ ?_, fun hlt ↦ ⟨R.tree.graph.mem_edgeSet.mpr h,
    Sym2.mem_mk_left x y, ?_⟩⟩
  · have heq : hx = Sym2.mem_mk_left x y := Subsingleton.elim _ _
    rwa [heq, sym2_other_mk_left] at hlt
  · rwa [sym2_other_mk_left]

theorem isOutPair_iff_exists_adj (R : RootedTree V A) (x : V ⊕ A) (e : Sym2 (V ⊕ A)) :
    R.IsOutPair x e ↔
      ∃ x' : V ⊕ A, R.tree.graph.Adj x x' ∧ e = s(x, x') ∧ R.ancestorLT x x' := by
  constructor
  · rintro ⟨he, hx, hlt⟩
    have heq : e = s(x, Sym2.Mem.other hx) := (Sym2.other_spec hx).symm
    exact ⟨Sym2.Mem.other hx, R.tree.graph.mem_edgeSet.mp (heq ▸ he), heq, hlt⟩
  · rintro ⟨x', hadj, rfl, hlt⟩
    exact (R.isOutPair_mk hadj).mpr hlt

theorem isInPair_iff_exists_adj (R : RootedTree V A) (x : V ⊕ A) (e : Sym2 (V ⊕ A)) :
    R.IsInPair x e ↔
      ∃ x' : V ⊕ A, R.tree.graph.Adj x x' ∧ e = s(x, x') ∧ R.ancestorLT x' x := by
  constructor
  · rintro ⟨he, hx, hlt⟩
    have heq : e = s(x, Sym2.Mem.other hx) := (Sym2.other_spec hx).symm
    exact ⟨Sym2.Mem.other hx, R.tree.graph.mem_edgeSet.mp (heq ▸ he), heq, hlt⟩
  · rintro ⟨x', hadj, rfl, hlt⟩
    exact (R.isInPair_mk hadj).mpr hlt

/-- Every incident pair `(x, e)` in `R` is either an out-pair or an in-pair. -/
theorem isOutPair_or_isInPair (R : RootedTree V A) {x : V ⊕ A} {e : Sym2 (V ⊕ A)}
    (he : e ∈ R.tree.graph.edgeSet) (hx : x ∈ e) :
    R.IsOutPair x e ∨ R.IsInPair x e := by
  have heq : e = s(x, Sym2.Mem.other hx) := (Sym2.other_spec hx).symm
  rcases R.adj_ancestorLT_or_symm (R.tree.graph.mem_edgeSet.mp (heq ▸ he)) with hlt | hgt
  · exact Or.inl ⟨he, hx, hlt⟩
  · exact Or.inr ⟨he, hx, hgt⟩

/-- No pair `(x, e)` can be simultaneously an out-pair and an in-pair. -/
theorem not_isInPair_of_isOutPair {R : RootedTree V A} {x : V ⊕ A} {e : Sym2 (V ⊕ A)}
    (h : R.IsOutPair x e) : ¬R.IsInPair x e := by
  rintro ⟨_, hx₂, hgt⟩
  obtain ⟨_, hx₁, hlt⟩ := h
  have heq : hx₂ = hx₁ := Subsingleton.elim _ _
  exact R.ancestorLT_irrefl x (R.ancestorLT_trans hlt (heq ▸ hgt))

/-- Every edge incident to the root defines an out-pair at the root. -/
theorem isOutPair_root_of_mem_edgeSet (R : RootedTree V A) {e : Sym2 (V ⊕ A)}
    (he : e ∈ R.tree.graph.edgeSet) (hroot : Sum.inl R.root ∈ e) :
    R.IsOutPair (.inl R.root) e := by
  rcases R.isOutPair_or_isInPair he hroot with hout | ⟨_, _, hin⟩
  · exact hout
  · exact (R.not_lt_root _ hin).elim

theorem isOutPair_root (R : RootedTree V A) {y : V ⊕ A}
    (h : R.tree.graph.Adj (.inl R.root) y) :
    R.IsOutPair (.inl R.root) s(.inl R.root, y) :=
  R.isOutPair_root_of_mem_edgeSet (R.tree.graph.mem_edgeSet.mpr h) (Sym2.mem_mk_left _ y)

/-- For every arrow `α`, `(arrowNeighbor α, arrowEdge α)` is an out-pair. -/
theorem isOutPair_arrowNeighbor (R : RootedTree V A) (α : A) :
    R.IsOutPair (R.tree.arrowNeighbor α) (R.tree.arrowEdge α) := by
  have hadj : R.tree.graph.Adj (R.tree.arrowNeighbor α) (.inr α) :=
    (R.tree.arrowNeighbor_adj α).symm
  have heq : R.tree.arrowEdge α = s(R.tree.arrowNeighbor α, .inr α) := by
    rw [R.tree.arrowEdge_def, Sym2.eq_swap]
  rw [heq, R.isOutPair_mk hadj]
  exact (R.adj_ancestorLT_or_symm hadj).resolve_right (R.not_ancestorLT_of_inr α _)

/-- If `(x, {x, x'})` is an out-pair, then `x` is the penultimate `0`-cell of
$\gamma_{v_0, x'}$. -/
theorem eq_penultimate_of_isOutPair (R : RootedTree V A) {x x' : V ⊕ A}
    (h : R.tree.graph.Adj x x') (hout : R.IsOutPair x s(x, x')) :
    x = (R.tree.uniquePath (.inl R.root) x').penultimate :=
  R.tree.isAcyclic.eq_penultimate_of_adj_end (R.tree.uniquePath_isPath (.inl R.root) x') h.symm
    ((R.ancestorLE_iff _ _).mp ((R.isOutPair_mk h).mp hout).ancestorLE)

/-- If `(x, {x, x'})` is an out-pair and `z` is a neighbor of `x'` distinct from `x`, then
`(x', {x', z})` is also an out-pair. -/
theorem isOutPair_neighbor_of_isOutPair (R : RootedTree V A) {x x' z : V ⊕ A}
    (h : R.tree.graph.Adj x x') (hout : R.IsOutPair x s(x, x'))
    (hz : R.tree.graph.Adj x' z) (hzx : z ≠ x) :
    R.IsOutPair x' s(x', z) := by
  rw [R.isOutPair_mk hz]
  refine (R.adj_ancestorLT_or_symm hz).resolve_right fun hgt ↦ hzx ?_
  exact (R.tree.isAcyclic.eq_penultimate_of_adj_end
    (R.tree.uniquePath_isPath (.inl R.root) x') hz
    ((R.ancestorLE_iff _ _).mp hgt.ancestorLE)).trans (R.eq_penultimate_of_isOutPair h hout).symm

private theorem allOutCells_adj_inr (T : DecoratedTree V A) {x : V ⊕ A} (α : A)
    (h : T.graph.Adj x (.inr α)) :
    T.allOutCells x s(x, .inr α) = {.inr α} := by
  ext y
  rw [T.mem_allOutCells_iff_eq_or_exists_neighbor h, Finset.mem_singleton]
  exact or_iff_left fun ⟨z, hz, hzx, _⟩ ↦
    hzx ((T.adj_inr_iff.mp hz).trans (T.adj_inr_iff.mp h.symm).symm)

private theorem pVal_eq_zero_of_arrowDir_eq_empty (T : DecoratedTree V A) {u : V ⊕ A}
    {e : Sym2 (V ⊕ A)} (hdir : T.arrowDir u e = ∅) :
    T.pVal u e = 0 := by
  rw [T.pVal_def]
  exact Finset.sum_eq_zero fun α _ ↦ (Finset.notMem_empty α.1 (hdir ▸ α.2)).elim

private theorem pVal_adj_inr_eq_f (T : DecoratedTree V A) {x : V ⊕ A} (α : A)
    (h : T.graph.Adj x (.inr α)) :
    T.pVal x s(x, .inr α) = T.f α := by
  classical
  have hall := allOutCells_adj_inr T α h
  by_cases hf0 : T.f α = 0
  · have hdir : T.arrowDir x s(x, .inr α) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro β hβ
      obtain ⟨hβ_nz, hβ_edge⟩ := T.mem_arrowDir.mp hβ
      have hm : Sum.inr β ∈ ({.inr α} : Finset (V ⊕ A)) := hall ▸ T.mem_allOutCells.mpr hβ_edge
      exact T.mem_nonZeroArrows.mp hβ_nz (Sum.inr_injective (Finset.mem_singleton.mp hm) ▸ hf0)
    rw [pVal_eq_zero_of_arrowDir_eq_empty T hdir, hf0]
  · have hdir : T.arrowDir x s(x, .inr α) = {α} := by
      ext β
      rw [T.mem_arrowDir, Finset.mem_singleton]
      refine ⟨fun ⟨_, hm⟩ ↦ Sum.inr_injective
        (Finset.mem_singleton.mp (hall ▸ T.mem_allOutCells.mpr hm)), ?_⟩
      rintro rfl
      exact ⟨T.mem_nonZeroArrows.mpr hf0, T.mem_allOutCells.mp (T.snd_mem_allOutCells h)⟩
    have hattach : (T.arrowDir x s(x, .inr α)).attach =
        {⟨α, hdir ▸ Finset.mem_singleton_self α⟩} := by
      ext ⟨β, hβ⟩
      simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      exact Finset.mem_singleton.mp (hdir ▸ hβ)
    rw [T.pVal_def, hattach, Finset.sum_singleton, T.xHatVal_eq_f_mul_pathQStar,
      T.uniquePath_adj h, T.pathQStar_adj, mul_one]

private theorem pVal_inl_eq_sum_neighbors (T : DecoratedTree V A) {x : V ⊕ A} {v : V}
    (h : T.graph.Adj x (.inl v)) :
    T.pVal x s(x, .inl v) =
      ∑ z ∈ ((Set.toFinite { z : V ⊕ A | T.graph.Adj (.inl v) z ∧ z ≠ x }).toFinset).attach,
        (∏ w ∈ (Set.toFinite { w : { w : V ⊕ A // T.graph.Adj (.inl v) w } |
          w.1 ≠ x ∧ w.1 ≠ z.1 }).toFinset, T.adjDec w.2) *
          T.pVal (.inl v) s(.inl v, z.1) := by
  classical
  let S := (Set.toFinite { z : V ⊕ A | T.graph.Adj (.inl v) z ∧ z ≠ x }).toFinset
  have hdir_disj : (S : Set (V ⊕ A)).PairwiseDisjoint
      (fun z ↦ T.arrowDir (.inl v) s(.inl v, z)) := by
    intro z₁ hz₁ z₂ hz₂ hne
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz₁ hz₂
    rw [Function.onFun, Finset.disjoint_left]
    intro α hα₁ hα₂
    exact Finset.disjoint_left.mp (T.disjoint_allOutCells_of_ne hz₁.1 hz₂.1 hne)
      (T.mem_allOutCells.mpr (T.mem_arrowDir.mp hα₁).2)
      (T.mem_allOutCells.mpr (T.mem_arrowDir.mp hα₂).2)
  have hdir_bi : T.arrowDir x s(x, .inl v) =
      S.biUnion (fun z ↦ T.arrowDir (.inl v) s(.inl v, z)) := by
    ext α
    simp only [T.mem_arrowDir, Finset.mem_biUnion, S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    have hall := T.mem_allOutCells_iff_eq_or_exists_neighbor (y := .inr α) h
    rw [T.mem_allOutCells] at hall
    refine ⟨fun ⟨hα_nz, hmem⟩ ↦ ?_, fun ⟨z, ⟨hz, hzx⟩, hα_nz, hyz⟩ ↦
      ⟨hα_nz, hall.mpr (Or.inr ⟨z, hz, hzx, T.mem_allOutCells.mpr hyz⟩)⟩⟩
    rcases hall.mp hmem with heq | ⟨z, hz, hzx, hyz⟩
    · exact (Sum.inl_ne_inr heq.symm).elim
    · exact ⟨z, ⟨hz, hzx⟩, hα_nz, T.mem_allOutCells.mp hyz⟩
  let g : A → ℤ := fun α ↦ T.f α * T.pathQStar (T.uniquePath x (.inr α))
  have hlhs : T.pVal x s(x, .inl v) = ∑ α ∈ T.arrowDir x s(x, .inl v), g α := by
    rw [T.pVal_def, ← Finset.sum_attach (T.arrowDir x s(x, .inl v)) g]
    exact Finset.sum_congr rfl fun α _ ↦ T.xHatVal_eq_f_mul_pathQStar x α.1 _
  rw [hlhs, hdir_bi, Finset.sum_biUnion hdir_disj, ← Finset.sum_attach S]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hz_prop : T.graph.Adj (.inl v) z.1 ∧ z.1 ≠ x := by
    have hm := z.2; rwa [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hm
  rw [T.pVal_def, Finset.mul_sum, ← Finset.sum_attach (T.arrowDir (.inl v) s(.inl v, z.1)) g]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  dsimp only [g]
  rw [T.xHatVal_eq_f_mul_pathQStar]
  obtain ⟨_, hnil', hsnd_eq, _, hwalk⟩ := T.uniquePath_cons_of_mem_edges h hz_prop.1 hz_prop.2
    (T.mem_arrowDir.mp α.2).2
  have hp : (SimpleGraph.Walk.cons h (T.uniquePath (.inl v) (.inr α.1))).IsPath :=
    hwalk ▸ T.uniquePath_isPath x (.inr α.1)
  rw [hwalk, T.pathQStar_cons_of_isPath h hp hnil', T.pathBigQ_cons_snd_eq_prod_adj h hp hnil']
  have hprod_eq : (∏ w ∈ (Set.toFinite { w : { w : V ⊕ A // T.graph.Adj (.inl v) w } |
      w.1 ≠ x ∧ w.1 ≠ (T.uniquePath (.inl v) (.inr α.1)).snd }).toFinset, T.adjDec w.2) =
      ∏ w ∈ (Set.toFinite { w : { w : V ⊕ A // T.graph.Adj (.inl v) w } |
        w.1 ≠ x ∧ w.1 ≠ z.1 }).toFinset, T.adjDec w.2 :=
    Finset.prod_congr (by ext w; simp [hsnd_eq]) fun _ _ ↦ rfl
  rw [hprod_eq]
  ring

private theorem valency_eq_card_other_neighbors_add_one (T : DecoratedTree V A) {x x' : V ⊕ A}
    (h : T.graph.Adj x x') :
    T.valency x' =
      (Set.toFinite { z : V ⊕ A | T.graph.Adj x' z ∧ z ≠ x }).toFinset.card + 1 := by
  classical
  rw [T.valency_eq_ncard_neighborSet,
    Set.ncard_eq_toFinset_card (T.graph.neighborSet x') (Set.toFinite _)]
  let S := (Set.toFinite { z : V ⊕ A | T.graph.Adj x' z ∧ z ≠ x }).toFinset
  have hx_not : x ∉ S := by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact fun ⟨_, hne⟩ ↦ hne rfl
  have heq : (Set.toFinite (T.graph.neighborSet x')).toFinset = insert x S := by
    ext z
    simp only [Set.Finite.mem_toFinset, SimpleGraph.mem_neighborSet, Finset.mem_insert, S,
      Set.mem_ofPred_eq]
    exact ⟨fun hz ↦ (eq_or_ne z x).imp_right fun hne ↦ ⟨hz, hne⟩,
      by rintro (rfl | ⟨hz, _⟩) <;> [exact h.symm; exact hz]⟩
  rw [heq, Finset.card_insert_of_notMem hx_not]

/-- If $f(\alpha) \in \{0, 1\}$ for all $\alpha \in \mathcal{A}$, then every out-pair $(x, e)$ of
a decorated rooted tree `R` satisfies
$p(x, e) = 1 + \sum_{y \in Y(x, e)} \phi(x, y)(\delta_y - 2)$. -/
theorem pVal_eq_one_add_sum_outCells (R : RootedTree V A)
    (hf : ∀ α : A, R.tree.f α = 0 ∨ R.tree.f α = 1)
    {x : V ⊕ A} {e : Sym2 (V ⊕ A)} (h : R.IsOutPair x e) :
    R.tree.pVal x e =
      1 + ∑ y ∈ R.tree.outCells x e, R.tree.phi x y * ((R.tree.valency y : ℤ) - 2) := by
  classical
  suffices hmain : ∀ (N : ℕ) (x : V ⊕ A) (e : Sym2 (V ⊕ A)),
      R.IsOutPair x e → (R.tree.allOutCells x e).card = N →
      R.tree.pVal x e =
        1 + ∑ y ∈ R.tree.outCells x e, R.tree.phi x y * ((R.tree.valency y : ℤ) - 2) from
    hmain _ x e h rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro x e hout hcard
    obtain ⟨x', hadj, rfl, hlt⟩ := (R.isOutPair_iff_exists_adj x e).mp hout
    let S := (Set.toFinite { z : V ⊕ A | R.tree.graph.Adj x' z ∧ z ≠ x }).toFinset
    by_cases hS : S.Nonempty
    · rcases x' with v | α
      · have hv_root : v ≠ R.root := fun hr ↦ R.not_lt_root x (hr ▸ hlt)
        have hx_pen := R.eq_penultimate_of_isOutPair hadj hout
        obtain ⟨_, huniq_pr⟩ :=
          (R.tree.isPseudoRoot_iff R.root).mp ((R.tree.isRoot_iff R.root).mp R.is_root).1
        have huniq_S : ∀ (z₁ z₂ : V ⊕ A) (hz₁ : R.tree.graph.Adj (.inl v) z₁)
            (hz₂ : R.tree.graph.Adj (.inl v) z₂),
            z₁ ≠ x → z₂ ≠ x → R.tree.adjDec hz₁ ≠ 1 → R.tree.adjDec hz₂ ≠ 1 → z₁ = z₂ := by
          intro z₁ z₂ hz₁ hz₂ hne₁ hne₂ hd₁ hd₂
          have hnil_rv : ¬(R.tree.uniquePath (.inl R.root) (.inl v)).Nil :=
            SimpleGraph.Walk.not_nil_of_ne (Sum.inl_injective.ne hv_root.symm)
          have hnot_e : ∀ {z : V ⊕ A}, R.tree.graph.Adj (.inl v) z → z ≠ x →
              s(.inl v, z) ∉ (R.tree.uniquePath (.inl R.root) (.inl v)).edges := by
            intro z hz hzx hm
            have heq := (mem_edges_iff_eq_lastEdge_of_isPath
              (R.tree.uniquePath_isPath (.inl R.root) (.inl v)) hnil_rv
              (Sym2.mem_mk_left (Sum.inl v) z)).mp hm
            rw [← hx_pen] at heq
            rcases Sym2.eq_iff.mp heq with ⟨hvx, _⟩ | ⟨_, hzx'⟩
            · exact hadj.ne hvx.symm
            · exact hzx hzx'
          have heq := huniq_pr v hv_root s(.inl v, z₁) s(.inl v, z₂)
            (R.tree.graph.mem_edgeSet.mpr hz₁) (R.tree.graph.mem_edgeSet.mpr hz₂)
            (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
            (hnot_e hz₁ hne₁) (hnot_e hz₂ hne₂)
            (by rwa [R.tree.incDec_mk]) (by rwa [R.tree.incDec_mk])
          rcases Sym2.eq_iff.mp heq with ⟨_, h12⟩ | ⟨hvz₂, _⟩
          · exact h12
          · exact (hz₂.ne hvz₂).elim
        obtain ⟨z₁, hz₁_mem, hz₁_unit⟩ : ∃ z₁ ∈ S, ∀ (z : V ⊕ A)
            (hz : R.tree.graph.Adj (.inl v) z), z ≠ x → z ≠ z₁ → R.tree.adjDec hz = 1 := by
          by_cases hex : ∃ z ∈ S, ∃ hz : R.tree.graph.Adj (.inl v) z, R.tree.adjDec hz ≠ 1
          · obtain ⟨z₁, hz₁_m, hz₁_a, hz₁_ne1⟩ := hex
            have hz₁_x : z₁ ≠ x := by
              rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz₁_m; exact hz₁_m.2
            refine ⟨z₁, hz₁_m, fun z hz hzx hzz₁ ↦ ?_⟩
            by_contra hne1
            exact hzz₁ (huniq_S z z₁ hz hz₁_a hzx hz₁_x hne1 hz₁_ne1)
          · push Not at hex
            obtain ⟨z₁, hz₁_m⟩ := hS
            exact ⟨z₁, hz₁_m, fun z hz hzx _ ↦ hex z
              (by rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact ⟨hz, hzx⟩) hz⟩
        have hz₁_prop : R.tree.graph.Adj (.inl v) z₁ ∧ z₁ ≠ x := by
          have hm := hz₁_mem; rwa [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hm
        let b : ℤ := R.tree.adjDec hz₁_prop.1
        have hprod_single : ∀ (P : V ⊕ A → Prop), P z₁ → (∀ w, P w → w ≠ x) →
            (∏ w ∈ (Set.toFinite { w : { w : V ⊕ A // R.tree.graph.Adj (.inl v) w } |
              P w.1 }).toFinset, R.tree.adjDec w.2) = b := by
          intro P hPz₁ hPx
          let U := (Set.toFinite { w : { w : V ⊕ A // R.tree.graph.Adj (.inl v) w } |
            P w.1 }).toFinset
          let w₁ : { w : V ⊕ A // R.tree.graph.Adj (.inl v) w } := ⟨z₁, hz₁_prop.1⟩
          have hw₁ : w₁ ∈ U := by rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact hPz₁
          rw [← Finset.mul_prod_erase U (fun w ↦ R.tree.adjDec w.2) hw₁]
          have hrest : (∏ w ∈ U.erase w₁, R.tree.adjDec w.2) = 1 := by
            apply Finset.prod_eq_one
            intro w hw
            obtain ⟨hne_w₁, hw_m⟩ := Finset.mem_erase.mp hw
            rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hw_m
            exact hz₁_unit w.1 w.2 (hPx w.1 hw_m) (fun heq ↦ hne_w₁ (Subtype.ext heq))
          rw [hrest, mul_one]
        have hb_bigQ : R.tree.adjBigQ hadj.symm = b := by
          rw [R.tree.adjBigQ_def]
          exact hprod_single (· ≠ x) hz₁_prop.2 fun _ h ↦ h
        have hih_z : ∀ z ∈ S, R.tree.pVal (.inl v) s(.inl v, z) =
            1 + ∑ y ∈ R.tree.outCells (.inl v) s(.inl v, z),
              R.tree.phi (.inl v) y * ((R.tree.valency y : ℤ) - 2) := by
          intro z hz_m
          have hz_p : R.tree.graph.Adj (.inl v) z ∧ z ≠ x := by
            rwa [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz_m
          have hlt_N : (R.tree.allOutCells (.inl v) s(.inl v, z)).card < N := by
            have hsum := R.tree.card_allOutCells_eq_one_add_sum hadj
            rw [hcard] at hsum
            have hle := Finset.single_le_sum (s := S)
              (f := fun w ↦ (R.tree.allOutCells (.inl v) s(.inl v, w)).card)
              (fun _ _ ↦ Nat.zero_le _) hz_m
            have hsum' : N = 1 + ∑ w ∈ S,
                (R.tree.allOutCells (.inl v) s(.inl v, w)).card := hsum
            omega
          exact ih _ hlt_N (.inl v) s(.inl v, z)
            (R.isOutPair_neighbor_of_isOutPair hadj hout hz_p.1 hz_p.2) rfl
        have hpVal_split : R.tree.pVal x s(x, .inl v) =
            R.tree.pVal (.inl v) s(.inl v, z₁) +
              b * ∑ z ∈ S.erase z₁, R.tree.pVal (.inl v) s(.inl v, z) := by
          rw [pVal_inl_eq_sum_neighbors R.tree hadj]
          let fB : V ⊕ A → ℤ := fun z ↦
            if z = z₁ then R.tree.pVal (.inl v) s(.inl v, z)
            else b * R.tree.pVal (.inl v) s(.inl v, z)
          have hcongr : (∑ z ∈ S.attach,
              (∏ w ∈ (Set.toFinite { w : { w : V ⊕ A // R.tree.graph.Adj (.inl v) w } |
                w.1 ≠ x ∧ w.1 ≠ z.1 }).toFinset, R.tree.adjDec w.2) *
                R.tree.pVal (.inl v) s(.inl v, z.1)) = ∑ z ∈ S, fB z := by
            rw [← Finset.sum_attach S fB]
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            dsimp only [fB]
            split_ifs with hzz₁
            · subst hzz₁
              have hp1 : (∏ w ∈ (Set.toFinite { w : { w : V ⊕ A //
                  R.tree.graph.Adj (.inl v) w } | w.1 ≠ x ∧ w.1 ≠ z.1 }).toFinset,
                  R.tree.adjDec w.2) = 1 :=
                Finset.prod_eq_one fun w hw ↦ by
                  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hw
                  exact hz₁_unit w.1 w.2 hw.1 hw.2
              rw [hp1, one_mul]
            · rw [hprod_single (fun w ↦ w ≠ x ∧ w ≠ z.1) ⟨hz₁_prop.2, Ne.symm hzz₁⟩ fun _ h ↦ h.1]
          rw [hcongr, ← Finset.add_sum_erase S fB hz₁_mem, Finset.mul_sum]
          exact congrArg₂ (· + ·) (by simp [fB])
            (Finset.sum_congr rfl fun z hz_er ↦ by simp [fB, (Finset.mem_erase.mp hz_er).1])
        let term : V ⊕ A → ℤ := fun y ↦ R.tree.phi x y * ((R.tree.valency y : ℤ) - 2)
        have hsum_z₁ : R.tree.pVal (.inl v) s(.inl v, z₁) =
            1 + ∑ y ∈ R.tree.outCells (.inl v) s(.inl v, z₁), term y := by
          rw [hih_z z₁ hz₁_mem]
          exact congrArg (1 + ·) (Finset.sum_congr rfl fun y hy ↦ by
            dsimp only [term]
            rw [R.tree.phi_eq_phi_of_unit_other_neighbors hadj hz₁_prop.1 hz₁_prop.2 hz₁_unit
              (R.tree.mem_outCells.mp hy).2])
        have hsum_other : b * (∑ z ∈ S.erase z₁, R.tree.pVal (.inl v) s(.inl v, z)) =
            b * ((S.erase z₁).card : ℤ) +
              ∑ z ∈ S.erase z₁, ∑ y ∈ R.tree.outCells (.inl v) s(.inl v, z), term y := by
          rw [Finset.mul_sum]
          have hstep : ∀ z ∈ S.erase z₁, b * R.tree.pVal (.inl v) s(.inl v, z) =
              b + ∑ y ∈ R.tree.outCells (.inl v) s(.inl v, z), term y := by
            intro z hz_er
            obtain ⟨hzz₁, hz_m⟩ := Finset.mem_erase.mp hz_er
            have hz_p : R.tree.graph.Adj (.inl v) z ∧ z ≠ x := by
              rwa [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz_m
            rw [hih_z z hz_m, mul_add, mul_one, Finset.mul_sum]
            refine congrArg (b + ·) (Finset.sum_congr rfl fun y hy ↦ ?_)
            have hmul := R.tree.adjDec_mul_phi_step_left hadj hz_p.1 hz_p.2
              (R.tree.mem_outCells.mp hy).2
            rw [hz₁_unit z hz_p.1 hz_p.2 hzz₁, one_mul, hb_bigQ] at hmul
            dsimp only [term]
            rw [hmul, mul_assoc]
          rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_const,
            nsmul_eq_mul, mul_comm]
        have herase_out : ∑ y ∈ (R.tree.outCells x s(x, .inl v)).erase (.inl v), term y =
            (∑ y ∈ R.tree.outCells (.inl v) s(.inl v, z₁), term y) +
              ∑ z ∈ S.erase z₁, ∑ y ∈ R.tree.outCells (.inl v) s(.inl v, z), term y := by
          have hdisj : (S : Set (V ⊕ A)).PairwiseDisjoint
              (fun z ↦ R.tree.outCells (.inl v) s(.inl v, z)) := by
            intro u₁ hu₁ u₂ hu₂ hne
            rw [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hu₁ hu₂
            exact R.tree.disjoint_outCells_of_ne hu₁.1 hu₂.1 hne
          rw [R.tree.outCells_erase_eq_biUnion hadj, Finset.sum_biUnion hdisj,
            ← Finset.add_sum_erase S
              (fun z ↦ ∑ y ∈ R.tree.outCells (.inl v) s(.inl v, z), term y) hz₁_mem]
        have hv_out : Sum.inl v ∈ R.tree.outCells x s(x, .inl v) :=
          R.tree.snd_mem_outCells_of_isZeroCell hadj (R.tree.isZeroCell_inl v)
        have hv_term : term (.inl v) = b * ((S.erase z₁).card : ℤ) := by
          dsimp only [term]
          rw [R.tree.phi_adj hadj, hb_bigQ, valency_eq_card_other_neighbors_add_one R.tree hadj]
          have hcard_er := Finset.card_erase_add_one hz₁_mem
          have hcast : ((S.card + 1 : ℕ) : ℤ) - 2 = ((S.erase z₁).card : ℤ) := by omega
          rw [hcast]
        have htotal := (Finset.add_sum_erase (R.tree.outCells x s(x, .inl v)) term hv_out).symm
        rw [hpVal_split, hsum_z₁, hsum_other]
        change _ = 1 + ∑ y ∈ R.tree.outCells x s(x, .inl v), term y
        rw [htotal, herase_out, hv_term]
        ring
      · exfalso
        obtain ⟨z, hz⟩ := hS
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz
        exact hz.2 ((R.tree.adj_inr_iff.mp hz.1).trans (R.tree.adj_inr_iff.mp hadj.symm).symm)
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      have hval1 : R.tree.valency x' = 1 := by
        rw [valency_eq_card_other_neighbors_add_one R.tree hadj]
        change S.card + 1 = 1
        rw [hS, Finset.card_empty]
      have hphi1 : R.tree.phi x x' = 1 := by
        rw [R.tree.phi_adj hadj, ← R.tree.bigQ_mk hadj.symm]
        exact R.tree.bigQ_eq_one_of_valency_eq_one
          (R.tree.graph.mem_edgeSet.mpr hadj.symm) (Sym2.mem_mk_left x' x) hval1
      have hall : R.tree.allOutCells x s(x, x') = {x'} := by
        ext y
        rw [R.tree.mem_allOutCells_iff_eq_or_exists_neighbor hadj, Finset.mem_singleton]
        refine or_iff_left fun ⟨z, hz, hzx, _⟩ ↦ Finset.notMem_empty z ?_
        rw [← hS, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact ⟨hz, hzx⟩
      by_cases hx'0 : R.tree.IsZeroCell x'
      · have hout_eq : R.tree.outCells x s(x, x') = {x'} := by
          ext y
          rw [R.tree.mem_outCells, ← R.tree.mem_allOutCells, hall, Finset.mem_singleton]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hx'0, h⟩⟩
        have hdir_empty : R.tree.arrowDir x s(x, x') = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro α hα
          obtain ⟨hα_nz, hα_edge⟩ := R.tree.mem_arrowDir.mp hα
          have hm : Sum.inr α ∈ ({x'} : Finset (V ⊕ A)) :=
            hall ▸ R.tree.mem_allOutCells.mpr hα_edge
          exact (R.tree.ne_inr_of_isZeroCell_of_mem_nonZeroArrows hx'0 hα_nz)
            (Finset.mem_singleton.mp hm).symm
        rw [pVal_eq_zero_of_arrowDir_eq_empty R.tree hdir_empty, hout_eq, Finset.sum_singleton,
          hphi1, hval1]
        omega
      · rcases x' with v | α
        · exact (hx'0 (R.tree.isZeroCell_inl v)).elim
        · have hf1 : R.tree.f α = 1 := (hf α).resolve_left fun h0 ↦
            hx'0 (R.tree.isZeroCell_inr.mpr (R.tree.mem_zeroArrows.mpr h0))
          have hout_empty : R.tree.outCells x s(x, .inr α) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro y hy
            obtain ⟨hy0, hy_edge⟩ := R.tree.mem_outCells.mp hy
            have hm : y ∈ ({.inr α} : Finset (V ⊕ A)) := hall ▸ R.tree.mem_allOutCells.mpr hy_edge
            exact hx'0 (Finset.mem_singleton.mp hm ▸ hy0)
          rw [pVal_adj_inr_eq_f R.tree α hadj, hf1, hout_empty, Finset.sum_empty, add_zero]

/-- Converse to `pVal_eq_one_add_sum_outCells`: if every out-pair $(x, e)$ of `R` satisfies
$p(x, e) = 1 + \sum_{y \in Y(x, e)} \phi(x, y)(\delta_y - 2)$, then $f(\alpha) \in \{0, 1\}$ for
every arrow $\alpha \in \mathcal{A}$. -/
theorem f_mem_zero_one_of_pVal_formula (R : RootedTree V A)
    (h : ∀ (x : V ⊕ A) (e : Sym2 (V ⊕ A)), R.IsOutPair x e →
      R.tree.pVal x e =
        1 + ∑ y ∈ R.tree.outCells x e, R.tree.phi x y * ((R.tree.valency y : ℤ) - 2))
    (α : A) :
    R.tree.f α = 0 ∨ R.tree.f α = 1 := by
  classical
  let x := R.tree.arrowNeighbor α
  have hadj : R.tree.graph.Adj x (.inr α) := (R.tree.arrowNeighbor_adj α).symm
  have heq_edge : R.tree.arrowEdge α = s(x, .inr α) := by
    rw [R.tree.arrowEdge_def, Sym2.eq_swap]
  have hformula := h x s(x, .inr α) (heq_edge ▸ R.isOutPair_arrowNeighbor α)
  rw [pVal_adj_inr_eq_f R.tree α hadj] at hformula
  by_cases hf0 : R.tree.f α = 0
  · exact Or.inl hf0
  · right
    have hall := allOutCells_adj_inr R.tree α hadj
    have hout_empty : R.tree.outCells x s(x, .inr α) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      obtain ⟨hy0, hy_edge⟩ := R.tree.mem_outCells.mp hy
      have hm : y ∈ ({.inr α} : Finset (V ⊕ A)) := hall ▸ R.tree.mem_allOutCells.mpr hy_edge
      rw [Finset.mem_singleton] at hm
      subst hm
      exact hf0 (R.tree.mem_zeroArrows.mp (R.tree.isZeroCell_inr.mp hy0))
    rwa [hout_empty, Finset.sum_empty, add_zero] at hformula

/-- Equivalence between $f(\mathcal{A}) \subseteq \{0, 1\}$ and the out-pair directional sum
formula on a decorated rooted tree `R`. -/
theorem forall_pVal_eq_one_add_sum_outCells_iff (R : RootedTree V A) :
    (∀ (x : V ⊕ A) (e : Sym2 (V ⊕ A)), R.IsOutPair x e →
      R.tree.pVal x e =
        1 + ∑ y ∈ R.tree.outCells x e, R.tree.phi x y * ((R.tree.valency y : ℤ) - 2)) ↔
      ∀ α : A, R.tree.f α = 0 ∨ R.tree.f α = 1 :=
  ⟨R.f_mem_zero_one_of_pVal_formula, fun hf _ _ hout ↦ R.pVal_eq_one_add_sum_outCells hf hout⟩

end OutPairsAndPValFormula

end RootedTree


end Papers.arxiv_2409_11559
