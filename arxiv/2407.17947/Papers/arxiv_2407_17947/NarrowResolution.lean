module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Berkholz, Moritz Lichter, Harry
   Vinall-Smeeth, "Supercritical Size-Width Tree-Like Resolution Trade-Offs for Graph
   Isomorphism", arXiv:2407.17947, https://arxiv.org/abs/2407.17947. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import CslibFrontier.Logics.Propositional.Resolution.TreeLike
public import Papers.arxiv_2407_17947.ColoredGraph

/-!
# Graph Isomorphism CNF, Narrow Resolution, and the Narrow Prover–Delayer Game

This module formalizes Sections 2 and 3 (plus Appendix A) of `arXiv:2407.17947`:

- The graph isomorphism CNF formula `isoCNF G H : Cslib.Logic.PL.CNF (V × W)`, proving
  satisfiability iff `G` and `H` are isomorphic as colored graphs.
- Narrow resolution derivations (both DAG / bounded-depth `NarrowDerives` and tree-like
  `NarrowDerivation`), their size, depth, narrow width, simulation by plain resolution
  (`Cslib.Logic.PL.CNF.RefutableInWidth`), and embedding of plain tree-like resolution
  (`Cslib.Logic.PL.CNF.Derivation`).
- The `k`-narrow Prover–Delayer game (`ProverWins`, `DelayerHasStrategy`) and **Lemma 1
  (`lem: game`)**: every `k`-narrow tree-like refutation `π` of `ISO(G, H)` yields a
  `⌊log₂ |π|⌋`-point (hence `⌈log₂ |π|⌉`-point) Prover strategy in the `(k + 1)`-narrow game.
- **Theorem `thm: logic_equiv`**: the equivalence between `L_{k, r}`-equivalence, the `r`-round
  `k`-pebble game, and `(k - 1)`-narrow resolution refutation depth, together with sharp repairs
  and compiling counterexamples for the unrestricted narrow rule at edge-count depth.

## Main definitions

- `Papers.arxiv_2407_17947.isoCNF`: the graph isomorphism CNF formula `ISO(G, H)`.
- `Papers.arxiv_2407_17947.NarrowDerivation`, `Papers.arxiv_2407_17947.NarrowDerives`:
  tree-like and DAG narrow resolution derivations.
- `Papers.arxiv_2407_17947.ProverWins`, `Papers.arxiv_2407_17947.DelayerHasStrategy`:
  the `k`-narrow Prover–Delayer game.

## Main results

- `Papers.arxiv_2407_17947.isoCNF_satisfiable_iff_nonempty_iso`
- `Papers.arxiv_2407_17947.narrowDerives_to_refutableInWidth`
- `Papers.arxiv_2407_17947.proverWins_of_narrowDerivation` (Lemma `lem: game`)
- `Papers.arxiv_2407_17947.logic_equiv_pebble_to_narrow` and
  `Papers.arxiv_2407_17947.logic_equiv_colorNarrow` (Theorem `thm: logic_equiv`)
-/

public section

namespace Papers.arxiv_2407_17947

open Cslib.Logic.PL

/-! ### Graph isomorphism CNF formula `ISO(G, H)` -/

section IsoCNF

variable {V W : Type*}

/-- Two vertex-mapping pairs `(u, v)` and `(u', v')` are incompatible for an isomorphism
between `G` and `H` (violating functionality, injectivity, or edge preservation). -/
def PairIncompatible (G : ColoredGraph V) (H : ColoredGraph W) (p q : V × W) : Prop :=
  (p.1 = q.1 ∧ p.2 ≠ q.2) ∨
  (p.1 ≠ q.1 ∧ p.2 = q.2) ∨
  (p.1 ≠ q.1 ∧ (G.Adj p.1 q.1 ↔ ¬ H.Adj p.2 q.2))

/-- Characterization of `PairIncompatible`. -/
theorem pairIncompatible_iff {G : ColoredGraph V} {H : ColoredGraph W} {p q : V × W} :
    PairIncompatible G H p q ↔
      (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (p.1 ≠ q.1 ∧ p.2 = q.2) ∨
      (p.1 ≠ q.1 ∧ (G.Adj p.1 q.1 ↔ ¬ H.Adj p.2 q.2)) :=
  Iff.rfl

/-- Symmetry of `PairIncompatible`. -/
theorem PairIncompatible.symm {G : ColoredGraph V} {H : ColoredGraph W} {p q : V × W}
    (h : PairIncompatible G H p q) : PairIncompatible G H q p := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr (Or.inl ⟨h1.symm, h2.symm⟩)
  · refine Or.inr (Or.inr ⟨h1.symm, ?_⟩)
    rw [show G.Adj q.1 p.1 ↔ G.Adj p.1 q.1 from ⟨G.adj_symm, G.adj_symm⟩,
        show H.Adj q.2 p.2 ↔ H.Adj p.2 q.2 from ⟨H.adj_symm, H.adj_symm⟩]
    exact h2

/-- `PairIncompatible` is irreflexive. -/
theorem PairIncompatible.irrefl (G : ColoredGraph V) (H : ColoredGraph W) (p : V × W) :
    ¬ PairIncompatible G H p p := by
  rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h rfl

/-- The row color clause `⋁_{v ∈ χ_H⁻¹(χ_G(u))} x_{u, v}` for a vertex `u ∈ V`. -/
noncomputable def rowColorClause [Fintype W] (G : ColoredGraph V) (H : ColoredGraph W) (u : V) :
    Clause (V × W) :=
  (H.colorClass (G.color u)).toList.map fun v ↦ ((u, v), true)

/-- The column color clause `⋁_{u ∈ χ_G⁻¹(χ_H(v))} x_{u, v}` for a vertex `v ∈ W`. -/
noncomputable def colColorClause [Fintype V] (G : ColoredGraph V) (H : ColoredGraph W) (v : W) :
    Clause (V × W) :=
  (G.colorClass (H.color v)).toList.map fun u ↦ ((u, v), true)

/-- Predicate identifying color clauses of `ISO(G, H)`. -/
def IsColorClause [Fintype V] [Fintype W] (G : ColoredGraph V) (H : ColoredGraph W)
    (c : Clause (V × W)) : Prop :=
  (∃ u : V, c = rowColorClause G H u) ∨ (∃ v : W, c = colColorClause G H v)

/-- Characterization of `IsColorClause`. -/
theorem isColorClause_iff [Fintype V] [Fintype W] {G : ColoredGraph V} {H : ColoredGraph W}
    {c : Clause (V × W)} :
    IsColorClause G H c ↔
      (∃ u : V, c = rowColorClause G H u) ∨ (∃ v : W, c = colColorClause G H v) :=
  Iff.rfl

/-- All color clauses of `ISO(G, H)`. -/
noncomputable def colorClauses [Fintype V] [Fintype W] (G : ColoredGraph V) (H : ColoredGraph W) :
    CNF (V × W) :=
  (Finset.univ : Finset V).toList.map (rowColorClause G H) ++
  (Finset.univ : Finset W).toList.map (colColorClause G H)

/-- All binary negative (bijection and edge) clauses of `ISO(G, H)`. -/
noncomputable def binaryClauses [Fintype V] [Fintype W] (G : ColoredGraph V) (H : ColoredGraph W) :
    CNF (V × W) :=
  let _ : DecidableRel (PairIncompatible G H) := Classical.decRel _
  (((Finset.univ : Finset (V × W)) ×ˢ (Finset.univ : Finset (V × W))).filter
    fun pq ↦ PairIncompatible G H pq.1 pq.2).toList.map
    fun pq ↦ [(pq.1, false), (pq.2, false)]

/-- The graph isomorphism CNF formula `ISO(G, H)` (Section 3 of `arXiv:2407.17947`). -/
noncomputable def isoCNF [Fintype V] [Fintype W] (G : ColoredGraph V) (H : ColoredGraph W) :
    CNF (V × W) :=
  colorClauses G H ++ binaryClauses G H

/-- Membership characterization for `rowColorClause`. -/
theorem mem_rowColorClause [Fintype W] (G : ColoredGraph V) (H : ColoredGraph W) (u : V)
    {l : Literal (V × W)} :
    l ∈ rowColorClause G H u ↔ ∃ v : W, H.color v = G.color u ∧ l = ((u, v), true) := by
  simp only [rowColorClause, List.mem_map, Finset.mem_toList, ColoredGraph.mem_colorClass]
  exact ⟨fun ⟨v, hv, hl⟩ ↦ ⟨v, hv, hl.symm⟩, fun ⟨v, hv, hl⟩ ↦ ⟨v, hv, hl.symm⟩⟩

/-- Membership characterization for `colColorClause`. -/
theorem mem_colColorClause [Fintype V] (G : ColoredGraph V) (H : ColoredGraph W) (v : W)
    {l : Literal (V × W)} :
    l ∈ colColorClause G H v ↔ ∃ u : V, G.color u = H.color v ∧ l = ((u, v), true) := by
  simp only [colColorClause, List.mem_map, Finset.mem_toList, ColoredGraph.mem_colorClass]
  exact ⟨fun ⟨u, hu, hl⟩ ↦ ⟨u, hu, hl.symm⟩, fun ⟨u, hu, hl⟩ ↦ ⟨u, hu, hl.symm⟩⟩

/-- Membership in `colorClauses` is equivalent to `IsColorClause`. -/
theorem mem_colorClauses_iff [Fintype V] [Fintype W] (G : ColoredGraph V) (H : ColoredGraph W)
    {c : Clause (V × W)} :
    c ∈ colorClauses G H ↔ IsColorClause G H c := by
  simp only [colorClauses, IsColorClause, List.mem_append, List.mem_map, Finset.mem_toList,
    Finset.mem_univ, true_and]
  constructor
  · rintro (⟨u, rfl⟩ | ⟨v, rfl⟩)
    · exact Or.inl ⟨u, rfl⟩
    · exact Or.inr ⟨v, rfl⟩
  · rintro (⟨u, rfl⟩ | ⟨v, rfl⟩)
    · exact Or.inl ⟨u, rfl⟩
    · exact Or.inr ⟨v, rfl⟩

/-- Membership characterization for `binaryClauses`. -/
theorem mem_binaryClauses_iff [Fintype V] [Fintype W] (G : ColoredGraph V) (H : ColoredGraph W)
    {c : Clause (V × W)} :
    c ∈ binaryClauses G H ↔
      ∃ p q : V × W, PairIncompatible G H p q ∧ c = [(p, false), (q, false)] := by
  simp only [binaryClauses, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_product, Finset.mem_univ, true_and]
  exact ⟨fun ⟨⟨p, q⟩, h, hc⟩ ↦ ⟨p, q, h, hc.symm⟩, fun ⟨p, q, h, hc⟩ ↦ ⟨(p, q), h, hc.symm⟩⟩

/-- Membership characterization for `isoCNF`. -/
theorem mem_isoCNF_iff [Fintype V] [Fintype W] (G : ColoredGraph V) (H : ColoredGraph W)
    {c : Clause (V × W)} :
    c ∈ isoCNF G H ↔
      IsColorClause G H c ∨
      ∃ p q : V × W, PairIncompatible G H p q ∧ c = [(p, false), (q, false)] := by
  rw [isoCNF, List.mem_append, mem_colorClauses_iff, mem_binaryClauses_iff]

/-- Every literal of a color clause is positive. -/
theorem isColorClause_pos [Fintype V] [Fintype W] {G : ColoredGraph V} {H : ColoredGraph W}
    {c : Clause (V × W)} (hc : IsColorClause G H c) {l : Literal (V × W)} (hl : l ∈ c) :
    l.2 = true := by
  rcases hc with ⟨u, rfl⟩ | ⟨v, rfl⟩
  · obtain ⟨_, _, rfl⟩ := (mem_rowColorClause G H u).1 hl; rfl
  · obtain ⟨_, _, rfl⟩ := (mem_colColorClause G H v).1 hl; rfl

/-- A clause containing a negative literal is not a color clause. -/
theorem not_isColorClause_of_neg_mem [Fintype V] [Fintype W] {G : ColoredGraph V}
    {H : ColoredGraph W} {c : Clause (V × W)} {x : V × W} (hx : (x, false) ∈ c) :
    ¬ IsColorClause G H c := by
  intro hc
  have := isColorClause_pos hc hx
  exact Bool.false_ne_true this

/-- Every color clause has width at most `max G.colorClassSize H.colorClassSize`. -/
theorem width_le_of_isColorClause [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : ColoredGraph V} {H : ColoredGraph W} {c : Clause (V × W)} (hc : IsColorClause G H c) :
    c.width ≤ max G.colorClassSize H.colorClassSize := by
  rcases hc with ⟨u, rfl⟩ | ⟨v, rfl⟩
  · calc (rowColorClause G H u).width
        ≤ (rowColorClause G H u).length := List.toFinset_card_le _
      _ = (H.colorClass (G.color u)).card := by simp [rowColorClause]
      _ ≤ H.colorClassSize := H.card_colorClass_le_colorClassSize _
      _ ≤ max G.colorClassSize H.colorClassSize := le_max_right _ _
  · calc (colColorClause G H v).width
        ≤ (colColorClause G H v).length := List.toFinset_card_le _
      _ = (G.colorClass (H.color v)).card := by simp [colColorClause]
      _ ≤ G.colorClassSize := G.card_colorClass_le_colorClassSize _
      _ ≤ max G.colorClassSize H.colorClassSize := le_max_left _ _

/-- Every clause of `isoCNF G H` has width at most
`max (max G.colorClassSize H.colorClassSize) 2`. -/
theorem width_le_of_mem_isoCNF [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : ColoredGraph V} {H : ColoredGraph W} {c : Clause (V × W)} (hc : c ∈ isoCNF G H) :
    c.width ≤ max (max G.colorClassSize H.colorClassSize) 2 := by
  rcases (mem_isoCNF_iff G H).1 hc with hcol | ⟨p, q, _, rfl⟩
  · exact (width_le_of_isColorClause hcol).trans (le_max_left _ _)
  · calc Clause.width [(p, false), (q, false)]
        ≤ [(p, false), (q, false)].length := List.toFinset_card_le _
      _ = 2 := rfl
      _ ≤ max (max G.colorClassSize H.colorClassSize) 2 := le_max_right _ _

/-- If two distinct color clauses contain variables `p` and `q`, they share at most one literal. -/
theorem card_inter_le_one_of_isColorClause [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : ColoredGraph V} {H : ColoredGraph W}
    {c₁ c₂ : Clause (V × W)} (hc₁ : IsColorClause G H c₁) (hc₂ : IsColorClause G H c₂)
    (hne : c₁ ≠ c₂) : (c₁.toFinset ∩ c₂.toFinset).card ≤ 1 := by
  apply Finset.card_le_one.2
  intro l₁ hl₁ l₂ hl₂
  simp only [Finset.mem_inter, List.mem_toFinset] at hl₁ hl₂
  rcases hc₁ with ⟨u₁, rfl⟩ | ⟨v₁, rfl⟩ <;> rcases hc₂ with ⟨u₂, rfl⟩ | ⟨v₂, rfl⟩
  · obtain ⟨w₁, _, rfl⟩ := (mem_rowColorClause G H u₁).1 hl₁.1
    obtain ⟨w₁', _, h1⟩ := (mem_rowColorClause G H u₂).1 hl₁.2
    simp only [Prod.mk.injEq] at h1
    exact absurd (congrArg (rowColorClause G H) h1.1.1) hne
  · obtain ⟨w₁, _, rfl⟩ := (mem_rowColorClause G H u₁).1 hl₁.1
    obtain ⟨u₁', _, h1⟩ := (mem_colColorClause G H v₂).1 hl₁.2
    obtain ⟨w₂, _, rfl⟩ := (mem_rowColorClause G H u₁).1 hl₂.1
    obtain ⟨u₂', _, h2⟩ := (mem_colColorClause G H v₂).1 hl₂.2
    simp only [Prod.mk.injEq] at h1 h2
    rw [h1.1.2, h2.1.2]
  · obtain ⟨u₁', _, rfl⟩ := (mem_colColorClause G H v₁).1 hl₁.1
    obtain ⟨w₁, _, h1⟩ := (mem_rowColorClause G H u₂).1 hl₁.2
    obtain ⟨u₂', _, rfl⟩ := (mem_colColorClause G H v₁).1 hl₂.1
    obtain ⟨w₂, _, h2⟩ := (mem_rowColorClause G H u₂).1 hl₂.2
    simp only [Prod.mk.injEq] at h1 h2
    rw [h1.1.1, h2.1.1]
  · obtain ⟨u₁', _, rfl⟩ := (mem_colColorClause G H v₁).1 hl₁.1
    obtain ⟨u₁'', _, h1⟩ := (mem_colColorClause G H v₂).1 hl₁.2
    simp only [Prod.mk.injEq] at h1
    exact absurd (congrArg (colColorClause G H) h1.1.2) hne

/-- `ISO(G, H)` is satisfiable if and only if `G` and `H` are isomorphic colored graphs. -/
theorem isoCNF_satisfiable_iff_nonempty_iso [Fintype V] [Fintype W]
    (G : ColoredGraph V) (H : ColoredGraph W) :
    (isoCNF G H).Satisfiable ↔ Nonempty (ColoredGraph.Iso G H) := by
  classical
  constructor
  · rintro ⟨σ, hσ⟩
    rw [CNF.eval_eq_true_iff] at hσ
    have hrow : ∀ u : V, ∃ v : W, H.color v = G.color u ∧ σ (u, v) = true := by
      intro u
      have hc := hσ _ ((mem_isoCNF_iff G H).2 (Or.inl (Or.inl ⟨u, rfl⟩)))
      obtain ⟨l, hl, hval⟩ := (Clause.eval_eq_true_iff σ _).1 hc
      obtain ⟨v, hcol, rfl⟩ := (mem_rowColorClause G H u).1 hl
      exact ⟨v, hcol, hval⟩
    have hcol : ∀ v : W, ∃ u : V, G.color u = H.color v ∧ σ (u, v) = true := by
      intro v
      have hc := hσ _ ((mem_isoCNF_iff G H).2 (Or.inl (Or.inr ⟨v, rfl⟩)))
      obtain ⟨l, hl, hval⟩ := (Clause.eval_eq_true_iff σ _).1 hc
      obtain ⟨u, hcol', rfl⟩ := (mem_colColorClause G H v).1 hl
      exact ⟨u, hcol', hval⟩
    have hcompat : ∀ p q, σ p = true → σ q = true → ¬ PairIncompatible G H p q := by
      intro p q hp hq hinc
      have hc := hσ _ ((mem_isoCNF_iff G H).2 (Or.inr ⟨p, q, hinc, rfl⟩))
      obtain ⟨l, hl, hval⟩ := (Clause.eval_eq_true_iff σ _).1 hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> simp_all
    choose f hfcol hfσ using hrow
    choose g hgcol hgσ using hcol
    have hgf : ∀ u, g (f u) = u := by
      intro u
      by_contra hne
      exact hcompat (g (f u), f u) (u, f u) (hgσ (f u)) (hfσ u) (Or.inr (Or.inl ⟨hne, rfl⟩))
    have hfg : ∀ v, f (g v) = v := by
      intro v
      by_contra hne
      exact hcompat (g v, f (g v)) (g v, v) (hfσ (g v)) (hgσ v) (Or.inl ⟨rfl, hne⟩)
    refine ⟨⟨⟨f, g, hgf, hfg⟩, ?_, hfcol⟩⟩
    intro u₁ u₂
    by_cases h12 : u₁ = u₂
    · subst h12; simp [ColoredGraph.adj_irrefl]
    · by_contra hiff
      have hinc : PairIncompatible G H (u₁, f u₁) (u₂, f u₂) := by
        refine Or.inr (Or.inr ⟨h12, ?_⟩)
        tauto
      exact hcompat _ _ (hfσ u₁) (hfσ u₂) hinc
  · rintro ⟨e⟩
    refine ⟨fun p ↦ decide (e.toEquiv p.1 = p.2), (CNF.eval_eq_true_iff _ _).2 fun c hc ↦ ?_⟩
    rw [Clause.eval_eq_true_iff]
    rcases (mem_isoCNF_iff G H).1 hc with (⟨u, rfl⟩ | ⟨v, rfl⟩) | ⟨p, q, hinc, rfl⟩
    · refine ⟨((u, e.toEquiv u), true), (mem_rowColorClause G H u).2 ⟨e.toEquiv u,
        e.map_color' u, rfl⟩, by simp⟩
    · refine ⟨((e.toEquiv.symm v, v), true), (mem_colColorClause G H v).2 ⟨e.toEquiv.symm v,
        by simpa using (e.map_color' (e.toEquiv.symm v)).symm, rfl⟩, by simp⟩
    · by_cases hp : e.toEquiv p.1 = p.2
      · refine ⟨(q, false), by simp, ?_⟩
        simp only [decide_eq_false_iff_not]
        intro hq
        rcases hinc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h2 (hp.symm.trans (by rw [h1, hq]))
        · exact h1 (e.toEquiv.injective (hp.trans (h2.trans hq.symm)))
        · have hadj := e.map_adj_iff' (u := p.1) (v := q.1)
          rw [hp, hq] at hadj
          tauto
      · exact ⟨(p, false), by simp, by simp [hp]⟩

end IsoCNF

/-! ### Narrow resolution derivations (tree-like and DAG) -/

section NarrowResolution

variable {V : Type*} [DecidableEq V]

/-- The conclusion of a narrow resolution step: retain the unresolved literals of the axiom `ax`
together with all literals of each premise `prems l hl` other than `l.negate`. -/
def narrowResolvent (ax : Clause V) (ls : List (Literal V))
    (prems : ∀ l ∈ ls, Clause V) : Clause V :=
  ax.filter (fun x ↦ decide (x ∉ ls)) ++
    (ls.attach.flatMap fun ⟨l, hl⟩ ↦ (prems l hl).filter (· ≠ l.negate))

/-- Membership characterization for `narrowResolvent`. -/
theorem mem_narrowResolvent {ax : Clause V} {ls : List (Literal V)}
    {prems : ∀ l ∈ ls, Clause V} {x : Literal V} :
    x ∈ narrowResolvent ax ls prems ↔
      (x ∈ ax ∧ x ∉ ls) ∨ (∃ l, ∃ hl : l ∈ ls, x ∈ prems l hl ∧ x ≠ l.negate) := by
  simp only [narrowResolvent, List.mem_append, List.mem_filter, decide_eq_true_eq,
    List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]

/-- Tree-like narrow resolution derivation of a clause `c` from a CNF formula `φ`
(Section 2, Definition of Narrow Resolution, `arXiv:2407.17947`). -/
inductive NarrowDerivation (φ : CNF V) : Clause V → Type _
  /-- Axiom rule: any clause in `φ`. -/
  | axiom_ {c : Clause V} (hc : c ∈ φ) : NarrowDerivation φ c
  /-- Binary resolution rule on variable `v`. -/
  | res {c₁ c₂ : Clause V} (v : V)
      (d₁ : NarrowDerivation φ c₁) (d₂ : NarrowDerivation φ c₂)
      (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂) :
      NarrowDerivation φ (c₁.resolvent c₂ v)
  /-- Narrow resolution rule resolving an axiom `ax ∈ φ` on a nonempty list of distinct literals
  `ls ⊆ ax` against premises `prems l hl` containing `l.negate`. -/
  | narrow {ax : Clause V} (hax : ax ∈ φ) (ls : List (Literal V))
      (hne : ls ≠ []) (hnodup : ls.Nodup) (hsub : ∀ l ∈ ls, l ∈ ax)
      (prems : ∀ l ∈ ls, Clause V)
      (dprems : ∀ l (hl : l ∈ ls), NarrowDerivation φ (prems l hl))
      (hneg : ∀ l (hl : l ∈ ls), l.negate ∈ prems l hl) :
      NarrowDerivation φ (narrowResolvent ax ls prems)

namespace NarrowDerivation

/-- Number of vertices `|π|` in a tree-like narrow resolution derivation.
In a `narrow` step, the axiom leaf `ax` contributes `1` vertex in addition to the derived node
and the premise subtrees, matching the DAG/tree definition in Section 2. -/
def size {φ : CNF V} : {c : Clause V} → NarrowDerivation φ c → ℕ
  | _, axiom_ _ => 1
  | _, res _ d₁ d₂ _ _ => 1 + d₁.size + d₂.size
  | _, narrow _ ls _ _ _ _ dprems _ =>
      2 + (ls.attach.map fun ⟨l, hl⟩ ↦ (dprems l hl).size).sum

/-- Size of a binary resolution step. -/
theorem size_res {φ : CNF V} {c₁ c₂ : Clause V} (v : V)
    (d₁ : NarrowDerivation φ c₁) (d₂ : NarrowDerivation φ c₂)
    (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂) :
    (NarrowDerivation.res v d₁ d₂ hv₁ hv₂).size = 1 + d₁.size + d₂.size := by
  rw [size]

/-- Size of a narrow resolution step. -/
theorem size_narrow {φ : CNF V} {ax : Clause V} (hax : ax ∈ φ) (ls : List (Literal V))
    (hne : ls ≠ []) (hnodup : ls.Nodup) (hsub : ∀ l ∈ ls, l ∈ ax)
    (prems : ∀ l ∈ ls, Clause V) (dprems : ∀ l (hl : l ∈ ls), NarrowDerivation φ (prems l hl))
    (hneg : ∀ l (hl : l ∈ ls), l.negate ∈ prems l hl) :
    (NarrowDerivation.narrow hax ls hne hnodup hsub prems dprems hneg).size =
      2 + (ls.attach.map fun ⟨l, hl⟩ ↦ (dprems l hl).size).sum := by
  rw [size]

/-- Every tree-like narrow derivation has positive size. -/
theorem size_pos {φ : CNF V} : {c : Clause V} → (d : NarrowDerivation φ c) → 0 < d.size
  | _, axiom_ _ => Nat.one_pos
  | _, res .. => by simp [size]
  | _, narrow .. => by simp [size]

/-- Length of the longest directed path from root to leaf in a tree-like narrow derivation. -/
def depth {φ : CNF V} : {c : Clause V} → NarrowDerivation φ c → ℕ
  | _, axiom_ _ => 0
  | _, res _ d₁ d₂ _ _ => 1 + max d₁.depth d₂.depth
  | _, narrow _ ls _ _ _ _ dprems _ =>
      1 + (ls.attach.map fun ⟨l, hl⟩ ↦ (dprems l hl).depth).foldr max 0

/-- Narrow width `w*(π)`: maximum width over all non-axiom clauses in `π`. -/
def narrowWidth {φ : CNF V} : {c : Clause V} → NarrowDerivation φ c → ℕ
  | _, axiom_ _ => 0
  | _, res (c₁ := c₁) (c₂ := c₂) v d₁ d₂ _ _ =>
      max (c₁.resolvent c₂ v).width (max d₁.narrowWidth d₂.narrowWidth)
  | _, narrow (ax := ax) _ ls _ _ _ prems dprems _ =>
      max (narrowResolvent ax ls prems).width
        ((ls.attach.map fun ⟨l, hl⟩ ↦ (dprems l hl).narrowWidth).foldr max 0)

/-- Narrow width of a binary resolution step. -/
theorem narrowWidth_res {φ : CNF V} {c₁ c₂ : Clause V} (v : V)
    (d₁ : NarrowDerivation φ c₁) (d₂ : NarrowDerivation φ c₂)
    (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂) :
    (NarrowDerivation.res v d₁ d₂ hv₁ hv₂).narrowWidth =
      max (c₁.resolvent c₂ v).width (max d₁.narrowWidth d₂.narrowWidth) := by
  rw [narrowWidth]

/-- Narrow width of a narrow resolution step. -/
theorem narrowWidth_narrow {φ : CNF V} {ax : Clause V} (hax : ax ∈ φ) (ls : List (Literal V))
    (hne : ls ≠ []) (hnodup : ls.Nodup) (hsub : ∀ l ∈ ls, l ∈ ax)
    (prems : ∀ l ∈ ls, Clause V) (dprems : ∀ l (hl : l ∈ ls), NarrowDerivation φ (prems l hl))
    (hneg : ∀ l (hl : l ∈ ls), l.negate ∈ prems l hl) :
    (NarrowDerivation.narrow hax ls hne hnodup hsub prems dprems hneg).narrowWidth =
      max (narrowResolvent ax ls prems).width
        ((ls.attach.map fun ⟨l, hl⟩ ↦ (dprems l hl).narrowWidth).foldr max 0) := by
  rw [narrowWidth]

/-- Width `w(π)`: maximum width over all clauses (including axioms) in `π`. -/
def width {φ : CNF V} : {c : Clause V} → NarrowDerivation φ c → ℕ
  | c, axiom_ _ => c.width
  | _, res (c₁ := c₁) (c₂ := c₂) v d₁ d₂ _ _ =>
      max (c₁.resolvent c₂ v).width (max d₁.width d₂.width)
  | _, narrow (ax := ax) _ ls _ _ _ prems dprems _ =>
      max (max (narrowResolvent ax ls prems).width ax.width)
        ((ls.attach.map fun ⟨l, hl⟩ ↦ (dprems l hl).width).foldr max 0)

/-- Every plain tree-like resolution derivation (`Cslib.Logic.PL.CNF.Derivation`) embeds into a
tree-like narrow resolution derivation with identical size and narrow width at most its width. -/
def ofPlain {φ : CNF V} : {c : Clause V} → φ.Derivation c → NarrowDerivation φ c
  | _, .mem hc => .axiom_ hc
  | _, .resolvent v d₁ d₂ hv₁ hv₂ => .res v (ofPlain d₁) (ofPlain d₂) hv₁ hv₂

/-- The embedding `ofPlain` preserves tree size exactly. -/
theorem size_ofPlain {φ : CNF V} :
    {c : Clause V} → (d : φ.Derivation c) → (ofPlain d).size = d.size
  | _, .mem _ => rfl
  | _, .resolvent _ d₁ d₂ _ _ => by
      simp only [ofPlain, size, CNF.Derivation.size_resolvent, size_ofPlain d₁, size_ofPlain d₂]
      omega

/-- Width of a plain tree-like resolution derivation (`Cslib.Logic.PL.CNF.Derivation`). -/
def plainWidth {φ : CNF V} : {c : Clause V} → φ.Derivation c → ℕ
  | c, .mem _ => c.width
  | _, .resolvent (c₁ := c₁) (c₂ := c₂) v d₁ d₂ _ _ =>
      max (c₁.resolvent c₂ v).width (max (plainWidth d₁) (plainWidth d₂))

/-- The narrow width of `ofPlain d` is at most the width of `d`. -/
theorem narrowWidth_ofPlain_le {φ : CNF V} :
    {c : Clause V} → (d : φ.Derivation c) → (ofPlain d).narrowWidth ≤ plainWidth d
  | _, .mem _ => Nat.zero_le _
  | _, .resolvent _ d₁ d₂ _ _ => by
      simp only [ofPlain, narrowWidth, plainWidth]
      exact max_le_max le_rfl (max_le_max (narrowWidth_ofPlain_le d₁) (narrowWidth_ofPlain_le d₂))

end NarrowDerivation

/-- Existence of a `k`-narrow resolution derivation of `c` from `φ` of depth at most `d`
(equivalent to DAG narrow resolution of narrow width `≤ k` and depth `≤ d`).
When `colorOnly` is `true`, the narrow rule is restricted to clauses satisfying `isWide`. -/
inductive NarrowDerives (φ : CNF V) (isWide : Clause V → Prop) (k : ℕ) :
    ℕ → Clause V → Prop
  /-- Axiom rule (depth `0`, exempt from the narrow width bound). -/
  | axiom_ {d : ℕ} {c : Clause V} (hc : c ∈ φ) : NarrowDerives φ isWide k d c
  /-- Resolution rule with conclusion of width at most `k`. -/
  | res {d : ℕ} {c₁ c₂ : Clause V} (v : V)
      (h₁ : NarrowDerives φ isWide k d c₁) (h₂ : NarrowDerives φ isWide k d c₂)
      (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂)
      (hw : (c₁.resolvent c₂ v).width ≤ k) :
      NarrowDerives φ isWide k (d + 1) (c₁.resolvent c₂ v)
  /-- Narrow resolution rule on a wide axiom `ax ∈ φ` with conclusion of width at most `k`. -/
  | narrow {d : ℕ} {ax : Clause V} (hax : ax ∈ φ) (hwide : isWide ax)
      (ls : List (Literal V)) (hne : ls ≠ []) (hnodup : ls.Nodup) (hsub : ∀ l ∈ ls, l ∈ ax)
      (prems : ∀ l ∈ ls, Clause V)
      (hprems : ∀ l (hl : l ∈ ls), NarrowDerives φ isWide k d (prems l hl))
      (hneg : ∀ l (hl : l ∈ ls), l.negate ∈ prems l hl)
      (hw : (narrowResolvent ax ls prems).width ≤ k) :
      NarrowDerives φ isWide k (d + 1) (narrowResolvent ax ls prems)

/-- Monotonicity of `NarrowDerives` in depth. -/
theorem NarrowDerives.mono_depth {φ : CNF V} {isWide : Clause V → Prop} {k d₁ d₂ : ℕ}
    {c : Clause V} (h : NarrowDerives φ isWide k d₁ c) (hd : d₁ ≤ d₂) :
    NarrowDerives φ isWide k d₂ c := by
  induction h generalizing d₂ with
  | axiom_ hc => exact .axiom_ hc
  | res v _ _ hv₁ hv₂ hw ih₁ ih₂ =>
    obtain ⟨d₂', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d₂ by omega)
    exact .res v (ih₁ (by omega)) (ih₂ (by omega)) hv₁ hv₂ hw
  | narrow hax hwide ls hne hnodup hsub prems _ hneg hw ih =>
    obtain ⟨d₂', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d₂ by omega)
    exact .narrow hax hwide ls hne hnodup hsub prems (fun l hl ↦ ih l hl (by omega)) hneg hw

/-- Monotonicity of `NarrowDerives` in narrow width. -/
theorem NarrowDerives.mono_width {φ : CNF V} {isWide : Clause V → Prop} {k₁ k₂ d : ℕ}
    {c : Clause V} (h : NarrowDerives φ isWide k₁ d c) (hk : k₁ ≤ k₂) :
    NarrowDerives φ isWide k₂ d c := by
  induction h with
  | axiom_ hc => exact .axiom_ hc
  | res v _ _ hv₁ hv₂ hw ih₁ ih₂ => exact .res v ih₁ ih₂ hv₁ hv₂ (hw.trans hk)
  | narrow hax hwide ls hne hnodup hsub prems _ hneg hw ih =>
    exact .narrow hax hwide ls hne hnodup hsub prems ih hneg (hw.trans hk)

/-- Monotonicity of `NarrowDerives` in the wide-axiom predicate. -/
theorem NarrowDerives.mono_wide {φ : CNF V} {P Q : Clause V → Prop} {k d : ℕ} {c : Clause V}
    (h : NarrowDerives φ P k d c) (hPQ : ∀ ax, P ax → Q ax) :
    NarrowDerives φ Q k d c := by
  induction h with
  | axiom_ hc => exact .axiom_ hc
  | res v _ _ hv₁ hv₂ hw ih₁ ih₂ => exact .res v ih₁ ih₂ hv₁ hv₂ hw
  | narrow hax hwide ls hne hnodup hsub prems _ hneg hw ih =>
    exact .narrow hax (hPQ _ hwide) ls hne hnodup hsub prems ih hneg hw

/-- Helper: resolve a clause `cur` against a list of premises `ls`, maintaining a subclause of
`target ∪ ls` of width at most `k + b`. -/
private theorem fold_narrow_to_plain {φ : CNF V} {k b : ℕ} {target : Clause V}
    (htarget : target.width ≤ k) :
    ∀ (ls : List (Literal V)) (prems : ∀ l ∈ ls, Clause V),
      ls.toFinset.card ≤ b →
      (∀ l (hl : l ∈ ls), ∃ ps, φ.IsProof ps ∧
        ∃ p ∈ ps, (∀ x ∈ p, x ∈ prems l hl) ∧ ∀ c ∈ ps, c.width ≤ k + b) →
      (∀ l (hl : l ∈ ls), ∀ x ∈ prems l hl, x ≠ l.negate → x ∈ target) →
      ∀ (cur : Clause V) (ps₀ : List (Clause V)),
        φ.IsProof ps₀ → cur ∈ ps₀ →
        (∀ c ∈ ps₀, c.width ≤ k + b) →
        (∀ x ∈ cur, x ∈ target ∨ x ∈ ls) →
        ∃ ps, φ.IsProof ps ∧ ∃ c' ∈ ps, (∀ x ∈ c', x ∈ target) ∧ ∀ c ∈ ps, c.width ≤ k + b
  | [], _, _, _, _, cur, ps₀, hps₀, hcur, hw₀, hsub =>
    ⟨ps₀, hps₀, cur, hcur, fun x hx ↦ (hsub x hx).resolve_right (List.not_mem_nil), hw₀⟩
  | l :: rest, prems, hcard, hprems, hres, cur, ps₀, hps₀, hcur, hw₀, hsub => by
    have hrest_card : rest.toFinset.card ≤ b :=
      (Finset.card_le_card fun x hx ↦ by
        simp only [List.mem_toFinset, List.mem_cons] at hx ⊢; exact Or.inr hx).trans hcard
    by_cases hlcur : l ∈ cur
    · obtain ⟨ps₁, hps₁, p, hp_mem, hp_sub, hwp₁⟩ := hprems l List.mem_cons_self
      by_cases hnegp : l.negate ∈ p
      · -- Resolve `cur` and `p` on `l.1`
        rcases l with ⟨v, pol⟩
        let newC : Clause V :=
          match pol with
          | true => cur.resolvent p v
          | false => p.resolvent cur v
        have hnew_sub : ∀ x ∈ newC, x ∈ target ∨ x ∈ rest := by
          intro x hx
          cases pol with
          | true =>
            simp only [newC, Clause.mem_resolvent] at hx
            rcases hx with ⟨hxcur, hne⟩ | ⟨hxp, hne⟩
            · rcases hsub x hxcur with ht | hr
              · exact Or.inl ht
              · rcases List.mem_cons.1 hr with rfl | hrest
                · exact absurd rfl hne
                · exact Or.inr hrest
            · exact Or.inl (hres (v, true) List.mem_cons_self x (hp_sub x hxp)
                (by simpa [Std.Sat.Literal.negate] using hne))
          | false =>
            simp only [newC, Clause.mem_resolvent] at hx
            rcases hx with ⟨hxp, hne⟩ | ⟨hxcur, hne⟩
            · exact Or.inl (hres (v, false) List.mem_cons_self x (hp_sub x hxp)
                (by simpa [Std.Sat.Literal.negate] using hne))
            · rcases hsub x hxcur with ht | hr
              · exact Or.inl ht
              · rcases List.mem_cons.1 hr with rfl | hrest
                · exact absurd rfl hne
                · exact Or.inr hrest
        have hnew_w : newC.width ≤ k + b := by
          have hsubF : newC.toFinset ⊆ target.toFinset ∪ rest.toFinset := by
            intro x hx
            rw [List.mem_toFinset] at hx
            simp only [Finset.mem_union, List.mem_toFinset]
            exact hnew_sub x hx
          calc newC.width
              ≤ (target.toFinset ∪ rest.toFinset).card := Finset.card_le_card hsubF
            _ ≤ target.toFinset.card + rest.toFinset.card := Finset.card_union_le _ _
            _ ≤ k + b := Nat.add_le_add htarget hrest_card
        have hps_new : φ.IsProof (newC :: (ps₀ ++ ps₁)) := by
          cases pol with
          | true =>
            exact (hps₀.append hps₁).resolvent v (List.mem_append_left _ hcur)
              (List.mem_append_right _ hp_mem) hlcur (by simpa [Std.Sat.Literal.negate] using hnegp)
          | false =>
            exact (hps₀.append hps₁).resolvent v (List.mem_append_right _ hp_mem)
              (List.mem_append_left _ hcur) (by simpa [Std.Sat.Literal.negate] using hnegp) hlcur
        have hw_new : ∀ c ∈ newC :: (ps₀ ++ ps₁), c.width ≤ k + b := by
          intro c hc
          rcases List.mem_cons.1 hc with rfl | hc
          · exact hnew_w
          · rcases List.mem_append.1 hc with hc | hc
            · exact hw₀ c hc
            · exact hwp₁ c hc
        exact fold_narrow_to_plain htarget rest
          (fun l' hl' ↦ prems l' (List.mem_cons_of_mem _ hl'))
          hrest_card
          (fun l' hl' ↦ hprems l' (List.mem_cons_of_mem _ hl'))
          (fun l' hl' ↦ hres l' (List.mem_cons_of_mem _ hl'))
          newC (newC :: (ps₀ ++ ps₁)) hps_new List.mem_cons_self hw_new hnew_sub
      · -- `p` already omits `l.negate`, so `p ⊆ target`!
        exact ⟨ps₁, hps₁, p, hp_mem,
          fun x hxp ↦ hres l List.mem_cons_self x (hp_sub x hxp) (fun heq ↦ hnegp (heq ▸ hxp)),
          hwp₁⟩
    · -- `cur` already omits `l`
      have hsub' : ∀ x ∈ cur, x ∈ target ∨ x ∈ rest := fun x hx ↦ by
        rcases hsub x hx with ht | hr
        · exact Or.inl ht
        · rcases List.mem_cons.1 hr with rfl | hrest
          · exact absurd hx hlcur
          · exact Or.inr hrest
      exact fold_narrow_to_plain htarget rest
        (fun l' hl' ↦ prems l' (List.mem_cons_of_mem _ hl'))
        hrest_card
        (fun l' hl' ↦ hprems l' (List.mem_cons_of_mem _ hl'))
        (fun l' hl' ↦ hres l' (List.mem_cons_of_mem _ hl'))
        cur ps₀ hps₀ hcur hw₀ hsub'

/-- **Simulating narrow resolution by plain resolution** (`arXiv:2407.17947`, Section 7):
if every clause of `φ` has width at most `b`, then every `k`-narrow resolution derivation of `c`
yields a plain resolution derivation of a subclause of `c` in width at most `k + b`. -/
theorem narrowDerives_to_plain_subclause {φ : CNF V} {isWide : Clause V → Prop} {k b d : ℕ}
    (hb : ∀ ax ∈ φ, ax.width ≤ b) {c : Clause V} (h : NarrowDerives φ isWide k d c) :
    ∃ ps, φ.IsProof ps ∧ ∃ c' ∈ ps, (∀ x ∈ c', x ∈ c) ∧ ∀ cl ∈ ps, cl.width ≤ k + b := by
  induction h with
  | axiom_ hc =>
    exact ⟨[_], CNF.IsProof.nil.mem hc, _, List.mem_singleton_self _, fun _ hx ↦ hx,
      fun cl hcl ↦ (List.mem_singleton.1 hcl ▸ hb _ hc).trans (Nat.le_add_left b k)⟩
  | @res _ c₁ c₂ v _ _ _ _ hw ih₁ ih₂ =>
    obtain ⟨ps₁, hps₁, c₁', hc₁', hsub₁, hw₁⟩ := ih₁
    obtain ⟨ps₂, hps₂, c₂', hc₂', hsub₂, hw₂⟩ := ih₂
    by_cases hv₁' : (v, true) ∈ c₁'
    · by_cases hv₂' : (v, false) ∈ c₂'
      · refine ⟨c₁'.resolvent c₂' v :: (ps₁ ++ ps₂),
          (hps₁.append hps₂).resolvent v (List.mem_append_left _ hc₁')
            (List.mem_append_right _ hc₂') hv₁' hv₂',
          c₁'.resolvent c₂' v, List.mem_cons_self,
          Clause.resolvent_subset_resolvent hsub₁ hsub₂, ?_⟩
        intro cl hcl
        rcases List.mem_cons.1 hcl with rfl | hcl
        · exact ((Clause.width_le_width
            (Clause.resolvent_subset_resolvent hsub₁ hsub₂)).trans hw).trans (Nat.le_add_right k b)
        · exact (List.mem_append.1 hcl).elim (hw₁ cl) (hw₂ cl)
      · exact ⟨ps₂, hps₂, c₂', hc₂', Clause.subset_resolvent_right hsub₂ hv₂', hw₂⟩
    · exact ⟨ps₁, hps₁, c₁', hc₁', Clause.subset_resolvent_left hsub₁ hv₁', hw₁⟩
  | @narrow _ ax hax _ ls _ _ hsub prems _ _ hw ih =>
    have hls_card : ls.toFinset.card ≤ b := by
      refine (Finset.card_le_card fun x hx ↦ ?_).trans (hb ax hax)
      exact List.mem_toFinset.2 (hsub x (List.mem_toFinset.1 hx))
    refine fold_narrow_to_plain hw ls prems hls_card ih ?_ ax [ax]
      (CNF.IsProof.nil.mem hax) List.mem_cons_self
      (fun cl hcl ↦ (List.mem_singleton.1 hcl ▸ hb ax hax).trans (Nat.le_add_left b k)) ?_
    · intro l hl x hx hne
      exact mem_narrowResolvent.2 (Or.inr ⟨l, hl, hx, hne⟩)
    · intro x hx
      by_cases hxl : x ∈ ls
      · exact Or.inr hxl
      · exact Or.inl (mem_narrowResolvent.2 (Or.inl ⟨hx, hxl⟩))

/-- If every clause of `φ` has width at most `b` and `φ` has a `k`-narrow resolution refutation,
then `φ` has a plain resolution refutation of width at most `k + b`. -/
theorem narrowDerives_to_refutableInWidth {φ : CNF V} {isWide : Clause V → Prop} {k b d : ℕ}
    (hb : ∀ ax ∈ φ, ax.width ≤ b) (h : NarrowDerives φ isWide k d []) :
    φ.RefutableInWidth (k + b) := by
  obtain ⟨ps, hps, c', hc', hsub, hw⟩ := narrowDerives_to_plain_subclause hb h
  have hc'_nil : c' = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx ↦
    List.not_mem_nil (hsub x hx)
  exact ⟨ps, hps, hc'_nil ▸ hc', hw⟩

end NarrowResolution

/-! ### Theorem `thm: logic_equiv`: Pebble games and narrow resolution depth -/

section LogicEquiv

variable {V W : Type*}

/-- The negative clause encoding a pebble position `P`: `⋁_{i : P i = some (u, v)} ¬ x_{u, v}`. -/
noncomputable def posClause {k : ℕ} (P : PebblePos k V W) : Clause (V × W) :=
  (Finset.univ : Finset (Fin k)).toList.filterMap fun i ↦
    (P i).map fun uv ↦ (uv, false)

/-- Membership characterization for `posClause`. -/
theorem mem_posClause {k : ℕ} {P : PebblePos k V W} {l : Literal (V × W)} :
    l ∈ posClause P ↔ ∃ i : Fin k, ∃ uv, P i = some uv ∧ l = (uv, false) := by
  simp only [posClause, List.mem_filterMap, Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    cases hPi : P i with
    | none => simp [hPi] at hi
    | some uv =>
      simp only [hPi, Option.map_some, Option.some.injEq] at hi
      exact ⟨i, uv, hPi, hi.symm⟩
  · rintro ⟨i, uv, hPi, rfl⟩
    exact ⟨i, by simp [hPi]⟩

/-- The clause of an empty pebble position is empty. -/
theorem posClause_empty {k : ℕ} : posClause (PebblePos.empty (k := k) (V := V) (W := W)) = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro l hl
  obtain ⟨_, _, h, _⟩ := mem_posClause.1 hl
  simp [PebblePos.empty_apply] at h

/-- Width of `posClause P` is at most the number of placed pebbles in `P`. -/
theorem width_posClause_le [DecidableEq V] [DecidableEq W] {k : ℕ} (P : PebblePos k V W) :
    (posClause P).width ≤ (Finset.univ.filter fun i : Fin k ↦ (P i).isSome).card := by
  have hsub : (posClause P).toFinset ⊆
      (Finset.univ.filter fun i : Fin k ↦ (P i).isSome).attach.image
        (fun ⟨i, hi⟩ ↦ ((P i).get (Finset.mem_filter.1 hi).2, false)) := by
    intro l hl
    obtain ⟨i, uv, hPi, rfl⟩ := mem_posClause.1 (List.mem_toFinset.1 hl)
    refine Finset.mem_image.2 ⟨⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, by simp [hPi]⟩⟩,
      Finset.mem_attach _ _, ?_⟩
    simp [hPi]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- Width of `posClause (P.remove p)` is at most `k - 1`. -/
theorem width_posClause_remove_le [DecidableEq V] [DecidableEq W] {k : ℕ}
    (P : PebblePos k V W) (p : Fin k) :
    (posClause (P.remove p)).width ≤ k - 1 := by
  refine (width_posClause_le (P.remove p)).trans ?_
  have hsub : (Finset.univ.filter fun i : Fin k ↦ ((P.remove p) i).isSome) ⊆
      Finset.univ.erase p := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ i⟩
    intro hip
    subst hip
    simp [PebblePos.remove_apply] at hi
  exact (Finset.card_le_card hsub).trans (by simp)

/-- **Theorem `thm: logic_equiv`, direction `(2) → (3)`**:
if Spoiler wins the `r`-round `k`-pebble game (`k ≥ 1`) from a color-preserving position `P`,
there is a `(k - 1)`-narrow (color-clause-only) resolution derivation of depth at most `r` of a
subclause of `posClause P`. -/
private theorem spoilerPebbleWins_to_narrowDerives [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {k : ℕ} {G : ColoredGraph V}
    {H : ColoredGraph W} (hk : 1 ≤ k) :
    ∀ {r : ℕ} {P : PebblePos k V W},
      (∀ i u v, P i = some (u, v) → G.color u = H.color v) →
      SpoilerPebbleWins G H r P →
      ∃ c : Clause (V × W), (∀ l ∈ c, l ∈ posClause P) ∧
        NarrowDerives (isoCNF G H) (IsColorClause G H) (k - 1) r c
  | 0, P, hcol, hS => by
    have hnotiso : ¬ IsPartialIso G H P := by
      simpa [spoilerPebbleWins_iff, duplicatorPebbleWins_zero] using hS
    have hex : ∃ i j u₁ v₁ u₂ v₂, P i = some (u₁, v₁) ∧ P j = some (u₂, v₂) ∧
        PairIncompatible G H (u₁, v₁) (u₂, v₂) := by
      by_contra hno
      push Not at hno
      apply hnotiso
      rw [isPartialIso_iff]
      refine ⟨hcol, fun i j u₁ v₁ u₂ v₂ hi hj ↦ ?_⟩
      have hnc := hno i j u₁ v₁ u₂ v₂ hi hj
      simp only [PairIncompatible, not_or, not_and, Classical.not_not] at hnc
      rcases hnc with ⟨h1, h2, h3⟩
      refine ⟨⟨fun hu ↦ h1 hu, fun hv ↦ by by_contra hu; exact h2 hu hv⟩, ?_⟩
      by_cases hu : u₁ = u₂
      · subst hu
        have hv : v₁ = v₂ := h1 rfl
        subst hv
        simp [ColoredGraph.adj_irrefl]
      · have hiff := h3 hu
        tauto
    obtain ⟨i, j, u₁, v₁, u₂, v₂, hi, hj, hinc⟩ := hex
    refine ⟨[((u₁, v₁), false), ((u₂, v₂), false)], ?_,
      .axiom_ ((mem_isoCNF_iff G H).2 (Or.inr ⟨(u₁, v₁), (u₂, v₂), hinc, rfl⟩))⟩
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact mem_posClause.2 ⟨i, (u₁, v₁), hi, rfl⟩
    · exact mem_posClause.2 ⟨j, (u₂, v₂), hj, rfl⟩
  | r + 1, P, hcol, hS => by
    by_cases hiso : IsPartialIso G H P
    · -- Spoiler has a winning move in `G` or in `H`
      have hmove : (∃ (p : Fin k) (u : V), ∀ v : W, SpoilerPebbleWins G H r (P.place p u v)) ∨
                   (∃ (p : Fin k) (v : W), ∀ u : V, SpoilerPebbleWins G H r (P.place p u v)) := by
        by_contra hno
        push Not at hno
        rw [spoilerPebbleWins_iff] at hS
        apply hS
        rw [duplicatorPebbleWins_succ]
        refine ⟨hiso, fun p u ↦ ?_, fun p v ↦ ?_⟩
        · obtain ⟨v, hv⟩ := hno.1 p u
          exact ⟨v, by simpa [spoilerPebbleWins_iff] using hv⟩
        · obtain ⟨u, hu⟩ := hno.2 p v
          exact ⟨u, by simpa [spoilerPebbleWins_iff] using hu⟩
      rcases hmove with ⟨p, u, hp⟩ | ⟨p, v, hp⟩
      · -- Spoiler places pebble `p` on `u ∈ V`
        have hcol' : ∀ v : W, H.color v = G.color u →
            ∀ i u' v', (P.place p u v) i = some (u', v') → G.color u' = H.color v' := by
          intro v hv i u' v' hi
          by_cases hip : i = p
          · subst hip
            simp only [PebblePos.place_apply, Function.update_self, Option.some.injEq,
              Prod.mk.injEq] at hi
            rw [← hi.1, ← hi.2, hv]
          · simp only [PebblePos.place_apply, Function.update_of_ne hip] at hi
            exact hcol i u' v' hi
        have hch : ∀ v : W, H.color v = G.color u →
            ∃ c : Clause (V × W),
              (∀ l ∈ c, l ∈ posClause (P.remove p) ∨ l = ((u, v), false)) ∧
              NarrowDerives (isoCNF G H) (IsColorClause G H) (k - 1) r c := by
          intro v hv
          obtain ⟨c, hsub, hder⟩ := spoilerPebbleWins_to_narrowDerives hk (hcol' v hv) (hp v)
          refine ⟨c, fun l hl ↦ ?_, hder⟩
          obtain ⟨i, xy, hPi, rfl⟩ := mem_posClause.1 (hsub l hl)
          by_cases hip : i = p
          · subst hip
            simp only [PebblePos.place_apply, Function.update_self, Option.some.injEq] at hPi
            exact Or.inr (by rw [hPi])
          · simp only [PebblePos.place_apply, Function.update_of_ne hip] at hPi
            exact Or.inl (mem_posClause.2 ⟨i, xy, by
              simp [PebblePos.remove_apply, Function.update_of_ne hip, hPi], rfl⟩)
        -- If any `v ∈ colorClass (G.color u)` gives a clause NOT containing `((u, v), false)`,
        -- done!
        by_cases hskip : ∃ v : W, H.color v = G.color u ∧
            ∃ c : Clause (V × W), (∀ l ∈ c, l ∈ posClause (P.remove p)) ∧
              NarrowDerives (isoCNF G H) (IsColorClause G H) (k - 1) r c
        · obtain ⟨v, _, c, hsub, hder⟩ := hskip
          refine ⟨c, fun l hl ↦ ?_, hder.mono_depth (Nat.le_succ r)⟩
          obtain ⟨i, xy, hPi, rfl⟩ := mem_posClause.1 (hsub l hl)
          by_cases hip : i = p
          · simp [PebblePos.remove_apply, hip] at hPi
          · simp only [PebblePos.remove_apply, Function.update_of_ne hip] at hPi
            exact mem_posClause.2 ⟨i, xy, hPi, rfl⟩
        · -- Otherwise, if `rowColorClause G H u = []`, it's already an axiom!
          by_cases hemp : rowColorClause G H u = []
          · refine ⟨[], fun _ h ↦ absurd h List.not_mem_nil,
              .axiom_ (hemp ▸ (mem_isoCNF_iff G H).2 (Or.inl (Or.inl ⟨u, rfl⟩)))⟩
          · -- Apply one narrow resolution step on `ax := rowColorClause G H u`!
            let ls := rowColorClause G H u
            have hnodup : ls.Nodup := by
              refine (Finset.nodup_toList _).map ?_
              intro v₁ v₂ h
              simp only [Prod.mk.injEq] at h
              exact h.1.2
            have hprem_ex : ∀ l ∈ ls, ∃ c : Clause (V × W),
                (∀ x ∈ c, x ∈ posClause (P.remove p) ∨ x = l.negate) ∧
                l.negate ∈ c ∧
                NarrowDerives (isoCNF G H) (IsColorClause G H) (k - 1) r c := by
              intro l hl
              obtain ⟨v, hv, rfl⟩ := (mem_rowColorClause G H u).1 hl
              obtain ⟨c, hsub, hder⟩ := hch v hv
              have hneg_mem : ((u, v), false) ∈ c := by
                by_contra hno
                exact hskip ⟨v, hv, c,
                  fun x hx ↦ (hsub x hx).resolve_right (fun heq ↦ hno (heq ▸ hx)), hder⟩
              exact ⟨c, hsub, hneg_mem, hder⟩
            let prems : ∀ l ∈ ls, Clause (V × W) := fun l hl ↦ (hprem_ex l hl).choose
            have hres_sub_rem : ∀ x ∈ narrowResolvent (rowColorClause G H u) ls prems,
                x ∈ posClause (P.remove p) := by
              intro x hx
              rcases mem_narrowResolvent.1 hx with ⟨hxax, hxnot⟩ | ⟨l, hl, hxp, hne⟩
              · exact absurd hxax hxnot
              · exact ((hprem_ex l hl).choose_spec.1 x hxp).resolve_right hne
            have hw : (narrowResolvent (rowColorClause G H u) ls prems).width ≤ k - 1 :=
              (Clause.width_le_width hres_sub_rem).trans (width_posClause_remove_le P p)
            refine ⟨narrowResolvent (rowColorClause G H u) ls prems, fun x hx ↦ ?_,
              .narrow ((mem_isoCNF_iff G H).2 (Or.inl (Or.inl ⟨u, rfl⟩))) (Or.inl ⟨u, rfl⟩)
                ls hemp hnodup (fun _ h ↦ h) prems
                (fun l hl ↦ (hprem_ex l hl).choose_spec.2.2)
                (fun l hl ↦ (hprem_ex l hl).choose_spec.2.1) hw⟩
            obtain ⟨i, xy, hPi, rfl⟩ := mem_posClause.1 (hres_sub_rem x hx)
            by_cases hip : i = p
            · simp [PebblePos.remove_apply, hip] at hPi
            · simp only [PebblePos.remove_apply, Function.update_of_ne hip] at hPi
              exact mem_posClause.2 ⟨i, xy, hPi, rfl⟩
      · -- Symmetric: Spoiler places pebble `p` on `v ∈ W`
        have hcol' : ∀ u : V, G.color u = H.color v →
            ∀ i u' v', (P.place p u v) i = some (u', v') → G.color u' = H.color v' := by
          intro u hu i u' v' hi
          by_cases hip : i = p
          · subst hip
            simp only [PebblePos.place_apply, Function.update_self, Option.some.injEq,
              Prod.mk.injEq] at hi
            rw [← hi.1, ← hi.2, hu]
          · simp only [PebblePos.place_apply, Function.update_of_ne hip] at hi
            exact hcol i u' v' hi
        have hch : ∀ u : V, G.color u = H.color v →
            ∃ c : Clause (V × W),
              (∀ l ∈ c, l ∈ posClause (P.remove p) ∨ l = ((u, v), false)) ∧
              NarrowDerives (isoCNF G H) (IsColorClause G H) (k - 1) r c := by
          intro u hu
          obtain ⟨c, hsub, hder⟩ := spoilerPebbleWins_to_narrowDerives hk (hcol' u hu) (hp u)
          refine ⟨c, fun l hl ↦ ?_, hder⟩
          obtain ⟨i, xy, hPi, rfl⟩ := mem_posClause.1 (hsub l hl)
          by_cases hip : i = p
          · subst hip
            simp only [PebblePos.place_apply, Function.update_self, Option.some.injEq] at hPi
            exact Or.inr (by rw [hPi])
          · simp only [PebblePos.place_apply, Function.update_of_ne hip] at hPi
            exact Or.inl (mem_posClause.2 ⟨i, xy, by
              simp [PebblePos.remove_apply, Function.update_of_ne hip, hPi], rfl⟩)
        by_cases hskip : ∃ u : V, G.color u = H.color v ∧
            ∃ c : Clause (V × W), (∀ l ∈ c, l ∈ posClause (P.remove p)) ∧
              NarrowDerives (isoCNF G H) (IsColorClause G H) (k - 1) r c
        · obtain ⟨u, _, c, hsub, hder⟩ := hskip
          refine ⟨c, fun l hl ↦ ?_, hder.mono_depth (Nat.le_succ r)⟩
          obtain ⟨i, xy, hPi, rfl⟩ := mem_posClause.1 (hsub l hl)
          by_cases hip : i = p
          · simp [PebblePos.remove_apply, hip] at hPi
          · simp only [PebblePos.remove_apply, Function.update_of_ne hip] at hPi
            exact mem_posClause.2 ⟨i, xy, hPi, rfl⟩
        · by_cases hemp : colColorClause G H v = []
          · refine ⟨[], fun _ h ↦ absurd h List.not_mem_nil,
              .axiom_ (hemp ▸ (mem_isoCNF_iff G H).2 (Or.inl (Or.inr ⟨v, rfl⟩)))⟩
          · let ls := colColorClause G H v
            have hnodup : ls.Nodup := by
              refine (Finset.nodup_toList _).map ?_
              intro u₁ u₂ h
              simp only [Prod.mk.injEq] at h
              exact h.1.1
            have hprem_ex : ∀ l ∈ ls, ∃ c : Clause (V × W),
                (∀ x ∈ c, x ∈ posClause (P.remove p) ∨ x = l.negate) ∧
                l.negate ∈ c ∧
                NarrowDerives (isoCNF G H) (IsColorClause G H) (k - 1) r c := by
              intro l hl
              obtain ⟨u, hu, rfl⟩ := (mem_colColorClause G H v).1 hl
              obtain ⟨c, hsub, hder⟩ := hch u hu
              have hneg_mem : ((u, v), false) ∈ c := by
                by_contra hno
                exact hskip ⟨u, hu, c,
                  fun x hx ↦ (hsub x hx).resolve_right (fun heq ↦ hno (heq ▸ hx)), hder⟩
              exact ⟨c, hsub, hneg_mem, hder⟩
            let prems : ∀ l ∈ ls, Clause (V × W) := fun l hl ↦ (hprem_ex l hl).choose
            have hres_sub_rem : ∀ x ∈ narrowResolvent (colColorClause G H v) ls prems,
                x ∈ posClause (P.remove p) := by
              intro x hx
              rcases mem_narrowResolvent.1 hx with ⟨hxax, hxnot⟩ | ⟨l, hl, hxp, hne⟩
              · exact absurd hxax hxnot
              · exact ((hprem_ex l hl).choose_spec.1 x hxp).resolve_right hne
            have hw : (narrowResolvent (colColorClause G H v) ls prems).width ≤ k - 1 :=
              (Clause.width_le_width hres_sub_rem).trans (width_posClause_remove_le P p)
            refine ⟨narrowResolvent (colColorClause G H v) ls prems, fun x hx ↦ ?_,
              .narrow ((mem_isoCNF_iff G H).2 (Or.inl (Or.inr ⟨v, rfl⟩))) (Or.inr ⟨v, rfl⟩)
                ls hemp hnodup (fun _ h ↦ h) prems
                (fun l hl ↦ (hprem_ex l hl).choose_spec.2.2)
                (fun l hl ↦ (hprem_ex l hl).choose_spec.2.1) hw⟩
            obtain ⟨i, xy, hPi, rfl⟩ := mem_posClause.1 (hres_sub_rem x hx)
            by_cases hip : i = p
            · simp [PebblePos.remove_apply, hip] at hPi
            · simp only [PebblePos.remove_apply, Function.update_of_ne hip] at hPi
              exact mem_posClause.2 ⟨i, xy, hPi, rfl⟩
    · -- Already not a partial isomorphism at `0` rounds
      have hS0 : SpoilerPebbleWins G H 0 P := by
        simpa [spoilerPebbleWins_iff, duplicatorPebbleWins_zero] using hiso
      obtain ⟨c, hsub, hder⟩ := spoilerPebbleWins_to_narrowDerives hk hcol (r := 0) hS0
      exact ⟨c, hsub, hder.mono_depth (Nat.zero_le _)⟩

/-- **Theorem `thm: logic_equiv`, direction `(2) → (3)`**:
if Spoiler wins the `r`-round `k`-pebble game (`k ≥ 1`) on `G, H`, then `ISO(G, H)` has a
`(k - 1)`-narrow (in fact color-clause-only narrow) resolution refutation of depth at most `r`. -/
theorem logic_equiv_pebble_to_narrow [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {k r : ℕ} {G : ColoredGraph V} {H : ColoredGraph W}
    (hk : 1 ≤ k) (hS : SpoilerPebbleWins G H r (PebblePos.empty (k := k))) :
    NarrowDerives (isoCNF G H) (IsColorClause G H) (k - 1) r [] := by
  have hcol : ∀ i u v, (PebblePos.empty (k := k)) i = some (u, v) → G.color u = H.color v :=
    fun _ _ _ h ↦ by simp [PebblePos.empty_apply] at h
  obtain ⟨c, hsub, hder⟩ := spoilerPebbleWins_to_narrowDerives hk hcol hS
  have hc : c = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl ↦ by
    have := hsub l hl
    rw [posClause_empty] at this
    exact List.not_mem_nil this
  exact hc ▸ hder

/-- A pebble position `P` contradicts a clause `c` if every negative literal `(uv, false) ∈ c`
is pebbled in `P`, and every positive literal `(uv, true) ∈ c` either has mismatched colors or
is `PairIncompatible` with some pebble in `P`. -/
private def PebbleContradicts {k : ℕ} (G : ColoredGraph V) (H : ColoredGraph W)
    (P : PebblePos k V W) (c : Clause (V × W)) : Prop :=
  (∀ uv, (uv, false) ∈ c → ∃ i : Fin k, P i = some uv) ∧
  (∀ uv, (uv, true) ∈ c → G.color uv.1 ≠ H.color uv.2 ∨
    ∃ i : Fin k, ∃ xy, P i = some xy ∧ PairIncompatible G H uv xy)

/-- Restricting a pebble position contradicting `c` to at most `c.width` pebbles. -/
private theorem PebbleContradicts.exists_free_pebble [DecidableEq V] [DecidableEq W]
    {k : ℕ} {G : ColoredGraph V} {H : ColoredGraph W} {P : PebblePos k V W} {c : Clause (V × W)}
    (hc : PebbleContradicts G H P c) (hw : c.width < k) :
    ∃ (P' : PebblePos k V W) (p : Fin k),
      P'.SubPos P ∧ P' p = none ∧ PebbleContradicts G H P' c := by
  classical
  let pick : Literal (V × W) → Option (Fin k) := fun l ↦
    if hmem : l ∈ c then
      match l with
      | (uv, false) => some (hc.1 uv hmem).choose
      | (uv, true) =>
          if hcol : G.color uv.1 ≠ H.color uv.2 then none
          else some ((hc.2 uv hmem).resolve_left hcol).choose
    else none
  let S : Finset (Fin k) := c.toFinset.biUnion fun l ↦ (pick l).toFinset
  have hScard : S.card < k := by
    have h1 : S.card ≤ c.toFinset.card := by
      calc S.card ≤ ∑ l ∈ c.toFinset, ((pick l).toFinset).card := Finset.card_biUnion_le
        _ ≤ ∑ _l ∈ c.toFinset, 1 := Finset.sum_le_sum fun l _ ↦ by
            cases pick l <;> simp
        _ = c.toFinset.card := by simp
    exact lt_of_le_of_lt h1 hw
  have hne : (Finset.univ \ S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have : Finset.univ ⊆ S := Finset.sdiff_eq_empty_iff_subset.1 hemp
    have := Finset.card_le_card this
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨p, hp⟩ := hne
  have hpS : p ∉ S := (Finset.mem_sdiff.1 hp).2
  let P' : PebblePos k V W := fun i ↦ if i ∈ S then P i else none
  have hsubP : P'.SubPos P := PebblePos.subPos_iff.2 fun i x hi ↦ by
    dsimp only [P'] at hi
    by_cases hiS : i ∈ S
    · simpa [hiS] using hi
    · simp [hiS] at hi
  refine ⟨P', p, hsubP, by simp [P', hpS], ?_, ?_⟩
  · intro uv huv
    let i := (hc.1 uv huv).choose
    have hPi : P i = some uv := (hc.1 uv huv).choose_spec
    have hiS : i ∈ S := Finset.mem_biUnion.2 ⟨(uv, false), List.mem_toFinset.2 huv, by
      simp [pick, huv, i]⟩
    exact ⟨i, by simp only [P', hiS, ite_true]; exact hPi⟩
  · intro uv huv
    by_cases hcol : G.color uv.1 ≠ H.color uv.2
    · exact Or.inl hcol
    · right
      let i := ((hc.2 uv huv).resolve_left hcol).choose
      obtain ⟨xy, hPi, hinc⟩ := ((hc.2 uv huv).resolve_left hcol).choose_spec
      have hiS : i ∈ S := Finset.mem_biUnion.2 ⟨(uv, true), List.mem_toFinset.2 huv, by
        simp [pick, huv, i, Classical.not_not.1 hcol]⟩
      exact ⟨i, xy, by simp only [P', hiS, ite_true]; exact hPi, hinc⟩

/-- **Theorem `thm: logic_equiv`, sharp direction `(3) → (2)` for color-clause narrow resolution**
(Torán–Wörz 2023): assuming every vertex color of `G` appears in `H` and vice versa (equivalently
`[] ∉ isoCNF G H`), if `ISO(G, H)` has a `(k - 1)`-narrow color-clause derivation of depth `r`
of a non-color clause `c`, then no `r`-round Duplicator winning position can contradict `c`. -/
private theorem not_pebbleContradicts_of_colorNarrow [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {k : ℕ} {G : ColoredGraph V}
    {H : ColoredGraph W} (hk : 1 ≤ k) :
    ∀ {r : ℕ} {c : Clause (V × W)},
      NarrowDerives (isoCNF G H) (IsColorClause G H) (k - 1) r c →
      ¬ IsColorClause G H c →
      ∀ {P : PebblePos k V W},
        PebbleContradicts G H P c → DuplicatorPebbleWins G H r P → False := by
  intro r c hder
  induction hder with
  | axiom_ hc =>
    intro hnotcol P hcon hdup
    rcases (mem_isoCNF_iff G H).1 hc with hcol | ⟨p, q, hinc, rfl⟩
    · exact hnotcol hcol
    · obtain ⟨i, hi⟩ := hcon.1 p (by simp)
      obtain ⟨j, hj⟩ := hcon.1 q (by simp)
      have hpair := hdup.partialIso.pair_iff hi hj
      rcases hinc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 (hpair.1.1 h1)
      · exact h1 (hpair.1.2 h2)
      · tauto
  | @res d c₁ c₂ x _ _ hv₁ hv₂ hw ih₁ ih₂ =>
    intro _ P hcon hdup
    have hnotcol₂ : ¬ IsColorClause G H c₂ := not_isColorClause_of_neg_mem hv₂
    obtain ⟨P', p, hsub, hp, hcon'⟩ :=
      hcon.exists_free_pebble (by omega : (c₁.resolvent c₂ x).width < k)
    have hdup' : DuplicatorPebbleWins G H (d + 1) P' := hdup.of_subPos hsub
    by_cases hcol₁ : ∃ v : W, c₁ = colColorClause G H v
    · obtain ⟨v, hc₁eq⟩ := hcol₁
      obtain ⟨u, hu⟩ := hdup'.moveRight p v
      have hsubU : P'.SubPos (P'.place p u v) := PebblePos.subPos_place_of_none hp u v
      by_cases hux : (u, v) = x
      · refine ih₂ hnotcol₂ ?_ hu
        refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
        · by_cases hyx : y = x
          · exact ⟨p, by rw [hyx, ← hux]; simp [PebblePos.place_apply]⟩
          · exact (hcon'.1 y (Clause.mem_resolvent.2 (Or.inr ⟨hy, by simp [hyx]⟩))).imp
              fun i hi ↦ hsubU.apply hi
        · exact (hcon'.2 y (Clause.mem_resolvent.2 (Or.inr ⟨hy, by simp⟩))).imp_right
            fun ⟨i, xy, hi, hi'⟩ ↦ ⟨i, xy, hsubU.apply hi, hi'⟩
      · have hiso := hu.partialIso
        have hcoluv : G.color u = H.color v :=
          hiso.color_eq (i := p) (by simp [PebblePos.place_apply])
        have hmem₁ : ((u, v), true) ∈ c₁ :=
          hc₁eq ▸ (mem_colColorClause G H v).2 ⟨u, hcoluv, rfl⟩
        have hmemRes : ((u, v), true) ∈ c₁.resolvent c₂ x :=
          Clause.mem_resolvent.2 (Or.inl ⟨hmem₁, fun h ↦ hux (congrArg Prod.fst h)⟩)
        obtain ⟨i, xy, hPi, hinc⟩ := (hcon'.2 (u, v) hmemRes).resolve_left (not_not.2 hcoluv)
        have hpair := hiso.pair_iff (i := p) (u₁ := u) (v₁ := v)
          (by simp [PebblePos.place_apply]) (hsubU.apply hPi)
        rcases hinc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h2 (hpair.1.1 h1)
        · exact h1 (hpair.1.2 h2)
        · tauto
    · obtain ⟨v, hv⟩ := hdup'.moveLeft p x.1
      have hsubU : P'.SubPos (P'.place p x.1 v) := PebblePos.subPos_place_of_none hp x.1 v
      by_cases hvx : (x.1, v) = x
      · refine ih₂ hnotcol₂ ?_ hv
        refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
        · by_cases hyx : y = x
          · exact ⟨p, by rw [hyx, ← hvx]; simp [PebblePos.place_apply]⟩
          · exact (hcon'.1 y (Clause.mem_resolvent.2 (Or.inr ⟨hy, by simp [hyx]⟩))).imp
              fun i hi ↦ hsubU.apply hi
        · exact (hcon'.2 y (Clause.mem_resolvent.2 (Or.inr ⟨hy, by simp⟩))).imp_right
            fun ⟨i, xy, hi, hi'⟩ ↦ ⟨i, xy, hsubU.apply hi, hi'⟩
      · have hne2 : v ≠ x.2 := fun h ↦ hvx (Prod.ext rfl h)
        by_cases hrow₁ : ∃ u : V, c₁ = rowColorClause G H u
        · obtain ⟨u, hc₁eq⟩ := hrow₁
          have hxu : x.1 = u := by
            rw [hc₁eq] at hv₁
            obtain ⟨w, _, hw⟩ := (mem_rowColorClause G H u).1 hv₁
            exact (Prod.mk.inj (Prod.mk.inj hw).1).1
          have hiso := hv.partialIso
          have hcolxv : G.color x.1 = H.color v :=
            hiso.color_eq (i := p) (by simp [PebblePos.place_apply])
          have hmem₁ : ((x.1, v), true) ∈ c₁ := by
            rw [hc₁eq, hxu]
            exact (mem_rowColorClause G H u).2 ⟨v, hxu ▸ hcolxv.symm, rfl⟩
          have hmemRes : ((x.1, v), true) ∈ c₁.resolvent c₂ x :=
            Clause.mem_resolvent.2 (Or.inl ⟨hmem₁, fun h ↦ hvx (congrArg Prod.fst h)⟩)
          obtain ⟨i, xy, hPi, hinc⟩ := (hcon'.2 (x.1, v) hmemRes).resolve_left (not_not.2 hcolxv)
          have hpair := hiso.pair_iff (i := p) (u₁ := x.1) (v₁ := v)
            (by simp [PebblePos.place_apply]) (hsubU.apply hPi)
          rcases hinc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h2 (hpair.1.1 h1)
          · exact h1 (hpair.1.2 h2)
          · tauto
        · have hnotcol₁ : ¬ IsColorClause G H c₁ := fun h ↦ h.elim hrow₁ hcol₁
          refine ih₁ hnotcol₁ ?_ hv
          refine ⟨fun y hy ↦ (hcon'.1 y (Clause.mem_resolvent.2 (Or.inl ⟨hy, by simp⟩))).imp
              fun i hi ↦ hsubU.apply hi, fun y hy ↦ ?_⟩
          by_cases hyx : y = x
          · rw [hyx]
            exact Or.inr ⟨p, (x.1, v), by simp [PebblePos.place_apply], Or.inl ⟨rfl, hne2.symm⟩⟩
          · exact (hcon'.2 y (Clause.mem_resolvent.2 (Or.inl ⟨hy, by simp [hyx]⟩))).imp_right
              fun ⟨i, xy, hi, hi'⟩ ↦ ⟨i, xy, hsubU.apply hi, hi'⟩
  | @narrow d ax hax hwide ls _ _ hsub prems _ hneg hw ih =>
    intro _ P hcon hdup
    obtain ⟨P', p, hsubP, hp, hcon'⟩ :=
      hcon.exists_free_pebble (by omega : (narrowResolvent ax ls prems).width < k)
    have hdup' : DuplicatorPebbleWins G H (d + 1) P' := hdup.of_subPos hsubP
    have hsubU : ∀ (u : V) (v : W), P'.SubPos (P'.place p u v) :=
      fun u v ↦ PebblePos.subPos_place_of_none hp u v
    rcases hwide with ⟨u, rfl⟩ | ⟨v, rfl⟩
    · obtain ⟨v, hv⟩ := hdup'.moveLeft p u
      have hiso := hv.partialIso
      have hcoluv : G.color u = H.color v :=
        hiso.color_eq (i := p) (by simp [PebblePos.place_apply])
      have hmemAx : ((u, v), true) ∈ rowColorClause G H u :=
        (mem_rowColorClause G H u).2 ⟨v, hcoluv.symm, rfl⟩
      by_cases hls : ((u, v), true) ∈ ls
      · have hnotcolC : ¬ IsColorClause G H (prems ((u, v), true) hls) :=
          not_isColorClause_of_neg_mem (by simpa [Std.Sat.Literal.negate] using hneg _ hls)
        refine ih ((u, v), true) hls hnotcolC ?_ hv
        refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
        · by_cases hyuv : y = (u, v)
          · exact ⟨p, by rw [hyuv]; simp [PebblePos.place_apply]⟩
          · exact (hcon'.1 y (mem_narrowResolvent.2 (Or.inr ⟨((u, v), true), hls, hy, by
              simp [Std.Sat.Literal.negate, hyuv]⟩))).imp fun i hi ↦ (hsubU u v).apply hi
        · exact (hcon'.2 y (mem_narrowResolvent.2 (Or.inr ⟨((u, v), true), hls, hy, by
            simp [Std.Sat.Literal.negate]⟩))).imp_right
            fun ⟨i, xy, hi, hi'⟩ ↦ ⟨i, xy, (hsubU u v).apply hi, hi'⟩
      · have hmemRes : ((u, v), true) ∈ narrowResolvent (rowColorClause G H u) ls prems :=
          mem_narrowResolvent.2 (Or.inl ⟨hmemAx, hls⟩)
        obtain ⟨i, xy, hPi, hinc⟩ := (hcon'.2 (u, v) hmemRes).resolve_left (not_not.2 hcoluv)
        have hpair := hiso.pair_iff (i := p) (u₁ := u) (v₁ := v)
          (by simp [PebblePos.place_apply]) ((hsubU u v).apply hPi)
        rcases hinc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h2 (hpair.1.1 h1)
        · exact h1 (hpair.1.2 h2)
        · tauto
    · obtain ⟨u, hu⟩ := hdup'.moveRight p v
      have hiso := hu.partialIso
      have hcoluv : G.color u = H.color v :=
        hiso.color_eq (i := p) (by simp [PebblePos.place_apply])
      have hmemAx : ((u, v), true) ∈ colColorClause G H v :=
        (mem_colColorClause G H v).2 ⟨u, hcoluv, rfl⟩
      by_cases hls : ((u, v), true) ∈ ls
      · have hnotcolC : ¬ IsColorClause G H (prems ((u, v), true) hls) :=
          not_isColorClause_of_neg_mem (by simpa [Std.Sat.Literal.negate] using hneg _ hls)
        refine ih ((u, v), true) hls hnotcolC ?_ hu
        refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
        · by_cases hyuv : y = (u, v)
          · exact ⟨p, by rw [hyuv]; simp [PebblePos.place_apply]⟩
          · exact (hcon'.1 y (mem_narrowResolvent.2 (Or.inr ⟨((u, v), true), hls, hy, by
              simp [Std.Sat.Literal.negate, hyuv]⟩))).imp fun i hi ↦ (hsubU u v).apply hi
        · exact (hcon'.2 y (mem_narrowResolvent.2 (Or.inr ⟨((u, v), true), hls, hy, by
            simp [Std.Sat.Literal.negate]⟩))).imp_right
            fun ⟨i, xy, hi, hi'⟩ ↦ ⟨i, xy, (hsubU u v).apply hi, hi'⟩
      · have hmemRes : ((u, v), true) ∈ narrowResolvent (colColorClause G H v) ls prems :=
          mem_narrowResolvent.2 (Or.inl ⟨hmemAx, hls⟩)
        obtain ⟨i, xy, hPi, hinc⟩ := (hcon'.2 (u, v) hmemRes).resolve_left (not_not.2 hcoluv)
        have hpair := hiso.pair_iff (i := p) (u₁ := u) (v₁ := v)
          (by simp [PebblePos.place_apply]) ((hsubU u v).apply hPi)
        rcases hinc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h2 (hpair.1.1 h1)
        · exact h1 (hpair.1.2 h2)
        · tauto

/-- **Theorem `thm: logic_equiv` (repaired exact equivalence under color-clause narrow resolution)**
(`arXiv:2407.17947`, Section 3; Immerman 1982, Torán–Wörz 2023):
for finite nonempty colored graphs `G, H` with matching color sets (`[] ∉ isoCNF G H`) and `k ≥ 1`,
the following three conditions are equivalent:
1. `¬ FOEquiv k r G H`,
2. `SpoilerPebbleWins G H r PebblePos.empty`,
3. `NarrowDerives (isoCNF G H) (IsColorClause G H) (k - 1) r []`. -/
theorem logic_equiv_colorNarrow [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [Nonempty V] [Nonempty W] {k r : ℕ}
    (hk : 1 ≤ k) {G : ColoredGraph V} {H : ColoredGraph W} (hnoEmpty : [] ∉ isoCNF G H) :
    (¬ FOEquiv k r G H ↔ SpoilerPebbleWins G H r (PebblePos.empty (k := k))) ∧
    (SpoilerPebbleWins G H r (PebblePos.empty (k := k)) ↔
      NarrowDerives (isoCNF G H) (IsColorClause G H) (k - 1) r []) := by
  constructor
  · rw [foEquiv_iff_duplicatorPebbleWins G H, spoilerPebbleWins_iff]
  · refine ⟨logic_equiv_pebble_to_narrow hk, fun hder ↦ spoilerPebbleWins_iff.2 fun hdup ↦ ?_⟩
    have hnotcol : ¬ IsColorClause G H [] := fun hcol ↦
      hnoEmpty ((mem_isoCNF_iff G H).2 (Or.inl hcol))
    have hcon : PebbleContradicts G H (PebblePos.empty (k := k)) [] :=
      ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil⟩
    exact not_pebbleContradicts_of_colorNarrow hk hder hnotcol hcon hdup

/-! ### Formalization Note Counterexamples for literal `thm: logic_equiv` (`(3) → (2)`) -/

/-- Counterexample 1 to the literal edge-count depth `(3) → (2)` in `thm: logic_equiv`:
when `G` has color `0` and `H` has color `1`, `[] ∈ isoCNF G H` yields a depth-`0` narrow
refutation while Duplicator wins the `0`-round `k`-pebble game. -/
theorem logic_equiv_depth_zero_counterexample (k : ℕ) :
    ∃ (G H : ColoredGraph (Fin 1)),
      NarrowDerives (isoCNF G H) (fun _ ↦ True) (k - 1) 0 [] ∧
      DuplicatorPebbleWins G H 0 (PebblePos.empty (k := k)) := by
  let G : ColoredGraph (Fin 1) := ⟨⊥, fun _ ↦ 0⟩
  let H : ColoredGraph (Fin 1) := ⟨⊥, fun _ ↦ 1⟩
  refine ⟨G, H, ?_, duplicatorPebbleWins_zero.2 (isPartialIso_empty G H)⟩
  have hcc : rowColorClause G H 0 = [] := by
    have hE : H.colorClass (G.color 0) = ∅ := by
      ext x; simp [ColoredGraph.mem_colorClass, G, H]
    simp [rowColorClause, hE]
  exact .axiom_ (hcc ▸ (mem_isoCNF_iff G H).2 (Or.inl (Or.inl ⟨0, rfl⟩)))

/-- Counterexample 2 to literal `(3) → (2)` in `thm: logic_equiv` under the unrestricted narrow
rule (even when every color class is nonempty and `k ≥ 1`): `K₂` vs `⊥` on `Fin 2` with colors
`0, 1` has an unrestricted `0`-narrow refutation of depth `1` (resolving the edge clause against
both unit color clauses in one step), while Duplicator wins the `1`-round `k`-pebble game for all
`k` (and the `r`-round `1`-pebble game for all `r`). -/
theorem logic_equiv_unrestricted_narrow_counterexample (k : ℕ) :
    ∃ (G H : ColoredGraph (Fin 2)),
      [] ∉ isoCNF G H ∧
      NarrowDerives (isoCNF G H) (fun _ ↦ True) (k - 1) 1 [] ∧
      DuplicatorPebbleWins G H 1 (PebblePos.empty (k := k)) ∧
      (∀ r : ℕ, DuplicatorPebbleWins G H r (PebblePos.empty (k := 1))) := by
  let G : ColoredGraph (Fin 2) := ⟨⊤, fun i ↦ i.val⟩
  let H : ColoredGraph (Fin 2) := ⟨⊥, fun i ↦ i.val⟩
  have hrow0 : rowColorClause G H 0 = [((0, 0), true)] := by
    have : H.colorClass (G.color 0) = {0} := by
      ext ⟨x, hx⟩
      match x, hx with
      | 0, _ => simp [ColoredGraph.mem_colorClass, G, H]
      | 1, _ => simp [ColoredGraph.mem_colorClass, G, H]
    simp [rowColorClause, this]
  have hrow1 : rowColorClause G H 1 = [((1, 1), true)] := by
    have : H.colorClass (G.color 1) = {1} := by
      ext ⟨x, hx⟩
      match x, hx with
      | 0, _ => simp [ColoredGraph.mem_colorClass, G, H]
      | 1, _ => simp [ColoredGraph.mem_colorClass, G, H]
    simp [rowColorClause, this]
  have hcol0 : colColorClause G H 0 = [((0, 0), true)] := by
    have : G.colorClass (H.color 0) = {0} := by
      ext ⟨x, hx⟩
      match x, hx with
      | 0, _ => simp [ColoredGraph.mem_colorClass, G, H]
      | 1, _ => simp [ColoredGraph.mem_colorClass, G, H]
    simp [colColorClause, this]
  have hcol1 : colColorClause G H 1 = [((1, 1), true)] := by
    have : G.colorClass (H.color 1) = {1} := by
      ext ⟨x, hx⟩
      match x, hx with
      | 0, _ => simp [ColoredGraph.mem_colorClass, G, H]
      | 1, _ => simp [ColoredGraph.mem_colorClass, G, H]
    simp [colColorClause, this]
  have hnoEmpty : [] ∉ isoCNF G H := by
    intro h
    rcases (mem_isoCNF_iff G H).1 h with (⟨⟨u, hu_lt⟩, hu⟩ | ⟨⟨v, hv_lt⟩, hv⟩) | ⟨_, _, _, heq⟩
    · match u, hu_lt with
      | 0, _ => change [] = rowColorClause G H 0 at hu; rw [hrow0] at hu; cases hu
      | 1, _ => change [] = rowColorClause G H 1 at hu; rw [hrow1] at hu; cases hu
    · match v, hv_lt with
      | 0, _ => change [] = colColorClause G H 0 at hv; rw [hcol0] at hv; cases hv
      | 1, _ => change [] = colColorClause G H 1 at hv; rw [hcol1] at hv; cases hv
    · cases heq
  have hinc : PairIncompatible G H (0, 0) (1, 1) :=
    Or.inr (Or.inr ⟨by decide, by simp [G, H, ColoredGraph.adj_iff]⟩)
  let ax : Clause (Fin 2 × Fin 2) := [((0, 0), false), ((1, 1), false)]
  have hax : ax ∈ isoCNF G H := (mem_isoCNF_iff G H).2 (Or.inr ⟨(0, 0), (1, 1), hinc, rfl⟩)
  let prems : ∀ l ∈ ax, Clause (Fin 2 × Fin 2) := fun l _ ↦
    if l = ((0, 0), false) then [((0, 0), true)] else [((1, 1), true)]
  have hres_nil : narrowResolvent ax ax prems = [] := by
    decide
  have hder : NarrowDerives (isoCNF G H) (fun _ ↦ True) (k - 1) 1 [] := by
    rw [← hres_nil]
    refine .narrow hax trivial ax (by decide) (by decide) (fun _ h ↦ h) prems ?_ ?_
      (by rw [hres_nil]; simp)
    · intro l hl
      simp only [ax, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · simpa [prems] using
          NarrowDerives.axiom_ (φ := isoCNF G H) (isWide := fun _ ↦ True) (k := k - 1) (d := 0)
            (hrow0 ▸ (mem_isoCNF_iff G H).2 (Or.inl (Or.inl ⟨0, rfl⟩)))
      · have hne : (((1, 1), false) : Literal (Fin 2 × Fin 2)) ≠ ((0, 0), false) := by decide
        simpa [prems, hne] using
          NarrowDerives.axiom_ (φ := isoCNF G H) (isWide := fun _ ↦ True) (k := k - 1) (d := 0)
            (hrow1 ▸ (mem_isoCNF_iff G H).2 (Or.inl (Or.inl ⟨1, rfl⟩)))
    · intro l hl
      simp only [ax, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> decide
  have hdup1 : DuplicatorPebbleWins G H 1 (PebblePos.empty (k := k)) := by
    rw [duplicatorPebbleWins_succ]
    refine ⟨isPartialIso_empty G H, fun p u ↦ ⟨u, ?_⟩, fun p v ↦ ⟨v, ?_⟩⟩
    · rw [duplicatorPebbleWins_zero, isPartialIso_iff]
      refine ⟨fun i x y hi ↦ ?_, fun i j x₁ y₁ x₂ y₂ hi hj ↦ ?_⟩
      · by_cases hip : i = p
        · subst hip; simp only [PebblePos.place_apply, Function.update_self, Option.some.injEq,
            Prod.mk.injEq] at hi; rw [← hi.1, ← hi.2]
        · simp [PebblePos.place_apply, PebblePos.empty_apply, Function.update_of_ne hip] at hi
      · by_cases hip : i = p <;> by_cases hjp : j = p
        · subst hip; subst hjp
          simp only [PebblePos.place_apply, Function.update_self, Option.some.injEq,
            Prod.mk.injEq] at hi hj
          rw [← hi.1, ← hi.2, ← hj.1, ← hj.2]; simp [ColoredGraph.adj_irrefl]
        · simp [PebblePos.place_apply, PebblePos.empty_apply, Function.update_of_ne hjp] at hj
        · simp [PebblePos.place_apply, PebblePos.empty_apply, Function.update_of_ne hip] at hi
        · simp [PebblePos.place_apply, PebblePos.empty_apply, Function.update_of_ne hip] at hi
    · rw [duplicatorPebbleWins_zero, isPartialIso_iff]
      refine ⟨fun i x y hi ↦ ?_, fun i j x₁ y₁ x₂ y₂ hi hj ↦ ?_⟩
      · by_cases hip : i = p
        · subst hip; simp only [PebblePos.place_apply, Function.update_self, Option.some.injEq,
            Prod.mk.injEq] at hi; rw [← hi.1, ← hi.2]
        · simp [PebblePos.place_apply, PebblePos.empty_apply, Function.update_of_ne hip] at hi
      · by_cases hip : i = p <;> by_cases hjp : j = p
        · subst hip; subst hjp
          simp only [PebblePos.place_apply, Function.update_self, Option.some.injEq,
            Prod.mk.injEq] at hi hj
          rw [← hi.1, ← hi.2, ← hj.1, ← hj.2]; simp [ColoredGraph.adj_irrefl]
        · simp [PebblePos.place_apply, PebblePos.empty_apply, Function.update_of_ne hjp] at hj
        · simp [PebblePos.place_apply, PebblePos.empty_apply, Function.update_of_ne hip] at hi
        · simp [PebblePos.place_apply, PebblePos.empty_apply, Function.update_of_ne hip] at hi
  have hdupAll1 : ∀ r : ℕ, ∀ P : PebblePos 1 (Fin 2) (Fin 2),
      (∀ i u v, P i = some (u, v) → u = v) → DuplicatorPebbleWins G H r P := by
    intro r
    induction r with
    | zero =>
      intro P hP
      rw [duplicatorPebbleWins_zero, isPartialIso_iff]
      refine ⟨fun i u v hi ↦ by rw [hP i u v hi], fun i j u₁ v₁ u₂ v₂ hi hj ↦ ?_⟩
      have hij : i = j := Subsingleton.elim i j
      subst hij
      rw [hi] at hj
      simp only [Option.some.injEq, Prod.mk.injEq] at hj
      rw [← hj.1, ← hj.2]; simp [ColoredGraph.adj_irrefl]
    | succ r ih =>
      intro P hP
      rw [duplicatorPebbleWins_succ]
      refine ⟨(ih P hP).partialIso, fun p u ↦ ⟨u, ih _ fun i x y hi ↦ ?_⟩,
        fun p v ↦ ⟨v, ih _ fun i x y hi ↦ ?_⟩⟩
      · have hip : i = p := Subsingleton.elim i p
        subst hip
        simp only [PebblePos.place_apply, Function.update_self, Option.some.injEq,
          Prod.mk.injEq] at hi
        rw [← hi.1, ← hi.2]
      · have hip : i = p := Subsingleton.elim i p
        subst hip
        simp only [PebblePos.place_apply, Function.update_self, Option.some.injEq,
          Prod.mk.injEq] at hi
        rw [← hi.1, ← hi.2]
  exact ⟨G, H, hnoEmpty, hder, hdup1, fun r ↦
    hdupAll1 r PebblePos.empty (fun _ _ _ h ↦ by simp [PebblePos.empty_apply] at h)⟩

end LogicEquiv

end Papers.arxiv_2407_17947
