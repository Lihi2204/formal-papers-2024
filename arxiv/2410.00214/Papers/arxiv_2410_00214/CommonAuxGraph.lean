module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Diamantidis, Takis
   Konstantopoulos, Linglong Yuan, "A combinatorial approach to phase transitions in random
   graph isomorphism problems", arXiv:2410.00214, https://arxiv.org/abs/2410.00214. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00214.BipartitePathsCycles

import Mathlib.Order.SymmDiff
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Auxiliary Edge Graph and Component Identities for Common Subgraphs

Construction and analysis of the bipartite auxiliary edge graph `\mathcal{T}(f, g)` associated to a
pair of `m`-element partial injections `f, g : PartialInj U V m` in Section 4 of
Diamantidis–Konstantopoulos–Yuan (`arXiv:2410.00214`):

1. First moment of `isPartialIso` (`prob_isPartialIso_eq`) and `partialIsoCount`
   (`integral_partialIsoCount_eq`).
2. Auxiliary edge graph `commonAuxGraph f g` on `CommonLeftVerts f g ⊕ CommonRightVerts f g`,
   satisfying `IsBipartiteSum` and `HasDegOneOrTwo`, together with component classes
   `commonCompClass`, `commonCycleCompClass`, `commonPathDiagCompClass`, and their path/cycle
   classification.
3. Exact joint probability `prob_both_isPartialIso_eq` (both over connected components and grouped
   by `(j, k)`) and second moment `integral_partialIsoCount_sq_eq`.
4. Overlap sets `agreeDomSet` (`Z(f, g)`), `agreeEdgeSet` (`\mathcal{Z}(f, g)`),
   `commonLeftDegOneSet` (`\mathcal{L}_1(f, g)`), `commonRightDegOneSet` (`\mathcal{R}_1(f, g)`),
   exact component-class sum identities, signed balance and cycle/path bounds, and sharp two-sided
   bounds on `(agreeEdgeSet f g).card`, all proved under standard Lean axioms.

## Main declarations

- `prob_isPartialIso_eq`, `integral_partialIsoCount_eq`.
- `commonLeftSet`, `CommonLeftVerts`, `commonRightSet`, `CommonRightVerts`, `commonAuxGraph`,
  `isBipartiteSum_commonAuxGraph`, `hasDegOneOrTwo_commonAuxGraph`.
- `commonCompClass`, `commonCycleCompClass`, `commonPathDiagCompClass`,
  `commonCycleCompClass_one_eq_empty`, `commonCompClass_nonempty_imp`,
  `commonCompClass_eq_empty_unless`, `commonCompClass_isComponentPath_of_diff_one`,
  `commonCompClass_diag_isPath_or_isCycle`.
- `prob_both_isPartialIso_eq`, `prob_both_isPartialIso_eq_prod_classes`,
  `integral_partialIsoCount_sq_eq`.
- `agreeDomSet`, `agreeEdgeSet`, `commonLeftDegOneSet`, `commonRightDegOneSet`,
  `card_commonLeftVerts_eq`, `card_commonRightVerts_eq`, `card_commonLeftDegOne_eq`,
  `card_commonRightDegOne_eq`.
- `sum_commonZigzag_diff_eq_int`, `sum_commonDegTwo_classes_eq`, `two_mul_sum_commonCycles_le`,
  `sum_commonCycles_le_half`, `sub_le_two_mul_sum_commonLeftSubOne`,
  `half_sub_le_sum_commonLeftSubOne`, `card_agreeEdgeSet_bounds`, `card_agreeEdgeSet_bounds_real`.

## Source correspondence

- `isomphasetr_arxivV2.tex` `\label{crito}` (L1709–1722):
  `prob_isPartialIso_eq`, `integral_partialIsoCount_eq`.
- `isomphasetr_arxivV2.tex` Sec. 4.2.1 & `\label{ccut}` (L1808–1920):
  `commonAuxGraph`, `commonCompClass_nonempty_imp`, `commonCompClass_eq_empty_unless`,
  `commonCompClass_isComponentPath_of_diff_one`, `commonCompClass_diag_isPath_or_isCycle`.
- `isomphasetr_arxivV2.tex` `\label{propN2tris}` (L1933–1996):
  `prob_both_isPartialIso_eq`, `prob_both_isPartialIso_eq_prod_classes`,
  `integral_partialIsoCount_sq_eq`.
- `isomphasetr_arxivV2.tex` `\label{sigmaident}` (L2021–2067, repaired):
  `card_commonLeftVerts_eq`, `card_commonRightVerts_eq`, `card_commonLeftDegOne_eq`,
  `card_commonRightDegOne_eq`.
- `isomphasetr_arxivV2.tex` `\label{por1}`–`\label{por4}` (L2070–2099):
  `sum_commonZigzag_diff_eq_int`, `sum_commonDegTwo_classes_eq`, `two_mul_sum_commonCycles_le`,
  `sub_le_two_mul_sum_commonLeftSubOne`.
- `isomphasetr_arxivV2.tex` `\label{lambduplem}` (L2101–2132):
  `card_agreeEdgeSet_bounds`, `card_agreeEdgeSet_bounds_real`.

## Formalization Notes

- In `isomphasetr_arxivV2.tex` (`arXiv:2410.00214v2`) Lemma `\label{sigmaident}` (Eqs.
  `\label{left}`–`\label{right1}`, L2021–2043), the displayed right-hand sides write
  `\binom{|Z|}{2}` in `\eqref{left}` and `\eqref{left1}` and `\binom{|\mathcal{Z}|}{2}` (and
  `\binom{\mathcal{Z}}{2}`) in `\eqref{right}` and `\eqref{right1}`, where `Z = Z(f, g)` is the
  pointwise agreement set and `\mathcal{Z} = \mathcal{Z}(f, g)` is the edge agreement set. By
  inclusion-exclusion on `\mathcal{P}_2(\mathrm{dom}\,f) \cup \mathcal{P}_2(\mathrm{dom}\,g)` and
  `\mathcal{P}_2(\mathrm{ran}\,f) \cup \mathcal{P}_2(\mathrm{ran}\,g)`, the intersection terms are
  `\binom{d}{2}` with `d = |\mathrm{dom}\,f \cap \mathrm{dom}\,g|` in `\eqref{left}` and
  `\eqref{left1}`, and `\binom{r}{2}` with `r = |\mathrm{ran}\,f \cap \mathrm{ran}\,g|` in
  `\eqref{right}` and `\eqref{right1}`. Indeed, the paper immediately uses these repaired values
  `\binom{d}{2}` and `\binom{r}{2}` in Corollary `\label{por1}`–`\label{por4}` (L2070–2099).
-/

public section

namespace Papers.arxiv_2410_00214

open MeasureTheory SimpleGraph
open scoped Finset symmDiff

/-! ### 1. Auxiliary edge graph `\mathcal{T}(f, g)` and vertex degrees -/

section AuxGraph

/-- Left vertex finset `\mathcal{L}(f, g) = \mathcal{P}_2(\mathrm{dom}\,f) \cup
\mathcal{P}_2(\mathrm{dom}\,g)` of the common-subgraph auxiliary edge graph. -/
def commonLeftSet {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V] {m : ℕ}
    (f g : PartialInj U V m) : Finset (EdgePair U) :=
  pairFinset f.dom ∪ pairFinset g.dom

/-- Unfolding lemma for `commonLeftSet`. -/
theorem commonLeftSet_def {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V] {m : ℕ}
    (f g : PartialInj U V m) :
    commonLeftSet f g = pairFinset f.dom ∪ pairFinset g.dom := by
  rw [commonLeftSet]

/-- Membership criterion for `commonLeftSet`. -/
@[simp]
theorem mem_commonLeftSet_iff {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V] {m : ℕ}
    {f g : PartialInj U V m} {e : EdgePair U} :
    e ∈ commonLeftSet f g ↔ e ∈ pairFinset f.dom ∨ e ∈ pairFinset g.dom := by
  rw [commonLeftSet, Finset.mem_union]

/-- Subtype of left vertices `\mathcal{L}(f, g)` of `\mathcal{T}(f, g)`. -/
abbrev CommonLeftVerts {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V] {m : ℕ}
    (f g : PartialInj U V m) : Type _ :=
  {e : EdgePair U // e ∈ commonLeftSet f g}

/-- Right vertex finset `\mathcal{R}(f, g) = \mathcal{P}_2(\mathrm{ran}\,f) \cup
\mathcal{P}_2(\mathrm{ran}\,g)` of the common-subgraph auxiliary edge graph. -/
def commonRightSet {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] {m : ℕ}
    (f g : PartialInj U V m) : Finset (EdgePair V) :=
  pairFinset f.ran ∪ pairFinset g.ran

/-- Unfolding lemma for `commonRightSet`. -/
theorem commonRightSet_def {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {m : ℕ} (f g : PartialInj U V m) :
    commonRightSet f g = pairFinset f.ran ∪ pairFinset g.ran := by
  rw [commonRightSet]

/-- Membership criterion for `commonRightSet`. -/
@[simp]
theorem mem_commonRightSet_iff {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] {m : ℕ} {f g : PartialInj U V m} {e' : EdgePair V} :
    e' ∈ commonRightSet f g ↔ e' ∈ pairFinset f.ran ∨ e' ∈ pairFinset g.ran := by
  rw [commonRightSet, Finset.mem_union]

/-- Subtype of right vertices `\mathcal{R}(f, g)` of `\mathcal{T}(f, g)`. -/
abbrev CommonRightVerts {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {m : ℕ} (f g : PartialInj U V m) : Type _ :=
  {e' : EdgePair V // e' ∈ commonRightSet f g}

/-- Bipartite auxiliary edge graph `\mathcal{T}(f, g)` on
`CommonLeftVerts f g ⊕ CommonRightVerts f g`, with an edge between `.inl e` and `.inr e'` iff
`f` or `g` maps `e` to `e'`. -/
def commonAuxGraph {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] {m : ℕ}
    (f g : PartialInj U V m) : SimpleGraph (CommonLeftVerts f g ⊕ CommonRightVerts f g) where
  Adj u v :=
    match u, v with
    | .inl e, .inr e' => f.mapEdge? e.1 = some e'.1 ∨ g.mapEdge? e.1 = some e'.1
    | .inr e', .inl e => f.mapEdge? e.1 = some e'.1 ∨ g.mapEdge? e.1 = some e'.1
    | .inl _, .inl _ => False
    | .inr _, .inr _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

/-- Adjacency between `.inl e` and `.inr e'` in `commonAuxGraph f g`. -/
@[simp]
theorem commonAuxGraph_adj_inl_inr {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) (e : CommonLeftVerts f g)
    (e' : CommonRightVerts f g) :
    (commonAuxGraph f g).Adj (.inl e) (.inr e') ↔
      f.mapEdge? e.1 = some e'.1 ∨ g.mapEdge? e.1 = some e'.1 := by
  unfold commonAuxGraph; rfl

/-- Adjacency between `.inr e'` and `.inl e` in `commonAuxGraph f g`. -/
@[simp]
theorem commonAuxGraph_adj_inr_inl {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) (e' : CommonRightVerts f g)
    (e : CommonLeftVerts f g) :
    (commonAuxGraph f g).Adj (.inr e') (.inl e) ↔
      f.mapEdge? e.1 = some e'.1 ∨ g.mapEdge? e.1 = some e'.1 := by
  unfold commonAuxGraph; rfl

/-- No two left vertices are adjacent in `commonAuxGraph f g`. -/
@[simp]
theorem commonAuxGraph_not_adj_inl_inl {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) (e₁ e₂ : CommonLeftVerts f g) :
    ¬ (commonAuxGraph f g).Adj (.inl e₁) (.inl e₂) := by
  unfold commonAuxGraph; exact id

/-- No two right vertices are adjacent in `commonAuxGraph f g`. -/
@[simp]
theorem commonAuxGraph_not_adj_inr_inr {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) (e₁' e₂' : CommonRightVerts f g) :
    ¬ (commonAuxGraph f g).Adj (.inr e₁') (.inr e₂') := by
  unfold commonAuxGraph; exact id

/-- Decidable adjacency instance for `commonAuxGraph f g`. -/
instance instDecidableRelCommonAuxGraphAdj {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) :
    DecidableRel (commonAuxGraph f g).Adj := fun u v ↦
  match u, v with
  | .inl e₁, .inl e₂ => isFalse (commonAuxGraph_not_adj_inl_inl f g e₁ e₂)
  | .inl e, .inr e' => decidable_of_iff' _ (commonAuxGraph_adj_inl_inr f g e e')
  | .inr e', .inl e => decidable_of_iff' _ (commonAuxGraph_adj_inr_inl f g e' e)
  | .inr e₁', .inr e₂' => isFalse (commonAuxGraph_not_adj_inr_inr f g e₁' e₂')

/-- `commonAuxGraph f g` is bipartite between `CommonLeftVerts f g` and `CommonRightVerts f g`. -/
theorem isBipartiteSum_commonAuxGraph {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) :
    IsBipartiteSum (commonAuxGraph f g) := by
  rw [isBipartiteSum_iff]
  intro u v hadj
  cases u <;> cases v
  · exact False.elim (commonAuxGraph_not_adj_inl_inl f g _ _ hadj)
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact False.elim (commonAuxGraph_not_adj_inr_inr f g _ _ hadj)

private lemma card_pair_or_singleton {α : Type*} [DecidableEq α] (a b : α) :
    ({a, b} : Finset α).card = if a = b then 1 else 2 := by
  split_ifs with h
  · subst h; simp
  · exact Finset.card_pair h

private lemma degree_inl_commonAuxGraph_cases {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m)
    (e : CommonLeftVerts f g) :
    ((commonAuxGraph f g).degree (.inl e) = 1 ↔
      (e.1 ∈ pairFinset f.dom ∧ e.1 ∈ pairFinset g.dom ∧ f.mapEdge? e.1 = g.mapEdge? e.1) ∨
        e.1 ∈ symmDiff (pairFinset f.dom) (pairFinset g.dom)) ∧
      ((commonAuxGraph f g).degree (.inl e) = 1 ∨ (commonAuxGraph f g).degree (.inl e) = 2) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have he := mem_commonLeftSet_iff.mp e.2
  by_cases hf : e.1 ∈ pairFinset f.dom <;> by_cases hg : e.1 ∈ pairFinset g.dom
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ((f.mapEdge?_eq_some_iff e.1).mpr hf)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ((g.mapEdge?_eq_some_iff e.1).mpr hg)
    let rx : CommonRightVerts f g :=
      ⟨x, mem_commonRightSet_iff.mpr (Or.inl (f.mapEdge?_mem_ran hx))⟩
    let ry : CommonRightVerts f g :=
      ⟨y, mem_commonRightSet_iff.mpr (Or.inr (g.mapEdge?_mem_ran hy))⟩
    have hn : (commonAuxGraph f g).neighborFinset (.inl e) = {.inr rx, .inr ry} := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      cases w with
      | inl a => simp
      | inr b =>
        simp only [commonAuxGraph_adj_inl_inr, hx, hy, Option.some.injEq, Sum.inr.injEq,
          Subtype.ext_iff, rx, ry]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl h1.symm) (fun h2 ↦ Or.inr h2.symm),
          fun h ↦ h.elim (fun h1 ↦ Or.inl h1.symm) (fun h2 ↦ Or.inr h2.symm)⟩
    rw [hn, card_pair_or_singleton]
    have hxy : (.inr rx : CommonLeftVerts f g ⊕ CommonRightVerts f g) = .inr ry ↔
        f.mapEdge? e.1 = g.mapEdge? e.1 := by
      simp [hx, hy, rx, ry, Subtype.ext_iff]
    have hnsd : e.1 ∉ symmDiff (pairFinset f.dom) (pairFinset g.dom) := by
      simp [Finset.mem_symmDiff, hf, hg]
    split_ifs with heq
    · exact ⟨by simp [hf, hg, hnsd, hxy.mp heq], Or.inl rfl⟩
    · exact ⟨by simp [hf, hg, hnsd, hxy.not.mp heq], Or.inr rfl⟩
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ((f.mapEdge?_eq_some_iff e.1).mpr hf)
    have hgn : g.mapEdge? e.1 = none :=
      Option.eq_none_iff_forall_not_mem.mpr fun y hy ↦
        hg ((g.mapEdge?_eq_some_iff e.1).mp (Option.isSome_iff_exists.mpr ⟨y, hy⟩))
    let rx : CommonRightVerts f g :=
      ⟨x, mem_commonRightSet_iff.mpr (Or.inl (f.mapEdge?_mem_ran hx))⟩
    have hn : (commonAuxGraph f g).neighborFinset (.inl e) = {.inr rx} := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      cases w with
      | inl a => simp
      | inr b =>
        simp only [commonAuxGraph_adj_inl_inr, hx, hgn, Option.some.injEq, reduceCtorEq, or_false,
          Sum.inr.injEq, Subtype.ext_iff, rx]
        exact ⟨Eq.symm, Eq.symm⟩
    rw [hn, Finset.card_singleton]
    have hsd : e.1 ∈ symmDiff (pairFinset f.dom) (pairFinset g.dom) := by
      simp [Finset.mem_symmDiff, hf, hg]
    exact ⟨by simp [hsd], Or.inl rfl⟩
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ((g.mapEdge?_eq_some_iff e.1).mpr hg)
    have hfn : f.mapEdge? e.1 = none :=
      Option.eq_none_iff_forall_not_mem.mpr fun x hx ↦
        hf ((f.mapEdge?_eq_some_iff e.1).mp (Option.isSome_iff_exists.mpr ⟨x, hx⟩))
    let ry : CommonRightVerts f g :=
      ⟨y, mem_commonRightSet_iff.mpr (Or.inr (g.mapEdge?_mem_ran hy))⟩
    have hn : (commonAuxGraph f g).neighborFinset (.inl e) = {.inr ry} := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      cases w with
      | inl a => simp
      | inr b =>
        simp only [commonAuxGraph_adj_inl_inr, hfn, hy, Option.some.injEq, reduceCtorEq, false_or,
          Sum.inr.injEq, Subtype.ext_iff, ry]
        exact ⟨Eq.symm, Eq.symm⟩
    rw [hn, Finset.card_singleton]
    have hsd : e.1 ∈ symmDiff (pairFinset f.dom) (pairFinset g.dom) := by
      simp [Finset.mem_symmDiff, hf, hg]
    exact ⟨by simp [hsd], Or.inl rfl⟩
  · exact False.elim (he.elim hf hg)

private lemma degree_inr_eq_degree_inl_symm {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m)
    (e' : CommonRightVerts f g) :
    (commonAuxGraph f g).degree (.inr e') =
      (commonAuxGraph f.symm g.symm).degree
        (.inl ⟨e'.1, by simpa [commonLeftSet_def, commonRightSet_def] using e'.2⟩) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij
    (fun w hw ↦ match w, hw with
      | .inl a, _ => .inr ⟨a.1, by simpa [commonRightSet_def, commonLeftSet_def] using a.2⟩
      | .inr _, hb => False.elim (commonAuxGraph_not_adj_inr_inr f g _ _
          ((SimpleGraph.mem_neighborFinset _ _ _).mp hb)))
    ?_ ?_ ?_
  · rintro (a | b) hw
    · simp only [SimpleGraph.mem_neighborFinset, commonAuxGraph_adj_inr_inl,
        commonAuxGraph_adj_inl_inr, PartialInj.symm_mapEdge?_eq_some] at hw ⊢
      exact hw
    · exact False.elim (commonAuxGraph_not_adj_inr_inr f g _ _
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hw))
  · rintro (a₁ | _) hw₁ (a₂ | _) hw₂ heq
    · simp only [Sum.inr.injEq, Subtype.ext_iff] at heq
      exact congrArg Sum.inl (Subtype.ext (Subtype.ext heq))
    · exact False.elim (commonAuxGraph_not_adj_inr_inr f g _ _
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hw₂))
    · exact False.elim (commonAuxGraph_not_adj_inr_inr f g _ _
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hw₁))
    · exact False.elim (commonAuxGraph_not_adj_inr_inr f g _ _
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hw₁))
  · rintro (_ | b) hw
    · exact False.elim (commonAuxGraph_not_adj_inl_inl f.symm g.symm _ _
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hw))
    · refine ⟨.inl ⟨b.1, by simpa [commonLeftSet_def, commonRightSet_def] using b.2⟩, ?_,
        by simp⟩
      simp only [SimpleGraph.mem_neighborFinset, commonAuxGraph_adj_inr_inl,
        commonAuxGraph_adj_inl_inr, PartialInj.symm_mapEdge?_eq_some] at hw ⊢
      exact hw

private lemma degree_inr_commonAuxGraph_cases {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m)
    (e' : CommonRightVerts f g) :
    ((commonAuxGraph f g).degree (.inr e') = 1 ↔
      (e'.1 ∈ pairFinset f.ran ∧ e'.1 ∈ pairFinset g.ran ∧
          f.symm.mapEdge? e'.1 = g.symm.mapEdge? e'.1) ∨
        e'.1 ∈ symmDiff (pairFinset f.ran) (pairFinset g.ran)) ∧
      ((commonAuxGraph f g).degree (.inr e') = 1 ∨ (commonAuxGraph f g).degree (.inr e') = 2) := by
  rw [degree_inr_eq_degree_inl_symm f g e']
  simpa using degree_inl_commonAuxGraph_cases f.symm g.symm
    ⟨e'.1, by simpa [commonLeftSet_def, commonRightSet_def] using e'.2⟩

/-- Every vertex of `commonAuxGraph f g` has degree `1` or `2`. -/
theorem hasDegOneOrTwo_commonAuxGraph {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) :
    HasDegOneOrTwo (commonAuxGraph f g) := by
  rw [hasDegOneOrTwo_iff]
  rintro (e | e')
  · exact (degree_inl_commonAuxGraph_cases f g e).2
  · exact (degree_inr_commonAuxGraph_cases f g e').2

end AuxGraph

/-! ### 2. Component classes and path/cycle classification -/

section ComponentClasses

/-- Connected components `\mathcal{C}_{j,k}(f, g)` of `commonAuxGraph f g` with `j` left vertices
and `k` right vertices. -/
noncomputable def commonCompClass {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) (j k : ℕ) :
    Finset (commonAuxGraph f g).ConnectedComponent :=
  Finset.univ.filter fun C ↦
    leftCount (commonAuxGraph f g) C = j ∧ rightCount (commonAuxGraph f g) C = k

/-- Unfolding lemma for `commonCompClass`. -/
theorem commonCompClass_def {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) (j k : ℕ) :
    commonCompClass f g j k =
      Finset.univ.filter fun C ↦
        leftCount (commonAuxGraph f g) C = j ∧ rightCount (commonAuxGraph f g) C = k := by
  rw [commonCompClass]

/-- Membership criterion for `commonCompClass`. -/
@[simp]
theorem mem_commonCompClass_iff {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} {f g : PartialInj U V m} {j k : ℕ}
    {C : (commonAuxGraph f g).ConnectedComponent} :
    C ∈ commonCompClass f g j k ↔
      leftCount (commonAuxGraph f g) C = j ∧ rightCount (commonAuxGraph f g) C = k := by
  rw [commonCompClass, Finset.mem_filter]; simp

/-- Diagonal all-degree-`2` cycle component class `\mathcal{C}_{j,j}^o(f, g)`. -/
noncomputable def commonCycleCompClass {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) (j : ℕ) :
    Finset (commonAuxGraph f g).ConnectedComponent :=
  (commonCompClass f g j j).filter fun C ↦ isAllDegTwo (commonAuxGraph f g) C

/-- Unfolding lemma for `commonCycleCompClass`. -/
theorem commonCycleCompClass_def {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) (j : ℕ) :
    commonCycleCompClass f g j =
      (commonCompClass f g j j).filter fun C ↦ isAllDegTwo (commonAuxGraph f g) C := by
  rw [commonCycleCompClass]

/-- Membership criterion for `commonCycleCompClass`. -/
@[simp]
theorem mem_commonCycleCompClass_iff {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} {f g : PartialInj U V m} {j : ℕ}
    {C : (commonAuxGraph f g).ConnectedComponent} :
    C ∈ commonCycleCompClass f g j ↔
      C ∈ commonCompClass f g j j ∧ isAllDegTwo (commonAuxGraph f g) C := by
  rw [commonCycleCompClass, Finset.mem_filter]

/-- Diagonal path component class `\mathcal{C}_{j,j}^*(f, g)`. -/
noncomputable def commonPathDiagCompClass {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) (j : ℕ) :
    Finset (commonAuxGraph f g).ConnectedComponent :=
  (commonCompClass f g j j).filter fun C ↦ ¬ isAllDegTwo (commonAuxGraph f g) C

/-- Unfolding lemma for `commonPathDiagCompClass`. -/
theorem commonPathDiagCompClass_def {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) (j : ℕ) :
    commonPathDiagCompClass f g j =
      (commonCompClass f g j j).filter fun C ↦ ¬ isAllDegTwo (commonAuxGraph f g) C := by
  rw [commonPathDiagCompClass]

/-- Membership criterion for `commonPathDiagCompClass`. -/
@[simp]
theorem mem_commonPathDiagCompClass_iff {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} {f g : PartialInj U V m} {j : ℕ}
    {C : (commonAuxGraph f g).ConnectedComponent} :
    C ∈ commonPathDiagCompClass f g j ↔
      C ∈ commonCompClass f g j j ∧ ¬ isAllDegTwo (commonAuxGraph f g) C := by
  rw [commonPathDiagCompClass, Finset.mem_filter]

/-- Partition `(commonCompClass f g j j).card = (commonPathDiagCompClass f g j).card +
(commonCycleCompClass f g j).card`. -/
theorem card_commonCompClass_diag_eq {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) (j : ℕ) :
    (commonCompClass f g j j).card =
      (commonPathDiagCompClass f g j).card + (commonCycleCompClass f g j).card := by
  rw [commonPathDiagCompClass_def, commonCycleCompClass_def, add_comm]
  exact ((commonCompClass f g j j).card_filter_add_card_filter_not _).symm

/-- There are no `2`-cycles in `commonAuxGraph f g`: `\mathcal{C}_{1,1}^o(f, g) = \emptyset`. -/
@[simp]
theorem commonCycleCompClass_one_eq_empty {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) :
    commonCycleCompClass f g 1 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro C hC
  obtain ⟨hmem, hall⟩ := mem_commonCycleCompClass_iff.mp hC
  obtain ⟨hj, _⟩ := mem_commonCompClass_iff.mp hmem
  rcases component_degOne_and_counts_cases (isBipartiteSum_commonAuxGraph f g)
      (hasDegOneOrTwo_commonAuxGraph f g) C with
    ⟨_, _, _, h2le, _⟩ | ⟨_, _, _, hnot⟩ | ⟨_, _, _, hnot⟩ | ⟨_, _, _, hnot⟩
  · omega
  · exact hnot hall
  · exact hnot hall
  · exact hnot hall

/-- Every nonempty component class `commonCompClass f g j k` satisfies `1 ≤ j`, `1 ≤ k`, and
`j + 1 = k ∨ j = k ∨ k + 1 = j`. -/
theorem commonCompClass_nonempty_imp {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} {f g : PartialInj U V m} {j k : ℕ}
    (hne : (commonCompClass f g j k).Nonempty) :
    1 ≤ j ∧ 1 ≤ k ∧ (j + 1 = k ∨ j = k ∨ k + 1 = j) := by
  rcases hne with ⟨C, hC⟩
  obtain ⟨rfl, rfl⟩ := mem_commonCompClass_iff.mp hC
  have hpos := leftCount_pos_and_rightCount_pos (isBipartiteSum_commonAuxGraph f g)
    (hasDegOneOrTwo_commonAuxGraph f g) C
  refine ⟨hpos.1, hpos.2, ?_⟩
  rcases component_degOne_and_counts_cases (isBipartiteSum_commonAuxGraph f g)
      (hasDegOneOrTwo_commonAuxGraph f g) C with
    ⟨_, _, hlr, _, _⟩ | ⟨_, _, hlr, _⟩ | ⟨_, _, hlr, _⟩ | ⟨_, _, hrl, _⟩ <;> omega

/-- `commonCompClass f g j k` is empty unless `j + 1 = k`, `j = k`, or `k + 1 = j`. -/
theorem commonCompClass_eq_empty_unless {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) {j k : ℕ}
    (h : ¬ (j + 1 = k ∨ j = k ∨ k + 1 = j)) :
    commonCompClass f g j k = ∅ := by
  by_contra hne
  exact h (commonCompClass_nonempty_imp (Finset.nonempty_of_ne_empty hne)).2.2

/-- Off-diagonal components (`j + 1 = k` or `k + 1 = j`) of `commonAuxGraph f g` are spanning
paths. -/
theorem commonCompClass_isComponentPath_of_diff_one {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} {f g : PartialInj U V m} {j k : ℕ}
    {C : (commonAuxGraph f g).ConnectedComponent} (hC : C ∈ commonCompClass f g j k)
    (hdiff : j + 1 = k ∨ k + 1 = j) :
    IsComponentPath (commonAuxGraph f g) C := by
  obtain ⟨rfl, rfl⟩ := mem_commonCompClass_iff.mp hC
  refine isComponentPath_of_count_diff_one (isBipartiteSum_commonAuxGraph f g)
    (hasDegOneOrTwo_commonAuxGraph f g) ?_
  omega

/-- Diagonal components `C ∈ commonCompClass f g j j` partition into spanning paths in
`commonPathDiagCompClass f g j` and spanning cycles in `commonCycleCompClass f g j`. -/
theorem commonCompClass_diag_isPath_or_isCycle {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} {f g : PartialInj U V m} {j : ℕ}
    {C : (commonAuxGraph f g).ConnectedComponent} (hC : C ∈ commonCompClass f g j j) :
    (C ∈ commonPathDiagCompClass f g j ∧ IsComponentPath (commonAuxGraph f g) C) ∨
      (C ∈ commonCycleCompClass f g j ∧ IsComponentCycle (commonAuxGraph f g) C) := by
  obtain ⟨hj, hk⟩ := mem_commonCompClass_iff.mp hC
  rcases isComponentPath_or_cycle_of_leftCount_eq_rightCount (isBipartiteSum_commonAuxGraph f g)
      (hasDegOneOrTwo_commonAuxGraph f g) (hj.trans hk.symm) with
    ⟨hnot, hp⟩ | ⟨hall, hc⟩
  · exact Or.inl ⟨mem_commonPathDiagCompClass_iff.mpr ⟨hC, hnot⟩, hp⟩
  · exact Or.inr ⟨mem_commonCycleCompClass_iff.mpr ⟨hC, hall⟩, hc⟩

end ComponentClasses

/-! ### 3. Joint isomorphism probabilities and first/second moments -/

section Moments

/-- Upper bound `leftCount ≤ 2 * m.choose 2` and `rightCount ≤ 2 * m.choose 2` on components of
`commonAuxGraph f g`. -/
theorem leftCount_and_rightCount_le_two_mul_choose {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m)
    (C : (commonAuxGraph f g).ConnectedComponent) :
    leftCount (commonAuxGraph f g) C ≤ 2 * m.choose 2 ∧
      rightCount (commonAuxGraph f g) C ≤ 2 * m.choose 2 := by
  have hL : leftCount (commonAuxGraph f g) C ≤ Fintype.card (CommonLeftVerts f g) := by
    rw [leftCount_def]
    exact Finset.card_le_univ _
  have hR : rightCount (commonAuxGraph f g) C ≤ Fintype.card (CommonRightVerts f g) := by
    rw [rightCount_def]
    exact Finset.card_le_univ _
  have hcL : Fintype.card (CommonLeftVerts f g) ≤ 2 * m.choose 2 := by
    rw [Fintype.card_coe, commonLeftSet_def]
    calc
      (pairFinset f.dom ∪ pairFinset g.dom).card
          ≤ (pairFinset f.dom).card + (pairFinset g.dom).card := Finset.card_union_le _ _
      _ = 2 * m.choose 2 := by simp [two_mul]
  have hcR : Fintype.card (CommonRightVerts f g) ≤ 2 * m.choose 2 := by
    rw [Fintype.card_coe, commonRightSet_def]
    calc
      (pairFinset f.ran ∪ pairFinset g.ran).card
          ≤ (pairFinset f.ran).card + (pairFinset g.ran).card := Finset.card_union_le _ _
      _ = 2 * m.choose 2 := by simp [two_mul]
  exact ⟨hL.trans hcL, hR.trans hcR⟩

/-- Exact joint probability that both `f` and `g` are partial graph isomorphisms, expressed as a
product over connected components of `commonAuxGraph f g`. -/
theorem prob_both_isPartialIso_eq {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) (p q : unitInterval) :
    (pairGraphMeasure U V p q).real
        {z : SimpleGraph U × SimpleGraph V | isPartialIso f z.1 z.2 ∧ isPartialIso g z.1 z.2} =
      ∏ C : (commonAuxGraph f g).ConnectedComponent,
        taujk (p : ℝ) (q : ℝ)
          (leftCount (commonAuxGraph f g) C) (rightCount (commonAuxGraph f g) C) := by
  let ιL : CommonLeftVerts f g ↪ EdgePair U := ⟨Subtype.val, Subtype.val_injective⟩
  let ιR : CommonRightVerts f g ↪ EdgePair V := ⟨Subtype.val, Subtype.val_injective⟩
  have hset :
      {z : SimpleGraph U × SimpleGraph V | isPartialIso f z.1 z.2 ∧ isPartialIso g z.1 z.2} =
        {z : SimpleGraph U × SimpleGraph V |
          ∀ (a : CommonLeftVerts f g) (b : CommonRightVerts f g),
            (commonAuxGraph f g).Adj (.inl a) (.inr b) →
              ((ιL a).1 ∈ z.1.edgeSet ↔ (ιR b).1 ∈ z.2.edgeSet)} := by
    ext z
    simp only [Set.mem_ofPred_eq, isPartialIso_iff, commonAuxGraph_adj_inl_inr, ιL, ιR,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hf, hg⟩ a b (hfab | hgab)
      · have ha : a.1 ∈ pairFinset f.dom :=
          (f.mapEdge?_eq_some_iff a.1).mp (Option.isSome_iff_exists.mpr ⟨b.1, hfab⟩)
        simpa [hfab] using hf a.1 ha
      · have ha : a.1 ∈ pairFinset g.dom :=
          (g.mapEdge?_eq_some_iff a.1).mp (Option.isSome_iff_exists.mpr ⟨b.1, hgab⟩)
        simpa [hgab] using hg a.1 ha
    · intro hz
      refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
      · obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp ((f.mapEdge?_eq_some_iff e).mpr he)
        have ha : e ∈ commonLeftSet f g := mem_commonLeftSet_iff.mpr (Or.inl he)
        have hb : e' ∈ commonRightSet f g :=
          mem_commonRightSet_iff.mpr (Or.inl (f.mapEdge?_mem_ran he'))
        simpa [he'] using hz ⟨e, ha⟩ ⟨e', hb⟩ (Or.inl he')
      · obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp ((g.mapEdge?_eq_some_iff e).mpr he)
        have ha : e ∈ commonLeftSet f g := mem_commonLeftSet_iff.mpr (Or.inr he)
        have hb : e' ∈ commonRightSet f g :=
          mem_commonRightSet_iff.mpr (Or.inr (g.mapEdge?_mem_ran he'))
        simpa [he'] using hz ⟨e, ha⟩ ⟨e', hb⟩ (Or.inr he')
  rw [hset]
  exact bipartiteEdgeGraph_prob_all_eq ιL ιR (commonAuxGraph f g)
    (isBipartiteSum_commonAuxGraph f g) p q

/-- Grouped component-class product formula for the joint partial-isomorphism probability. -/
theorem prob_both_isPartialIso_eq_prod_classes {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) (p q : unitInterval) :
    (pairGraphMeasure U V p q).real
        {z : SimpleGraph U × SimpleGraph V | isPartialIso f z.1 z.2 ∧ isPartialIso g z.1 z.2} =
      ∏ jk ∈ Finset.Icc 1 (2 * m.choose 2) ×ˢ Finset.Icc 1 (2 * m.choose 2),
        taujk (p : ℝ) (q : ℝ) jk.1 jk.2 ^ (commonCompClass f g jk.1 jk.2).card := by
  classical
  rw [prob_both_isPartialIso_eq]
  let S := Finset.Icc 1 (2 * m.choose 2) ×ˢ Finset.Icc 1 (2 * m.choose 2)
  have hmaps : ∀ C ∈ (Finset.univ : Finset (commonAuxGraph f g).ConnectedComponent),
      (leftCount (commonAuxGraph f g) C, rightCount (commonAuxGraph f g) C) ∈ S := by
    intro C _
    have hpos := leftCount_pos_and_rightCount_pos (isBipartiteSum_commonAuxGraph f g)
      (hasDegOneOrTwo_commonAuxGraph f g) C
    have hle := leftCount_and_rightCount_le_two_mul_choose f g C
    simp only [S, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨hpos.1, hle.1⟩, ⟨hpos.2, hle.2⟩⟩
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  refine Finset.prod_congr rfl fun jk _ ↦ ?_
  have hfib :
      (Finset.univ.filter fun C : (commonAuxGraph f g).ConnectedComponent ↦
          (leftCount (commonAuxGraph f g) C, rightCount (commonAuxGraph f g) C) = jk) =
        commonCompClass f g jk.1 jk.2 := by
    ext C
    simp [commonCompClass_def, Prod.ext_iff]
  rw [hfib]
  have hcongr : ∀ C ∈ commonCompClass f g jk.1 jk.2,
      taujk (p : ℝ) (q : ℝ)
          (leftCount (commonAuxGraph f g) C) (rightCount (commonAuxGraph f g) C) =
        taujk (p : ℝ) (q : ℝ) jk.1 jk.2 := by
    intro C hC
    obtain ⟨hj, hk⟩ := mem_commonCompClass_iff.mp hC
    rw [hj, hk]
  rw [Finset.prod_congr rfl hcongr, Finset.prod_const]

/-- Probability that a fixed `f : PartialInj U V m` is a partial graph isomorphism equals
`\tau(p, q)^{\binom{m}{2}}`. -/
theorem prob_isPartialIso_eq {U V : Type*} [Fintype U] [Finite V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f : PartialInj U V m) (p q : unitInterval) :
    (pairGraphMeasure U V p q).real {z : SimpleGraph U × SimpleGraph V | isPartialIso f z.1 z.2} =
      tau (p : ℝ) (q : ℝ) ^ m.choose 2 := by
  classical
  cases nonempty_fintype V
  have hset :
      {z : SimpleGraph U × SimpleGraph V | isPartialIso f z.1 z.2} =
        {z : SimpleGraph U × SimpleGraph V | isPartialIso f z.1 z.2 ∧ isPartialIso f z.1 z.2} := by
    ext z; simp
  rw [hset, prob_both_isPartialIso_eq]
  have hdegL : ∀ a : CommonLeftVerts f f, (commonAuxGraph f f).degree (.inl a) = 1 := by
    intro a
    rw [(degree_inl_commonAuxGraph_cases f f a).1]
    have ha : a.1 ∈ pairFinset f.dom := by simpa [commonLeftSet_def] using a.2
    exact Or.inl ⟨ha, ha, rfl⟩
  have hdegR : ∀ b : CommonRightVerts f f, (commonAuxGraph f f).degree (.inr b) = 1 := by
    intro b
    rw [(degree_inr_commonAuxGraph_cases f f b).1]
    have hb : b.1 ∈ pairFinset f.ran := by simpa [commonRightSet_def] using b.2
    exact Or.inl ⟨hb, hb, rfl⟩
  have hcounts : ∀ C : (commonAuxGraph f f).ConnectedComponent,
      leftCount (commonAuxGraph f f) C = 1 ∧ rightCount (commonAuxGraph f f) C = 1 := by
    intro C
    have hpos := leftCount_pos_and_rightCount_pos (isBipartiteSum_commonAuxGraph f f)
      (hasDegOneOrTwo_commonAuxGraph f f) C
    have hL2 : leftDegTwoCount (commonAuxGraph f f) C = 0 := by
      rw [leftDegTwoCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a _; rw [hdegL a]; omega
    have hR2 : rightDegTwoCount (commonAuxGraph f f) C = 0 := by
      rw [rightDegTwoCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b _; rw [hdegR b]; omega
    have hL := leftDegOneCount_add_leftDegTwoCount (hasDegOneOrTwo_commonAuxGraph f f) C
    have hR := rightDegOneCount_add_rightDegTwoCount (hasDegOneOrTwo_commonAuxGraph f f) C
    have hle := card_degOne_in_component_le_two (hasDegOneOrTwo_commonAuxGraph f f) C
    omega
  have hcard : Fintype.card (commonAuxGraph f f).ConnectedComponent = m.choose 2 := by
    have hsum := sum_leftCount_eq_card (commonAuxGraph f f)
    simp_rw [(hcounts _).1] at hsum
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_coe] at hsum
    have hc : (commonLeftSet f f).card = m.choose 2 := by
      rw [commonLeftSet_def, Finset.union_idempotent, card_pairFinset, f.card_dom]
    exact hsum.trans hc
  have htau11 : taujk (p : ℝ) (q : ℝ) 1 1 = tau (p : ℝ) (q : ℝ) := by
    simp [tau_eq, taujk_def]
  simp_rw [(hcounts _).1, (hcounts _).2]
  rw [Finset.prod_const, Finset.card_univ, hcard, htau11]

/-- First-moment identity for the number `partialIsoCount U V m` of `m`-isomorphisms. -/
theorem integral_partialIsoCount_eq {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (m : ℕ) (p q : unitInterval) :
    (∫ z, (partialIsoCount U V m z : ℝ) ∂(pairGraphMeasure U V p q)) =
      (Fintype.card (PartialInj U V m) : ℝ) * tau (p : ℝ) (q : ℝ) ^ m.choose 2 := by
  classical
  let E : PartialInj U V m → Set (SimpleGraph U × SimpleGraph V) :=
    fun f ↦ {z | isPartialIso f z.1 z.2}
  have hfn : (fun z : SimpleGraph U × SimpleGraph V ↦ (partialIsoCount U V m z : ℝ)) =
      fun z ↦ ∑ f : PartialInj U V m,
        (E f).indicator (1 : SimpleGraph U × SimpleGraph V → ℝ) z := by
    ext z
    rw [partialIsoCount_eq_sum_nat]
    push_cast
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hf : isPartialIso f z.1 z.2 <;> simp [E, hf]
  rw [hfn, ProbabilityTheory.integral_sum_indicator_one _ _ E
    (fun _ _ ↦ (Set.toFinite _).measurableSet)]
  simp_rw [E, prob_isPartialIso_eq]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Second-moment expansion of `partialIsoCount U V m` over pairs of partial injections. -/
theorem integral_partialIsoCount_sq_eq {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (m : ℕ) (p q : unitInterval) :
    (∫ z, (partialIsoCount U V m z : ℝ) ^ 2 ∂(pairGraphMeasure U V p q)) =
      ∑ f : PartialInj U V m, ∑ g : PartialInj U V m,
        (pairGraphMeasure U V p q).real
          {z : SimpleGraph U × SimpleGraph V |
            isPartialIso f z.1 z.2 ∧ isPartialIso g z.1 z.2} := by
  classical
  let E : PartialInj U V m → Set (SimpleGraph U × SimpleGraph V) :=
    fun f ↦ {z | isPartialIso f z.1 z.2}
  have hfn : (fun z : SimpleGraph U × SimpleGraph V ↦ (partialIsoCount U V m z : ℝ) ^ 2) =
      fun z ↦ (∑ f : PartialInj U V m,
        (E f).indicator (1 : SimpleGraph U × SimpleGraph V → ℝ) z) ^ 2 := by
    ext z
    congr 1
    rw [partialIsoCount_eq_sum_nat]
    push_cast
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hf : isPartialIso f z.1 z.2 <;> simp [E, hf]
  rw [hfn, ProbabilityTheory.integral_sq_sum_indicator_one _ _ E
    (fun _ _ ↦ (Set.toFinite _).measurableSet)]
  rfl

end Moments

/-! ### 4. Overlap sets, component-class sum identities, and balance bounds -/

section OverlapIdentities

/-- Pointwise agreement set `Z(f, g) = \{u ∈ \mathrm{dom}\,f ∩ \mathrm{dom}\,g : f(u) = g(u)\}`. -/
def agreeDomSet {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V] {m : ℕ}
    (f g : PartialInj U V m) : Finset U :=
  (f.dom ∩ g.dom).filter fun u ↦ f.toFun u = g.toFun u

/-- Unfolding lemma for `agreeDomSet`. -/
theorem agreeDomSet_def {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V] {m : ℕ}
    (f g : PartialInj U V m) :
    agreeDomSet f g = (f.dom ∩ g.dom).filter fun u ↦ f.toFun u = g.toFun u := by
  rw [agreeDomSet]

/-- Membership criterion for `agreeDomSet`. -/
@[simp]
theorem mem_agreeDomSet_iff {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V] {m : ℕ}
    {f g : PartialInj U V m} {u : U} :
    u ∈ agreeDomSet f g ↔ u ∈ f.dom ∧ u ∈ g.dom ∧ f.toFun u = g.toFun u := by
  rw [agreeDomSet, Finset.mem_filter, Finset.mem_inter, and_assoc]

/-- Edge agreement set `\mathcal{Z}(f, g) = \{e ∈ \mathcal{P}_2(\mathrm{dom}\,f) ∩
\mathcal{P}_2(\mathrm{dom}\,g) : f(e) = g(e)\}`. -/
def agreeEdgeSet {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V] {m : ℕ}
    (f g : PartialInj U V m) : Finset (EdgePair U) :=
  (pairFinset f.dom ∩ pairFinset g.dom).filter fun e ↦ f.mapEdge? e = g.mapEdge? e

/-- Unfolding lemma for `agreeEdgeSet`. -/
theorem agreeEdgeSet_def {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V] {m : ℕ}
    (f g : PartialInj U V m) :
    agreeEdgeSet f g =
      (pairFinset f.dom ∩ pairFinset g.dom).filter fun e ↦ f.mapEdge? e = g.mapEdge? e := by
  rw [agreeEdgeSet]

/-- Membership criterion for `agreeEdgeSet`. -/
@[simp]
theorem mem_agreeEdgeSet_iff {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V] {m : ℕ}
    {f g : PartialInj U V m} {e : EdgePair U} :
    e ∈ agreeEdgeSet f g ↔
      e ∈ pairFinset f.dom ∧ e ∈ pairFinset g.dom ∧ f.mapEdge? e = g.mapEdge? e := by
  rw [agreeEdgeSet, Finset.mem_filter, Finset.mem_inter, and_assoc]

/-- Degree-`1` left vertex finset `\mathcal{L}_1(f, g)` of `commonAuxGraph f g`. -/
def commonLeftDegOneSet {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {m : ℕ} (f g : PartialInj U V m) : Finset (CommonLeftVerts f g) :=
  Finset.univ.filter fun e ↦ (commonAuxGraph f g).degree (.inl e) = 1

/-- Unfolding lemma for `commonLeftDegOneSet`. -/
theorem commonLeftDegOneSet_def {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) :
    commonLeftDegOneSet f g =
      Finset.univ.filter fun e ↦ (commonAuxGraph f g).degree (.inl e) = 1 := by
  rw [commonLeftDegOneSet]

/-- Membership criterion for `commonLeftDegOneSet`. -/
@[simp]
theorem mem_commonLeftDegOneSet_iff {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] {m : ℕ} {f g : PartialInj U V m} {e : CommonLeftVerts f g} :
    e ∈ commonLeftDegOneSet f g ↔ (commonAuxGraph f g).degree (.inl e) = 1 := by
  rw [commonLeftDegOneSet, Finset.mem_filter]; simp

/-- Degree-`1` right vertex finset `\mathcal{R}_1(f, g)` of `commonAuxGraph f g`. -/
def commonRightDegOneSet {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {m : ℕ} (f g : PartialInj U V m) : Finset (CommonRightVerts f g) :=
  Finset.univ.filter fun e' ↦ (commonAuxGraph f g).degree (.inr e') = 1

/-- Unfolding lemma for `commonRightDegOneSet`. -/
theorem commonRightDegOneSet_def {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) :
    commonRightDegOneSet f g =
      Finset.univ.filter fun e' ↦ (commonAuxGraph f g).degree (.inr e') = 1 := by
  rw [commonRightDegOneSet]

/-- Membership criterion for `commonRightDegOneSet`. -/
@[simp]
theorem mem_commonRightDegOneSet_iff {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] {m : ℕ} {f g : PartialInj U V m} {e' : CommonRightVerts f g} :
    e' ∈ commonRightDegOneSet f g ↔ (commonAuxGraph f g).degree (.inr e') = 1 := by
  rw [commonRightDegOneSet, Finset.mem_filter]; simp

private lemma card_agreeDomSet_le_symm {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) :
    (agreeDomSet f g).card ≤ (agreeDomSet f.symm g.symm).card := by
  rcases (agreeDomSet f g).eq_empty_or_nonempty with he | ⟨u₀, hu₀⟩
  · simp [he]
  · let v₀ : V := (f.toFun u₀).get ((f.mem_dom_iff).mp (mem_agreeDomSet_iff.mp hu₀).1)
    refine Finset.card_le_card_of_injOn
      (fun u ↦ if h : (f.toFun u).isSome then (f.toFun u).get h else v₀)
      (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_)
    · obtain ⟨huf, _, hfg⟩ := mem_agreeDomSet_iff.mp hu
      have hs := (f.mem_dom_iff).mp huf
      have hfv : f.toFun u = some ((f.toFun u).get hs) := (Option.some_get _).symm
      have hf' := f.symm_toFun_eq_some.mpr hfv
      have hg' := g.symm_toFun_eq_some.mpr (hfg.symm.trans hfv)
      simp only [hs, ↓reduceDIte, Finset.mem_coe, mem_agreeDomSet_iff, PartialInj.mem_dom_iff]
      exact ⟨by simp [hf'], by simp [hg'], hf'.trans hg'.symm⟩
    · have hs₁ := (f.mem_dom_iff).mp (mem_agreeDomSet_iff.mp hu₁).1
      have hs₂ := (f.mem_dom_iff).mp (mem_agreeDomSet_iff.mp hu₂).1
      simp only [hs₁, hs₂, ↓reduceDIte] at heq
      have h1 : f.toFun u₁ = some ((f.toFun u₁).get hs₁) := (Option.some_get _).symm
      have h2 : f.toFun u₂ = some ((f.toFun u₂).get hs₂) := (Option.some_get _).symm
      exact f.injOn (h1.trans (congrArg some heq)) h2

/-- Inversion preserves the cardinality of `agreeDomSet`. -/
theorem card_agreeDomSet_symm {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) :
    (agreeDomSet f.symm g.symm).card = (agreeDomSet f g).card :=
  le_antisymm (by simpa using card_agreeDomSet_le_symm f.symm g.symm)
    (card_agreeDomSet_le_symm f g)

private lemma card_agreeEdgeSet_le_symm {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) :
    (agreeEdgeSet f g).card ≤ (agreeEdgeSet f.symm g.symm).card := by
  rcases (agreeEdgeSet f g).eq_empty_or_nonempty with he | ⟨e₀, he₀⟩
  · simp [he]
  · let e₀' : EdgePair V :=
      (f.mapEdge? e₀).get ((f.mapEdge?_eq_some_iff e₀).mpr (mem_agreeEdgeSet_iff.mp he₀).1)
    refine Finset.card_le_card_of_injOn
      (fun e ↦ if h : (f.mapEdge? e).isSome then (f.mapEdge? e).get h else e₀')
      (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_)
    · obtain ⟨hef, _, hfg⟩ := mem_agreeEdgeSet_iff.mp he
      have hs := (f.mapEdge?_eq_some_iff e).mpr hef
      have hfe : f.mapEdge? e = some ((f.mapEdge? e).get hs) := (Option.some_get _).symm
      have hf' := f.symm_mapEdge?_eq_some.mpr hfe
      have hg' := g.symm_mapEdge?_eq_some.mpr (hfg.symm.trans hfe)
      simp only [hs, ↓reduceDIte, Finset.mem_coe, mem_agreeEdgeSet_iff,
        ← PartialInj.mapEdge?_eq_some_iff]
      exact ⟨by simp [hf'], by simp [hg'], hf'.trans hg'.symm⟩
    · have hs₁ := (f.mapEdge?_eq_some_iff e₁).mpr (mem_agreeEdgeSet_iff.mp he₁).1
      have hs₂ := (f.mapEdge?_eq_some_iff e₂).mpr (mem_agreeEdgeSet_iff.mp he₂).1
      simp only [hs₁, hs₂, ↓reduceDIte] at heq
      have h1 : f.mapEdge? e₁ = some ((f.mapEdge? e₁).get hs₁) := (Option.some_get _).symm
      have h2 : f.mapEdge? e₂ = some ((f.mapEdge? e₂).get hs₂) := (Option.some_get _).symm
      exact f.mapEdge?_inj (h1.trans (congrArg some heq)) h2

/-- Inversion preserves the cardinality of `agreeEdgeSet`. -/
theorem card_agreeEdgeSet_symm {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) :
    (agreeEdgeSet f.symm g.symm).card = (agreeEdgeSet f g).card :=
  le_antisymm (by simpa using card_agreeEdgeSet_le_symm f.symm g.symm)
    (card_agreeEdgeSet_le_symm f g)

/-- Upper bound `|\mathcal{Z}(f, g)| ≤ \binom{|\mathrm{dom}\,f ∩ \mathrm{dom}\,g|}{2}`. -/
theorem card_agreeEdgeSet_le_dom_choose {U V : Type*} [Fintype U] [DecidableEq U]
    [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) :
    (agreeEdgeSet f g).card ≤ (f.dom ∩ g.dom).card.choose 2 := by
  calc
    (agreeEdgeSet f g).card ≤ (pairFinset f.dom ∩ pairFinset g.dom).card := by
      rw [agreeEdgeSet_def]
      exact Finset.card_filter_le _ _
    _ = (f.dom ∩ g.dom).card.choose 2 := by
      rw [← pairFinset_inter, card_pairFinset]

/-- Upper bound `|\mathcal{Z}(f, g)| ≤ \binom{|\mathrm{ran}\,f ∩ \mathrm{ran}\,g|}{2}`. -/
theorem card_agreeEdgeSet_le_ran_choose {U V : Type*} [Fintype U] [Finite V] [DecidableEq U]
    [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) :
    (agreeEdgeSet f g).card ≤ (f.ran ∩ g.ran).card.choose 2 := by
  cases nonempty_fintype V
  rw [← card_agreeEdgeSet_symm]
  simpa using card_agreeEdgeSet_le_dom_choose f.symm g.symm

private lemma choose_two_inter_dom_le {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V]
    {m : ℕ} (f g : PartialInj U V m) :
    (f.dom ∩ g.dom).card.choose 2 ≤ m.choose 2 := by
  refine Nat.choose_le_choose 2 ?_
  calc
    (f.dom ∩ g.dom).card ≤ f.dom.card := Finset.card_le_card Finset.inter_subset_left
    _ = m := f.card_dom

private lemma choose_two_inter_ran_le {U V : Type*} [Fintype U] [DecidableEq U]
    [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) :
    (f.ran ∩ g.ran).card.choose 2 ≤ m.choose 2 := by
  refine Nat.choose_le_choose 2 ?_
  calc
    (f.ran ∩ g.ran).card ≤ f.ran.card := Finset.card_le_card Finset.inter_subset_left
    _ = m := f.card_ran

private lemma sum_Icc_fiber_card {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (idx : α → ℕ) (M : ℕ) (hidx : ∀ a, P a → idx a ∈ Finset.Icc 1 M) (w : ℕ → ℕ) :
    ∑ j ∈ Finset.Icc 1 M, w j * (Finset.univ.filter fun a ↦ P a ∧ idx a = j).card =
      ∑ a ∈ Finset.univ.filter P, w (idx a) := by
  have hmaps : ∀ a ∈ Finset.univ.filter P, idx a ∈ Finset.Icc 1 M :=
    fun a ha ↦ hidx a (Finset.mem_filter.mp ha).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfib : (Finset.univ.filter P).filter (fun a ↦ idx a = j) =
      Finset.univ.filter (fun a ↦ P a ∧ idx a = j) := by
    ext a; simp [Finset.mem_filter]
  rw [hfib]
  have hcongr : ∀ a ∈ Finset.univ.filter (fun a ↦ P a ∧ idx a = j), w (idx a) = w j := by
    intro a ha; rw [(Finset.mem_filter.mp ha).2.2]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma sum_Icc_leftCount_fiber {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m)
    (P : (commonAuxGraph f g).ConnectedComponent → Prop) [DecidablePred P] (w : ℕ → ℕ) :
    ∑ j ∈ Finset.Icc 1 (2 * m.choose 2),
        w j * (Finset.univ.filter fun C ↦ P C ∧ leftCount (commonAuxGraph f g) C = j).card =
      ∑ C ∈ Finset.univ.filter P, w (leftCount (commonAuxGraph f g) C) :=
  sum_Icc_fiber_card P (leftCount (commonAuxGraph f g)) (2 * m.choose 2)
    (fun C _ ↦ Finset.mem_Icc.mpr
      ⟨(leftCount_pos_and_rightCount_pos (isBipartiteSum_commonAuxGraph f g)
          (hasDegOneOrTwo_commonAuxGraph f g) C).1,
       (leftCount_and_rightCount_le_two_mul_choose f g C).1⟩) w

private lemma sum_Icc_commonCompClass_diag {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) (w : ℕ → ℕ) :
    ∑ j ∈ Finset.Icc 1 (2 * m.choose 2), w j * (commonCompClass f g j j).card =
      ∑ C ∈ Finset.univ.filter (fun C : (commonAuxGraph f g).ConnectedComponent ↦
          leftCount (commonAuxGraph f g) C = rightCount (commonAuxGraph f g) C),
        w (leftCount (commonAuxGraph f g) C) := by
  classical
  rw [← sum_Icc_leftCount_fiber f g _ w]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2; ext C
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_commonCompClass_iff]
  omega

private lemma sum_Icc_commonPathDiagCompClass {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) (w : ℕ → ℕ) :
    ∑ j ∈ Finset.Icc 1 (2 * m.choose 2), w j * (commonPathDiagCompClass f g j).card =
      ∑ C ∈ Finset.univ.filter (fun C : (commonAuxGraph f g).ConnectedComponent ↦
          leftCount (commonAuxGraph f g) C = rightCount (commonAuxGraph f g) C ∧
            ¬ isAllDegTwo (commonAuxGraph f g) C),
        w (leftCount (commonAuxGraph f g) C) := by
  classical
  rw [← sum_Icc_leftCount_fiber f g _ w]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2; ext C
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_commonPathDiagCompClass_iff,
    mem_commonCompClass_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1.trans h2.symm, h3⟩, h1⟩,
    fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h3, h1.symm.trans h3⟩, h2⟩⟩

private lemma sum_Icc_commonCycleCompClass {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) (w : ℕ → ℕ) :
    ∑ j ∈ Finset.Icc 1 (2 * m.choose 2), w j * (commonCycleCompClass f g j).card =
      ∑ C ∈ Finset.univ.filter (fun C : (commonAuxGraph f g).ConnectedComponent ↦
          isAllDegTwo (commonAuxGraph f g) C),
        w (leftCount (commonAuxGraph f g) C) := by
  classical
  rw [← sum_Icc_leftCount_fiber f g _ w]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2; ext C
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_commonCycleCompClass_iff,
    mem_commonCompClass_iff]
  constructor
  · rintro ⟨⟨hj, _⟩, hall⟩
    exact ⟨hall, hj⟩
  · rintro ⟨hall, hj⟩
    rcases component_degOne_and_counts_cases (isBipartiteSum_commonAuxGraph f g)
        (hasDegOneOrTwo_commonAuxGraph f g) C with
      ⟨_, _, hlr, _, _⟩ | ⟨_, _, _, hnot⟩ | ⟨_, _, _, hnot⟩ | ⟨_, _, _, hnot⟩
    · exact ⟨⟨hj, hlr.symm.trans hj⟩, hall⟩
    · exact absurd hall hnot
    · exact absurd hall hnot
    · exact absurd hall hnot

private lemma sum_Icc_commonCompClass_rightExtra {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) (w : ℕ → ℕ) :
    ∑ j ∈ Finset.Icc 1 (2 * m.choose 2), w j * (commonCompClass f g j (j + 1)).card =
      ∑ C ∈ Finset.univ.filter (fun C : (commonAuxGraph f g).ConnectedComponent ↦
          rightCount (commonAuxGraph f g) C = leftCount (commonAuxGraph f g) C + 1),
        w (leftCount (commonAuxGraph f g) C) := by
  classical
  rw [← sum_Icc_leftCount_fiber f g _ w]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2; ext C
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_commonCompClass_iff]
  omega

private lemma sum_Icc_commonCompClass_leftExtra {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) (w : ℕ → ℕ) :
    ∑ j ∈ Finset.Icc 1 (2 * m.choose 2), w j * (commonCompClass f g (j + 1) j).card =
      ∑ C ∈ Finset.univ.filter (fun C : (commonAuxGraph f g).ConnectedComponent ↦
          leftCount (commonAuxGraph f g) C = rightCount (commonAuxGraph f g) C + 1),
        w (rightCount (commonAuxGraph f g) C) := by
  classical
  rw [← sum_Icc_fiber_card
    (fun C : (commonAuxGraph f g).ConnectedComponent ↦
      leftCount (commonAuxGraph f g) C = rightCount (commonAuxGraph f g) C + 1)
    (rightCount (commonAuxGraph f g)) (2 * m.choose 2)
    (fun C _ ↦ Finset.mem_Icc.mpr
      ⟨(leftCount_pos_and_rightCount_pos (isBipartiteSum_commonAuxGraph f g)
          (hasDegOneOrTwo_commonAuxGraph f g) C).2,
       (leftCount_and_rightCount_le_two_mul_choose f g C).2⟩) w]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2; ext C
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_commonCompClass_iff]
  omega

/-- Repaired left-vertex count and component-sum identity for `commonAuxGraph f g` in terms of
`d = (f.dom ∩ g.dom).card`. -/
theorem card_commonLeftVerts_eq {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) :
    Fintype.card (CommonLeftVerts f g) = 2 * m.choose 2 - (f.dom ∩ g.dom).card.choose 2 ∧
      ∑ j ∈ Finset.Icc 1 (2 * m.choose 2),
          (j * (commonCompClass f g j j).card +
            j * (commonCompClass f g j (j + 1)).card +
            (j + 1) * (commonCompClass f g (j + 1) j).card) =
        2 * m.choose 2 - (f.dom ∩ g.dom).card.choose 2 := by
  classical
  have hcard : Fintype.card (CommonLeftVerts f g) =
      2 * m.choose 2 - (f.dom ∩ g.dom).card.choose 2 := by
    rw [Fintype.card_coe, commonLeftSet_def]
    have hie := Finset.card_union_add_card_inter (pairFinset f.dom) (pairFinset g.dom)
    rw [← pairFinset_inter, card_pairFinset, card_pairFinset, card_pairFinset, f.card_dom,
      g.card_dom] at hie
    omega
  refine ⟨hcard, ?_⟩
  rw [← hcard, ← sum_leftCount_eq_card (commonAuxGraph f g), Finset.sum_add_distrib,
    Finset.sum_add_distrib, sum_Icc_commonCompClass_diag f g (fun j ↦ j),
    sum_Icc_commonCompClass_rightExtra f g (fun j ↦ j),
    sum_Icc_commonCompClass_leftExtra f g (fun j ↦ j + 1)]
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rcases component_degOne_and_counts_cases (isBipartiteSum_commonAuxGraph f g)
      (hasDegOneOrTwo_commonAuxGraph f g) C with
    ⟨_, _, hlr, _, _⟩ | ⟨_, _, hlr, _⟩ | ⟨_, _, hlr, _⟩ | ⟨_, _, hrl, _⟩ <;>
    split_ifs <;> omega

/-- Repaired right-vertex count and component-sum identity for `commonAuxGraph f g` in terms of
`r = (f.ran ∩ g.ran).card`. -/
theorem card_commonRightVerts_eq {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) :
    Fintype.card (CommonRightVerts f g) = 2 * m.choose 2 - (f.ran ∩ g.ran).card.choose 2 ∧
      ∑ j ∈ Finset.Icc 1 (2 * m.choose 2),
          (j * (commonCompClass f g j j).card +
            j * (commonCompClass f g (j + 1) j).card +
            (j + 1) * (commonCompClass f g j (j + 1)).card) =
        2 * m.choose 2 - (f.ran ∩ g.ran).card.choose 2 := by
  classical
  have hcard : Fintype.card (CommonRightVerts f g) =
      2 * m.choose 2 - (f.ran ∩ g.ran).card.choose 2 := by
    rw [Fintype.card_coe, commonRightSet_def]
    have hie := Finset.card_union_add_card_inter (pairFinset f.ran) (pairFinset g.ran)
    rw [← pairFinset_inter, card_pairFinset, card_pairFinset, card_pairFinset, f.card_ran,
      g.card_ran] at hie
    omega
  refine ⟨hcard, ?_⟩
  rw [← hcard, ← sum_rightCount_eq_card (commonAuxGraph f g), Finset.sum_add_distrib,
    Finset.sum_add_distrib, sum_Icc_commonCompClass_diag f g (fun j ↦ j),
    sum_Icc_commonCompClass_leftExtra f g (fun j ↦ j),
    sum_Icc_commonCompClass_rightExtra f g (fun j ↦ j + 1)]
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rcases component_degOne_and_counts_cases (isBipartiteSum_commonAuxGraph f g)
      (hasDegOneOrTwo_commonAuxGraph f g) C with
    ⟨_, _, hlr, _, _⟩ | ⟨_, _, hlr, _⟩ | ⟨_, _, hlr, _⟩ | ⟨_, _, hrl, _⟩ <;>
    split_ifs <;> omega

private lemma card_symmDiff_eq_sum_sub_two_inter {α : Type*} [DecidableEq α] (A B : Finset α) :
    (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have hsd : symmDiff A B = (A ∪ B) \ (A ∩ B) := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    tauto
  have hsub : A ∩ B ⊆ A ∪ B := Finset.inter_subset_union
  have h1 := Finset.card_sdiff_add_card_eq_card hsub
  have h2 := Finset.card_union_add_card_inter A B
  rw [← hsd] at h1
  omega

/-- Repaired degree-`1` left-vertex count and component-sum identity for `commonAuxGraph f g` in
terms of `d = (f.dom ∩ g.dom).card` and `|\mathcal{Z}(f, g)|`. -/
theorem card_commonLeftDegOne_eq {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) :
    (commonLeftDegOneSet f g).card =
        (agreeEdgeSet f g).card + 2 * m.choose 2 - 2 * (f.dom ∩ g.dom).card.choose 2 ∧
      ∑ j ∈ Finset.Icc 1 (2 * m.choose 2),
          ((commonPathDiagCompClass f g j).card + 2 * (commonCompClass f g (j + 1) j).card) =
        (commonLeftDegOneSet f g).card := by
  classical
  have himg : (commonLeftDegOneSet f g).image Subtype.val =
      agreeEdgeSet f g ∪ symmDiff (pairFinset f.dom) (pairFinset g.dom) := by
    ext e
    simp only [Finset.mem_image, mem_commonLeftDegOneSet_iff, Finset.mem_union,
      mem_agreeEdgeSet_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (degree_inl_commonAuxGraph_cases f g a).1.mp ha
    · intro h
      have hmem : e ∈ commonLeftSet f g := by
        rcases h with ⟨hf, _, _⟩ | hsd
        · exact mem_commonLeftSet_iff.mpr (Or.inl hf)
        · rw [Finset.mem_symmDiff] at hsd
          exact mem_commonLeftSet_iff.mpr (hsd.elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.1))
      exact ⟨⟨e, hmem⟩, (degree_inl_commonAuxGraph_cases f g ⟨e, hmem⟩).1.mpr h, rfl⟩
  have hdisj : Disjoint (agreeEdgeSet f g) (symmDiff (pairFinset f.dom) (pairFinset g.dom)) := by
    rw [Finset.disjoint_left]
    intro e he hsd
    obtain ⟨hf, hg, _⟩ := mem_agreeEdgeSet_iff.mp he
    rw [Finset.mem_symmDiff] at hsd
    exact hsd.elim (fun h ↦ h.2 hg) (fun h ↦ h.2 hf)
  have hcard : (commonLeftDegOneSet f g).card =
      (agreeEdgeSet f g).card + 2 * m.choose 2 - 2 * (f.dom ∩ g.dom).card.choose 2 := by
    have hinj := Finset.card_image_of_injective (commonLeftDegOneSet f g) Subtype.val_injective
    rw [himg, Finset.card_union_of_disjoint hdisj] at hinj
    have hsd := card_symmDiff_eq_sum_sub_two_inter (pairFinset f.dom) (pairFinset g.dom)
    rw [← pairFinset_inter, card_pairFinset, card_pairFinset, card_pairFinset, f.card_dom,
      g.card_dom] at hsd
    have hle := choose_two_inter_dom_le f g
    omega
  refine ⟨hcard, ?_⟩
  rw [commonLeftDegOneSet_def,
    card_degOne_left_eq_sum_cases (isBipartiteSum_commonAuxGraph f g)
      (hasDegOneOrTwo_commonAuxGraph f g),
    Finset.sum_add_distrib]
  have h1 := sum_Icc_commonPathDiagCompClass f g (fun _ ↦ 1)
  have h2 := sum_Icc_commonCompClass_leftExtra f g (fun _ ↦ 2)
  simp only [one_mul, Finset.sum_const, smul_eq_mul, mul_one] at h1
  simp only [Finset.sum_const, smul_eq_mul, mul_comm _ 2] at h2
  rw [h1, h2]

/-- Repaired degree-`1` right-vertex count and component-sum identity for `commonAuxGraph f g` in
terms of `r = (f.ran ∩ g.ran).card` and `|\mathcal{Z}(f, g)|`. -/
theorem card_commonRightDegOne_eq {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) :
    (commonRightDegOneSet f g).card =
        (agreeEdgeSet f g).card + 2 * m.choose 2 - 2 * (f.ran ∩ g.ran).card.choose 2 ∧
      ∑ j ∈ Finset.Icc 1 (2 * m.choose 2),
          ((commonPathDiagCompClass f g j).card + 2 * (commonCompClass f g j (j + 1)).card) =
        (commonRightDegOneSet f g).card := by
  classical
  have hbij : (commonRightDegOneSet f g).card = (commonLeftDegOneSet f.symm g.symm).card := by
    refine Finset.card_bij
      (fun b _ ↦ ⟨b.1, by simpa [commonLeftSet_def, commonRightSet_def] using b.2⟩)
      (fun b hb ↦ ?_) (fun b₁ _ b₂ _ heq ↦ Subtype.ext (Subtype.mk.inj heq))
      (fun a ha ↦ ⟨⟨a.1, by simpa [commonRightSet_def, commonLeftSet_def] using a.2⟩, ?_,
        by simp⟩)
    · rw [mem_commonLeftDegOneSet_iff, ← degree_inr_eq_degree_inl_symm]
      exact mem_commonRightDegOneSet_iff.mp hb
    · rw [mem_commonRightDegOneSet_iff, degree_inr_eq_degree_inl_symm]
      exact mem_commonLeftDegOneSet_iff.mp ha
  have hcard : (commonRightDegOneSet f g).card =
      (agreeEdgeSet f g).card + 2 * m.choose 2 - 2 * (f.ran ∩ g.ran).card.choose 2 := by
    rw [hbij, (card_commonLeftDegOne_eq f.symm g.symm).1, card_agreeEdgeSet_symm,
      PartialInj.dom_symm, PartialInj.dom_symm]
  refine ⟨hcard, ?_⟩
  rw [commonRightDegOneSet_def,
    card_degOne_right_eq_sum_cases (isBipartiteSum_commonAuxGraph f g)
      (hasDegOneOrTwo_commonAuxGraph f g),
    Finset.sum_add_distrib]
  have h1 := sum_Icc_commonPathDiagCompClass f g (fun _ ↦ 1)
  have h2 := sum_Icc_commonCompClass_rightExtra f g (fun _ ↦ 2)
  simp only [one_mul, Finset.sum_const, smul_eq_mul, mul_one] at h1
  simp only [Finset.sum_const, smul_eq_mul, mul_comm _ 2] at h2
  rw [h1, h2]

private lemma card_commonRightVerts_sub_degOne_eq {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) :
    Fintype.card (CommonRightVerts f g) -
        (Finset.univ.filter fun b : CommonRightVerts f g ↦
          (commonAuxGraph f g).degree (.inr b) = 1).card =
      (f.ran ∩ g.ran).card.choose 2 - (agreeEdgeSet f g).card := by
  rw [← commonRightDegOneSet_def, (card_commonRightVerts_eq f g).1,
    (card_commonRightDegOne_eq f g).1]
  have h1 := card_agreeEdgeSet_le_ran_choose f g
  have h2 := choose_two_inter_ran_le f g
  omega

/-- Sum of `|\mathcal{C}_{j,j+1}(f,g)|` over `1 ≤ j ≤ 2 \binom{m}{2}` equals total extra-right
components. -/
theorem sum_commonRightExtra_eq {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) :
    ∑ j ∈ Finset.Icc 1 (2 * m.choose 2), (commonCompClass f g j (j + 1)).card =
      (Finset.univ.filter fun C : (commonAuxGraph f g).ConnectedComponent ↦
        rightCount (commonAuxGraph f g) C = leftCount (commonAuxGraph f g) C + 1).card := by
  simpa using sum_Icc_commonCompClass_rightExtra f g (fun _ ↦ 1)

/-- Sum of `|\mathcal{C}_{j+1,j}(f,g)|` over `1 ≤ j ≤ 2 \binom{m}{2}` equals total extra-left
components. -/
theorem sum_commonLeftExtra_eq {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) :
    ∑ j ∈ Finset.Icc 1 (2 * m.choose 2), (commonCompClass f g (j + 1) j).card =
      (Finset.univ.filter fun C : (commonAuxGraph f g).ConnectedComponent ↦
        leftCount (commonAuxGraph f g) C = rightCount (commonAuxGraph f g) C + 1).card := by
  simpa using sum_Icc_commonCompClass_leftExtra f g (fun _ ↦ 1)

/-- Component-level signed balance identity between extra-right and extra-left components of
`commonAuxGraph f g`. -/
theorem card_commonRightExtra_sub_leftExtra_eq_int {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) :
    ((Finset.univ.filter fun C : (commonAuxGraph f g).ConnectedComponent ↦
        rightCount (commonAuxGraph f g) C = leftCount (commonAuxGraph f g) C + 1).card : ℤ) -
      ((Finset.univ.filter fun C : (commonAuxGraph f g).ConnectedComponent ↦
        leftCount (commonAuxGraph f g) C = rightCount (commonAuxGraph f g) C + 1).card : ℤ) =
      ((f.dom ∩ g.dom).card.choose 2 : ℤ) - ((f.ran ∩ g.ran).card.choose 2 : ℤ) := by
  rw [card_rightExtra_sub_card_leftExtra_eq_int (isBipartiteSum_commonAuxGraph f g)
    (hasDegOneOrTwo_commonAuxGraph f g),
    (card_commonRightVerts_eq f g).1, (card_commonLeftVerts_eq f g).1]
  have hd := choose_two_inter_dom_le f g
  have hr := choose_two_inter_ran_le f g
  omega

/-- Signed difference of off-diagonal path component counts equals `\binom{d}{2} - \binom{r}{2}`. -/
theorem sum_commonZigzag_diff_eq_int {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) :
    ∑ j ∈ Finset.Icc 1 (2 * m.choose 2),
        (((commonCompClass f g j (j + 1)).card : ℤ) -
          ((commonCompClass f g (j + 1) j).card : ℤ)) =
      ((f.dom ∩ g.dom).card.choose 2 : ℤ) - ((f.ran ∩ g.ran).card.choose 2 : ℤ) := by
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, sum_commonRightExtra_eq,
    sum_commonLeftExtra_eq, card_commonRightExtra_sub_leftExtra_eq_int]

/-- Four-class degree-`2` decomposition equal to `\binom{r}{2} - |\mathcal{Z}(f, g)|`. -/
theorem sum_commonDegTwo_classes_eq {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) :
    ∑ j ∈ Finset.Icc 1 (2 * m.choose 2),
        ((j - 1) * (commonPathDiagCompClass f g j).card +
          j * (commonCycleCompClass f g j).card +
          (j - 1) * (commonCompClass f g j (j + 1)).card +
          j * (commonCompClass f g (j + 1) j).card) =
      (f.ran ∩ g.ran).card.choose 2 - (agreeEdgeSet f g).card := by
  rw [← card_commonRightVerts_sub_degOne_eq,
    ← sum_degTwo_classes_eq_card_right_sub_degOne (isBipartiteSum_commonAuxGraph f g)
      (hasDegOneOrTwo_commonAuxGraph f g),
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_Icc_commonPathDiagCompClass f g (fun j ↦ j - 1),
    sum_Icc_commonCycleCompClass f g (fun j ↦ j),
    sum_Icc_commonCompClass_rightExtra f g (fun j ↦ j - 1),
    sum_Icc_commonCompClass_leftExtra f g (fun j ↦ j)]

/-- Twice the total number of cycle components is at most `\binom{r}{2} - |\mathcal{Z}(f, g)|`. -/
theorem two_mul_sum_commonCycles_le {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) :
    2 * ∑ j ∈ Finset.Icc 2 (2 * m.choose 2), (commonCycleCompClass f g j).card ≤
      (f.ran ∩ g.ran).card.choose 2 - (agreeEdgeSet f g).card := by
  classical
  have hsum : ∑ j ∈ Finset.Icc 2 (2 * m.choose 2), (commonCycleCompClass f g j).card =
      (Finset.univ.filter fun C : (commonAuxGraph f g).ConnectedComponent ↦
        isAllDegTwo (commonAuxGraph f g) C).card := by
    have h1 := sum_Icc_commonCycleCompClass f g (fun _ ↦ 1)
    simp only [one_mul, Finset.sum_const, smul_eq_mul, mul_one] at h1
    rw [← h1]
    refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega)) fun j hj₁ hj₂ ↦ ?_
    have hj_eq : j = 1 := by
      rw [Finset.mem_Icc] at hj₁ hj₂
      omega
    subst hj_eq
    simp
  rw [hsum, ← card_commonRightVerts_sub_degOne_eq]
  exact two_mul_card_allDegTwo_le_card_right_sub_degOne (isBipartiteSum_commonAuxGraph f g)
    (hasDegOneOrTwo_commonAuxGraph f g)

/-- Real half-bound on the total number of cycle components. -/
theorem sum_commonCycles_le_half {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) :
    (∑ j ∈ Finset.Icc 2 (2 * m.choose 2), ((commonCycleCompClass f g j).card : ℝ)) ≤
      (((f.ran ∩ g.ran).card.choose 2 - (agreeEdgeSet f g).card : ℕ) : ℝ) / 2 := by
  have hnat := two_mul_sum_commonCycles_le f g
  have hreal : (2 : ℝ) *
      (∑ j ∈ Finset.Icc 2 (2 * m.choose 2), ((commonCycleCompClass f g j).card : ℝ)) ≤
      (((f.ran ∩ g.ran).card.choose 2 - (agreeEdgeSet f g).card : ℕ) : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- Lower bound comparing `\binom{r}{2} - |\mathcal{Z}(f, g)|` with twice the weighted component
sum. -/
theorem sub_le_two_mul_sum_commonLeftSubOne {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) :
    (f.ran ∩ g.ran).card.choose 2 - (agreeEdgeSet f g).card ≤
      2 * ∑ j ∈ Finset.Icc 1 (2 * m.choose 2),
        ((j - 1) * (commonCompClass f g j j).card +
          (j - 1) * (commonCompClass f g j (j + 1)).card +
          j * (commonCompClass f g (j + 1) j).card) := by
  rw [← card_commonRightVerts_sub_degOne_eq, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_Icc_commonCompClass_diag f g (fun j ↦ j - 1),
    sum_Icc_commonCompClass_rightExtra f g (fun j ↦ j - 1),
    sum_Icc_commonCompClass_leftExtra f g (fun j ↦ j),
    ← sum_leftCount_sub_one_eq_sum_classes (isBipartiteSum_commonAuxGraph f g)
      (hasDegOneOrTwo_commonAuxGraph f g)]
  exact card_right_sub_degOne_le_two_mul_sum_leftCount_sub_one (isBipartiteSum_commonAuxGraph f g)
    (hasDegOneOrTwo_commonAuxGraph f g)

/-- Real half lower bound comparing `(\binom{r}{2} - |\mathcal{Z}(f, g)|) / 2` with the weighted
component sum. -/
theorem half_sub_le_sum_commonLeftSubOne {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) :
    (((f.ran ∩ g.ran).card.choose 2 - (agreeEdgeSet f g).card : ℕ) : ℝ) / 2 ≤
      ∑ j ∈ Finset.Icc 1 (2 * m.choose 2),
        (((j - 1) * (commonCompClass f g j j).card +
          (j - 1) * (commonCompClass f g j (j + 1)).card +
          j * (commonCompClass f g (j + 1) j).card : ℕ) : ℝ) := by
  have hnat := sub_le_two_mul_sum_commonLeftSubOne f g
  have hreal : (((f.ran ∩ g.ran).card.choose 2 - (agreeEdgeSet f g).card : ℕ) : ℝ) ≤
      2 * ∑ j ∈ Finset.Icc 1 (2 * m.choose 2),
        (((j - 1) * (commonCompClass f g j j).card +
          (j - 1) * (commonCompClass f g j (j + 1)).card +
          j * (commonCompClass f g (j + 1) j).card : ℕ) : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast hnat
  linarith

end OverlapIdentities

/-! ### 5. Sharp two-sided bounds on `|\mathcal{Z}(f, g)|` -/

section AgreeEdgeBounds

private lemma pairFinset_agreeDomSet_subset {U V : Type*} [Fintype U] [DecidableEq U]
    [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) :
    pairFinset (agreeDomSet f g) ⊆ agreeEdgeSet f g := by
  rintro ⟨e, hne⟩ he
  induction e using Sym2.ind with | _ u v =>
  have huv : u ≠ v := by simpa using hne
  have hmk : (⟨s(u, v), hne⟩ : EdgePair U) = mkEdgePair huv := rfl
  rw [hmk, mkEdgePair_mem_pairFinset huv, mem_agreeDomSet_iff, mem_agreeDomSet_iff] at he
  obtain ⟨⟨huf, hug, hfg_u⟩, ⟨hvf, hvg, hfg_v⟩⟩ := he
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ((f.mem_dom_iff).mp huf)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ((f.mem_dom_iff).mp hvf)
  have hgx : g.toFun u = some x := hfg_u.symm.trans hx
  have hgy : g.toFun v = some y := hfg_v.symm.trans hy
  rw [hmk, mem_agreeEdgeSet_iff, mkEdgePair_mem_pairFinset huv, mkEdgePair_mem_pairFinset huv]
  refine ⟨⟨huf, hvf⟩, ⟨hug, hvg⟩, ?_⟩
  rw [f.mapEdge?_mk huv hx hy, g.mapEdge?_mk huv hgx hgy]

private lemma swapped_edge_properties {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V]
    {m : ℕ} {f g : PartialInj U V m} {e : EdgePair U}
    (he : e ∈ agreeEdgeSet f g \ pairFinset (agreeDomSet f g)) :
    ∀ u v : U, e.1 = s(u, v) →
      u ≠ v ∧ u ∈ (f.dom ∩ g.dom) \ agreeDomSet f g ∧
        v ∈ (f.dom ∩ g.dom) \ agreeDomSet f g ∧
        f.toFun u = g.toFun v ∧ f.toFun v = g.toFun u := by
  intro u v huv_eq
  obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp he
  obtain ⟨hfd, hgd, hfg_e⟩ := mem_agreeEdgeSet_iff.mp hmem
  have huv : u ≠ v := by
    have hnd := e.2
    rw [huv_eq] at hnd
    simpa using hnd
  have he_mk : e = mkEdgePair huv := Subtype.ext huv_eq
  rw [he_mk, mkEdgePair_mem_pairFinset huv] at hfd hgd hnot
  obtain ⟨x₁, hx₁⟩ := Option.isSome_iff_exists.mp ((f.mem_dom_iff).mp hfd.1)
  obtain ⟨y₁, hy₁⟩ := Option.isSome_iff_exists.mp ((f.mem_dom_iff).mp hfd.2)
  obtain ⟨x₂, hx₂⟩ := Option.isSome_iff_exists.mp ((g.mem_dom_iff).mp hgd.1)
  obtain ⟨y₂, hy₂⟩ := Option.isSome_iff_exists.mp ((g.mem_dom_iff).mp hgd.2)
  rw [he_mk, f.mapEdge?_mk huv hx₁ hy₁, g.mapEdge?_mk huv hx₂ hy₂, Option.some.injEq] at hfg_e
  have hs : s(x₁, y₁) = s(x₂, y₂) := congrArg Subtype.val hfg_e
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exfalso
    exact hnot ⟨mem_agreeDomSet_iff.mpr ⟨hfd.1, hgd.1, hx₁.trans hx₂.symm⟩,
      mem_agreeDomSet_iff.mpr ⟨hfd.2, hgd.2, hy₁.trans hy₂.symm⟩⟩
  · have hu_not : u ∉ agreeDomSet f g := fun huZ ↦ by
      have h1 := (mem_agreeDomSet_iff.mp huZ).2.2
      rw [hx₁, hx₂] at h1
      exact huv (g.injOn (hx₂.trans h1.symm) hy₂)
    have hv_not : v ∉ agreeDomSet f g := fun hvZ ↦ by
      have h1 := (mem_agreeDomSet_iff.mp hvZ).2.2
      rw [hy₁, hy₂] at h1
      exact huv (f.injOn hx₁ (hy₁.trans h1))
    exact ⟨huv, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hfd.1, hgd.1⟩, hu_not⟩,
      Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hfd.2, hgd.2⟩, hv_not⟩,
      hx₁.trans hy₂.symm, hy₁.trans hx₂.symm⟩

private lemma card_agreeEdgeSet_dom_bounds {U V : Type*} [Fintype U] [DecidableEq U]
    [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) :
    (agreeDomSet f g).card ≤ (f.dom ∩ g.dom).card ∧
      (agreeDomSet f g).card.choose 2 ≤ (agreeEdgeSet f g).card ∧
      2 * (agreeEdgeSet f g).card ≤
        2 * (agreeDomSet f g).card.choose 2 +
          ((f.dom ∩ g.dom).card - (agreeDomSet f g).card) := by
  have hZ_sub : agreeDomSet f g ⊆ f.dom ∩ g.dom := by
    rw [agreeDomSet_def]; exact Finset.filter_subset _ _
  have hZ_le : (agreeDomSet f g).card ≤ (f.dom ∩ g.dom).card := Finset.card_le_card hZ_sub
  have hp_sub : pairFinset (agreeDomSet f g) ⊆ agreeEdgeSet f g :=
    pairFinset_agreeDomSet_subset f g
  have hp_le : (agreeDomSet f g).card.choose 2 ≤ (agreeEdgeSet f g).card := by
    rw [← card_pairFinset]
    exact Finset.card_le_card hp_sub
  let S := agreeEdgeSet f g \ pairFinset (agreeDomSet f g)
  let D := (f.dom ∩ g.dom) \ agreeDomSet f g
  let verts : EdgePair U → Finset U := fun e ↦ D.filter (· ∈ e.1)
  have hcard2 : ∀ e ∈ S, (verts e).card = 2 := by
    rintro ⟨e, hne⟩ he
    induction e using Sym2.ind with | _ u v =>
    obtain ⟨huv, huD, hvD, _, _⟩ := swapped_edge_properties he u v rfl
    have hveq : verts ⟨s(u, v), hne⟩ = {u, v} := by
      ext w
      simp only [verts, Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun h ↦ h.2, fun h ↦ ?_⟩
      rcases h with rfl | rfl
      · exact ⟨huD, Or.inl rfl⟩
      · exact ⟨hvD, Or.inr rfl⟩
    rw [hveq, Finset.card_pair huv]
  have hdisj : (S : Set (EdgePair U)).PairwiseDisjoint verts := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu₁ hu₂
    apply hne
    obtain ⟨v₁, hv₁⟩ := Sym2.mem_iff_exists.mp (Finset.mem_filter.mp hu₁).2
    obtain ⟨v₂, hv₂⟩ := Sym2.mem_iff_exists.mp (Finset.mem_filter.mp hu₂).2
    obtain ⟨_, _, _, _, hfu₁⟩ := swapped_edge_properties he₁ u v₁ hv₁
    obtain ⟨_, _, _, _, hfu₂⟩ := swapped_edge_properties he₂ u v₂ hv₂
    have hug : u ∈ g.dom :=
      (Finset.mem_inter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu₁).1).1).2
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ((g.mem_dom_iff).mp hug)
    have hv_eq : v₁ = v₂ := f.injOn (hfu₁.trans hy) (hfu₂.trans hy)
    exact Subtype.ext (hv₁.trans (hv_eq ▸ hv₂.symm))
  have hbiU_sub : S.biUnion verts ⊆ D := by
    intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨e, _, hue⟩
    exact (Finset.mem_filter.mp hue).1
  have htwo_S : 2 * S.card ≤ (f.dom ∩ g.dom).card - (agreeDomSet f g).card := by
    have hsum : 2 * S.card = (S.biUnion verts).card := by
      rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard2, Finset.sum_const,
        smul_eq_mul, mul_comm]
    have hD : D.card + (agreeDomSet f g).card = (f.dom ∩ g.dom).card :=
      Finset.card_sdiff_add_card_eq_card hZ_sub
    have hleD : (S.biUnion verts).card ≤ D.card := Finset.card_le_card hbiU_sub
    omega
  have hsplit : S.card + (agreeDomSet f g).card.choose 2 = (agreeEdgeSet f g).card := by
    simpa [S, card_pairFinset] using Finset.card_sdiff_add_card_eq_card hp_sub
  exact ⟨hZ_le, hp_le, by omega⟩

/-- Lower bound `\binom{|Z(f, g)|}{2} ≤ |\mathcal{Z}(f, g)|`. -/
theorem choose_card_agreeDomSet_le_agreeEdgeSet {U V : Type*} [Fintype U] [DecidableEq U]
    [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) :
    (agreeDomSet f g).card.choose 2 ≤ (agreeEdgeSet f g).card :=
  (card_agreeEdgeSet_dom_bounds f g).2.1

/-- Sharp two-sided bounds on `|\mathcal{Z}(f, g)|` in terms of `|Z(f, g)|` and
`r = |\mathrm{ran}\,f ∩ \mathrm{ran}\,g|`. -/
theorem card_agreeEdgeSet_bounds {U V : Type*} [Fintype U] [Finite V] [DecidableEq U]
    [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) :
    (agreeDomSet f g).card ≤ (f.ran ∩ g.ran).card ∧
      2 * (agreeDomSet f g).card.choose 2 ≤ 2 * (agreeEdgeSet f g).card ∧
      2 * (agreeEdgeSet f g).card ≤
        2 * (agreeDomSet f g).card.choose 2 +
          ((f.ran ∩ g.ran).card - (agreeDomSet f g).card) := by
  cases nonempty_fintype V
  have hsym := card_agreeEdgeSet_dom_bounds f.symm g.symm
  rw [card_agreeDomSet_symm, card_agreeEdgeSet_symm, PartialInj.dom_symm,
    PartialInj.dom_symm] at hsym
  exact ⟨hsym.1, Nat.mul_le_mul_left 2 hsym.2.1, hsym.2.2⟩

/-- Real `/ 2` form of the two-sided bounds on `|\mathcal{Z}(f, g)|`. -/
theorem card_agreeEdgeSet_bounds_real {U V : Type*} [Fintype U] [Finite V] [DecidableEq U]
    [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) :
    ((agreeDomSet f g).card.choose 2 : ℝ) ≤ ((agreeEdgeSet f g).card : ℝ) ∧
      ((agreeEdgeSet f g).card : ℝ) ≤
        ((agreeDomSet f g).card.choose 2 : ℝ) +
          (((f.ran ∩ g.ran).card : ℝ) - ((agreeDomSet f g).card : ℝ)) / 2 := by
  obtain ⟨hle, _, hup⟩ := card_agreeEdgeSet_bounds f g
  refine ⟨by exact_mod_cast choose_card_agreeDomSet_le_agreeEdgeSet f g, ?_⟩
  have hup_real : (2 : ℝ) * ((agreeEdgeSet f g).card : ℝ) ≤
      2 * ((agreeDomSet f g).card.choose 2 : ℝ) +
        (((f.ran ∩ g.ran).card - (agreeDomSet f g).card : ℕ) : ℝ) := by
    exact_mod_cast hup
  rw [Nat.cast_sub hle] at hup_real
  linarith

end AgreeEdgeBounds

end Papers.arxiv_2410_00214
