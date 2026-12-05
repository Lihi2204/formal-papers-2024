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
public import Papers.arxiv_2409_11559.Isos
public import Papers.arxiv_2409_11559.Simplifications
public import Papers.arxiv_2409_11559.ValencyTwo

import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

/-!
# Decorated Trees: $2$-Prepartitions and Contracting Determinant-Zero Edges

This module formalizes $2$-prepartitions of finite sets, contractible determinant-zero edges, the
contraction operation on decorated trees, and the invariance of cell multiplicities $N_w$, global
multiplicity $M(\mathcal{T})$, and $F(\mathcal{T})$ under determinant-zero edge contraction under
standard Lean axioms, following Cassou-Noguès and Daigle (`arXiv:2409.11559v1`).

## Main declarations

* `Papers.arxiv_2409_11559.TwoPrepartition`: $2$-prepartitions $\{E_1, E_2\}$ of a finite set $E$,
  with `swap`, `emptyLeft`, `emptyRight`, and `ofSubset`.
* `Papers.arxiv_2409_11559.DecoratedTree.IsContractibleEdge`,
  `Papers.arxiv_2409_11559.DecoratedTree.contractZeroDetEdge`: contractibility condition
  $q(e, v_1) = Q(e, v_2) \land q(e, v_2) = Q(e, v_1)$ and contraction of a determinant-zero edge.
* `Papers.arxiv_2409_11559.DecoratedTree.mult_eq_of_isContractibleEdge`,
  `Papers.arxiv_2409_11559.DecoratedTree.mult_contractZeroDetEdge_new`,
  `Papers.arxiv_2409_11559.DecoratedTree.mult_contractZeroDetEdge_other`,
  `Papers.arxiv_2409_11559.DecoratedTree.M_contractZeroDetEdge`,
  `Papers.arxiv_2409_11559.DecoratedTree.F_contractZeroDetEdge`: preservation of $N_w$, $M$, and
  $F$ under determinant-zero edge contraction.

## Source correspondence

* Contracting an edge of determinant zero and contractibility criterion
  (`oO092hrdn7e30q9mwgfnzPloa7Wg7`, `f985bbvAbYqbpqkqlqy6542`) —
  `DecoratedTree.IsContractibleEdge`, `DecoratedTree.IsContractibleEdge.adjDet_eq_zero`,
  `DecoratedTree.adjDet_eq_zero_iff_isContractibleEdge_or`, `DecoratedTree.contractZeroDetEdge`
* Invariance of $N_w$, $M$, and $F$ under contracting an edge of determinant zero
  (`0v82u395u4i83hrf993md4tj09`) —
  `DecoratedTree.mult_eq_of_isContractibleEdge`, `DecoratedTree.mult_contractZeroDetEdge_new`,
  `DecoratedTree.mult_contractZeroDetEdge_other`, `DecoratedTree.M_contractZeroDetEdge`,
  `DecoratedTree.F_contractZeroDetEdge`
* $2$-prepartitions (`87tr432hb8re85g78s87jbuf`) — `TwoPrepartition`,
  `TwoPrepartition.emptyLeft`, `TwoPrepartition.swap`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_11559

universe u

/-! ### `2`-Prepartitions of a finite set -/

/-- A *$2$-prepartition* of a finite set `E` consists of two disjoint subsets `fst` and `snd` of
`E` whose union is `E`. -/
@[ext]
structure TwoPrepartition {α : Type*} (E : Finset α) where
  /-- First part $E_1 \subseteq E$. -/
  fst : Finset α
  /-- Second part $E_2 \subseteq E$. -/
  snd : Finset α
  /-- Inclusion $E_1 \subseteq E$. -/
  fst_subset : fst ⊆ E
  /-- Inclusion $E_2 \subseteq E$. -/
  snd_subset : snd ⊆ E
  /-- Exhaustiveness $E_1 \cup E_2 = E$. -/
  mem_or_iff : ∀ x, (x ∈ fst ∨ x ∈ snd) ↔ x ∈ E
  /-- Disjointness $E_1 \cap E_2 = \varnothing$. -/
  disjoint : Disjoint fst snd

namespace TwoPrepartition

section Basic

variable {α : Type*} {E : Finset α}

/-- Swap the two parts $(E_1, E_2) \mapsto (E_2, E_1)$ of a $2$-prepartition. -/
def swap (P : TwoPrepartition E) : TwoPrepartition E where
  fst := P.snd; snd := P.fst
  fst_subset := P.snd_subset; snd_subset := P.fst_subset
  mem_or_iff x := or_comm.trans (P.mem_or_iff x); disjoint := P.disjoint.symm

@[simp, grind =] theorem swap_fst (P : TwoPrepartition E) : P.swap.fst = P.snd := by rfl
@[simp, grind =] theorem swap_snd (P : TwoPrepartition E) : P.swap.snd = P.fst := by rfl
@[simp] theorem swap_swap (P : TwoPrepartition E) : P.swap.swap = P := by ext <;> rfl

/-- The trivial $2$-prepartition $(\varnothing, E)$ of `E`. -/
def emptyLeft (E : Finset α) : TwoPrepartition E where
  fst := ∅; snd := E
  fst_subset := Finset.empty_subset E; snd_subset := Finset.Subset.refl E
  mem_or_iff x := by simp
  disjoint := Finset.disjoint_empty_left E

@[simp, grind =] theorem emptyLeft_fst (E : Finset α) : (emptyLeft E).fst = ∅ := by rfl
@[simp, grind =] theorem emptyLeft_snd (E : Finset α) : (emptyLeft E).snd = E := by rfl

/-- The trivial $2$-prepartition $(E, \varnothing)$ of `E`. -/
def emptyRight (E : Finset α) : TwoPrepartition E where
  fst := E; snd := ∅
  fst_subset := Finset.Subset.refl E; snd_subset := Finset.empty_subset E
  mem_or_iff x := by simp
  disjoint := Finset.disjoint_empty_right E

@[simp, grind =] theorem emptyRight_fst (E : Finset α) : (emptyRight E).fst = E := by rfl
@[simp, grind =] theorem emptyRight_snd (E : Finset α) : (emptyRight E).snd = ∅ := by rfl

/-- Build the $2$-prepartition $(E_1, E \setminus E_1)$ from any subset $E_1 \subseteq E$. -/
def ofSubset [DecidableEq α] {E : Finset α} (E₁ : Finset α) (h : E₁ ⊆ E) :
    TwoPrepartition E where
  fst := E₁; snd := E \ E₁
  fst_subset := h; snd_subset := Finset.sdiff_subset
  mem_or_iff x := by
    rw [Finset.mem_sdiff]
    exact ⟨fun hx ↦ hx.elim (fun h1 ↦ h h1) And.left, fun hx ↦ by by_cases h1 : x ∈ E₁ <;> tauto⟩
  disjoint := Finset.disjoint_sdiff

@[simp, grind =] theorem ofSubset_fst [DecidableEq α] {E : Finset α} (E₁ : Finset α) (h : E₁ ⊆ E) :
    (ofSubset E₁ h).fst = E₁ := by rfl
@[simp, grind =] theorem ofSubset_snd [DecidableEq α] {E : Finset α} (E₁ : Finset α) (h : E₁ ⊆ E) :
    (ofSubset E₁ h).snd = E \ E₁ := by rfl

theorem notMem_snd_of_mem_fst (P : TwoPrepartition E) {x : α} (hx : x ∈ P.fst) : x ∉ P.snd :=
  Finset.disjoint_left.mp P.disjoint hx

theorem notMem_fst_of_mem_snd (P : TwoPrepartition E) {x : α} (hx : x ∈ P.snd) : x ∉ P.fst :=
  Finset.disjoint_right.mp P.disjoint hx

@[simp] theorem union_eq [DecidableEq α] (P : TwoPrepartition E) : P.fst ∪ P.snd = E := by
  ext x; rw [Finset.mem_union]; exact P.mem_or_iff x

@[simp] theorem inter_eq_empty [DecidableEq α] (P : TwoPrepartition E) : P.fst ∩ P.snd = ∅ :=
  Finset.disjoint_iff_inter_eq_empty.mp P.disjoint

theorem prod_eq {β : Type*} [CommMonoid β] (P : TwoPrepartition E) (g : α → β) :
    (∏ x ∈ P.fst, g x) * (∏ x ∈ P.snd, g x) = ∏ x ∈ E, g x := by
  classical rw [← Finset.prod_union P.disjoint, P.union_eq]

theorem card_add_card (P : TwoPrepartition E) : P.fst.card + P.snd.card = E.card := by
  classical rw [← Finset.card_union_of_disjoint P.disjoint, P.union_eq]

end Basic

end TwoPrepartition

namespace DecoratedTree

private theorem not_adj_of_adj_common {V A : Type u} [Fintype V] [Fintype A]
    (T : DecoratedTree V A) {a b c : V ⊕ A}
    (hab : T.graph.Adj a b) (hbc : T.graph.Adj b c) (hac_ne : a ≠ c) : ¬T.graph.Adj a c := by
  intro hac
  have hp₁ : (SimpleGraph.Walk.cons hab (.cons hbc .nil)).IsPath := by
    rw [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.cons_isPath_iff]
    exact ⟨⟨.nil, by simp [hbc.ne]⟩, by simp [hab.ne, hac_ne]⟩
  have hp₂ : (SimpleGraph.Walk.cons hac .nil).IsPath :=
    (SimpleGraph.Walk.cons_isPath_iff hac .nil).mpr ⟨.nil, by simp [hac.ne]⟩
  have hlen := congrArg SimpleGraph.Walk.length
    ((T.uniquePath_eq_of_isPath hp₁).symm.trans (T.uniquePath_eq_of_isPath hp₂))
  simp at hlen

private theorem dvd_adjBigQ_of_adj_ne {V A : Type u} [Fintype V] [Fintype A]
    (T : DecoratedTree V A) {x y z : V ⊕ A} (hxy : T.graph.Adj x y)
    (hxz : T.graph.Adj x z) (hzy : z ≠ y) : T.adjDec hxz ∣ T.adjBigQ hxy := by
  rw [T.adjBigQ_def]
  exact Finset.dvd_prod_of_mem (a := (⟨z, hxz⟩ : { u : V ⊕ A // T.graph.Adj x u }))
    (fun u ↦ T.adjDec u.2) (by rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact hzy)

/-! ### Contractible determinant-zero edges and contraction -/

section ContractZeroDetEdge

variable {V A : Type u} [Fintype V] [Fintype A]

/-- An edge $e = \{v_1, v_2\}$ joining two vertices $v_1, v_2 \in \mathcal{V}$ is *contractible* if
$q(e, v_1) = Q(e, v_2)$ and $q(e, v_2) = Q(e, v_1)$. -/
def IsContractibleEdge (T : DecoratedTree V A) {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) : Prop :=
  T.adjDec hadj = T.adjBigQ hadj.symm ∧ T.adjDec hadj.symm = T.adjBigQ hadj

@[simp, grind =]
theorem isContractibleEdge_iff (T : DecoratedTree V A) {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) :
    T.IsContractibleEdge hadj ↔
      T.adjDec hadj = T.adjBigQ hadj.symm ∧ T.adjDec hadj.symm = T.adjBigQ hadj := Iff.rfl

/-- Every contractible vertex-vertex edge has determinant zero. -/
theorem IsContractibleEdge.adjDet_eq_zero {T : DecoratedTree V A} {v₁ v₂ : V}
    {hadj : T.graph.Adj (.inl v₁) (.inl v₂)} (h : T.IsContractibleEdge hadj) :
    T.adjDet hadj = 0 := (T.adjDet_eq_zero_iff hadj).mpr (Or.inl h)

/-- Symmetry of edge contractibility under reversing the oriented adjacency. -/
theorem IsContractibleEdge.symm {T : DecoratedTree V A} {v₁ v₂ : V}
    {hadj : T.graph.Adj (.inl v₁) (.inl v₂)} (h : T.IsContractibleEdge hadj) :
    T.IsContractibleEdge hadj.symm := ⟨h.2, h.1⟩

theorem isContractibleEdge_symm_iff (T : DecoratedTree V A) {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) :
    T.IsContractibleEdge hadj.symm ↔ T.IsContractibleEdge hadj :=
  ⟨IsContractibleEdge.symm, IsContractibleEdge.symm⟩

/-- A vertex-vertex edge has determinant zero if and only if either it is contractible or
$(q_1, q_2) = (-Q_2, -Q_1)$. -/
theorem adjDet_eq_zero_iff_isContractibleEdge_or (T : DecoratedTree V A) {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) :
    T.adjDet hadj = 0 ↔
      T.IsContractibleEdge hadj ∨
        (T.adjDec hadj = -T.adjBigQ hadj.symm ∧ T.adjDec hadj.symm = -T.adjBigQ hadj) :=
  T.adjDet_eq_zero_iff hadj

/-- The two endpoints of a contractible determinant-zero edge have equal multiplicities
$N_{v_1} = N_{v_2}$. -/
theorem mult_eq_of_isContractibleEdge {T : DecoratedTree V A} {v₁ v₂ : V}
    {hadj : T.graph.Adj (.inl v₁) (.inl v₂)} (hcont : T.IsContractibleEdge hadj) :
    T.mult (.inl v₁) = T.mult (.inl v₂) := by
  rw [T.mult_eq_adjBigQ_mul_pVal_add_adjDec_mul_pVal hadj (T.isZeroCell_inl v₁),
    T.mult_eq_adjBigQ_mul_pVal_add_adjDec_mul_pVal hadj.symm (T.isZeroCell_inl v₂),
    Sym2.eq_swap (a := Sum.inl v₂) (b := Sum.inl v₁), hcont.1, hcont.2]
  ring

private def contractUnmerge {v₁ v₂ : V} :
    (({ w : V // w ≠ v₁ ∧ w ≠ v₂ } ⊕ Unit) ⊕ A) → Option (V ⊕ A)
  | .inl (.inl w) => some (.inl w.1)
  | .inl (.inr ()) => none
  | .inr α => some (.inr α)

private def contractAdjAux (T : DecoratedTree V A) (v₁ v₂ : V) :
    Option (V ⊕ A) → Option (V ⊕ A) → Prop
  | some x, some y => T.graph.Adj x y
  | none, some y => T.graph.Adj (.inl v₁) y ∨ T.graph.Adj (.inl v₂) y
  | some x, none => T.graph.Adj x (.inl v₁) ∨ T.graph.Adj x (.inl v₂)
  | none, none => False

private theorem contractAdjAux_symm (T : DecoratedTree V A) (v₁ v₂ : V) :
    ∀ ox oy, contractAdjAux T v₁ v₂ ox oy → contractAdjAux T v₁ v₂ oy ox
  | some _, some _, h => T.graph.symm.symm _ _ h
  | none, some _, h => h.imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm
  | some _, none, h => h.imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm
  | none, none, h => h

private theorem contractAdjAux_irrefl (T : DecoratedTree V A) (v₁ v₂ : V) :
    ∀ ox, ¬contractAdjAux T v₁ v₂ ox ox
  | some x, h => T.graph.loopless.irrefl x h
  | none, h => h

private def contractGraph (T : DecoratedTree V A) (v₁ v₂ : V) :
    SimpleGraph (({ w : V // w ≠ v₁ ∧ w ≠ v₂ } ⊕ Unit) ⊕ A) where
  Adj x' y' := contractAdjAux T v₁ v₂ (contractUnmerge x') (contractUnmerge y')
  symm := ⟨fun _ _ h ↦ contractAdjAux_symm T v₁ v₂ _ _ h⟩
  loopless := ⟨fun _ h ↦ contractAdjAux_irrefl T v₁ v₂ _ h⟩

private noncomputable def contractCell (v₁ v₂ : V) :
    V ⊕ A → ({ w : V // w ≠ v₁ ∧ w ≠ v₂ } ⊕ Unit) ⊕ A
  | .inl w => by
      classical
      exact if hw : w ≠ v₁ ∧ w ≠ v₂ then .inl (.inl ⟨w, hw⟩) else .inl (.inr ())
  | .inr α => .inr α

omit [Fintype V] [Fintype A] in
private theorem contractCell_v1 (v₁ v₂ : V) :
    (contractCell v₁ v₂ (.inl v₁ : V ⊕ A)) = .inl (.inr ()) := by simp [contractCell]

omit [Fintype V] [Fintype A] in
private theorem contractCell_v2 (v₁ v₂ : V) :
    (contractCell v₁ v₂ (.inl v₂ : V ⊕ A)) = .inl (.inr ()) := by simp [contractCell]

omit [Fintype V] [Fintype A] in
private theorem contractCell_inl_of_ne {v₁ v₂ w : V} (hw : w ≠ v₁ ∧ w ≠ v₂) :
    (contractCell v₁ v₂ (.inl w : V ⊕ A)) = .inl (.inl ⟨w, hw⟩) := by simp [contractCell, hw]

omit [Fintype V] [Fintype A] in
private theorem contractCell_eq_new_iff {v₁ v₂ : V} {x : V ⊕ A} :
    contractCell v₁ v₂ x = .inl (.inr ()) ↔ x = .inl v₁ ∨ x = .inl v₂ := by
  classical rcases x with w | α
  · simp only [contractCell, Sum.inl.injEq]
    by_cases hw : w ≠ v₁ ∧ w ≠ v₂
    · simp [hw]
    · simp only [hw, ↓reduceDIte, true_iff]; tauto
  · simp [contractCell]

omit [Fintype V] [Fintype A] in
private theorem contractUnmerge_contractCell_of_ne {v₁ v₂ : V} {x : V ⊕ A}
    (hx : x ≠ .inl v₁ ∧ x ≠ .inl v₂) : contractUnmerge (contractCell v₁ v₂ x) = some x := by
  rcases x with w | α
  · have hw : w ≠ v₁ ∧ w ≠ v₂ := ⟨fun h ↦ hx.1 (congrArg Sum.inl h),
      fun h ↦ hx.2 (congrArg Sum.inl h)⟩
    simp [contractCell, hw, contractUnmerge]
  · rfl

omit [Fintype V] [Fintype A] in
private theorem contractCell_unmerge_eq {v₁ v₂ : V}
    {x' : ({ w : V // w ≠ v₁ ∧ w ≠ v₂ } ⊕ Unit) ⊕ A} {x : V ⊕ A}
    (hx : contractUnmerge x' = some x) : contractCell v₁ v₂ x = x' := by
  rcases x' with (⟨w, hw⟩ | ⟨⟩) | α
  · simp only [contractUnmerge, Option.some.injEq] at hx; subst hx; exact contractCell_inl_of_ne hw
  · cases hx
  · simp only [contractUnmerge, Option.some.injEq] at hx; subst hx; rfl

omit [Fintype V] [Fintype A] in
private theorem contractCell_surj (v₁ v₂ : V)
    (x' : ({ w : V // w ≠ v₁ ∧ w ≠ v₂ } ⊕ Unit) ⊕ A) :
    ∃ x : V ⊕ A, contractCell v₁ v₂ x = x' := by
  rcases x' with (⟨w, hw⟩ | ⟨⟩) | α
  · exact ⟨.inl w, contractCell_inl_of_ne hw⟩
  · exact ⟨.inl v₁, contractCell_v1 v₁ v₂⟩
  · exact ⟨.inr α, rfl⟩

omit [Fintype V] [Fintype A] in
private theorem contractCell_eq_iff {v₁ v₂ : V} {x y : V ⊕ A} :
    contractCell v₁ v₂ x = contractCell v₁ v₂ y ↔
      x = y ∨ (x = .inl v₁ ∧ y = .inl v₂) ∨ (x = .inl v₂ ∧ y = .inl v₁) := by
  constructor
  · intro heq
    by_cases hx : x = .inl v₁ ∨ x = .inl v₂
    · have hy := contractCell_eq_new_iff.mp (heq.symm.trans (contractCell_eq_new_iff.mpr hx))
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> tauto
    · push Not at hx
      have hy : y ≠ .inl v₁ ∧ y ≠ .inl v₂ := by
        by_contra hy_not
        have hy_or : y = .inl v₁ ∨ y = .inl v₂ := by tauto
        have hx_or := contractCell_eq_new_iff.mp (heq.trans (contractCell_eq_new_iff.mpr hy_or))
        tauto
      have h1 := contractUnmerge_contractCell_of_ne hx
      rw [heq, contractUnmerge_contractCell_of_ne hy, Option.some.injEq] at h1
      exact Or.inl h1.symm
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · rw [contractCell_v1, contractCell_v2]
    · rw [contractCell_v2, contractCell_v1]

private theorem contractGraph_adj_of_adj (T : DecoratedTree V A) {v₁ v₂ : V}
    {x y : V ⊕ A} (h : T.graph.Adj x y)
    (hne : contractCell v₁ v₂ x ≠ contractCell v₁ v₂ y) :
    (T.contractGraph v₁ v₂).Adj (contractCell v₁ v₂ x) (contractCell v₁ v₂ y) := by
  change contractAdjAux T v₁ v₂ (contractUnmerge (contractCell v₁ v₂ x))
    (contractUnmerge (contractCell v₁ v₂ y))
  by_cases hx : x = .inl v₁ ∨ x = .inl v₂
  · have hy : y ≠ .inl v₁ ∧ y ≠ .inl v₂ :=
      ⟨fun h1 ↦ hne (by rw [contractCell_eq_new_iff.mpr hx, h1, contractCell_v1]),
       fun h2 ↦ hne (by rw [contractCell_eq_new_iff.mpr hx, h2, contractCell_v2])⟩
    rw [contractCell_eq_new_iff.mpr hx, contractUnmerge_contractCell_of_ne hy]
    rcases hx with rfl | rfl <;> [exact Or.inl h; exact Or.inr h]
  · push Not at hx
    by_cases hy : y = .inl v₁ ∨ y = .inl v₂
    · rw [contractUnmerge_contractCell_of_ne hx, contractCell_eq_new_iff.mpr hy]
      rcases hy with rfl | rfl <;> [exact Or.inl h; exact Or.inr h]
    · push Not at hy
      rw [contractUnmerge_contractCell_of_ne hx, contractUnmerge_contractCell_of_ne hy]; exact h

private theorem exists_lift_of_contractGraph_adj (T : DecoratedTree V A)
    {v₁ v₂ : V} {x' y' : ({ w : V // w ≠ v₁ ∧ w ≠ v₂ } ⊕ Unit) ⊕ A}
    (hadj' : (T.contractGraph v₁ v₂).Adj x' y') :
    ∃ x y : V ⊕ A, contractCell v₁ v₂ x = x' ∧ contractCell v₁ v₂ y = y' ∧ T.graph.Adj x y := by
  change contractAdjAux T v₁ v₂ (contractUnmerge x') (contractUnmerge y') at hadj'
  rcases hx : contractUnmerge x' with _ | x <;> rcases hy : contractUnmerge y' with _ | y <;>
    rw [hx, hy] at hadj'
  · exact hadj'.elim
  · have hx_eq : x' = .inl (.inr ()) := by
      rcases x' with (w | ⟨⟩) | α <;> simp [contractUnmerge] at hx ⊢
    rcases hadj' with h1 | h2
    · exact ⟨.inl v₁, y, hx_eq ▸ contractCell_v1 v₁ v₂, contractCell_unmerge_eq hy, h1⟩
    · exact ⟨.inl v₂, y, hx_eq ▸ contractCell_v2 v₁ v₂, contractCell_unmerge_eq hy, h2⟩
  · have hy_eq : y' = .inl (.inr ()) := by
      rcases y' with (w | ⟨⟩) | α <;> simp [contractUnmerge] at hy ⊢
    rcases hadj' with h1 | h2
    · exact ⟨x, .inl v₁, contractCell_unmerge_eq hx, hy_eq ▸ contractCell_v1 v₁ v₂, h1⟩
    · exact ⟨x, .inl v₂, contractCell_unmerge_eq hx, hy_eq ▸ contractCell_v2 v₁ v₂, h2⟩
  · exact ⟨x, y, contractCell_unmerge_eq hx, contractCell_unmerge_eq hy, hadj'⟩

private noncomputable def contractProjectWalk (T : DecoratedTree V A) (v₁ v₂ : V) :
    ∀ {a b : V ⊕ A}, T.graph.Walk a b →
      (T.contractGraph v₁ v₂).Walk (contractCell v₁ v₂ a) (contractCell v₁ v₂ b)
  | _, _, .nil => .nil
  | a, _, .cons (v := b) h q => by
      classical
      exact if heq : contractCell v₁ v₂ a = contractCell v₁ v₂ b then
        (contractProjectWalk T v₁ v₂ q).copy heq.symm rfl
      else
        .cons (contractGraph_adj_of_adj T h heq) (contractProjectWalk T v₁ v₂ q)

private theorem contractProjectWalk_cons_eq (T : DecoratedTree V A) (v₁ v₂ : V)
    {a b c : V ⊕ A} (h : T.graph.Adj a b) (q : T.graph.Walk b c)
    (heq : contractCell v₁ v₂ a = contractCell v₁ v₂ b) :
    contractProjectWalk T v₁ v₂ (.cons h q) =
      (contractProjectWalk T v₁ v₂ q).copy heq.symm rfl := by simp [contractProjectWalk, heq]

private theorem contractProjectWalk_cons_ne (T : DecoratedTree V A) (v₁ v₂ : V)
    {a b c : V ⊕ A} (h : T.graph.Adj a b) (q : T.graph.Walk b c)
    (hne : contractCell v₁ v₂ a ≠ contractCell v₁ v₂ b) :
    contractProjectWalk T v₁ v₂ (.cons h q) =
      .cons (contractGraph_adj_of_adj T h hne) (contractProjectWalk T v₁ v₂ q) := by
  simp [contractProjectWalk, hne]

private theorem walk_cons_copy {X : Type*} {G : SimpleGraph X}
    {a b c a' b' c' : X} (hadj : G.Adj a b) (q : G.Walk b c)
    (ha : a = a') (hb : b = b') (hc : c = c') (hadj' : G.Adj a' b') :
    (SimpleGraph.Walk.cons hadj q).copy ha hc = .cons hadj' (q.copy hb hc) := by
  subst ha hb hc; rfl

private theorem contractProjectWalk_uniquePath_start_congr
    (T : DecoratedTree V A) {v₁ v₂ : V} (hadj : T.graph.Adj (.inl v₁) (.inl v₂))
    {x₁ x₂ y : V ⊕ A} (hx : contractCell v₁ v₂ x₁ = contractCell v₁ v₂ x₂) :
    (contractProjectWalk T v₁ v₂ (T.uniquePath x₁ y)).copy hx rfl =
      contractProjectWalk T v₁ v₂ (T.uniquePath x₂ y) := by
  have hv12 : ∀ z : V ⊕ A,
      (contractProjectWalk T v₁ v₂ (T.uniquePath (.inl v₁) z)).copy
        ((contractCell_v1 v₁ v₂).trans (contractCell_v2 v₁ v₂).symm) rfl =
        contractProjectWalk T v₁ v₂ (T.uniquePath (.inl v₂) z) := by
    intro z
    have heq12 : contractCell v₁ v₂ (.inl v₁ : V ⊕ A) = contractCell v₁ v₂ (.inl v₂) :=
      (contractCell_v1 v₁ v₂).trans (contractCell_v2 v₁ v₂).symm
    rcases T.adj_uniquePath_dichotomy hadj z with ⟨hwalk, _, _, _⟩ | ⟨hwalk, _, _, _⟩
    · rw [hwalk, contractProjectWalk_cons_eq T v₁ v₂ hadj _ heq12]; simp
    · rw [hwalk, contractProjectWalk_cons_eq T v₁ v₂ hadj.symm _ heq12.symm]
  rcases contractCell_eq_iff.mp hx with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp
  · exact hv12 y
  · rw [← hv12 y]; simp

private theorem eq_contractProjectWalk_of_isPath (T : DecoratedTree V A)
    {v₁ v₂ : V} (hadj : T.graph.Adj (.inl v₁) (.inl v₂))
    {x' y' : ({ w : V // w ≠ v₁ ∧ w ≠ v₂ } ⊕ Unit) ⊕ A}
    {p' : (T.contractGraph v₁ v₂).Walk x' y'} (hp' : p'.IsPath)
    {x y : V ⊕ A} (hx : contractCell v₁ v₂ x = x') (hy : contractCell v₁ v₂ y = y') :
    p' = (contractProjectWalk T v₁ v₂ (T.uniquePath x y)).copy hx hy := by
  induction p' generalizing x with
  | nil =>
    have hxy : contractCell v₁ v₂ x = contractCell v₁ v₂ y := hx.trans hy.symm
    rcases contractCell_eq_iff.mp hxy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [contractProjectWalk]
    · rw [T.uniquePath_adj hadj, contractProjectWalk_cons_eq T v₁ v₂ hadj .nil hxy]
      simp [contractProjectWalk]
    · rw [T.uniquePath_adj hadj.symm, contractProjectWalk_cons_eq T v₁ v₂ hadj.symm .nil hxy]
      simp [contractProjectWalk]
  | @cons a' b' c' hadj' q' ih =>
    obtain ⟨hq', ha'_not⟩ := (SimpleGraph.Walk.cons_isPath_iff hadj' q').mp hp'
    obtain ⟨x₀, z₀, hx₀, hz₀, h₀⟩ := exists_lift_of_contractGraph_adj T hadj'
    have hq_eq := ih hq' hz₀ hy
    have hne_xz : contractCell v₁ v₂ x₀ ≠ contractCell v₁ v₂ z₀ := by rw [hx₀, hz₀]; exact hadj'.ne
    rcases T.adj_uniquePath_dichotomy h₀ y with ⟨hwalk, _, _, _⟩ | ⟨hwalk, _, _, _⟩
    · have hcongr := contractProjectWalk_uniquePath_start_congr T hadj (y := y)
        (hx.trans hx₀.symm)
      have hproj : contractProjectWalk T v₁ v₂ (T.uniquePath x₀ y) =
          .cons (contractGraph_adj_of_adj T h₀ hne_xz)
            (contractProjectWalk T v₁ v₂ (T.uniquePath z₀ y)) := by
        rw [hwalk, contractProjectWalk_cons_ne T v₁ v₂ h₀ _ hne_xz]
      have hcopy : (contractProjectWalk T v₁ v₂ (T.uniquePath x y)).copy hx hy =
          (contractProjectWalk T v₁ v₂ (T.uniquePath x₀ y)).copy hx₀ hy := by rw [← hcongr]; simp
      rw [hcopy, hproj, walk_cons_copy _ _ hx₀ hz₀ hy hadj', ← hq_eq]
    · exfalso
      have hproj : contractProjectWalk T v₁ v₂ (T.uniquePath z₀ y) =
          .cons (contractGraph_adj_of_adj T h₀.symm hne_xz.symm)
            (contractProjectWalk T v₁ v₂ (T.uniquePath x₀ y)) := by
        rw [hwalk, contractProjectWalk_cons_ne T v₁ v₂ h₀.symm _ hne_xz.symm]
      have hmem : a' ∈ q'.support := by
        rw [hq_eq, SimpleGraph.Walk.support_copy, hproj, SimpleGraph.Walk.support_cons, ← hx₀]
        exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
      exact ha'_not hmem

private theorem contractGraph_is_tree (T : DecoratedTree V A) {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) :
    ∀ x' y' : ({ w : V // w ≠ v₁ ∧ w ≠ v₂ } ⊕ Unit) ⊕ A,
      ∃! p' : (T.contractGraph v₁ v₂).Walk x' y', p'.IsPath := by
  classical
  intro x' y'
  obtain ⟨x, hx⟩ := contractCell_surj v₁ v₂ x'
  obtain ⟨y, hy⟩ := contractCell_surj v₁ v₂ y'
  let w' := (contractProjectWalk T v₁ v₂ (T.uniquePath x y)).copy hx hy
  refine ⟨w'.toPath.1, w'.toPath.2, fun p' hp' ↦
    (eq_contractProjectWalk_of_isPath T hadj hp' hx hy).trans
      (eq_contractProjectWalk_of_isPath T hadj w'.toPath.2 hx hy).symm⟩

private theorem contractGraph_arrow_valency_one (T : DecoratedTree V A) (v₁ v₂ : V) (α : A) :
    Set.ncard ((T.contractGraph v₁ v₂).incidenceSet (.inr α)) = 1 := by
  classical
  rw [Set.ncard_congr' ((T.contractGraph v₁ v₂).incidenceSetEquivNeighborSet (.inr α)),
    Set.ncard_eq_one]
  refine ⟨contractCell v₁ v₂ (T.arrowNeighbor α), ?_⟩
  ext y'; simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
  constructor
  · intro hy'
    obtain ⟨x, y, hx, hy, hxy⟩ := exists_lift_of_contractGraph_adj T hy'
    have hx_eq : x = .inr α := by
      rcases x with w | β
      · by_cases hw : w ≠ v₁ ∧ w ≠ v₂ <;> simp [contractCell, hw] at hx
      · exact congrArg Sum.inr (Sum.inr.inj hx)
    subst hx_eq; rw [← hy, T.adj_inr_iff.mp hxy]
  · rintro rfl
    exact contractGraph_adj_of_adj T (T.arrowNeighbor_adj α) fun heq ↦ by
      rcases contractCell_eq_iff.mp heq with h0 | ⟨h0, _⟩ | ⟨h0, _⟩
      · exact (T.arrowNeighbor_adj α).ne h0
      · cases h0
      · cases h0

private noncomputable def contractDecAux (T : DecoratedTree V A) (v₁ v₂ : V) :
    ∀ (ox oy : Option (V ⊕ A)), contractAdjAux T v₁ v₂ ox oy → ℤ
  | some _, some _, h => T.adjDec h
  | none, some y, hor => by
      classical
      exact if h1 : T.graph.Adj (.inl v₁) y then T.adjDec h1 else T.adjDec (hor.resolve_left h1)
  | some x, none, hor => by
      classical
      exact if h1 : T.graph.Adj x (.inl v₁) then T.adjDec h1 else T.adjDec (hor.resolve_left h1)
  | none, none, hf => hf.elim

private noncomputable def contractDec (T : DecoratedTree V A) (v₁ v₂ : V)
    (x' y' : ({ w : V // w ≠ v₁ ∧ w ≠ v₂ } ⊕ Unit) ⊕ A)
    (h' : (T.contractGraph v₁ v₂).Adj x' y') : ℤ :=
  contractDecAux T v₁ v₂ (contractUnmerge x') (contractUnmerge y') h'

private theorem contractDec_eq_of_lift (T : DecoratedTree V A) {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂))
    {x' y' : ({ w : V // w ≠ v₁ ∧ w ≠ v₂ } ⊕ Unit) ⊕ A}
    (h' : (T.contractGraph v₁ v₂).Adj x' y') {x y : V ⊕ A}
    (hx : contractCell v₁ v₂ x = x') (hy : contractCell v₁ v₂ y = y')
    (h : T.graph.Adj x y) : contractDec T v₁ v₂ x' y' h' = T.adjDec h := by
  have hne : x' ≠ y' := h'.ne
  have hgen : ∀ (ox oy : Option (V ⊕ A)) (hm : contractAdjAux T v₁ v₂ ox oy),
      ox = contractUnmerge x' → oy = contractUnmerge y' →
      contractDecAux T v₁ v₂ ox oy hm = T.adjDec h := by
    intro ox oy hm hox hoy
    by_cases hx_new : x' = .inl (.inr ())
    · have hy_not : y ≠ .inl v₁ ∧ y ≠ .inl v₂ :=
        ⟨fun h1 ↦ hne (by rw [hx_new, ← hy, h1, contractCell_v1]),
         fun h2 ↦ hne (by rw [hx_new, ← hy, h2, contractCell_v2])⟩
      have hun_x : ox = none := hox.trans (by rw [hx_new]; rfl)
      have hun_y : oy = some y := hoy.trans (by
        rw [← hy]; exact contractUnmerge_contractCell_of_ne hy_not)
      subst hun_x hun_y
      rcases contractCell_eq_new_iff.mp (hx.trans hx_new) with rfl | rfl
      · simp [contractDecAux, h]
      · have hn1 : ¬T.graph.Adj (.inl v₁) y := not_adj_of_adj_common T hadj h hy_not.1.symm
        simp [contractDecAux, hn1]
    · have hx_not : x ≠ .inl v₁ ∧ x ≠ .inl v₂ :=
        ⟨fun h1 ↦ hx_new (by rw [← hx, h1, contractCell_v1]),
         fun h2 ↦ hx_new (by rw [← hx, h2, contractCell_v2])⟩
      have hun_x : ox = some x := hox.trans (by
        rw [← hx]; exact contractUnmerge_contractCell_of_ne hx_not)
      by_cases hy_new : y' = .inl (.inr ())
      · have hun_y : oy = none := hoy.trans (by rw [hy_new]; rfl)
        subst hun_x hun_y
        rcases contractCell_eq_new_iff.mp (hy.trans hy_new) with rfl | rfl
        · simp [contractDecAux, h]
        · have hn1 : ¬T.graph.Adj x (.inl v₁) := not_adj_of_adj_common T h hadj.symm hx_not.1
          simp [contractDecAux, hn1]
      · have hy_not : y ≠ .inl v₁ ∧ y ≠ .inl v₂ :=
          ⟨fun h1 ↦ hy_new (by rw [← hy, h1, contractCell_v1]),
           fun h2 ↦ hy_new (by rw [← hy, h2, contractCell_v2])⟩
        have hun_y : oy = some y := hoy.trans (by
          rw [← hy]; exact contractUnmerge_contractCell_of_ne hy_not)
        subst hun_x hun_y; rfl
  exact hgen _ _ h' rfl rfl

private theorem contractDec_coprime (T : DecoratedTree V A) {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hcont : T.IsContractibleEdge hadj)
    (v' : { w : V // w ≠ v₁ ∧ w ≠ v₂ } ⊕ Unit)
    (y' z' : ({ w : V // w ≠ v₁ ∧ w ≠ v₂ } ⊕ Unit) ⊕ A)
    (hy' : (T.contractGraph v₁ v₂).Adj (.inl v') y')
    (hz' : (T.contractGraph v₁ v₂).Adj (.inl v') z') (hne : y' ≠ z') :
    Int.gcd (contractDec T v₁ v₂ (.inl v') y' hy') (contractDec T v₁ v₂ (.inl v') z' hz') = 1 := by
  obtain ⟨x₁, y, hx₁, hy, hxy⟩ := exists_lift_of_contractGraph_adj T hy'
  obtain ⟨x₂, z, hx₂, hz, hxz⟩ := exists_lift_of_contractGraph_adj T hz'
  rw [contractDec_eq_of_lift T hadj hy' hx₁ hy hxy, contractDec_eq_of_lift T hadj hz' hx₂ hz hxz]
  have hyz : y ≠ z := fun heq ↦ hne (hy.symm.trans (heq ▸ hz))
  rcases v' with ⟨w, hw⟩ | ⟨⟩
  · have hxw₁ : x₁ = .inl w := by
      rcases contractCell_eq_iff.mp (hx₁.trans (contractCell_inl_of_ne hw).symm) with
        rfl | ⟨_, h2⟩ | ⟨_, h2⟩
      · rfl
      · exact (hw.2 (Sum.inl.inj h2)).elim
      · exact (hw.1 (Sum.inl.inj h2)).elim
    have hxw₂ : x₂ = .inl w := by
      rcases contractCell_eq_iff.mp (hx₂.trans (contractCell_inl_of_ne hw).symm) with
        rfl | ⟨_, h2⟩ | ⟨_, h2⟩
      · rfl
      · exact (hw.2 (Sum.inl.inj h2)).elim
      · exact (hw.1 (Sum.inl.inj h2)).elim
    subst hxw₁ hxw₂; exact T.gcd_adjDec_eq_one hxy hxz hyz
  · have hy_not : y ≠ .inl v₁ ∧ y ≠ .inl v₂ :=
      ⟨fun h1 ↦ hy'.ne.symm (by rw [← hy, h1, contractCell_v1]),
       fun h2 ↦ hy'.ne.symm (by rw [← hy, h2, contractCell_v2])⟩
    have hz_not : z ≠ .inl v₁ ∧ z ≠ .inl v₂ :=
      ⟨fun h1 ↦ hz'.ne.symm (by rw [← hz, h1, contractCell_v1]),
       fun h2 ↦ hz'.ne.symm (by rw [← hz, h2, contractCell_v2])⟩
    have hcross : ∀ {a b : V ⊕ A} (ha : T.graph.Adj (.inl v₁) a) (hb : T.graph.Adj (.inl v₂) b),
        a ≠ .inl v₂ → b ≠ .inl v₁ → Int.gcd (T.adjDec ha) (T.adjDec hb) = 1 := by
      intro a b ha hb ha2 hb1
      have hcop : IsCoprime (T.adjDec hadj.symm) (T.adjBigQ hadj.symm) :=
        Int.isCoprime_iff_gcd_eq_one.mpr (T.gcd_adjDec_adjBigQ hadj.symm)
      have hd₁ := hcont.2.symm ▸ dvd_adjBigQ_of_adj_ne T hadj ha ha2
      have hd₂ := dvd_adjBigQ_of_adj_ne T hadj.symm hb hb1
      exact Int.isCoprime_iff_gcd_eq_one.mp
        ((hcop.of_isCoprime_of_dvd_left hd₁).of_isCoprime_of_dvd_right hd₂)
    rcases contractCell_eq_new_iff.mp hx₁ with rfl | rfl <;>
      rcases contractCell_eq_new_iff.mp hx₂ with rfl | rfl
    · exact T.gcd_adjDec_eq_one hxy hxz hyz
    · exact hcross hxy hxz hy_not.2 hz_not.1
    · rw [Int.gcd_comm]; exact hcross hxz hxy hz_not.2 hy_not.1
    · exact T.gcd_adjDec_eq_one hxy hxz hyz

/-- Contracting a contractible determinant-zero edge $e = \{v_1, v_2\}$ into a single merged
vertex `.inr ()` in `{ w : V // w ≠ v₁ ∧ w ≠ v₂ } ⊕ Unit`. -/
noncomputable def contractZeroDetEdge [DecidableEq V] (T : DecoratedTree V A) {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hcont : T.IsContractibleEdge hadj) :
    DecoratedTree ({ w : V // w ≠ v₁ ∧ w ≠ v₂ } ⊕ Unit) A :=
  DecoratedTree.ofAdjDec (T.contractGraph v₁ v₂)
    (T.contractGraph_is_tree hadj) (T.contractGraph_arrow_valency_one v₁ v₂) T.f
    (T.contractDec v₁ v₂)
    (fun α y' h' ↦ by
      obtain ⟨x, y, hx, hy, hxy⟩ := exists_lift_of_contractGraph_adj T h'
      have hx_eq : x = .inr α := by
        rcases x with w | β
        · by_cases hw : w ≠ v₁ ∧ w ≠ v₂ <;> simp [contractCell, hw] at hx
        · exact congrArg Sum.inr (Sum.inr.inj hx)
      subst hx_eq; rw [contractDec_eq_of_lift T hadj h' hx hy hxy]; exact T.adjDec_inr hxy)
    (T.contractDec_coprime hadj hcont)

@[simp, grind =] theorem contractZeroDetEdge_f_apply [DecidableEq V] (T : DecoratedTree V A)
    {v₁ v₂ : V} (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hcont : T.IsContractibleEdge hadj)
    (α : A) : (T.contractZeroDetEdge hadj hcont).f α = T.f α := by rfl

theorem contractZeroDetEdge_adj_new_new [DecidableEq V] (T : DecoratedTree V A) {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hcont : T.IsContractibleEdge hadj) :
    ¬(T.contractZeroDetEdge hadj hcont).graph.Adj (.inl (.inr ())) (.inl (.inr ())) :=
  (T.contractZeroDetEdge hadj hcont).graph.loopless.irrefl _

@[simp, grind =] theorem contractZeroDetEdge_adj_inl_inl_iff [DecidableEq V] (T : DecoratedTree V A)
    {v₁ v₂ : V} (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hcont : T.IsContractibleEdge hadj)
    (w₁ w₂ : { w : V // w ≠ v₁ ∧ w ≠ v₂ }) :
    (T.contractZeroDetEdge hadj hcont).graph.Adj (.inl (.inl w₁)) (.inl (.inl w₂)) ↔
      T.graph.Adj (.inl w₁.1) (.inl w₂.1) := by rfl

@[simp, grind =] theorem contractZeroDetEdge_adj_inl_inr_iff [DecidableEq V] (T : DecoratedTree V A)
    {v₁ v₂ : V} (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hcont : T.IsContractibleEdge hadj)
    (w : { w : V // w ≠ v₁ ∧ w ≠ v₂ }) (α : A) :
    (T.contractZeroDetEdge hadj hcont).graph.Adj (.inl (.inl w)) (.inr α) ↔
      T.graph.Adj (.inl w.1) (.inr α) := by rfl

@[simp, grind =] theorem contractZeroDetEdge_adj_inr_inl_iff [DecidableEq V] (T : DecoratedTree V A)
    {v₁ v₂ : V} (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hcont : T.IsContractibleEdge hadj)
    (α : A) (w : { w : V // w ≠ v₁ ∧ w ≠ v₂ }) :
    (T.contractZeroDetEdge hadj hcont).graph.Adj (.inr α) (.inl (.inl w)) ↔
      T.graph.Adj (.inr α) (.inl w.1) := by rfl

@[simp, grind =] theorem contractZeroDetEdge_adj_inr_inr_iff [DecidableEq V] (T : DecoratedTree V A)
    {v₁ v₂ : V} (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hcont : T.IsContractibleEdge hadj)
    (α₁ α₂ : A) : (T.contractZeroDetEdge hadj hcont).graph.Adj (.inr α₁) (.inr α₂) ↔
      T.graph.Adj (.inr α₁) (.inr α₂) := by rfl

@[simp, grind =] theorem contractZeroDetEdge_adj_new_inl_iff [DecidableEq V] (T : DecoratedTree V A)
    {v₁ v₂ : V} (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hcont : T.IsContractibleEdge hadj)
    (w : { w : V // w ≠ v₁ ∧ w ≠ v₂ }) :
    (T.contractZeroDetEdge hadj hcont).graph.Adj (.inl (.inr ())) (.inl (.inl w)) ↔
      T.graph.Adj (.inl v₁) (.inl w.1) ∨ T.graph.Adj (.inl v₂) (.inl w.1) := by rfl

@[simp, grind =] theorem contractZeroDetEdge_adj_inl_new_iff [DecidableEq V] (T : DecoratedTree V A)
    {v₁ v₂ : V} (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hcont : T.IsContractibleEdge hadj)
    (w : { w : V // w ≠ v₁ ∧ w ≠ v₂ }) :
    (T.contractZeroDetEdge hadj hcont).graph.Adj (.inl (.inl w)) (.inl (.inr ())) ↔
      T.graph.Adj (.inl w.1) (.inl v₁) ∨ T.graph.Adj (.inl w.1) (.inl v₂) := by rfl

@[simp, grind =] theorem contractZeroDetEdge_adj_new_inr_iff [DecidableEq V] (T : DecoratedTree V A)
    {v₁ v₂ : V} (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hcont : T.IsContractibleEdge hadj)
    (α : A) : (T.contractZeroDetEdge hadj hcont).graph.Adj (.inl (.inr ())) (.inr α) ↔
      T.graph.Adj (.inl v₁) (.inr α) ∨ T.graph.Adj (.inl v₂) (.inr α) := by rfl

@[simp, grind =] theorem contractZeroDetEdge_adj_inr_new_iff [DecidableEq V] (T : DecoratedTree V A)
    {v₁ v₂ : V} (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hcont : T.IsContractibleEdge hadj)
    (α : A) : (T.contractZeroDetEdge hadj hcont).graph.Adj (.inr α) (.inl (.inr ())) ↔
      T.graph.Adj (.inr α) (.inl v₁) ∨ T.graph.Adj (.inr α) (.inl v₂) := by rfl

private theorem contractZeroDetEdge_adjDec_of_lift [DecidableEq V] (T : DecoratedTree V A)
    {v₁ v₂ : V} (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hcont : T.IsContractibleEdge hadj)
    {x' y' : ({ w : V // w ≠ v₁ ∧ w ≠ v₂ } ⊕ Unit) ⊕ A}
    (h' : (T.contractZeroDetEdge hadj hcont).graph.Adj x' y')
    {x y : V ⊕ A} (hx : contractCell v₁ v₂ x = x') (hy : contractCell v₁ v₂ y = y')
    (h : T.graph.Adj x y) : (T.contractZeroDetEdge hadj hcont).adjDec h' = T.adjDec h :=
  (ofAdjDec_adjDec _ _ _ _ _ _ _ h').trans (contractDec_eq_of_lift T hadj h' hx hy h)

@[simp, grind =] theorem contractZeroDetEdge_adjDec_inl_inl [DecidableEq V] (T : DecoratedTree V A)
    {v₁ v₂ : V} (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hcont : T.IsContractibleEdge hadj)
    {w₁ w₂ : { w : V // w ≠ v₁ ∧ w ≠ v₂ }}
    (h' : (T.contractZeroDetEdge hadj hcont).graph.Adj (.inl (.inl w₁)) (.inl (.inl w₂))) :
    (T.contractZeroDetEdge hadj hcont).adjDec h' =
      T.adjDec ((T.contractZeroDetEdge_adj_inl_inl_iff hadj hcont w₁ w₂).mp h') :=
  T.contractZeroDetEdge_adjDec_of_lift hadj hcont h'
    (contractCell_inl_of_ne w₁.2) (contractCell_inl_of_ne w₂.2) _

@[simp, grind =] theorem contractZeroDetEdge_adjDec_inl_inr [DecidableEq V] (T : DecoratedTree V A)
    {v₁ v₂ : V} (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hcont : T.IsContractibleEdge hadj)
    {w : { w : V // w ≠ v₁ ∧ w ≠ v₂ }} {α : A}
    (h' : (T.contractZeroDetEdge hadj hcont).graph.Adj (.inl (.inl w)) (.inr α)) :
    (T.contractZeroDetEdge hadj hcont).adjDec h' =
      T.adjDec ((T.contractZeroDetEdge_adj_inl_inr_iff hadj hcont w α).mp h') :=
  T.contractZeroDetEdge_adjDec_of_lift hadj hcont h' (contractCell_inl_of_ne w.2) rfl _

theorem contractZeroDetEdge_adjDec_new_inl_left [DecidableEq V] (T : DecoratedTree V A)
    {v₁ v₂ : V} (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hcont : T.IsContractibleEdge hadj)
    {w : { w : V // w ≠ v₁ ∧ w ≠ v₂ }}
    (h' : (T.contractZeroDetEdge hadj hcont).graph.Adj (.inl (.inr ())) (.inl (.inl w)))
    (h : T.graph.Adj (.inl v₁) (.inl w.1)) :
    (T.contractZeroDetEdge hadj hcont).adjDec h' = T.adjDec h :=
  T.contractZeroDetEdge_adjDec_of_lift hadj hcont h'
    (contractCell_v1 v₁ v₂) (contractCell_inl_of_ne w.2) h

theorem contractZeroDetEdge_adjDec_new_inl_right [DecidableEq V] (T : DecoratedTree V A)
    {v₁ v₂ : V} (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hcont : T.IsContractibleEdge hadj)
    {w : { w : V // w ≠ v₁ ∧ w ≠ v₂ }}
    (h' : (T.contractZeroDetEdge hadj hcont).graph.Adj (.inl (.inr ())) (.inl (.inl w)))
    (h : T.graph.Adj (.inl v₂) (.inl w.1)) :
    (T.contractZeroDetEdge hadj hcont).adjDec h' = T.adjDec h :=
  T.contractZeroDetEdge_adjDec_of_lift hadj hcont h'
    (contractCell_v2 v₁ v₂) (contractCell_inl_of_ne w.2) h

theorem contractZeroDetEdge_adjDec_inl_new_left [DecidableEq V] (T : DecoratedTree V A)
    {v₁ v₂ : V} (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hcont : T.IsContractibleEdge hadj)
    {w : { w : V // w ≠ v₁ ∧ w ≠ v₂ }}
    (h' : (T.contractZeroDetEdge hadj hcont).graph.Adj (.inl (.inl w)) (.inl (.inr ())))
    (h : T.graph.Adj (.inl w.1) (.inl v₁)) :
    (T.contractZeroDetEdge hadj hcont).adjDec h' = T.adjDec h :=
  T.contractZeroDetEdge_adjDec_of_lift hadj hcont h'
    (contractCell_inl_of_ne w.2) (contractCell_v1 v₁ v₂) h

theorem contractZeroDetEdge_adjDec_inl_new_right [DecidableEq V] (T : DecoratedTree V A)
    {v₁ v₂ : V} (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hcont : T.IsContractibleEdge hadj)
    {w : { w : V // w ≠ v₁ ∧ w ≠ v₂ }}
    (h' : (T.contractZeroDetEdge hadj hcont).graph.Adj (.inl (.inl w)) (.inl (.inr ())))
    (h : T.graph.Adj (.inl w.1) (.inl v₂)) :
    (T.contractZeroDetEdge hadj hcont).adjDec h' = T.adjDec h :=
  T.contractZeroDetEdge_adjDec_of_lift hadj hcont h'
    (contractCell_inl_of_ne w.2) (contractCell_v2 v₁ v₂) h

theorem contractZeroDetEdge_adjDec_new_inr_left [DecidableEq V] (T : DecoratedTree V A)
    {v₁ v₂ : V} (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hcont : T.IsContractibleEdge hadj)
    {α : A} (h' : (T.contractZeroDetEdge hadj hcont).graph.Adj (.inl (.inr ())) (.inr α))
    (h : T.graph.Adj (.inl v₁) (.inr α)) :
    (T.contractZeroDetEdge hadj hcont).adjDec h' = T.adjDec h :=
  T.contractZeroDetEdge_adjDec_of_lift hadj hcont h' (contractCell_v1 v₁ v₂) rfl h

theorem contractZeroDetEdge_adjDec_new_inr_right [DecidableEq V] (T : DecoratedTree V A)
    {v₁ v₂ : V} (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hcont : T.IsContractibleEdge hadj)
    {α : A} (h' : (T.contractZeroDetEdge hadj hcont).graph.Adj (.inl (.inr ())) (.inr α))
    (h : T.graph.Adj (.inl v₂) (.inr α)) :
    (T.contractZeroDetEdge hadj hcont).adjDec h' = T.adjDec h :=
  T.contractZeroDetEdge_adjDec_of_lift hadj hcont h' (contractCell_v2 v₁ v₂) rfl h

private theorem lift_adj_unique (T : DecoratedTree V A) {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂))
    {x₁ y₁ x₂ y₂ : V ⊕ A} (h₁ : T.graph.Adj x₁ y₁) (h₂ : T.graph.Adj x₂ y₂)
    (hne : contractCell v₁ v₂ x₁ ≠ contractCell v₁ v₂ y₁)
    (hx : contractCell v₁ v₂ x₁ = contractCell v₁ v₂ x₂)
    (hy : contractCell v₁ v₂ y₁ = contractCell v₁ v₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have hx_eq : ∀ {a₁ b₁ a₂ b₂ : V ⊕ A}, T.graph.Adj a₁ b₁ → T.graph.Adj a₂ b₂ →
      contractCell v₁ v₂ a₁ ≠ contractCell v₁ v₂ b₁ →
      contractCell v₁ v₂ a₁ = contractCell v₁ v₂ a₂ →
      contractCell v₁ v₂ b₁ = contractCell v₁ v₂ b₂ → a₁ = a₂ := by
    intro a₁ b₁ a₂ b₂ ha₁ ha₂ hne_ab ha hb
    rcases contractCell_eq_iff.mp ha with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exfalso
      have hb₁_not : b₁ ≠ .inl v₁ ∧ b₁ ≠ .inl v₂ :=
        ⟨ha₁.ne.symm, fun h0 ↦ hne_ab (by rw [h0, contractCell_v1, contractCell_v2])⟩
      rcases contractCell_eq_iff.mp hb with rfl | ⟨h0, _⟩ | ⟨h0, _⟩
      · exact not_adj_of_adj_common T hadj ha₂ hb₁_not.1.symm ha₁
      · exact hb₁_not.1 h0
      · exact hb₁_not.2 h0
    · exfalso
      have hb₁_not : b₁ ≠ .inl v₁ ∧ b₁ ≠ .inl v₂ :=
        ⟨fun h0 ↦ hne_ab (by rw [h0, contractCell_v2, contractCell_v1]), ha₁.ne.symm⟩
      rcases contractCell_eq_iff.mp hb with rfl | ⟨h0, _⟩ | ⟨h0, _⟩
      · exact not_adj_of_adj_common T hadj.symm ha₂ hb₁_not.2.symm ha₁
      · exact hb₁_not.1 h0
      · exact hb₁_not.2 h0
  exact ⟨hx_eq h₁ h₂ hne hx hy, hx_eq h₁.symm h₂.symm hne.symm hy hx⟩

private noncomputable def contractNbOtherEquiv (T : DecoratedTree V A) {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) {u : V ⊕ A} (hu : u ≠ .inl v₁ ∧ u ≠ .inl v₂) :
    { z : V ⊕ A // T.graph.Adj u z } ≃
      { z' : ({ w : V // w ≠ v₁ ∧ w ≠ v₂ } ⊕ Unit) ⊕ A //
        (T.contractGraph v₁ v₂).Adj (contractCell v₁ v₂ u) z' } := by
  classical
  have hne_z (z : { z : V ⊕ A // T.graph.Adj u z }) :
      contractCell v₁ v₂ u ≠ contractCell v₁ v₂ z.1 := fun heq ↦ by
    rcases contractCell_eq_iff.mp heq with h0 | ⟨h0, _⟩ | ⟨h0, _⟩
    · exact z.2.ne h0
    · exact hu.1 h0
    · exact hu.2 h0
  have hex : ∀ z' : { z' // (T.contractGraph v₁ v₂).Adj (contractCell v₁ v₂ u) z' },
      ∃ z : V ⊕ A, contractCell v₁ v₂ z = z'.1 ∧ T.graph.Adj u z := fun z' ↦ by
    obtain ⟨x, z, hx, hz, hxz⟩ := exists_lift_of_contractGraph_adj T z'.2
    rcases contractCell_eq_iff.mp hx with rfl | ⟨_, h2⟩ | ⟨_, h2⟩
    · exact ⟨z, hz, hxz⟩
    · exact (hu.2 h2).elim
    · exact (hu.1 h2).elim
  refine
    { toFun := fun z ↦ ⟨contractCell v₁ v₂ z.1, contractGraph_adj_of_adj T z.2 (hne_z z)⟩
      invFun := fun z' ↦ ⟨(hex z').choose, (hex z').choose_spec.2⟩
      left_inv := fun z ↦ Subtype.ext <| by
        let z' : { z' // (T.contractGraph v₁ v₂).Adj (contractCell v₁ v₂ u) z' } :=
          ⟨contractCell v₁ v₂ z.1, contractGraph_adj_of_adj T z.2 (hne_z z)⟩
        exact (lift_adj_unique T hadj (hex z').choose_spec.2 z.2
          (by rw [(hex z').choose_spec.1]; exact z'.2.ne) rfl (hex z').choose_spec.1).2
      right_inv := fun z' ↦ Subtype.ext (hex z').choose_spec.1 }

/-- Contracting a contractible determinant-zero edge preserves valencies of all remaining
vertices. -/
@[simp]
theorem valency_contractZeroDetEdge_inl [DecidableEq V] (T : DecoratedTree V A) {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hcont : T.IsContractibleEdge hadj)
    (w : { w : V // w ≠ v₁ ∧ w ≠ v₂ }) :
    (T.contractZeroDetEdge hadj hcont).valency (.inl (.inl w)) = T.valency (.inl w.1) := by
  rw [(T.contractZeroDetEdge hadj hcont).valency_eq_ncard_neighborSet,
    T.valency_eq_ncard_neighborSet, ← contractCell_inl_of_ne w.2]
  exact (Set.ncard_congr' (T.contractNbOtherEquiv hadj
    ⟨fun h ↦ w.2.1 (Sum.inl.inj h), fun h ↦ w.2.2 (Sum.inl.inj h)⟩)).symm

/-- Contracting a contractible determinant-zero edge preserves valencies of all arrows. -/
theorem valency_contractZeroDetEdge_inr [DecidableEq V] (T : DecoratedTree V A) {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hcont : T.IsContractibleEdge hadj) (α : A) :
    (T.contractZeroDetEdge hadj hcont).valency (.inr α) = T.valency (.inr α) := by
  rw [(T.contractZeroDetEdge hadj hcont).valency_inr, T.valency_inr]

/-- Valency relation $\delta'_v + 2 = \delta_{v_1} + \delta_{v_2}$ at the merged vertex `.inr ()`
obtained by contracting a determinant-zero edge $e = \{v_1, v_2\}$. -/
theorem valency_contractZeroDetEdge_new [DecidableEq V] (T : DecoratedTree V A) {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hcont : T.IsContractibleEdge hadj) :
    (T.contractZeroDetEdge hadj hcont).valency (.inl (.inr ())) + 2 =
      T.valency (.inl v₁) + T.valency (.inl v₂) := by
  classical
  let S₁ : Set (V ⊕ A) := T.graph.neighborSet (.inl v₁) \ {.inl v₂}
  let S₂ : Set (V ⊕ A) := T.graph.neighborSet (.inl v₂) \ {.inl v₁}
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun z hz₁ hz₂ ↦
    not_adj_of_adj_common T hadj hz₂.1 (Ne.symm (Set.notMem_singleton_iff.mp hz₂.2)) hz₁.1
  have hnot_mem : ∀ z ∈ S₁ ∪ S₂, z ≠ .inl v₁ ∧ z ≠ .inl v₂ := by
    rintro z (⟨hz₁, hz₂⟩ | ⟨hz₂, hz₁⟩) <;> [exact ⟨hz₁.ne.symm, hz₂⟩; exact ⟨hz₁, hz₂.ne.symm⟩]
  have hnb_eq : (T.contractZeroDetEdge hadj hcont).graph.neighborSet (.inl (.inr ())) =
      contractCell v₁ v₂ '' (S₁ ∪ S₂) := by
    ext z'; simp only [SimpleGraph.mem_neighborSet, Set.mem_image, Set.mem_union]
    refine ⟨fun hz' ↦ ?_, ?_⟩
    · obtain ⟨x, z, hx, hz, hxz⟩ := exists_lift_of_contractGraph_adj T hz'
      have hz_ne : z ≠ .inl v₁ ∧ z ≠ .inl v₂ :=
        ⟨fun h1 ↦ hz'.ne.symm (by rw [← hz, h1, contractCell_v1]),
         fun h2 ↦ hz'.ne.symm (by rw [← hz, h2, contractCell_v2])⟩
      rcases contractCell_eq_new_iff.mp hx with rfl | rfl
      · exact ⟨z, Or.inl ⟨hxz, hz_ne.2⟩, hz⟩
      · exact ⟨z, Or.inr ⟨hxz, hz_ne.1⟩, hz⟩
    · rintro ⟨z, ⟨hz₁, hz₂⟩ | ⟨hz₂, hz₁⟩, rfl⟩
      · rw [← contractCell_v1 v₁ v₂]; exact contractGraph_adj_of_adj T hz₁ fun heq ↦
          (contractCell_eq_new_iff.mp (heq.symm.trans (contractCell_v1 v₁ v₂))).elim hz₁.ne.symm hz₂
      · rw [← contractCell_v2 v₁ v₂]; exact contractGraph_adj_of_adj T hz₂ fun heq ↦
          (contractCell_eq_new_iff.mp (heq.symm.trans (contractCell_v2 v₁ v₂))).elim hz₁ hz₂.ne.symm
  have hcard_img : (contractCell v₁ v₂ '' (S₁ ∪ S₂)).ncard = (S₁ ∪ S₂).ncard :=
    (Set.ncard_congr (s := S₁ ∪ S₂) (t := contractCell v₁ v₂ '' (S₁ ∪ S₂))
      (fun a _ ↦ contractCell v₁ v₂ a) (fun a ha ↦ ⟨a, ha, rfl⟩)
      (fun a b ha _ heq ↦ (contractCell_eq_iff.mp heq).elim id fun h ↦
        h.elim (fun h1 ↦ ((hnot_mem a ha).1 h1.1).elim) (fun h2 ↦ ((hnot_mem a ha).2 h2.1).elim))
      (fun b ⟨a, ha, hab⟩ ↦ ⟨a, ha, hab⟩)).symm
  have hv_eq (u w : V) (huw : T.graph.Adj (.inl u) (.inl w)) :
      T.graph.neighborSet (.inl u) = insert (.inl w) (T.graph.neighborSet (.inl u) \ {.inl w}) := by
    ext z; simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_sdiff,
      Set.mem_singleton_iff]
    exact ⟨fun hz ↦ by by_cases h : z = .inl w <;> [exact Or.inl h; exact Or.inr ⟨hz, h⟩],
      by rintro (rfl | ⟨hz, _⟩) <;> [exact huw; exact hz]⟩
  rw [(T.contractZeroDetEdge hadj hcont).valency_eq_ncard_neighborSet,
    T.valency_eq_ncard_neighborSet, T.valency_eq_ncard_neighborSet, hnb_eq, hcard_img,
    Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    hv_eq v₁ v₂ hadj, Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
    hv_eq v₂ v₁ hadj.symm, Set.ncard_insert_of_notMem (by simp) (Set.toFinite _)]
  dsimp only [S₁, S₂]
  omega

/-! ### Invariance of $N_w$, $M(\mathcal{T})$, and $F(\mathcal{T})$ under contraction -/

private theorem contractProjectWalk_edges_iff (T : DecoratedTree V A) {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) {a b : V ⊕ A} (p : T.graph.Walk a b)
    {u z : V ⊕ A} (huz : T.graph.Adj u z)
    (hne_uz : contractCell v₁ v₂ u ≠ contractCell v₁ v₂ z) :
    s(contractCell v₁ v₂ u, contractCell v₁ v₂ z) ∈ (contractProjectWalk T v₁ v₂ p).edges ↔
      s(u, z) ∈ p.edges := by
  induction p with
  | nil => simp [contractProjectWalk]
  | @cons w₁ w₂ w₃ hw q ih =>
    by_cases heq : contractCell v₁ v₂ w₁ = contractCell v₁ v₂ w₂
    · rw [contractProjectWalk_cons_eq T v₁ v₂ hw q heq, SimpleGraph.Walk.edges_copy, ih,
        SimpleGraph.Walk.edges_cons, List.mem_cons]
      have hne_edge : s(u, z) ≠ s(w₁, w₂) := fun hs ↦
        (Sym2.eq_iff.mp hs).elim (fun ⟨rfl, rfl⟩ ↦ hne_uz heq) (fun ⟨rfl, rfl⟩ ↦ hne_uz heq.symm)
      simp [hne_edge]
    · rw [contractProjectWalk_cons_ne T v₁ v₂ hw q heq, SimpleGraph.Walk.edges_cons,
        SimpleGraph.Walk.edges_cons, List.mem_cons, List.mem_cons, ih]
      refine or_congr_left ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
      · rcases Sym2.eq_iff.mp hs with ⟨hu, hz⟩ | ⟨hu, hz⟩
        · obtain ⟨rfl, rfl⟩ := lift_adj_unique T hadj huz hw hne_uz hu hz; rfl
        · obtain ⟨rfl, rfl⟩ := lift_adj_unique T hadj huz hw.symm hne_uz hu hz; exact Sym2.eq_swap
      · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sym2.eq_swap]

private theorem contractProjectWalk_support_iff (T : DecoratedTree V A) (v₁ v₂ : V)
    {a b : V ⊕ A} (p : T.graph.Walk a b)
    (u' : ({ w : V // w ≠ v₁ ∧ w ≠ v₂ } ⊕ Unit) ⊕ A) :
    u' ∈ (contractProjectWalk T v₁ v₂ p).support ↔
      ∃ u ∈ p.support, contractCell v₁ v₂ u = u' := by
  induction p with
  | nil => simp [contractProjectWalk, eq_comm]
  | @cons w₁ w₂ w₃ hw q ih =>
    by_cases heq : contractCell v₁ v₂ w₁ = contractCell v₁ v₂ w₂
    · rw [contractProjectWalk_cons_eq T v₁ v₂ hw q heq, SimpleGraph.Walk.support_copy, ih,
        SimpleGraph.Walk.support_cons]
      refine ⟨fun ⟨u, hu, hu'⟩ ↦ ⟨u, List.mem_cons_of_mem _ hu, hu'⟩, fun ⟨u, hu, h_eq⟩ ↦ ?_⟩
      subst h_eq; rcases List.mem_cons.mp hu with rfl | hu_q
      · exact ⟨w₂, q.start_mem_support, heq.symm⟩
      · exact ⟨u, hu_q, rfl⟩
    · rw [contractProjectWalk_cons_ne T v₁ v₂ hw q heq, SimpleGraph.Walk.support_cons,
        SimpleGraph.Walk.support_cons, List.mem_cons, ih]
      refine ⟨?_, fun ⟨u, hu, h_eq⟩ ↦ ?_⟩
      · rintro (rfl | ⟨u, hu, hu'⟩)
        · exact ⟨w₁, List.mem_cons_self, rfl⟩
        · exact ⟨u, List.mem_cons_of_mem _ hu, hu'⟩
      · subst h_eq; rcases List.mem_cons.mp hu with rfl | hu_q
        · exact Or.inl rfl
        · exact Or.inr ⟨u, hu_q, rfl⟩

private theorem contractZeroDetEdge_uniquePath_eq [DecidableEq V] (T : DecoratedTree V A)
    {v₁ v₂ : V} (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hcont : T.IsContractibleEdge hadj)
    (x y : V ⊕ A) :
    ((T.contractZeroDetEdge hadj hcont).uniquePath
      (contractCell v₁ v₂ x) (contractCell v₁ v₂ y) :
      (T.contractGraph v₁ v₂).Walk (contractCell v₁ v₂ x) (contractCell v₁ v₂ y)) =
      contractProjectWalk T v₁ v₂ (T.uniquePath x y) := by
  exact eq_contractProjectWalk_of_isPath T hadj
    ((T.contractZeroDetEdge hadj hcont).uniquePath_isPath _ _) rfl rfl

private theorem contractZeroDetEdge_uniquePath_edges [DecidableEq V] (T : DecoratedTree V A)
    {v₁ v₂ : V} (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hcont : T.IsContractibleEdge hadj)
    (x y : V ⊕ A) :
    ((T.contractZeroDetEdge hadj hcont).uniquePath
      (contractCell v₁ v₂ x) (contractCell v₁ v₂ y)).edges =
      (contractProjectWalk T v₁ v₂ (T.uniquePath x y)).edges :=
  congrArg SimpleGraph.Walk.edges (T.contractZeroDetEdge_uniquePath_eq hadj hcont x y)

private theorem contractZeroDetEdge_uniquePath_support [DecidableEq V] (T : DecoratedTree V A)
    {v₁ v₂ : V} (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hcont : T.IsContractibleEdge hadj)
    (x y : V ⊕ A) :
    ((T.contractZeroDetEdge hadj hcont).uniquePath
      (contractCell v₁ v₂ x) (contractCell v₁ v₂ y)).support =
      (contractProjectWalk T v₁ v₂ (T.uniquePath x y)).support :=
  congrArg SimpleGraph.Walk.support (T.contractZeroDetEdge_uniquePath_eq hadj hcont x y)

private theorem contractZeroDetEdge_pathBigQ_other [DecidableEq V] (T : DecoratedTree V A)
    {v₁ v₂ : V} (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hcont : T.IsContractibleEdge hadj)
    (x y : V ⊕ A) {u : V ⊕ A} (hu : u ≠ .inl v₁ ∧ u ≠ .inl v₂) :
    (T.contractZeroDetEdge hadj hcont).pathBigQ
      ((T.contractZeroDetEdge hadj hcont).uniquePath
        (contractCell v₁ v₂ x) (contractCell v₁ v₂ y)) (contractCell v₁ v₂ u) =
      T.pathBigQ (T.uniquePath x y) u := by
  classical
  let eqv := T.contractNbOtherEquiv hadj hu
  have hne_z (z : { z : V ⊕ A // T.graph.Adj u z }) :
      contractCell v₁ v₂ u ≠ contractCell v₁ v₂ z.1 := fun heq ↦ by
    rcases contractCell_eq_iff.mp heq with h0 | ⟨h0, _⟩ | ⟨h0, _⟩ <;>
      [exact z.2.ne h0; exact hu.1 h0; exact hu.2 h0]
  rw [(T.contractZeroDetEdge hadj hcont).pathBigQ_eq_prod_neighbors, T.pathBigQ_eq_prod_neighbors]
  symm
  refine Finset.prod_bij (fun z _ ↦ (⟨(eqv z).1, (eqv z).2⟩ :
      { z' // (T.contractZeroDetEdge hadj hcont).graph.Adj (contractCell v₁ v₂ u) z' }))
    (fun z hz ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz ⊢
      change s(contractCell v₁ v₂ u, contractCell v₁ v₂ z.1) ∉
        ((T.contractZeroDetEdge hadj hcont).uniquePath
          (contractCell v₁ v₂ x) (contractCell v₁ v₂ y)).edges
      rw [T.contractZeroDetEdge_uniquePath_edges hadj hcont x y]
      exact mt (contractProjectWalk_edges_iff T hadj (T.uniquePath x y) z.2 (hne_z z)).mp hz)
    (fun _ _ _ _ heq ↦ eqv.injective (Subtype.ext (congrArg Subtype.val heq)))
    (fun z' hz' ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz'
      let z := eqv.symm ⟨z'.1, z'.2⟩
      have hval : (eqv z).1 = z'.1 := congrArg Subtype.val (eqv.apply_symm_apply ⟨z'.1, z'.2⟩)
      refine ⟨z, ?_, Subtype.ext hval⟩
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      intro hm; apply hz'
      rw [← hval, T.contractZeroDetEdge_uniquePath_edges hadj hcont x y]
      exact (contractProjectWalk_edges_iff T hadj (T.uniquePath x y) z.2 (hne_z z)).mpr hm)
    (fun z _ ↦ (T.contractZeroDetEdge_adjDec_of_lift hadj hcont (eqv z).2 rfl rfl z.2).symm)

private theorem contractZeroDetEdge_pathBigQ_new [DecidableEq V] (T : DecoratedTree V A)
    {v₁ v₂ : V} (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hcont : T.IsContractibleEdge hadj)
    (x y : V ⊕ A) :
    (T.contractZeroDetEdge hadj hcont).pathBigQ
      ((T.contractZeroDetEdge hadj hcont).uniquePath
        (contractCell v₁ v₂ x) (contractCell v₁ v₂ y)) (.inl (.inr ())) =
      (∏ z ∈ (Set.toFinite { z : { z : V ⊕ A // T.graph.Adj (.inl v₁) z } |
          z.1 ≠ .inl v₂ ∧ s(.inl v₁, z.1) ∉ (T.uniquePath x y).edges }).toFinset,
        T.adjDec z.2) *
      (∏ z ∈ (Set.toFinite { z : { z : V ⊕ A // T.graph.Adj (.inl v₂) z } |
          z.1 ≠ .inl v₁ ∧ s(.inl v₂, z.1) ∉ (T.uniquePath x y).edges }).toFinset,
        T.adjDec z.2) := by
  classical
  let γ := T.uniquePath x y
  let γ' := (T.contractZeroDetEdge hadj hcont).uniquePath
    (contractCell v₁ v₂ x) (contractCell v₁ v₂ y)
  have hγ'_e : γ'.edges = (contractProjectWalk T v₁ v₂ γ).edges :=
    T.contractZeroDetEdge_uniquePath_edges hadj hcont x y
  rw [(T.contractZeroDetEdge hadj hcont).pathBigQ_eq_prod_neighbors]
  let U' := (Set.toFinite { z' : { z' // (T.contractZeroDetEdge hadj hcont).graph.Adj
    (.inl (.inr ())) z' } | s(.inl (.inr ()), z'.1) ∉ γ'.edges }).toFinset
  let pred₁ : { z' // (T.contractZeroDetEdge hadj hcont).graph.Adj (.inl (.inr ())) z' } → Prop :=
    fun z' ↦ ∃ z : V ⊕ A, contractCell v₁ v₂ z = z'.1 ∧ T.graph.Adj (.inl v₁) z
  rw [← Finset.prod_filter_mul_prod_filter_not U' pred₁
    (fun z' ↦ (T.contractZeroDetEdge hadj hcont).adjDec z'.2)]
  have hside (u w : V) (huw : u ≠ w)
      (hcell_u : contractCell v₁ v₂ (.inl u : V ⊕ A) = .inl (.inr ()))
      (hcell_w : contractCell v₁ v₂ (.inl w : V ⊕ A) = .inl (.inr ()))
      (P : { z' // (T.contractZeroDetEdge hadj hcont).graph.Adj (.inl (.inr ())) z' } → Prop)
      [DecidablePred P]
      (hP_fwd : ∀ z : { z : V ⊕ A // T.graph.Adj (.inl u) z }, z.1 ≠ .inl w →
        ∀ h_adj' : (T.contractZeroDetEdge hadj hcont).graph.Adj (.inl (.inr ()))
          (contractCell v₁ v₂ z.1), P ⟨contractCell v₁ v₂ z.1, h_adj'⟩)
      (hP_rev : ∀ z', P z' → ∃ z : V ⊕ A, contractCell v₁ v₂ z = z'.1 ∧ T.graph.Adj (.inl u) z) :
      ∏ z' ∈ U'.filter P, (T.contractZeroDetEdge hadj hcont).adjDec z'.2 =
        ∏ z ∈ (Set.toFinite { z : { z : V ⊕ A // T.graph.Adj (.inl u) z } |
          z.1 ≠ .inl w ∧ s(.inl u, z.1) ∉ γ.edges }).toFinset, T.adjDec z.2 := by
    have hcell_iff : ∀ a : V ⊕ A,
        contractCell v₁ v₂ a = .inl (.inr ()) → a = .inl u ∨ a = .inl w := by
      intro a ha
      rcases contractCell_eq_new_iff.mp ha with rfl | rfl <;>
        rcases contractCell_eq_new_iff.mp hcell_u with hu1 | hu2 <;>
        rcases contractCell_eq_new_iff.mp hcell_w with hw1 | hw2
      all_goals try exact Or.inl hu1.symm
      all_goals try exact Or.inl hu2.symm
      all_goals try exact Or.inr hw1.symm
      all_goals try exact Or.inr hw2.symm
      · exact (huw (Sum.inl.inj (hu2.trans hw2.symm))).elim
      · exact (huw (Sum.inl.inj (hu1.trans hw1.symm))).elim
    symm
    refine Finset.prod_bij
      (fun z hz ↦ by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz
        have hne : contractCell v₁ v₂ (.inl u : V ⊕ A) ≠ contractCell v₁ v₂ z.1 := fun heq ↦
          (hcell_iff z.1 (heq.symm.trans hcell_u)).elim z.2.ne.symm hz.1
        exact ⟨contractCell v₁ v₂ z.1, hcell_u ▸ contractGraph_adj_of_adj T z.2 hne⟩)
      (fun z hz ↦ by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz
        have hne : contractCell v₁ v₂ (.inl u : V ⊕ A) ≠ contractCell v₁ v₂ z.1 := fun heq ↦
          (hcell_iff z.1 (heq.symm.trans hcell_u)).elim z.2.ne.symm hz.1
        rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        refine ⟨?_, hP_fwd z hz.1 _⟩
        change s(.inl (.inr ()), contractCell v₁ v₂ z.1) ∉ γ'.edges
        rw [← hcell_u, hγ'_e]; exact mt (contractProjectWalk_edges_iff T hadj γ z.2 hne).mp hz.2)
      (fun z₁ hz₁ _ _ heq ↦ Subtype.ext <| by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz₁
        rcases contractCell_eq_iff.mp (congrArg Subtype.val heq) with h0 | ⟨h0, _⟩ | ⟨h0, _⟩
        · exact h0
        · exact (hcell_iff (.inl v₁) (contractCell_v1 v₁ v₂)).elim
            (fun h ↦ (z₁.2.ne.symm (h0.trans h)).elim) (fun h ↦ (hz₁.1 (h0.trans h)).elim)
        · exact (hcell_iff (.inl v₂) (contractCell_v2 v₁ v₂)).elim
            (fun h ↦ (z₁.2.ne.symm (h0.trans h)).elim) (fun h ↦ (hz₁.1 (h0.trans h)).elim))
      (fun z' hz' ↦ by
        rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz'
        obtain ⟨z, hz_eq, huz⟩ := hP_rev z' hz'.2
        have hz_new : z ≠ .inl w := fun hw ↦ z'.2.ne.symm (hz_eq.symm.trans (hw ▸ hcell_w))
        have hne : contractCell v₁ v₂ (.inl u : V ⊕ A) ≠ contractCell v₁ v₂ z := fun heq ↦
          z'.2.ne (hz_eq ▸ hcell_u.symm.trans heq)
        refine ⟨⟨z, huz⟩, ?_, Subtype.ext hz_eq⟩
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        refine ⟨hz_new, fun hm ↦ hz'.1 ?_⟩
        rw [← hz_eq, ← hcell_u, hγ'_e]
        exact (contractProjectWalk_edges_iff T hadj γ huz hne).mpr hm)
      (fun z _ ↦ (T.contractZeroDetEdge_adjDec_of_lift hadj hcont _ hcell_u rfl z.2).symm)
  congr 1
  · exact hside v₁ v₂ (fun h ↦ hadj.ne (congrArg Sum.inl h))
      (contractCell_v1 v₁ v₂) (contractCell_v2 v₁ v₂) pred₁
      (fun z _ _ ↦ ⟨z.1, rfl, z.2⟩) (fun _ h ↦ h)
  · exact hside v₂ v₁ (fun h ↦ hadj.ne.symm (congrArg Sum.inl h))
      (contractCell_v2 v₁ v₂) (contractCell_v1 v₁ v₂) (fun z' ↦ ¬pred₁ z')
      (fun z hz _ ⟨w, hw_eq, hv₁w⟩ ↦ by
        rcases contractCell_eq_iff.mp hw_eq with rfl | ⟨h0, _⟩ | ⟨_, h2⟩
        · exact not_adj_of_adj_common T hadj z.2 hz.symm hv₁w
        · exact hv₁w.ne.symm h0
        · exact hz h2)
      (fun z' hnot_v₁ ↦ by
        obtain ⟨x₀, z, hx₀, hz_eq, hxz⟩ := exists_lift_of_contractGraph_adj T z'.2
        rcases contractCell_eq_new_iff.mp hx₀ with rfl | rfl
        · exact (hnot_v₁ ⟨z, hz_eq, hxz⟩).elim
        · exact ⟨z, hz_eq, hxz⟩)

private theorem mem_edges_uniquePath_of_mem_support_adj (T : DecoratedTree V A) {x y a b : V ⊕ A}
    (hab : T.graph.Adj a b) (ha : a ∈ (T.uniquePath x y).support)
    (hb : b ∈ (T.uniquePath x y).support) : s(a, b) ∈ (T.uniquePath x y).edges := by
  have happ₁ := T.uniquePath_append_of_mem_support ha
  have hs := congrArg SimpleGraph.Walk.support happ₁.symm
  rw [SimpleGraph.Walk.support_append] at hs
  rw [← happ₁, SimpleGraph.Walk.edges_append, List.mem_append]
  rcases List.mem_append.mp (hs ▸ hb) with h1 | h2
  · left; rw [← T.uniquePath_append_of_mem_support h1, T.uniquePath_adj hab.symm,
      SimpleGraph.Walk.edges_append, List.mem_append]; exact Or.inr (by simp [Sym2.eq_swap])
  · right; rw [← T.uniquePath_append_of_mem_support (List.mem_of_mem_tail h2),
      T.uniquePath_adj hab, SimpleGraph.Walk.edges_append, List.mem_append]; exact Or.inl (by simp)

private theorem contractZeroDetEdge_one_end_prod (T : DecoratedTree V A) {u w : V}
    (huw : T.graph.Adj (.inl u) (.inl w)) (hcont_u : T.adjDec huw = T.adjBigQ huw.symm)
    {x y : V ⊕ A} (hw_not : Sum.inl w ∉ (T.uniquePath x y).support) :
    (∏ z ∈ (Set.toFinite { z : { z : V ⊕ A // T.graph.Adj (.inl u) z } |
        z.1 ≠ .inl w ∧ s(.inl u, z.1) ∉ (T.uniquePath x y).edges }).toFinset, T.adjDec z.2) *
      (∏ z ∈ (Set.toFinite { z : { z : V ⊕ A // T.graph.Adj (.inl w) z } |
        z.1 ≠ .inl u ∧ s(.inl w, z.1) ∉ (T.uniquePath x y).edges }).toFinset, T.adjDec z.2) =
      T.pathBigQ (T.uniquePath x y) (.inl u) := by
  classical
  let γ := T.uniquePath x y
  have hPw : (∏ z ∈ (Set.toFinite { z : { z : V ⊕ A // T.graph.Adj (.inl w) z } |
      z.1 ≠ .inl u ∧ s(.inl w, z.1) ∉ γ.edges }).toFinset, T.adjDec z.2) = T.adjBigQ huw.symm := by
    rw [T.adjBigQ_def]
    refine Finset.prod_congr (by
      ext z; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨And.left, fun hz1 ↦ ⟨hz1, fun hm ↦ hw_not (γ.fst_mem_support_of_mem_edges hm)⟩⟩)
      fun _ _ ↦ rfl
  rw [hPw, ← hcont_u, mul_comm, T.pathBigQ_eq_prod_neighbors]
  let U := (Set.toFinite { z : { z : V ⊕ A // T.graph.Adj (.inl u) z } |
    s(.inl u, z.1) ∉ γ.edges }).toFinset
  have hmw : (⟨.inl w, huw⟩ : { z // T.graph.Adj (.inl u) z }) ∈ U := by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact fun hm ↦ hw_not (γ.snd_mem_support_of_mem_edges hm)
  rw [← Finset.mul_prod_erase U (fun z ↦ T.adjDec z.2) hmw]
  congr 1
  refine Finset.prod_congr (by
    ext z; simp only [Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, U]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun (h0 : z = ⟨.inl w, huw⟩) ↦ h1 (congrArg Subtype.val h0), h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun h0 ↦ h1 (Subtype.ext h0), h2⟩⟩)
    fun _ _ ↦ rfl

private theorem contractZeroDetEdge_xVal_eq [DecidableEq V] (T : DecoratedTree V A) {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hcont : T.IsContractibleEdge hadj)
    (x : V ⊕ A) (α : A) (hx' : contractCell v₁ v₂ x ≠ .inr α) (hx : x ≠ .inr α) :
    (T.contractZeroDetEdge hadj hcont).xVal (contractCell v₁ v₂ x) α hx' = T.xVal x α hx := by
  classical
  let T' := T.contractZeroDetEdge hadj hcont
  let γ := T.uniquePath x (.inr α)
  let γ' := T'.uniquePath (contractCell v₁ v₂ x) (.inr α)
  have hγ'_s : γ'.support = (contractProjectWalk T v₁ v₂ γ).support :=
    T.contractZeroDetEdge_uniquePath_support hadj hcont x (.inr α)
  rw [T'.xVal_eq_f_mul_prod_support, T.xVal_eq_f_mul_prod_support, T.contractZeroDetEdge_f_apply]
  congr 1
  let S' := (Set.toFinite { u' | u' ∈ γ'.support }).toFinset
  let S := (Set.toFinite { u | u ∈ γ.support }).toFinset
  rw [← Finset.prod_filter_mul_prod_filter_not S' (· ≠ .inl (.inr ())) (fun u' ↦ T'.pathBigQ γ' u'),
    ← Finset.prod_filter_mul_prod_filter_not S (fun u ↦ u ≠ .inl v₁ ∧ u ≠ .inl v₂)
      (fun u ↦ T.pathBigQ γ u)]
  congr 1
  · symm
    refine Finset.prod_bij (fun u _ ↦ contractCell v₁ v₂ u)
      (fun u hu ↦ by
        rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hu ⊢
        refine ⟨?_, fun hnew ↦ (contractCell_eq_new_iff.mp hnew).elim hu.2.1 hu.2.2⟩
        rw [hγ'_s, contractProjectWalk_support_iff]; exact ⟨u, hu.1, rfl⟩)
      (fun u₁ hu₁ _ _ heq ↦ by
        rw [Finset.mem_filter] at hu₁
        rcases contractCell_eq_iff.mp heq with h0 | ⟨h0, _⟩ | ⟨h0, _⟩ <;>
          [exact h0; exact (hu₁.2.1 h0).elim; exact (hu₁.2.2 h0).elim])
      (fun u' hu' ↦ by
        rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hu'
        obtain ⟨hu'_supp, hu'_ne⟩ := hu'
        rw [hγ'_s, contractProjectWalk_support_iff] at hu'_supp
        obtain ⟨u, hu_supp, rfl⟩ := hu'_supp
        refine ⟨u, ?_, rfl⟩
        rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨hu_supp, fun h1 ↦ hu'_ne (h1 ▸ contractCell_v1 v₁ v₂),
          fun h2 ↦ hu'_ne (h2 ▸ contractCell_v2 v₁ v₂)⟩)
      (fun u hu ↦ (T.contractZeroDetEdge_pathBigQ_other hadj hcont x (.inr α)
        (Finset.mem_filter.mp hu).2).symm)
  · have hnew_mem : (.inl (.inr ()) : ({ w : V // w ≠ v₁ ∧ w ≠ v₂ } ⊕ Unit) ⊕ A) ∈ S' ↔
        Sum.inl v₁ ∈ γ.support ∨ Sum.inl v₂ ∈ γ.support := by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hγ'_s, contractProjectWalk_support_iff]
      refine ⟨fun ⟨u, hu, heq⟩ ↦ ?_, ?_⟩
      · rcases contractCell_eq_new_iff.mp heq with rfl | rfl <;> [exact Or.inl hu; exact Or.inr hu]
      · rintro (hv₁ | hv₂) <;>
          [exact ⟨.inl v₁, hv₁, contractCell_v1 v₁ v₂⟩; exact ⟨.inl v₂, hv₂, contractCell_v2 v₁ v₂⟩]
    have hnew_val : T'.pathBigQ γ' (.inl (.inr ())) =
        (∏ z ∈ (Set.toFinite { z : { z : V ⊕ A // T.graph.Adj (.inl v₁) z } |
            z.1 ≠ .inl v₂ ∧ s(.inl v₁, z.1) ∉ γ.edges }).toFinset, T.adjDec z.2) *
        (∏ z ∈ (Set.toFinite { z : { z : V ⊕ A // T.graph.Adj (.inl v₂) z } |
            z.1 ≠ .inl v₁ ∧ s(.inl v₂, z.1) ∉ γ.edges }).toFinset, T.adjDec z.2) :=
      T.contractZeroDetEdge_pathBigQ_new hadj hcont x (.inr α)
    have hS'_sing (h : Sum.inl v₁ ∈ γ.support ∨ Sum.inl v₂ ∈ γ.support) :
        S'.filter (fun u' ↦ ¬u' ≠ .inl (.inr ())) = {.inl (.inr ())} := by
      ext u'; simp only [Finset.mem_filter, not_not, Finset.mem_singleton]
      exact ⟨And.right, fun hu ↦ ⟨hu ▸ hnew_mem.mpr h, hu⟩⟩
    by_cases hv₁ : Sum.inl v₁ ∈ γ.support <;> by_cases hv₂ : Sum.inl v₂ ∈ γ.support
    · have hS : S.filter (fun u ↦ ¬(u ≠ .inl v₁ ∧ u ≠ .inl v₂)) = {.inl v₁, .inl v₂} := by
        ext u; simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
          Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨_, hnot⟩ ↦ by tauto,
          by rintro (rfl | rfl) <;> [exact ⟨hv₁, by simp⟩; exact ⟨hv₂, by simp⟩]⟩
      have hedge := mem_edges_uniquePath_of_mem_support_adj T hadj hv₁ hv₂
      have hQ₁ : T.pathBigQ γ (.inl v₁) =
          ∏ z ∈ (Set.toFinite { z : { z : V ⊕ A // T.graph.Adj (.inl v₁) z } |
            z.1 ≠ .inl v₂ ∧ s(.inl v₁, z.1) ∉ γ.edges }).toFinset, T.adjDec z.2 := by
        rw [T.pathBigQ_eq_prod_neighbors]
        refine Finset.prod_congr ?_ fun _ _ ↦ rfl
        ext z; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨fun hn ↦ ⟨fun h2 ↦ hn (h2 ▸ hedge), hn⟩, And.right⟩
      have hQ₂ : T.pathBigQ γ (.inl v₂) =
          ∏ z ∈ (Set.toFinite { z : { z : V ⊕ A // T.graph.Adj (.inl v₂) z } |
            z.1 ≠ .inl v₁ ∧ s(.inl v₂, z.1) ∉ γ.edges }).toFinset, T.adjDec z.2 := by
        rw [T.pathBigQ_eq_prod_neighbors]
        refine Finset.prod_congr ?_ fun _ _ ↦ rfl
        ext z; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨fun hn ↦ ⟨fun h1 ↦ hn (h1 ▸ Sym2.eq_swap ▸ hedge), hn⟩, And.right⟩
      rw [hS'_sing (Or.inl hv₁), Finset.prod_singleton, hnew_val, hS, Finset.prod_pair hadj.ne,
        hQ₁, hQ₂]
    · have hS : S.filter (fun u ↦ ¬(u ≠ .inl v₁ ∧ u ≠ .inl v₂)) = {.inl v₁} := by
        ext u; simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
          Finset.mem_singleton]
        exact ⟨fun ⟨hu, hnot⟩ ↦ (show u = .inl v₁ ∨ u = .inl v₂ by tauto).elim id
          fun h2 ↦ (hv₂ (h2 ▸ hu)).elim, by rintro rfl; exact ⟨hv₁, by simp⟩⟩
      rw [hS'_sing (Or.inl hv₁), Finset.prod_singleton, hnew_val, hS, Finset.prod_singleton,
        T.contractZeroDetEdge_one_end_prod hadj hcont.1 hv₂]
    · have hS : S.filter (fun u ↦ ¬(u ≠ .inl v₁ ∧ u ≠ .inl v₂)) = {.inl v₂} := by
        ext u; simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
          Finset.mem_singleton]
        exact ⟨fun ⟨hu, hnot⟩ ↦ (show u = .inl v₁ ∨ u = .inl v₂ by tauto).elim
          (fun h1 ↦ (hv₁ (h1 ▸ hu)).elim) id, by rintro rfl; exact ⟨hv₂, by simp⟩⟩
      rw [hS'_sing (Or.inr hv₂), Finset.prod_singleton, hnew_val, hS, Finset.prod_singleton,
        mul_comm, T.contractZeroDetEdge_one_end_prod hadj.symm hcont.2 hv₁]
    · have hS' : S'.filter (fun u' ↦ ¬u' ≠ .inl (.inr ())) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro u' hu'
        rw [Finset.mem_filter, not_not] at hu'
        rcases hnew_mem.mp (hu'.2 ▸ hu'.1) with h1 | h2 <;> [exact hv₁ h1; exact hv₂ h2]
      have hS : S.filter (fun u ↦ ¬(u ≠ .inl v₁ ∧ u ≠ .inl v₂)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
        rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hu
        rcases (show u = .inl v₁ ∨ u = .inl v₂ by tauto) with rfl | rfl <;>
          [exact hv₁ hu.1; exact hv₂ hu.1]
      rw [hS', hS, Finset.prod_empty, Finset.prod_empty]

private theorem contractZeroDetEdge_mult_contractCell [DecidableEq V] (T : DecoratedTree V A)
    {v₁ v₂ : V} (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hcont : T.IsContractibleEdge hadj)
    (x : V ⊕ A) :
    (T.contractZeroDetEdge hadj hcont).mult (contractCell v₁ v₂ x) = T.mult x :=
  mult_eq_of_xVal_eq (T.contractZeroDetEdge hadj hcont) T id Function.injective_id
    (fun _ ↦ rfl) (fun α _ ↦ ⟨α, rfl⟩) (contractCell v₁ v₂ x) x
    (fun α ↦ ⟨fun h' heq ↦ h' (heq ▸ rfl), fun h heq ↦ by
      have heq' : contractCell v₁ v₂ x = contractCell v₁ v₂ (.inr α) := heq
      rcases contractCell_eq_iff.mp heq' with h0 | ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h h0
      · cases h2
      · cases h2⟩)
    (T.contractZeroDetEdge_xVal_eq hadj hcont x)

/-- At the merged vertex `.inr ()`, $N'_v = N_{v_1}$. -/
@[simp]
theorem mult_contractZeroDetEdge_new [DecidableEq V] (T : DecoratedTree V A) {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hcont : T.IsContractibleEdge hadj) :
    (T.contractZeroDetEdge hadj hcont).mult (.inl (.inr ())) = T.mult (.inl v₁) := by
  rw [← contractCell_v1 v₁ v₂]; exact T.contractZeroDetEdge_mult_contractCell hadj hcont (.inl v₁)

/-- At the merged vertex `.inr ()`, $N'_v = N_{v_2}$. -/
theorem mult_contractZeroDetEdge_new_right [DecidableEq V] (T : DecoratedTree V A) {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hcont : T.IsContractibleEdge hadj) :
    (T.contractZeroDetEdge hadj hcont).mult (.inl (.inr ())) = T.mult (.inl v₂) := by
  rw [← contractCell_v2 v₁ v₂]; exact T.contractZeroDetEdge_mult_contractCell hadj hcont (.inl v₂)

/-- Multiplicity $N_w$ is preserved at every uncontracted vertex $w \notin \{v_1, v_2\}$ and arrow
$\alpha \in \mathcal{A}$. -/
theorem mult_contractZeroDetEdge_other [DecidableEq V] (T : DecoratedTree V A) {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hcont : T.IsContractibleEdge hadj)
    (x' : { w : V // w ≠ v₁ ∧ w ≠ v₂ } ⊕ A) :
    (T.contractZeroDetEdge hadj hcont).mult (Sum.map Sum.inl id x') =
      T.mult (Sum.map Subtype.val id x') := by
  rcases x' with w | α
  · simpa only [Sum.map_inl, contractCell_inl_of_ne w.2] using
      T.contractZeroDetEdge_mult_contractCell hadj hcont (.inl w.1)
  · exact T.contractZeroDetEdge_mult_contractCell hadj hcont (.inr α)

@[simp] theorem mult_contractZeroDetEdge_inl [DecidableEq V] (T : DecoratedTree V A) {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hcont : T.IsContractibleEdge hadj)
    (w : { w : V // w ≠ v₁ ∧ w ≠ v₂ }) :
    (T.contractZeroDetEdge hadj hcont).mult (.inl (.inl w)) = T.mult (.inl w.1) :=
  T.mult_contractZeroDetEdge_other hadj hcont (.inl w)

@[simp] theorem mult_contractZeroDetEdge_inr [DecidableEq V] (T : DecoratedTree V A) {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hcont : T.IsContractibleEdge hadj) (α : A) :
    (T.contractZeroDetEdge hadj hcont).mult (.inr α) = T.mult (.inr α) :=
  T.mult_contractZeroDetEdge_other hadj hcont (.inr α)

/-- Contracting a contractible determinant-zero edge preserves $F(\mathcal{T})$. -/
@[simp]
theorem F_contractZeroDetEdge [DecidableEq V] (T : DecoratedTree V A) {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hcont : T.IsContractibleEdge hadj) :
    (T.contractZeroDetEdge hadj hcont).F = T.F :=
  F_eq_of_bij (T.contractZeroDetEdge hadj hcont) T id Function.injective_id
    (fun _ ↦ rfl) (fun α _ ↦ ⟨α, rfl⟩)
    (fun α β h' h ↦ T.contractZeroDetEdge_xVal_eq hadj hcont (.inr α) β h' h)

/-- Contracting a contractible determinant-zero edge preserves $M(\mathcal{T})$. -/
@[simp]
theorem M_contractZeroDetEdge [DecidableEq V] (T : DecoratedTree V A) {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (hcont : T.IsContractibleEdge hadj) :
    (T.contractZeroDetEdge hadj hcont).M = T.M := by
  classical
  let T' := T.contractZeroDetEdge hadj hcont
  rw [T'.M_def, T.M_def]; congr 1
  have hv₁_mem : (.inl v₁ : V ⊕ A) ∈ T.zeroCells := T.mem_zeroCells.mpr (T.isZeroCell_inl v₁)
  have hv₂_mem : (.inl v₂ : V ⊕ A) ∈ T.zeroCells.erase (.inl v₁) :=
    Finset.mem_erase.mpr ⟨hadj.ne.symm, T.mem_zeroCells.mpr (T.isZeroCell_inl v₂)⟩
  have hnew_mem : (.inl (.inr ()) : ({ w : V // w ≠ v₁ ∧ w ≠ v₂ } ⊕ Unit) ⊕ A) ∈ T'.zeroCells :=
    T'.mem_zeroCells.mpr (T'.isZeroCell_inl (.inr ()))
  rw [← Finset.add_sum_erase _ _ hv₁_mem, ← Finset.add_sum_erase _ _ hv₂_mem,
    ← Finset.add_sum_erase _ _ hnew_mem]
  have hrest : ∑ x' ∈ T'.zeroCells.erase (.inl (.inr ())),
        T'.mult x' * ((T'.valency x' : ℤ) - 2) =
      ∑ x ∈ (T.zeroCells.erase (.inl v₁)).erase (.inl v₂),
        T.mult x * ((T.valency x : ℤ) - 2) := by
    symm
    refine Finset.sum_bij (fun x _ ↦ contractCell v₁ v₂ x)
      (fun x hx ↦ by
        rw [Finset.mem_erase, Finset.mem_erase, T.mem_zeroCells] at hx
        rw [Finset.mem_erase, T'.mem_zeroCells]
        refine ⟨fun heq ↦ (contractCell_eq_new_iff.mp heq).elim hx.2.1 hx.1, ?_⟩
        rcases x with w | α
        · rw [contractCell_inl_of_ne ⟨fun h ↦ hx.2.1 (congrArg Sum.inl h),
            fun h ↦ hx.1 (congrArg Sum.inl h)⟩]; exact T'.isZeroCell_inl _
        · exact T'.isZeroCell_inr.mpr (T'.mem_zeroArrows.mpr
            (T.mem_zeroArrows.mp (T.isZeroCell_inr.mp hx.2.2))))
      (fun x₁ hx₁ _ _ heq ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hx₁
        rcases contractCell_eq_iff.mp heq with h0 | ⟨h0, _⟩ | ⟨h0, _⟩ <;>
          [exact h0; exact (hx₁.2.1 h0).elim; exact (hx₁.1 h0).elim])
      (fun x' hx' ↦ by
        rw [Finset.mem_erase, T'.mem_zeroCells] at hx'
        rcases x' with (w | ⟨⟩) | α
        · refine ⟨.inl w.1, Finset.mem_erase.mpr ⟨fun h ↦ w.2.2 (Sum.inl.inj h),
            Finset.mem_erase.mpr ⟨fun h ↦ w.2.1 (Sum.inl.inj h),
              T.mem_zeroCells.mpr (T.isZeroCell_inl _)⟩⟩, contractCell_inl_of_ne w.2⟩
        · exact (hx'.1 rfl).elim
        · refine ⟨.inr α, Finset.mem_erase.mpr ⟨Sum.inr_ne_inl, Finset.mem_erase.mpr
            ⟨Sum.inr_ne_inl, T.mem_zeroCells.mpr (T.isZeroCell_inr.mpr (T.mem_zeroArrows.mpr
              (T'.mem_zeroArrows.mp (T'.isZeroCell_inr.mp hx'.2))))⟩⟩, rfl⟩)
      (fun x hx ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hx
        rw [T.contractZeroDetEdge_mult_contractCell hadj hcont x]
        rcases x with w | α
        · rw [contractCell_inl_of_ne ⟨fun h ↦ hx.2.1 (congrArg Sum.inl h),
            fun h ↦ hx.1 (congrArg Sum.inl h)⟩, T.valency_contractZeroDetEdge_inl]
        · exact congrArg (fun k : ℕ ↦ T.mult (.inr α) * ((k : ℤ) - 2))
            (T.valency_contractZeroDetEdge_inr hadj hcont α).symm)
  have hval := T.valency_contractZeroDetEdge_new hadj hcont
  have hval_z : ((T'.valency (.inl (.inr ())) : ℤ) - 2) =
      ((T.valency (.inl v₁) : ℤ) - 2) + ((T.valency (.inl v₂) : ℤ) - 2) := by
    dsimp only [T'] at *; omega
  rw [hrest, T.mult_contractZeroDetEdge_new hadj hcont, mult_eq_of_isContractibleEdge hcont, hval_z]
  ring

end ContractZeroDetEdge

end DecoratedTree

end Papers.arxiv_2409_11559
