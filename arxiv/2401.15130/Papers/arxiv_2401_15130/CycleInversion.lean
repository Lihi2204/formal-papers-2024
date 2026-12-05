module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Charbit, Stéphan Thomassé,
   "Dichromatic Number and Cycle Inversions", arXiv:2401.15130v1,
   https://arxiv.org/abs/2401.15130v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.ArcReversal
public import PaperLib.Combinatorics.Digraph.FeedbackArcSet
public import Papers.arxiv_2401_15130.DichromaticOrdering

/-!
# Cycle Inversions and 2-Acyclic Colorability

Formalization of the Section 3 cycle-inversion corollary of Pierre Charbit and Stéphan Thomassé,
"Dichromatic Number and Cycle Inversions" (`arXiv:2401.15130v1`,
`main.tex`).

Starting from any finite loopless digraph `D` and an arbitrary vertex ordering `σ`, iteratively
reversing a directed cycle `C` having strictly more backward than forward arcs strictly decreases
`D.backwardArcCount σ`, and therefore terminates at a loopless digraph `D'` with the same
underlying simple graph (`D'.toSimpleGraphInclusive = D.toSimpleGraphInclusive`) satisfying
`|C| ≤ 2 * cycleForwardArcCount σ C` for all cycles, hence `D'.AcyclicColorable 2`
(`D'.chromaticNumber ≤ 2`) by `theorem_acyclicColorable_iff_exists_ordering`.

We also provide the oriented refinement (when `D.IsOriented`, `reverseCycle D C` agrees with
iterated `Digraph.reverseArc`, preserves `IsOriented` and `arcCount`, and strictly increases
`forwardArcCount σ`), together with a `Fin 3` counterexample on the bidirected triangle `K_3^{↔}`
showing why `backwardArcCount` (rather than `forwardArcCount`) is required when digons are present.

## Main declarations

- `Papers.arxiv_2401_15130.reverseCycle`, `Papers.arxiv_2401_15130.CycleInvertible`
- `Papers.arxiv_2401_15130.reverseCycle_eq_foldl_reverseArc`,
  `Papers.arxiv_2401_15130.backwardArcCount_reverseCycle_lt`
- `Papers.arxiv_2401_15130.corollary_exists_cycleInvertible_acyclicColorable_two`,
  `Papers.arxiv_2401_15130.corollary_exists_cycleInvertible_chromaticNumber_le_two`,
  `Papers.arxiv_2401_15130.corollary_oriented_exists_cycleInvertible_acyclicColorable_two`
- `Papers.arxiv_2401_15130.exists_fin_three_digon_forwardArcCount_decrease_witness`,
  `Papers.arxiv_2401_15130.exists_fin_three_oriented_cycleInversion_witness`

## Source correspondence

- `main.tex` (`arXiv:2401.15130v1`):
  - Section 3, Corollary 3.1 (`main.tex:141-146`):
    `corollary_exists_cycleInvertible_acyclicColorable_two`,
    `corollary_exists_cycleInvertible_chromaticNumber_le_two`,
    `corollary_oriented_exists_cycleInvertible_acyclicColorable_two`

## Termination potential

When `D` is a simple loopless digraph containing a digon (`u → v → u`), reversing a directed
circuit with more backward than forward arcs can merge arcs into existing opposite arcs and
strictly decrease `forwardArcCount` (witnessed on `K_3^{↔}` in
`exists_fin_three_digon_forwardArcCount_decrease_witness`). Minimizing `backwardArcCount`
establishes termination for all finite loopless digraphs (`backwardArcCount_reverseCycle_lt`);
for oriented (digon-free) digraphs, `forwardArcCount` strictly increases
(`forwardArcCount_reverseCycle_gt`).
-/

public section

namespace Papers.arxiv_2401_15130

open Finset Function

/-! ### Cycle Reversal and Oriented Single-Arc Equivalence -/

section CycleReversal

variable {V : Type*}

/-- Reverse the directed arcs along `cycleArcList C` in `D`: delete every `(x, y) ∈ cycleArcList C`
and insert `(y, x)` for every `(y, x) ∈ cycleArcList C`, keeping the result a simple digraph. -/
@[expose] def reverseCycle (D : Digraph V) (C : List V) : Digraph V where
  Adj x y := (D.Adj x y ∧ (x, y) ∉ cycleArcList C) ∨ (y, x) ∈ cycleArcList C

/-- Definitional unfolding of `reverseCycle`. -/
lemma reverseCycle_def (D : Digraph V) (C : List V) :
    reverseCycle D C =
      ⟨fun x y ↦ (D.Adj x y ∧ (x, y) ∉ cycleArcList C) ∨ (y, x) ∈ cycleArcList C⟩ :=
  rfl

/-- Adjacency characterization for `reverseCycle D C`. -/
@[simp] theorem reverseCycle_adj (D : Digraph V) (C : List V) (x y : V) :
    (reverseCycle D C).Adj x y ↔
      (D.Adj x y ∧ (x, y) ∉ cycleArcList C) ∨ (y, x) ∈ cycleArcList C :=
  .rfl

/-- Reversing the empty list leaves every digraph unchanged. -/
@[simp] theorem reverseCycle_nil (D : Digraph V) : reverseCycle D [] = D := by
  ext x y
  simp

/-- Reversing a directed cycle `C` in a loopless digraph `D` produces a loopless digraph. -/
theorem isLoopless_reverseCycle {D : Digraph V} (hD : D.IsLoopless) {C : List V}
    (hC : D.IsDirectedCycle C) : (reverseCycle D C).IsLoopless := by
  intro v hv
  rcases (reverseCycle_adj D C v v).mp hv with ⟨hvv, _⟩ | hmem
  · exact hD v hvv
  · exact hD v (adj_of_mem_cycleArcList hC hmem)

/-- Reversing a directed cycle `C` preserves the inclusive underlying simple graph. -/
theorem toSimpleGraphInclusive_reverseCycle {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) :
    (reverseCycle D C).toSimpleGraphInclusive = D.toSimpleGraphInclusive := by
  ext x y
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, reverseCycle_adj]
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_⟩
    rcases h with (⟨hxy, _⟩ | hyx) | (⟨hyx, _⟩ | hxy)
    · exact .inl hxy
    · exact .inr (adj_of_mem_cycleArcList hC hyx)
    · exact .inr hyx
    · exact .inl (adj_of_mem_cycleArcList hC hxy)
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_⟩
    rcases h with hxy | hyx
    · by_cases hmem : (x, y) ∈ cycleArcList C
      · exact .inr (.inr hmem)
      · exact .inl (.inl ⟨hxy, hmem⟩)
    · by_cases hmem : (y, x) ∈ cycleArcList C
      · exact .inl (.inr hmem)
      · exact .inr (.inl ⟨hyx, hmem⟩)

private lemma not_swap_mem_cycleArcList_of_isOriented {D : Digraph V} (hD : D.IsOriented)
    {C : List V} (hC : D.IsDirectedCycle C) {e : V × V} (he : e ∈ cycleArcList C) :
    (e.2, e.1) ∉ cycleArcList C := fun hswap ↦
  hD (adj_of_mem_cycleArcList hC he) (adj_of_mem_cycleArcList hC hswap)

/-- Reversing a directed cycle `C` in an oriented digraph `D` yields an oriented digraph. -/
theorem isOriented_reverseCycle {D : Digraph V} (hD : D.IsOriented) {C : List V}
    (hC : D.IsDirectedCycle C) : (reverseCycle D C).IsOriented := by
  intro x y hxy hyx
  rcases (reverseCycle_adj D C x y).mp hxy with ⟨hDxy, hnot_xy⟩ | hyx_mem <;>
    rcases (reverseCycle_adj D C y x).mp hyx with ⟨hDyx, hnot_yx⟩ | hxy_mem
  · exact hD hDxy hDyx
  · exact hnot_xy hxy_mem
  · exact hnot_yx hyx_mem
  · exact not_swap_mem_cycleArcList_of_isOriented hD hC hxy_mem hyx_mem

private lemma reverseCycle_aux_foldl_reverseArc (l : List (V × V)) :
    ∀ (D : Digraph V), D.IsOriented → l.Nodup → (∀ e ∈ l, D.Adj e.1 e.2) →
      (∀ e ∈ l, (e.2, e.1) ∉ l) →
      l.foldl (fun E e ↦ E.reverseArc e.1 e.2) D =
        ⟨fun x y ↦ (D.Adj x y ∧ (x, y) ∉ l) ∨ (y, x) ∈ l⟩ := by
  induction l with
  | nil =>
    intro D _ _ _ _
    ext x y
    simp
  | cons a t ih =>
    intro D hD hnd hadj hnswap
    rw [List.nodup_cons] at hnd
    rcases a with ⟨u, v⟩
    have ha_adj : D.Adj u v := hadj (u, v) (List.mem_cons_self ..)
    have ha_ne : u ≠ v := hD.isLoopless.ne_of_adj ha_adj
    have ha_swap : (v, u) ∉ (u, v) :: t := hnswap (u, v) (List.mem_cons_self ..)
    have ha_swap_t : (v, u) ∉ t := fun h ↦ ha_swap (List.mem_cons_of_mem _ h)
    let D₁ : Digraph V := D.reverseArc u v
    have hD₁ : D₁.IsOriented := hD.reverseArc u v
    have ht_adj : ∀ e ∈ t, D₁.Adj e.1 e.2 := by
      intro e het
      have hne1 : ¬ (e.1 = u ∧ e.2 = v) := fun ⟨h₁, h₂⟩ ↦
        hnd.1 ((Prod.ext h₁ h₂ : e = (u, v)) ▸ het)
      have hne2 : ¬ (e.1 = v ∧ e.2 = u) := fun ⟨h₁, h₂⟩ ↦
        ha_swap_t ((Prod.ext h₁.symm h₂.symm : (v, u) = e) ▸ het)
      exact (D.reverseArc_adj_of_ne hne1 hne2).mpr
        (hadj e (List.mem_cons_of_mem _ het))
    have ht_swap : ∀ e ∈ t, (e.2, e.1) ∉ t := fun e het he_swap ↦
      hnswap e (List.mem_cons_of_mem _ het) (List.mem_cons_of_mem _ he_swap)
    rw [List.foldl_cons, ih D₁ hD₁ hnd.2 ht_adj ht_swap]
    ext x y
    change ((D₁.Adj x y ∧ (x, y) ∉ t) ∨ (y, x) ∈ t) ↔
      ((D.Adj x y ∧ (x, y) ∉ (u, v) :: t) ∨ (y, x) ∈ (u, v) :: t)
    by_cases hxy_uv : x = u ∧ y = v
    · rcases hxy_uv with ⟨rfl, rfl⟩
      have hD₁_false : ¬ D₁.Adj x y := by
        rw [Digraph.reverseArc_adj_left_right]
        exact hD.not_adj_symm ha_adj
      simp [hD₁_false, List.mem_cons, ha_swap_t, ha_ne.symm]
    · by_cases hyx_uv : x = v ∧ y = u
      · rcases hyx_uv with ⟨rfl, rfl⟩
        have hD₁_true : D₁.Adj x y := by
          rw [Digraph.reverseArc_adj_right_left]
          exact ha_adj
        simp [hD₁_true, ha_swap_t, List.mem_cons]
      · have hadj_iff : D₁.Adj x y ↔ D.Adj x y := D.reverseArc_adj_of_ne hxy_uv hyx_uv
        have hyx_not : ¬ (y = u ∧ x = v) := fun h ↦ hyx_uv ⟨h.2, h.1⟩
        simp [hadj_iff, List.mem_cons, hxy_uv, hyx_not]

/-- For an oriented digraph `D` and directed cycle `C`, `reverseCycle D C` coincides with
sequentially applying `Digraph.reverseArc` along `cycleArcList C`. -/
theorem reverseCycle_eq_foldl_reverseArc {D : Digraph V} (hD : D.IsOriented) {C : List V}
    (hC : D.IsDirectedCycle C) :
    reverseCycle D C = (cycleArcList C).foldl (fun E e ↦ E.reverseArc e.1 e.2) D := by
  have hfold := reverseCycle_aux_foldl_reverseArc (cycleArcList C) D hD
    (nodup_cycleArcList_of_nodup hC.nodup)
    (fun e he ↦ adj_of_mem_cycleArcList hC he)
    (fun e he ↦ not_swap_mem_cycleArcList_of_isOriented hD hC he)
  exact hfold.symm

/-- Reversing a directed cycle `C` in a finite oriented digraph `D` preserves `D.arcCount`. -/
theorem arcCount_reverseCycle_of_isOriented [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    {C : List V} (hC : D.IsDirectedCycle C) : (reverseCycle D C).arcCount = D.arcCount := by
  rw [reverseCycle_eq_foldl_reverseArc hD hC]
  have haux : ∀ (l : List (V × V)) (E : Digraph V),
      (l.foldl (fun G e ↦ G.reverseArc e.1 e.2) E).arcCount = E.arcCount := by
    intro l
    induction l with
    | nil => intro E; rfl
    | cons a t ih =>
      intro E
      rw [List.foldl_cons, ih (E.reverseArc a.1 a.2), Digraph.arcCount_reverseArc]
  exact haux (cycleArcList C) D

end CycleReversal

/-! ### Cycle-Inversion Reachability and Backward-Arc Descent -/

section CycleInvertibleSection

variable {V : Type*}

/-- `CycleInvertible D D'` holds when `D'` can be obtained from `D` by reversing a finite sequence
of directed cycles (`reverseCycle`). -/
inductive CycleInvertible {V : Type*} : Digraph V → Digraph V → Prop
  | refl (D : Digraph V) : CycleInvertible D D
  | step {D D'' : Digraph V} (C : List V) :
      D.IsDirectedCycle C → CycleInvertible (reverseCycle D C) D'' → CycleInvertible D D''

/-- A single cycle inversion `D ↦ reverseCycle D C` witnesses `CycleInvertible`. -/
theorem CycleInvertible.single {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C) :
    CycleInvertible D (reverseCycle D C) :=
  CycleInvertible.step C hC (CycleInvertible.refl _)

/-- `CycleInvertible` is transitive. -/
theorem CycleInvertible.trans {D₁ D₂ D₃ : Digraph V} (h₁₂ : CycleInvertible D₁ D₂)
    (h₂₃ : CycleInvertible D₂ D₃) : CycleInvertible D₁ D₃ := by
  induction h₁₂ with
  | refl _ => exact h₂₃
  | step C hC _ ih => exact CycleInvertible.step C hC (ih h₂₃)

/-- `CycleInvertible` preserves looplessness. -/
theorem CycleInvertible.isLoopless {D D' : Digraph V} (h : CycleInvertible D D')
    (hD : D.IsLoopless) : D'.IsLoopless := by
  induction h with
  | refl _ => exact hD
  | step C hC _ ih => exact ih (isLoopless_reverseCycle hD hC)

/-- `CycleInvertible` preserves the inclusive underlying simple graph. -/
theorem CycleInvertible.toSimpleGraphInclusive_eq {D D' : Digraph V} (h : CycleInvertible D D') :
    D'.toSimpleGraphInclusive = D.toSimpleGraphInclusive := by
  induction h with
  | refl _ => rfl
  | step C hC _ ih => exact ih.trans (toSimpleGraphInclusive_reverseCycle hC)

/-- `CycleInvertible` preserves asymmetry (`IsOriented`). -/
theorem CycleInvertible.isOriented {D D' : Digraph V} (h : CycleInvertible D D')
    (hD : D.IsOriented) : D'.IsOriented := by
  induction h with
  | refl _ => exact hD
  | step C hC _ ih => exact ih (isOriented_reverseCycle hD hC)

/-- `CycleInvertible` preserves `arcCount` on finite oriented digraphs. -/
theorem CycleInvertible.arcCount_eq [Fintype V] {D D' : Digraph V} (h : CycleInvertible D D')
    (hD : D.IsOriented) : D'.arcCount = D.arcCount := by
  induction h with
  | refl _ => rfl
  | step C hC _ ih =>
    exact (ih (isOriented_reverseCycle hD hC)).trans (arcCount_reverseCycle_of_isOriented hD hC)

/-- Predicate asserting that `cs : List (List V)` is a valid sequential chain of directed-cycle
inversions transforming `D` into `D'`. -/
def ValidCycleSequence (D : Digraph V) (cs : List (List V)) (D' : Digraph V) : Prop :=
  match cs with
  | [] => D' = D
  | C :: rest => D.IsDirectedCycle C ∧ ValidCycleSequence (reverseCycle D C) rest D'

@[simp] theorem validCycleSequence_nil (D D' : Digraph V) :
    ValidCycleSequence D [] D' ↔ D' = D := .rfl

@[simp] theorem validCycleSequence_cons (D : Digraph V) (C : List V) (rest : List (List V))
    (D' : Digraph V) :
    ValidCycleSequence D (C :: rest) D' ↔
      D.IsDirectedCycle C ∧ ValidCycleSequence (reverseCycle D C) rest D' := .rfl

/-- `CycleInvertible D D'` holds if and only if there exists a finite list of directed cycles
transforming `D` into `D'` sequentially. -/
theorem cycleInvertible_iff_exists_sequence (D D' : Digraph V) :
    CycleInvertible D D' ↔ ∃ cs : List (List V), ValidCycleSequence D cs D' := by
  constructor
  · intro h
    induction h with
    | refl E => exact ⟨[], rfl⟩
    | step C hC _ ih =>
      obtain ⟨cs, hcs⟩ := ih
      exact ⟨C :: cs, hC, hcs⟩
  · rintro ⟨cs, hcs⟩
    induction cs generalizing D with
    | nil =>
      rw [validCycleSequence_nil] at hcs
      subst hcs
      exact CycleInvertible.refl _
    | cons C rest ih =>
      rw [validCycleSequence_cons] at hcs
      exact CycleInvertible.step C hcs.1 (ih (reverseCycle D C) hcs.2)

/-- For any finite digraph `D`, directed cycle `C`, and map `σ : V → α` into a linear order,
reversing `C` satisfies the backward-arc cardinality inequality
`(reverseCycle D C).backwardArcCount σ + cycleBackwardArcCount σ C ≤
  D.backwardArcCount σ + cycleForwardArcCount σ C`
with `cycleBackwardArcCount σ C ≤ D.backwardArcCount σ`. -/
theorem backwardArcCount_reverseCycle_add_le [Finite V] {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) {α : Type*} [LinearOrder α] (σ : V → α) :
    (reverseCycle D C).backwardArcCount σ + cycleBackwardArcCount σ C ≤
      D.backwardArcCount σ + cycleForwardArcCount σ C ∧
      cycleBackwardArcCount σ C ≤ D.backwardArcCount σ := by
  let B_C : Set (V × V) := {p : V × V | p ∈ cycleArcList C ∧ σ p.2 < σ p.1}
  let F_C : Set (V × V) := {p : V × V | p ∈ cycleArcList C ∧ σ p.1 < σ p.2}
  have hnd : (cycleArcList C).Nodup := nodup_cycleArcList_of_nodup hC.nodup
  have hB_card : B_C.ncard = cycleBackwardArcCount σ C :=
    (cycleBackwardArcCount_eq_ncard σ hnd).symm
  have hF_card : F_C.ncard = cycleForwardArcCount σ C :=
    (cycleForwardArcCount_eq_ncard σ hnd).symm
  have hB_sub : B_C ⊆ D.backwardArcSet σ := by
    intro p ⟨hp_mem, hp_lt⟩
    exact ⟨adj_of_mem_cycleArcList hC hp_mem, hp_lt⟩
  have hB_le : cycleBackwardArcCount σ C ≤ D.backwardArcCount σ := by
    rw [← hB_card, Digraph.backwardArcCount_def]
    exact Set.ncard_le_ncard hB_sub (Set.toFinite _)
  have hsub : (reverseCycle D C).backwardArcSet σ ⊆
      (D.backwardArcSet σ \ B_C) ∪ (Prod.swap '' F_C) := by
    intro p ⟨hadj, hlt⟩
    rcases (reverseCycle_adj D C p.1 p.2).mp hadj with ⟨hD_adj, hnot⟩ | hswap_mem
    · refine .inl ⟨⟨hD_adj, hlt⟩, fun hpB ↦ hnot hpB.1⟩
    · refine .inr ⟨p.swap, ⟨hswap_mem, hlt⟩, Prod.swap_swap p⟩
  have hdiff_add : (D.backwardArcSet σ \ B_C).ncard + B_C.ncard =
      (D.backwardArcSet σ).ncard := by
    rw [← Set.ncard_union_eq disjoint_sdiff_self_left (Set.toFinite _) (Set.toFinite _),
      Set.sdiff_union_of_subset hB_sub]
  have hswap_card : (Prod.swap '' F_C).ncard = F_C.ncard :=
    Set.ncard_image_of_injective F_C Prod.swap_injective
  have hncard_le : ((reverseCycle D C).backwardArcSet σ).ncard ≤
      (D.backwardArcSet σ \ B_C).ncard + (Prod.swap '' F_C).ncard :=
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      (Set.ncard_union_le (D.backwardArcSet σ \ B_C) (Prod.swap '' F_C))
  refine ⟨?_, hB_le⟩
  rw [Digraph.backwardArcCount_def, Digraph.backwardArcCount_def, ← hB_card, ← hF_card]
  omega

/-- Reversing a directed cycle `C` whose forward arc count is strictly less than its backward arc
count strictly decreases the total backward arc count `D.backwardArcCount σ`. -/
theorem backwardArcCount_reverseCycle_lt [Finite V] {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) {α : Type*} [LinearOrder α] (σ : V → α)
    (hfb : cycleForwardArcCount σ C < cycleBackwardArcCount σ C) :
    (reverseCycle D C).backwardArcCount σ < D.backwardArcCount σ := by
  have h := (backwardArcCount_reverseCycle_add_le hC σ).1
  omega

/-- In a finite oriented digraph `D`, reversing a directed cycle `C` strictly increases
`D.forwardArcCount σ` by `cycleBackwardArcCount σ C - cycleForwardArcCount σ C` whenever
`cycleForwardArcCount σ C < cycleBackwardArcCount σ C`. -/
theorem forwardArcCount_reverseCycle_gt [Finite V] {D : Digraph V} (hD : D.IsOriented)
    {C : List V} (hC : D.IsDirectedCycle C) {α : Type*} [LinearOrder α] {σ : V → α}
    (hσ : Function.Injective σ) (hfb : cycleForwardArcCount σ C < cycleBackwardArcCount σ C) :
    D.forwardArcCount σ < (reverseCycle D C).forwardArcCount σ := by
  cases nonempty_fintype V
  have hbwd := backwardArcCount_reverseCycle_lt hC σ hfb
  have hD_sum := hD.isLoopless.forwardArcCount_add_backwardArcCount_eq_arcCount hσ
  have hD'_sum :=
    (isOriented_reverseCycle hD hC).isLoopless.forwardArcCount_add_backwardArcCount_eq_arcCount hσ
  have harc := arcCount_reverseCycle_of_isOriented hD hC
  omega

end CycleInvertibleSection

/-! ### Cycle Inversion to 2-Acyclic Colorability -/

section CycleInversionCorollary

variable {V : Type*}

private lemma exists_cycleInvertible_forall_cycleBackward_le_forward [Fintype V]
    (σ : V ≃ Fin (Fintype.card V)) :
    ∀ (n : ℕ) (D : Digraph V), D.IsLoopless → D.backwardArcCount σ ≤ n →
      ∃ D' : Digraph V, CycleInvertible D D' ∧ D'.IsLoopless ∧
        D'.toSimpleGraphInclusive = D.toSimpleGraphInclusive ∧
        ∀ C : List V, D'.IsDirectedCycle C →
          cycleBackwardArcCount σ C ≤ cycleForwardArcCount σ C := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro D hD hle
    by_cases hgood : ∀ C : List V, D.IsDirectedCycle C →
        cycleBackwardArcCount σ C ≤ cycleForwardArcCount σ C
    · exact ⟨D, CycleInvertible.refl D, hD, rfl, hgood⟩
    · push Not at hgood
      obtain ⟨C, hC, hfb⟩ := hgood
      have hlt : (reverseCycle D C).backwardArcCount σ < D.backwardArcCount σ :=
        backwardArcCount_reverseCycle_lt hC σ hfb
      have hlt_n : (reverseCycle D C).backwardArcCount σ < n := lt_of_lt_of_le hlt hle
      obtain ⟨D', hinv, hD'loop, hsg, hcond⟩ :=
        ih _ hlt_n (reverseCycle D C) (isLoopless_reverseCycle hD hC) le_rfl
      exact ⟨D', CycleInvertible.step C hC hinv, hD'loop,
        hsg.trans (toSimpleGraphInclusive_reverseCycle hC), hcond⟩

/-- **Corollary (Charbit–Thomassé, Section 3)**: for any finite loopless digraph `D`, one can
sequentially reverse directed circuits so that the resulting loopless digraph `D'` (having the same
underlying simple graph) is `2`-acyclically colorable. -/
theorem corollary_exists_cycleInvertible_acyclicColorable_two [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) :
    ∃ D' : Digraph V, CycleInvertible D D' ∧ D'.IsLoopless ∧
      D'.toSimpleGraphInclusive = D.toSimpleGraphInclusive ∧ D'.AcyclicColorable 2 := by
  cases nonempty_fintype V
  let σ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  obtain ⟨D', hinv, hD'loop, hsg, hcond⟩ :=
    exists_cycleInvertible_forall_cycleBackward_le_forward σ (D.backwardArcCount σ) D hD le_rfl
  have hcol : D'.AcyclicColorable 2 := by
    refine (theorem_acyclicColorable_iff_exists_ordering D' (k := 2) (by omega)).mpr ⟨σ, ?_⟩
    intro C hC
    have hsum := cycleForwardArcCount_add_cycleBackwardArcCount_eq_length hD'loop hC σ.injective
    have hle := hcond C hC
    omega
  exact ⟨D', hinv, hD'loop, hsg, hcol⟩

/-- Chromatic-number form of `corollary_exists_cycleInvertible_acyclicColorable_two`. -/
theorem corollary_exists_cycleInvertible_chromaticNumber_le_two [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) :
    ∃ D' : Digraph V, CycleInvertible D D' ∧ D'.IsLoopless ∧
      D'.toSimpleGraphInclusive = D.toSimpleGraphInclusive ∧
      D'.chromaticNumber ≤ 2 ∧ D'.echromaticNumber ≤ 2 := by
  obtain ⟨D', hinv, hD'loop, hsg, hcol⟩ :=
    corollary_exists_cycleInvertible_acyclicColorable_two hD
  exact ⟨D', hinv, hD'loop, hsg,
    (Digraph.chromaticNumber_le_iff_acyclicColorable hD'loop).mpr hcol,
    Digraph.echromaticNumber_le_iff_acyclicColorable.mpr hcol⟩

/-- Oriented refinement of `corollary_exists_cycleInvertible_acyclicColorable_two`: for any finite
oriented (digon-free) digraph `D`, sequentially reversing directed circuits preserves `IsOriented`,
`toSimpleGraphInclusive`, and `arcCount` (and agrees with `Digraph.reverseArc` step by step) while
reaching `D'.AcyclicColorable 2` (`D'.chromaticNumber ≤ 2`). -/
theorem corollary_oriented_exists_cycleInvertible_acyclicColorable_two [Fintype V]
    {D : Digraph V} (hD : D.IsOriented) :
    ∃ D' : Digraph V, CycleInvertible D D' ∧ D'.IsOriented ∧
      D'.toSimpleGraphInclusive = D.toSimpleGraphInclusive ∧
      D'.arcCount = D.arcCount ∧ D'.AcyclicColorable 2 ∧ D'.chromaticNumber ≤ 2 := by
  obtain ⟨D', hinv, hD'loop, hsg, hcol⟩ :=
    corollary_exists_cycleInvertible_acyclicColorable_two hD.isLoopless
  have hD'ori : D'.IsOriented := hinv.isOriented hD
  refine ⟨D', hinv, hD'ori, hsg, hinv.arcCount_eq hD, hcol,
    (Digraph.chromaticNumber_le_iff_acyclicColorable hD'loop).mpr hcol⟩

end CycleInversionCorollary

/-! ### Digon Counterexample to Forward-Arc Monotonicity and Oriented Witness on `Fin 3` -/

section Witnesses

/-- Counterexample on `Fin 3` to the forward-arc monotonicity claim in `main.tex:145` when
digons are present: on the simple loopless bidirected triangle `D := (⊤ : Digraph (Fin 3)).loopless`
with ordering `σ = id` and directed 3-cycle `C = [0, 2, 1]`, we have
`cycleForwardArcCount σ C = 1 < 2 = cycleBackwardArcCount σ C`, reversing `C` strictly **decreases**
`forwardArcCount` (`3 → 2`) while strictly **decreasing** `backwardArcCount` (`3 → 1`) and
achieving `2`-acyclic colorability (whereas every simple loopless digraph on `Fin 3` with
`arcCount = 6` equals `D` and has `¬ AcyclicColorable 2`, showing parallel-arc merging is
forced). -/
theorem exists_fin_three_digon_forwardArcCount_decrease_witness :
    let D : Digraph (Fin 3) := (⊤ : Digraph (Fin 3)).loopless
    let C : List (Fin 3) := [0, 2, 1]
    let σ : Fin 3 ≃ Fin 3 := Equiv.refl (Fin 3)
    D.IsLoopless ∧ ¬ D.AcyclicColorable 2 ∧ D.chromaticNumber = 3 ∧
      D.IsDirectedCycle C ∧
      cycleForwardArcCount σ C < cycleBackwardArcCount σ C ∧
      (reverseCycle D C).forwardArcCount σ < D.forwardArcCount σ ∧
      (reverseCycle D C).backwardArcCount σ < D.backwardArcCount σ ∧
      (reverseCycle D C).AcyclicColorable 2 ∧
      (∀ E : Digraph (Fin 3), E.IsLoopless → E.arcCount = D.arcCount → ¬ E.AcyclicColorable 2) := by
  let D : Digraph (Fin 3) := (⊤ : Digraph (Fin 3)).loopless
  let C : List (Fin 3) := [0, 2, 1]
  let σ : Fin 3 ≃ Fin 3 := Equiv.refl (Fin 3)
  have hD_loop : D.IsLoopless := Digraph.isLoopless_loopless ⊤
  have hnot2 : ¬ D.AcyclicColorable 2 := by
    rintro ⟨c, hc⟩
    have hnot_inj : ¬ Function.Injective c := fun hinj ↦ by
      have := Fintype.card_le_of_injective c hinj
      norm_num at this
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    obtain ⟨u, v, hceq, huv⟩ := hnot_inj
    have hu : u ∈ c ⁻¹' {c u} := rfl
    have hv : v ∈ c ⁻¹' {c u} := hceq.symm
    have h1 : (D.induce (c ⁻¹' {c u})).Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
      Digraph.induce_adj.mpr ⟨trivial, huv⟩
    have h2 : (D.induce (c ⁻¹' {c u})).Adj ⟨v, hv⟩ ⟨u, hu⟩ :=
      Digraph.induce_adj.mpr ⟨trivial, huv.symm⟩
    exact hc (c u) ⟨u, hu⟩ ((Relation.TransGen.single h1).tail h2)
  have hcol3 : D.AcyclicColorable 3 := by
    simpa [Fintype.card_fin] using Digraph.acyclicColorable_of_finite hD_loop
  have hchr : D.chromaticNumber = 3 := by
    have heq : D.echromaticNumber = (2 + 1 : ℕ) :=
      Digraph.echromaticNumber_eq_add_one_iff.mpr ⟨hcol3, hnot2⟩
    simpa [Digraph.chromaticNumber_def] using congrArg ENat.toNat heq
  have hC : D.IsDirectedCycle C :=
    ⟨by decide, by decide, by simp [C, D, List.isChain_cons_cons], by simp [C, D]⟩
  have hfb : cycleForwardArcCount σ C < cycleBackwardArcCount σ C := by
    simp [C, σ, cycleForwardArcCount_eq_list_sum, cycleBackwardArcCount_eq_list_sum,
      cycleArcList_triple]
  have heq_cyc : reverseCycle D C = Digraph.cycTournamentFinThree := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      simp [D, C, reverseCycle_adj, cycleArcList_triple, Digraph.cycTournamentFinThree_adj]
  have hfwd_dec : (reverseCycle D C).forwardArcCount σ < D.forwardArcCount σ := by
    have hS1 : D.forwardArcSet σ =
        (({(0, 1), (0, 2), (1, 2)} : Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3)) := by
      ext ⟨u, v⟩
      fin_cases u <;> fin_cases v <;> simp [D, σ]
    have hS2 : (reverseCycle D C).forwardArcSet σ =
        (({(0, 1), (1, 2)} : Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3)) := by
      rw [heq_cyc]
      ext ⟨u, v⟩
      fin_cases u <;> fin_cases v <;> simp [σ, Digraph.cycTournamentFinThree_adj]
    have h1 : D.forwardArcCount σ = 3 := by
      rw [Digraph.forwardArcCount_def, hS1, Set.ncard_coe_finset]
      decide
    have h2 : (reverseCycle D C).forwardArcCount σ = 2 := by
      rw [Digraph.forwardArcCount_def, hS2, Set.ncard_coe_finset]
      decide
    omega
  have hbwd_dec : (reverseCycle D C).backwardArcCount σ < D.backwardArcCount σ :=
    backwardArcCount_reverseCycle_lt hC σ hfb
  have hcol_rev : (reverseCycle D C).AcyclicColorable 2 := by
    rw [heq_cyc]
    exact Digraph.echromaticNumber_le_iff_acyclicColorable.mp
      (by simp [Digraph.echromaticNumber_cycTournamentFinThree])
  refine ⟨hD_loop, hnot2, hchr, hC, hfb, hfwd_dec, hbwd_dec, hcol_rev, fun E hE harc ↦ ?_⟩
  have hle : E.arcSet ⊆ D.arcSet := fun ⟨_, _⟩ huv ↦ ⟨trivial, hE.ne_of_adj huv⟩
  have hEq : E.arcSet = D.arcSet :=
    Set.eq_of_subset_of_ncard_le hle (by simpa [Digraph.arcCount_def] using harc.ge)
      (Set.toFinite _)
  have hED : E = D := by
    ext u v
    exact Set.ext_iff.mp hEq (u, v)
  exact hED ▸ hnot2

/-- Oriented cycle-inversion witness on `Fin 3`: reversing `C = [0, 2, 1]` in
`Digraph.cycTournamentFinThree.reverse` agrees with folding `Digraph.reverseArc`, preserves
`IsOriented` and `arcCount = 3`, strictly increases `forwardArcCount id` (`1 → 2`), strictly
decreases `backwardArcCount id` (`2 → 1`), and produces `Digraph.cycTournamentFinThree`. -/
theorem exists_fin_three_oriented_cycleInversion_witness :
    let D : Digraph (Fin 3) := Digraph.cycTournamentFinThree.reverse
    let C : List (Fin 3) := [0, 2, 1]
    let σ : Fin 3 ≃ Fin 3 := Equiv.refl (Fin 3)
    D.IsOriented ∧ D.IsDirectedCycle C ∧
      reverseCycle D C = Digraph.cycTournamentFinThree ∧
      reverseCycle D C = (cycleArcList C).foldl (fun E e ↦ E.reverseArc e.1 e.2) D ∧
      (reverseCycle D C).IsOriented ∧
      (reverseCycle D C).arcCount = D.arcCount ∧
      D.forwardArcCount σ < (reverseCycle D C).forwardArcCount σ ∧
      (reverseCycle D C).backwardArcCount σ < D.backwardArcCount σ ∧
      (reverseCycle D C).AcyclicColorable 2 := by
  let D : Digraph (Fin 3) := Digraph.cycTournamentFinThree.reverse
  let C : List (Fin 3) := [0, 2, 1]
  let σ : Fin 3 ≃ Fin 3 := Equiv.refl (Fin 3)
  have hD_ori : D.IsOriented :=
    Digraph.isOriented_reverse_iff.mpr Digraph.isTournament_cycTournamentFinThree.isOriented
  have hC : D.IsDirectedCycle C :=
    ⟨by decide, by decide,
      by simp [C, D, List.isChain_cons_cons, Digraph.cycTournamentFinThree_adj],
      by simp [C, D, Digraph.cycTournamentFinThree_adj]⟩
  have heq : reverseCycle D C = Digraph.cycTournamentFinThree := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      simp [D, C, reverseCycle_adj, cycleArcList_triple, Digraph.cycTournamentFinThree_adj]
  have hfb : cycleForwardArcCount σ C < cycleBackwardArcCount σ C := by
    simp [C, σ, cycleForwardArcCount_eq_list_sum, cycleBackwardArcCount_eq_list_sum,
      cycleArcList_triple]
  have hcol2 : (reverseCycle D C).AcyclicColorable 2 := by
    rw [heq]
    exact Digraph.echromaticNumber_le_iff_acyclicColorable.mp
      (by simp [Digraph.echromaticNumber_cycTournamentFinThree])
  refine ⟨hD_ori, hC, heq, reverseCycle_eq_foldl_reverseArc hD_ori hC,
    isOriented_reverseCycle hD_ori hC, arcCount_reverseCycle_of_isOriented hD_ori hC,
    forwardArcCount_reverseCycle_gt hD_ori hC σ.injective hfb,
    backwardArcCount_reverseCycle_lt hC σ hfb, hcol2⟩

end Witnesses

end Papers.arxiv_2401_15130
