module

/- Source paper attribution (adapted work):
   Adapted from: Elliot Krop, Aryan Mittal, and Michael C. Wigal,
   "The Cordiality Game and the Game Cordiality Number", arXiv:2403.18060 (v1),
   https://arxiv.org/abs/2403.18060v1 (DOI: 10.1007/s00373-024-02798-1).
   Copyright (c) 2024 Elliot Krop, Aryan Mittal, and Michael C. Wigal; licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the preprint; no
   endorsement by the original authors is implied.
-/

public import Papers.arxiv_2403_18060.Paths

/-!
# Branch Reductions (Cases 1–7) for the Cordiality Game on Trees

This module formalizes the notion of a branch of a graph and the seven even-order branch
strategies (Cases 1–7) used in the inductive proof of Theorem 3.1 of Elliot Krop, Aryan Mittal,
and Michael C. Wigal, *The Cordiality Game and the Game Cordiality Number* (`arXiv:2403.18060v1`,
pp. 5–10), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_18060.IsBranchAt`: predicate asserting that `S : Finset V` is a non-trivial
  branch attached to `Finset.univ \ S` exclusively at the cut vertex `v ∉ S`.
- `Papers.arxiv_2403_18060.branchTailBoard`: tail board `Finset.univ.erase (0 : Fin (m + 1))`
  of cardinality `m` for a rooted branch model on `Fin (m + 1)`.
- `Papers.arxiv_2403_18060.gameCordialityNumber_le_of_branch_model`: general bridge reducing a
  branch isomorphic to a canonical rooted branch model `H : SimpleGraph (Fin (m + 1))` (with `m`
  even) to `gameCordialityNumber (G.induce ↑(Finset.univ \ S)) + m / 2`.
- `Papers.arxiv_2403_18060.branchCase1Graph` through
  `Papers.arxiv_2403_18060.branchCase7Graph`: canonical rooted branch graphs for Cases 1–7.
- `Papers.arxiv_2403_18060.gameCordialityNumber_le_of_branch_case1` through
  `Papers.arxiv_2403_18060.gameCordialityNumber_le_of_branch_case7`: follow-the-leader upper
  bounds for all seven branch configurations.

## Source correspondence

- Section 3 (`arXiv:2403.18060v1`, pp. 5–10):
  - Branch definition (`IsBranchAt`).
  - Case 1 (`\label{Case:1}`, p. 5): `branchCase1Graph`,
    `gameCordialityNumber_le_of_branch_case1`.
  - Case 2 (`\label{Case:2}`, p. 6): `branchCase2Graph`,
    `gameCordialityNumber_le_of_branch_case2`.
  - Case 3 (`\label{Case:3}`, p. 6): `branchCase3Graph`,
    `gameCordialityNumber_le_of_branch_case3`.
  - Case 4 (`\label{Case:4}`, p. 7): `branchCase4Graph`,
    `gameCordialityNumber_le_of_branch_case4`.
  - Case 5 (`\label{Case:5}`, p. 7): `branchCase5Graph`,
    `gameCordialityNumber_le_of_branch_case5`.
  - Case 6 (`\label{Case:6}`, pp. 8–9): `branchCase6Graph`,
    `gameCordialityNumber_le_of_branch_case6`.
  - Case 7 (`\label{Case:7}`, p. 10): `branchCase7Graph`,
    `gameCordialityNumber_le_of_branch_case7`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2403_18060

/-! ### 1. Branch Attachment and Canonical Rooted Branch Model Reduction -/

section BranchModel

/-- A subset `S : Finset V` forms a branch of `G` attached at `v ∉ S` when `S` is nonempty and
every edge between `S` and `Finset.univ \ S` has its outside endpoint equal to `v`. -/
def IsBranchAt {V : Type*} (G : SimpleGraph V) (v : V) (S : Finset V) : Prop :=
  v ∉ S ∧ S.Nonempty ∧ ∀ u ∈ S, ∀ w : V, G.Adj u w → w ∉ S → w = v

/-- Definitional expansion of `Papers.arxiv_2403_18060.IsBranchAt`. -/
theorem isBranchAt_def {V : Type*} (G : SimpleGraph V) (v : V) (S : Finset V) :
    IsBranchAt G v S ↔
      v ∉ S ∧ S.Nonempty ∧ ∀ u ∈ S, ∀ w : V, G.Adj u w → w ∉ S → w = v := Iff.rfl

/-- The `m`-element tail board `Finset.univ.erase (0 : Fin (m + 1))` of a rooted branch model
on `Fin (m + 1)`. -/
def branchTailBoard (m : ℕ) : Finset (Fin (m + 1)) :=
  Finset.univ.erase 0

/-- Definitional expansion of `Papers.arxiv_2403_18060.branchTailBoard`. -/
theorem branchTailBoard_def (m : ℕ) :
    branchTailBoard m = Finset.univ.erase 0 := rfl

private lemma mem_branchTailBoard_iff {m : ℕ} {x : Fin (m + 1)} :
    x ∈ branchTailBoard m ↔ x ≠ 0 :=
  Finset.mem_erase.trans (and_iff_left (Finset.mem_univ x))

private def branchTailEquiv {V : Type*} [DecidableEq V] {v : V} {S : Finset V}
    {m : ℕ} (hv : v ∉ S)
    (e : ↥(insert v S) ≃ Fin (m + 1)) (he0 : e ⟨v, Finset.mem_insert_self v S⟩ = 0) :
    ↥S ≃ ↥(branchTailBoard m) := by
  refine
    { toFun := fun y ↦ ⟨e ⟨y.1, Finset.mem_insert_of_mem y.2⟩, mem_branchTailBoard_iff.mpr ?_⟩
      invFun := fun z ↦
        ⟨(e.symm z.1).1, by
          have hz : (e.symm z.1).1 ≠ v := by
            intro hEq
            have hSub : e.symm z.1 = ⟨v, Finset.mem_insert_self v S⟩ := Subtype.ext hEq
            have hz0 : z.1 = 0 := by
              rw [← e.apply_symm_apply z.1, hSub, he0]
            exact (mem_branchTailBoard_iff.mp z.2) hz0
          exact (Finset.mem_insert.mp (e.symm z.1).2).resolve_left hz⟩
      left_inv := fun y ↦ by ext; simp
      right_inv := fun z ↦ by ext; simp }
  intro h0
  have hSub : e ⟨y.1, Finset.mem_insert_of_mem y.2⟩ = e ⟨v, Finset.mem_insert_self v S⟩ :=
    h0.trans he0.symm
  have hy : y.1 = v := congrArg Subtype.val (e.injective hSub)
  exact hv (hy ▸ y.2)

private lemma map_subtype_branchTailEquiv {V : Type*} [DecidableEq V] {v : V} {S : Finset V}
    {m : ℕ} (hv : v ∉ S)
    (e : ↥(insert v S) ≃ Fin (m + 1)) (he0 : e ⟨v, Finset.mem_insert_self v S⟩ = 0)
    (A : Finset V) :
    (A.subtype (· ∈ insert v S)).map e.toEmbedding =
      (if v ∈ A then {0} else ∅) ∪
        ((A.subtype (· ∈ S)).map (branchTailEquiv hv e he0).toEmbedding).map
          (Function.Embedding.subtype _) := by
  by_cases hvA : v ∈ A
  · simp only [hvA, ↓reduceIte, Finset.singleton_union]
    ext z
    simp only [Finset.mem_map, Finset.mem_subtype, Subtype.exists, Equiv.coe_toEmbedding,
      Finset.mem_insert, Function.Embedding.coe_subtype, branchTailEquiv, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨a, haIns, haA, rfl⟩
      by_cases hav : a = v
      · subst hav; exact Or.inl he0
      · have haS : a ∈ S := haIns.resolve_left hav
        have hne0 : e ⟨a, Finset.mem_insert_of_mem haS⟩ ≠ 0 := fun h0 ↦
          hav (congrArg Subtype.val (e.injective (h0.trans he0.symm)))
        exact Or.inr ⟨e ⟨a, Finset.mem_insert_of_mem haS⟩, mem_branchTailBoard_iff.mpr hne0,
          ⟨a, haS, haA, rfl⟩, rfl⟩
    · rintro (rfl | ⟨w, hw, ⟨a, haS, haA, hEq⟩, rfl⟩)
      · exact ⟨v, Or.inl rfl, hvA, he0⟩
      · obtain rfl := Subtype.ext_iff.mp hEq
        exact ⟨a, Or.inr haS, haA, rfl⟩
  · simp only [hvA, ↓reduceIte, Finset.empty_union]
    ext z
    simp only [Finset.mem_map, Finset.mem_subtype, Subtype.exists, Equiv.coe_toEmbedding,
      Function.Embedding.coe_subtype, branchTailEquiv, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨a, haIns, haA, rfl⟩
      have hav : a ≠ v := fun hEq ↦ hvA (hEq ▸ haA)
      have haS : a ∈ S := (Finset.mem_insert.mp haIns).resolve_left hav
      have hne0 : e ⟨a, Finset.mem_insert_of_mem haS⟩ ≠ 0 := fun h0 ↦
        hav (congrArg Subtype.val (e.injective (h0.trans he0.symm)))
      exact ⟨e ⟨a, Finset.mem_insert_of_mem haS⟩, mem_branchTailBoard_iff.mpr hne0,
        ⟨a, haS, haA, rfl⟩, rfl⟩
    · rintro ⟨w, hw, ⟨a, haS, haA, hEq⟩, rfl⟩
      obtain rfl := Subtype.ext_iff.mp hEq
      exact ⟨a, Finset.mem_insert_of_mem haS, haA, rfl⟩

/-- **Canonical Rooted Branch Model Reduction**: if `S` is a branch of `G` attached at `v ∉ S` with
`#S = m` even, `G.induce ↑(insert v S)` is isomorphic to `H : SimpleGraph (Fin (m + 1))` carrying
`v` to `0`, and Admirable wins both the Maker-starts and Impish-starts pass-once games on
`branchTailBoard m` for a target family `ℱ₀` whose balanced subsets `W` give
`H.edgeBoundaryDiscrepancy W ≤ m / 2` and `H.edgeBoundaryDiscrepancy (insert 0 W) ≤ m / 2`, then
`gameCordialityNumber G ≤ gameCordialityNumber (G.induce ↑(Finset.univ \ S)) + m / 2`. -/
theorem gameCordialityNumber_le_of_branch_model {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v : V} {S : Finset V} {m : ℕ}
    (hBr : IsBranchAt G v S) (hCard : #S = m) (hEven : Even m)
    {H : SimpleGraph (Fin (m + 1))}
    (e : G.induce ((insert v S : Finset V) : Set V) ≃g H)
    (he0 : e ⟨v, Finset.mem_insert_self v S⟩ = 0)
    {ℱ₀ : Set (Finset (Fin (m + 1)))}
    (hM : Combinatorics.TerminalMakerWins (branchTailBoard m) ℱ₀)
    (hP : Combinatorics.SecondTerminalMakerWinsPass (branchTailBoard m) ℱ₀)
    (hBound : ∀ W : Finset (Fin (m + 1)),
      W ⊆ branchTailBoard m → #W = m / 2 → W ∈ ℱ₀ →
        H.edgeBoundaryDiscrepancy W ≤ m / 2 ∧
          H.edgeBoundaryDiscrepancy (insert 0 W) ≤ m / 2) :
    gameCordialityNumber G ≤
      gameCordialityNumber (G.induce ((Finset.univ \ S : Finset V) : Set V)) + m / 2 := by
  obtain ⟨hv, _, hAttach⟩ := hBr
  have hne : (Finset.univ \ S).Nonempty :=
    ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩
  let φ : ↥S ≃ ↥(branchTailBoard m) := branchTailEquiv hv e.toEquiv he0
  let ι : ↥S ↪ Fin (m + 1) := φ.toEmbedding.trans (Function.Embedding.subtype _)
  let ℱ_S : Set (Finset ↥S) :=
    {T | #T = m / 2 ∧ T.map ι ∈ ℱ₀}
  have hMap : (Finset.univ : Finset ↥S).map ι = branchTailBoard m := by
    ext z
    simp only [ι, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
      Function.Embedding.coe_subtype, Subtype.exists]
    refine ⟨fun ⟨y, hyS, hEq⟩ ↦ hEq ▸ (φ ⟨y, hyS⟩).2, fun hz ↦ ?_⟩
    exact ⟨(φ.symm ⟨z, hz⟩).1, (φ.symm ⟨z, hz⟩).2, by simp⟩
  have hM' : Combinatorics.TerminalMakerWins (Finset.univ : Finset ↥S) {T | T.map ι ∈ ℱ₀} := by
    rw [← hMap] at hM
    exact (Combinatorics.terminalMakerWins_map_iff (B := (Finset.univ : Finset ↥S)) ι
      (fun _ _ ↦ Iff.rfl)).mp hM
  have hP' : Combinatorics.SecondTerminalMakerWinsPass
      (Finset.univ : Finset ↥S) {T | T.map ι ∈ ℱ₀} := by
    rw [← hMap] at hP
    exact (Combinatorics.secondTerminalMakerWinsPass_map_iff_of_subset
      (B := (Finset.univ : Finset ↥S)) ι (fun _ _ ↦ Iff.rfl)).mp hP
  have hM_S : Combinatorics.TerminalMakerWins Finset.univ ℱ_S := by
    rw [Combinatorics.terminalMakerWins_iff_card] at hM' ⊢
    simp only [Finset.card_univ, Fintype.card_coe, hCard] at hM' ⊢
    obtain ⟨k, hk⟩ := hEven
    have hdiv : (m + 1) / 2 = m / 2 := by omega
    rw [hdiv] at hM' ⊢
    exact hM'.mono_family fun T hT ↦ by
      simp only [ℱ_S, Set.mem_ofPred_eq] at hT ⊢
      exact ⟨hT.1, hT.2.1, hT.2.1, hT.2.2⟩
  have hP_S : Combinatorics.SecondTerminalMakerWinsPass Finset.univ ℱ_S := by
    rw [Combinatorics.secondTerminalMakerWinsPass_iff_card] at hP' ⊢
    simp only [Finset.card_univ, Fintype.card_coe, hCard] at hP' ⊢
    obtain ⟨k, hk⟩ := hEven
    have hdiv : (m + 1) / 2 = m / 2 := by omega
    rw [hdiv] at hP' ⊢
    exact hP'.mono_family fun T hT ↦ by
      simp only [ℱ_S, Set.mem_ofPred_eq] at hT ⊢
      exact ⟨hT.1, hT.2.1, hT.2.1.elim id id, hT.2.2⟩
  refine gameCordialityNumber_le_induce_sdiff_add hne (hCard ▸ hEven) hM_S hP_S fun A hA ↦ ?_
  obtain ⟨hCardA, hMemA⟩ := hA
  let W : Finset (Fin (m + 1)) := (A.subtype (· ∈ S)).map ι
  have hWSub : W ⊆ branchTailBoard m := by
    intro z hz
    simp only [W, ι, Finset.mem_map, Function.Embedding.trans_apply,
      Function.Embedding.coe_subtype, Subtype.exists] at hz
    obtain ⟨y, hyS, _, rfl⟩ := hz
    exact (φ ⟨y, hyS⟩).2
  have hWCard : #W = m / 2 := by
    simpa [W, Finset.card_map] using hCardA
  obtain ⟨hB₀, hB₁⟩ := hBound W hWSub hWCard hMemA
  have hW_eq : ((A.subtype (· ∈ S)).map φ.toEmbedding).map (Function.Embedding.subtype _) = W := by
    ext z
    simp only [W, ι, Finset.mem_map, Finset.mem_subtype, Subtype.exists, Equiv.coe_toEmbedding,
      Function.Embedding.coe_subtype, Function.Embedding.trans_apply]
    constructor
    · rintro ⟨_, _, ⟨a, haS, haA, hEq⟩, rfl⟩
      obtain rfl := Subtype.ext_iff.mp hEq
      exact ⟨a, haS, haA, rfl⟩
    · rintro ⟨a, haS, haA, rfl⟩
      exact ⟨(φ ⟨a, haS⟩).1, (φ ⟨a, haS⟩).2, ⟨a, haS, haA, rfl⟩, rfl⟩
  rw [edgeBoundaryDiscrepancy_incidentSpanningSubgraph_eq_induce_insert hAttach A,
    ← e.edgeBoundaryDiscrepancy_map,
    map_subtype_branchTailEquiv hv e.toEquiv he0 A, hW_eq]
  by_cases hvA : v ∈ A
  · simp only [hvA, ↓reduceIte, Finset.singleton_union]
    exact hB₁
  · simp only [hvA, ↓reduceIte, Finset.empty_union]
    exact hB₀

end BranchModel

/-! ### 2. Small Strategy Combinators on `branchTailBoard m` -/

section TailStrategies

private lemma card_sdiff_erase_left_lt {X : Type*} [DecidableEq X] {B A C : Finset X} {m : X}
    (hm : m ∈ B \ (A ∪ C)) :
    #(B \ (insert m A ∪ C)) < #(B \ (A ∪ C)) := by
  refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at hx
    exact Finset.mem_sdiff.mpr ⟨hx.1,
      fun h ↦ hx.2 ((Finset.mem_union.mp h).elim (Or.inl ∘ Or.inr) Or.inr)⟩
  · have hm' := hsub hm
    rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at hm'
    exact hm'.2 (Or.inl (Or.inl rfl))

private lemma card_sdiff_erase_right_lt {X : Type*} [DecidableEq X] {B A C : Finset X} {r : X}
    (hr : r ∈ B \ (A ∪ C)) :
    #(B \ (A ∪ insert r C)) < #(B \ (A ∪ C)) := by
  refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at hx
    exact Finset.mem_sdiff.mpr ⟨hx.1,
      fun h ↦ hx.2 ((Finset.mem_union.mp h).elim Or.inl (Or.inr ∘ Or.inr))⟩
  · have hr' := hsub hr
    rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at hr'
    exact hr'.2 (Or.inr (Or.inl rfl))

private lemma tail_makerWinsAnyPassFrom_of_disjoint {X : Type*} [DecidableEq X]
    (B D : Finset X) (ℱ : Set (Finset X)) (hℱ : IsUpperSet ℱ)
    {makerTurn canPass : Bool} {A C : Finset X}
    (hAD : Disjoint A D) (hDC : D ⊆ C) (hA : A ∈ ℱ) :
    Combinatorics.TerminalMakerWinsAnyPassFrom B {S | Disjoint S D ∧ S ∈ ℱ}
      makerTurn canPass A C := by
  suffices ∀ n : ℕ, ∀ mt cp : Bool, ∀ A C : Finset X,
      2 * #(B \ (A ∪ C)) + cp.toNat = n →
      Disjoint A D → D ⊆ C → A ∈ ℱ →
      Combinatorics.TerminalMakerWinsAnyPassFrom B {S | Disjoint S D ∧ S ∈ ℱ} mt cp A C from
    this _ makerTurn canPass A C rfl hAD hDC hA
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro mt cp A C hn hAD hDC hA
    by_cases hEnd : B \ (A ∪ C) = ∅
    · exact Combinatorics.TerminalMakerWinsAnyPassFrom.terminal hEnd ⟨hAD, hA⟩
    · have hne : (B \ (A ∪ C)).Nonempty := Finset.nonempty_iff_ne_empty.mpr hEnd
      cases mt
      · cases cp
        · refine Combinatorics.TerminalMakerWinsAnyPassFrom.breakerNoPass hne fun r hr ↦ ?_
          have hlt : 2 * #(B \ (A ∪ insert r C)) + false.toNat < n := by
            have := card_sdiff_erase_right_lt hr; simp only [Bool.toNat_false] at hn ⊢; omega
          exact ih _ hlt true false A (insert r C) rfl hAD
            (hDC.trans (Finset.subset_insert r C)) hA
        · refine Combinatorics.TerminalMakerWinsAnyPassFrom.breakerCanPass hne ?_ fun r hr ↦ ?_
          · have hlt : 2 * #(B \ (A ∪ C)) + false.toNat < n := by
              simp only [Bool.toNat_true, Bool.toNat_false] at hn ⊢; omega
            exact ih _ hlt true false A C rfl hAD hDC hA
          · have hlt : 2 * #(B \ (A ∪ insert r C)) + true.toNat < n := by
              have := card_sdiff_erase_right_lt hr; simp only [Bool.toNat_true] at hn ⊢; omega
            exact ih _ hlt true true A (insert r C) rfl hAD
              (hDC.trans (Finset.subset_insert r C)) hA
      · obtain ⟨m, hm⟩ := hne
        have hmD : m ∉ D := fun hMem ↦
          (Finset.mem_sdiff.mp hm).2 (Finset.mem_union_right _ (hDC hMem))
        have hlt : 2 * #(B \ (insert m A ∪ C)) + cp.toNat < n := by
          have := card_sdiff_erase_left_lt hm; omega
        exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep m hm <|
          ih _ hlt false cp (insert m A) C rfl
            (Finset.disjoint_insert_left.mpr ⟨hmD, hAD⟩) hDC
            (hℱ (Finset.subset_insert m A) hA)

private lemma tail_makerWinsAnyPassFrom_false_hit_pair {X : Type*} [DecidableEq X]
    (B D : Finset X) (ℱ : Set (Finset X)) (hℱ : IsUpperSet ℱ)
    {canPass : Bool} {A C : Finset X} (a b : X)
    (hab : a ≠ b) (ha : a ∈ B \ (A ∪ C)) (hb : b ∈ B \ (A ∪ C))
    (hAD : Disjoint A D) (hDC : D ⊆ C)
    (haℱ : insert a A ∈ ℱ) (hbℱ : insert b A ∈ ℱ) :
    Combinatorics.TerminalMakerWinsAnyPassFrom B {S | Disjoint S D ∧ S ∈ ℱ}
      false canPass A C := by
  have haD : a ∉ D := fun h ↦ (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_right _ (hDC h))
  have hbD : b ∉ D := fun h ↦ (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_right _ (hDC h))
  have hStep : ∀ cp' : Bool, ∀ r ∈ B \ (A ∪ C),
      Combinatorics.TerminalMakerWinsAnyPassFrom B {S | Disjoint S D ∧ S ∈ ℱ}
        true cp' A (insert r C) := by
    intro cp' r _
    by_cases hra : r = a
    · subst hra
      have hb' : b ∈ B \ (A ∪ insert r C) := by
        obtain ⟨hbB, hbAC⟩ := Finset.mem_sdiff.mp hb
        exact Finset.mem_sdiff.mpr ⟨hbB, fun h ↦ (Finset.mem_union.mp h).elim
          (fun hA ↦ hbAC (Finset.mem_union_left _ hA))
          (fun hC ↦ (Finset.mem_insert.mp hC).elim (fun hEq ↦ hab.symm hEq)
            (fun hC₀ ↦ hbAC (Finset.mem_union_right _ hC₀)))⟩
      exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep b hb' <|
        tail_makerWinsAnyPassFrom_of_disjoint B D ℱ hℱ
          (Finset.disjoint_insert_left.mpr ⟨hbD, hAD⟩)
          (hDC.trans (Finset.subset_insert r C)) hbℱ
    · have ha' : a ∈ B \ (A ∪ insert r C) := by
        obtain ⟨haB, haAC⟩ := Finset.mem_sdiff.mp ha
        exact Finset.mem_sdiff.mpr ⟨haB, fun h ↦ (Finset.mem_union.mp h).elim
          (fun hA ↦ haAC (Finset.mem_union_left _ hA))
          (fun hC ↦ (Finset.mem_insert.mp hC).elim (fun hEq ↦ hra hEq.symm)
            (fun hC₀ ↦ haAC (Finset.mem_union_right _ hC₀)))⟩
      exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep a ha' <|
        tail_makerWinsAnyPassFrom_of_disjoint B D ℱ hℱ
          (Finset.disjoint_insert_left.mpr ⟨haD, hAD⟩)
          (hDC.trans (Finset.subset_insert r C)) haℱ
  cases canPass
  · exact Combinatorics.TerminalMakerWinsAnyPassFrom.breakerNoPass ⟨a, ha⟩ (hStep false)
  · refine Combinatorics.TerminalMakerWinsAnyPassFrom.breakerCanPass ⟨a, ha⟩ ?_ (hStep true)
    exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep a ha <|
      tail_makerWinsAnyPassFrom_of_disjoint B D ℱ hℱ
        (Finset.disjoint_insert_left.mpr ⟨haD, hAD⟩) hDC haℱ

private lemma tail_makerWinsAnyPassFrom_false_hit_empty {X : Type*} [DecidableEq X]
    (B : Finset X) (ℱ : Set (Finset X)) (hℱ : IsUpperSet ℱ)
    {canPass : Bool} {A C : Finset X} (a b : X)
    (hab : a ≠ b) (ha : a ∈ B \ (A ∪ C)) (hb : b ∈ B \ (A ∪ C))
    (haℱ : insert a A ∈ ℱ) (hbℱ : insert b A ∈ ℱ) :
    Combinatorics.TerminalMakerWinsAnyPassFrom B ℱ false canPass A C :=
  (tail_makerWinsAnyPassFrom_false_hit_pair B ∅ ℱ hℱ a b hab ha hb
    (Finset.disjoint_empty_right A) (Finset.empty_subset C) haℱ hbℱ).mono_family
    fun _ h ↦ by simp only [Set.mem_ofPred_eq] at h; exact h.2

private lemma tail_isUpperSet_two_pairs {X : Type*} (a₁ a₂ b₁ b₂ : X) :
    IsUpperSet {A : Finset X | (a₁ ∈ A ∨ a₂ ∈ A) ∧ (b₁ ∈ A ∨ b₂ ∈ A)} :=
  fun _ _ hSub ⟨h₁, h₂⟩ ↦
    ⟨h₁.elim (fun h ↦ Or.inl (hSub h)) (fun h ↦ Or.inr (hSub h)),
     h₂.elim (fun h ↦ Or.inl (hSub h)) (fun h ↦ Or.inr (hSub h))⟩

private lemma tail_makerWins_two_pairs (m : ℕ) (a₁ a₂ b₁ b₂ : Fin (m + 1))
    (ha₁ : a₁ ∈ branchTailBoard m) (hb₁ : b₁ ∈ branchTailBoard m)
    (hb₂ : b₂ ∈ branchTailBoard m) (hne1 : b₁ ≠ a₁) (hne2 : b₂ ≠ a₁) (hbb : b₁ ≠ b₂) :
    Combinatorics.TerminalMakerWins (branchTailBoard m)
      {A : Finset (Fin (m + 1)) | (a₁ ∈ A ∨ a₂ ∈ A) ∧ (b₁ ∈ A ∨ b₂ ∈ A)} := by
  rw [Combinatorics.terminalMakerWins_def,
    ← Combinatorics.terminalMakerWinsAnyPassFrom_canPass_false_iff]
  have hb₁' : b₁ ∈ branchTailBoard m \ (insert a₁ ∅ ∪ ∅) := by
    simp [Finset.mem_sdiff, hb₁, hne1]
  have hb₂' : b₂ ∈ branchTailBoard m \ (insert a₁ ∅ ∪ ∅) := by
    simp [Finset.mem_sdiff, hb₂, hne2]
  exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep a₁ ha₁ <|
    tail_makerWinsAnyPassFrom_false_hit_empty (branchTailBoard m) _
      (tail_isUpperSet_two_pairs a₁ a₂ b₁ b₂) b₁ b₂ hbb hb₁' hb₂'
      ⟨Or.inl (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert_self _ _))),
       Or.inl (Finset.mem_insert_self _ _)⟩
      ⟨Or.inl (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert_self _ _))),
       Or.inr (Finset.mem_insert_self _ _)⟩

private lemma tail_secondMakerWinsPass_two_pairs (m : ℕ) (a₁ a₂ b₁ b₂ : Fin (m + 1))
    (ha₁ : a₁ ∈ branchTailBoard m) (ha₂ : a₂ ∈ branchTailBoard m)
    (hb₁ : b₁ ∈ branchTailBoard m) (hb₂ : b₂ ∈ branchTailBoard m)
    (haa : a₁ ≠ a₂) (hbb : b₁ ≠ b₂)
    (hab11 : a₁ ≠ b₁) (hab12 : a₁ ≠ b₂) (hab21 : a₂ ≠ b₁) (hab22 : a₂ ≠ b₂) :
    Combinatorics.SecondTerminalMakerWinsPass (branchTailBoard m)
      {A : Finset (Fin (m + 1)) | (a₁ ∈ A ∨ a₂ ∈ A) ∧ (b₁ ∈ A ∨ b₂ ∈ A)} := by
  let 𝒢 : Set (Finset (Fin (m + 1))) :=
    {A | (a₁ ∈ A ∨ a₂ ∈ A) ∧ (b₁ ∈ A ∨ b₂ ∈ A)}
  have hUp := tail_isUpperSet_two_pairs a₁ a₂ b₁ b₂
  rw [Combinatorics.secondTerminalMakerWinsPass_nonempty_iff ⟨a₁, ha₁⟩]
  intro r hr
  by_cases hra₁ : r = a₁
  · subst hra₁
    have ha₂' : a₂ ∈ branchTailBoard m \ (∅ ∪ {r}) := by simp [ha₂, haa.symm]
    have hb₁' : b₁ ∈ branchTailBoard m \ (insert a₂ ∅ ∪ {r}) := by
      simp [hb₁, hab21.symm, hab11.symm]
    have hb₂' : b₂ ∈ branchTailBoard m \ (insert a₂ ∅ ∪ {r}) := by
      simp [hb₂, hab22.symm, hab12.symm]
    exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep a₂ ha₂' <|
      tail_makerWinsAnyPassFrom_false_hit_empty (branchTailBoard m) 𝒢 hUp b₁ b₂ hbb hb₁' hb₂'
        ⟨Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert_self _ _))),
         Or.inl (Finset.mem_insert_self _ _)⟩
        ⟨Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert_self _ _))),
         Or.inr (Finset.mem_insert_self _ _)⟩
  · by_cases hra₂ : r = a₂
    · subst hra₂
      have ha₁' : a₁ ∈ branchTailBoard m \ (∅ ∪ {r}) := by simp [ha₁, haa]
      have hb₁' : b₁ ∈ branchTailBoard m \ (insert a₁ ∅ ∪ {r}) := by
        simp [hb₁, hab11.symm, hab21.symm]
      have hb₂' : b₂ ∈ branchTailBoard m \ (insert a₁ ∅ ∪ {r}) := by
        simp [hb₂, hab12.symm, hab22.symm]
      exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep a₁ ha₁' <|
        tail_makerWinsAnyPassFrom_false_hit_empty (branchTailBoard m) 𝒢 hUp b₁ b₂ hbb hb₁' hb₂'
          ⟨Or.inl (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert_self _ _))),
           Or.inl (Finset.mem_insert_self _ _)⟩
          ⟨Or.inl (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert_self _ _))),
           Or.inr (Finset.mem_insert_self _ _)⟩
    · by_cases hrb₁ : r = b₁
      · subst hrb₁
        have hb₂' : b₂ ∈ branchTailBoard m \ (∅ ∪ {r}) := by simp [hb₂, hbb.symm]
        have ha₁' : a₁ ∈ branchTailBoard m \ (insert b₂ ∅ ∪ {r}) := by
          simp [ha₁, hab12, hab11]
        have ha₂' : a₂ ∈ branchTailBoard m \ (insert b₂ ∅ ∪ {r}) := by
          simp [ha₂, hab22, hab21]
        exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep b₂ hb₂' <|
          tail_makerWinsAnyPassFrom_false_hit_empty (branchTailBoard m) 𝒢 hUp a₁ a₂ haa ha₁' ha₂'
            ⟨Or.inl (Finset.mem_insert_self _ _),
             Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert_self _ _)))⟩
            ⟨Or.inr (Finset.mem_insert_self _ _),
             Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert_self _ _)))⟩
      · by_cases hrb₂ : r = b₂
        · subst hrb₂
          have hb₁' : b₁ ∈ branchTailBoard m \ (∅ ∪ {r}) := by simp [hb₁, hbb]
          have ha₁' : a₁ ∈ branchTailBoard m \ (insert b₁ ∅ ∪ {r}) := by
            simp [ha₁, hab11, hab12]
          have ha₂' : a₂ ∈ branchTailBoard m \ (insert b₁ ∅ ∪ {r}) := by
            simp [ha₂, hab21, hab22]
          exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep b₁ hb₁' <|
            tail_makerWinsAnyPassFrom_false_hit_empty (branchTailBoard m) 𝒢 hUp a₁ a₂ haa ha₁' ha₂'
              ⟨Or.inl (Finset.mem_insert_self _ _),
               Or.inl (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert_self _ _)))⟩
              ⟨Or.inr (Finset.mem_insert_self _ _),
               Or.inl (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert_self _ _)))⟩
        · have ha₁' : a₁ ∈ branchTailBoard m \ (∅ ∪ {r}) := by simp [ha₁, Ne.symm hra₁]
          have hb₁' : b₁ ∈ branchTailBoard m \ (insert a₁ ∅ ∪ {r}) := by
            simp [hb₁, hab11.symm, Ne.symm hrb₁]
          have hb₂' : b₂ ∈ branchTailBoard m \ (insert a₁ ∅ ∪ {r}) := by
            simp [hb₂, hab12.symm, Ne.symm hrb₂]
          exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep a₁ ha₁' <|
            tail_makerWinsAnyPassFrom_false_hit_empty (branchTailBoard m) 𝒢 hUp b₁ b₂ hbb hb₁' hb₂'
              ⟨Or.inl (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert_self _ _))),
               Or.inl (Finset.mem_insert_self _ _)⟩
              ⟨Or.inl (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert_self _ _))),
               Or.inr (Finset.mem_insert_self _ _)⟩

private lemma edgeBoundaryDiscrepancy_eq_natAbs_fin {k : ℕ}
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] (W : Finset (Fin k)) :
    H.edgeBoundaryDiscrepancy W =
      (2 * (#(H.edgeBoundaryFinset W) : ℤ) - (#H.edgeFinset : ℤ)).natAbs := by
  rw [edgeBoundaryDiscrepancy_def, signedEdgeBoundaryDiscrepancy_eq_sub_card_edgeFinset,
    edgeBoundaryCard_eq_card_edgeBoundaryFinset]

end TailStrategies

/-! ### 3. Canonical Rooted Branch Graphs and Cases 1–7 -/

section Cases

/-- Case 1 branch graph on `Fin 5`: path `0 - 1 - 2 - 3 - 4` attached at endpoint `0`. -/
def branchCase1Graph : SimpleGraph (Fin 5) := pathGraph 5

/-- Definitional expansion of `Papers.arxiv_2403_18060.branchCase1Graph`. -/
theorem branchCase1Graph_def : branchCase1Graph = pathGraph 5 := rfl

/-- Case 2 branch graph on `Fin 3`: `P_3` with central attachment vertex `0` and leaves `1, 2`. -/
def branchCase2Graph : SimpleGraph (Fin 3) where
  Adj a b := ((a == 0 && (b == 1 || b == 2)) || (b == 0 && (a == 1 || a == 2))) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Case 3 branch graph on `Fin 5`: `P_5` (`1 - 2 - 0 - 3 - 4`) attached at central vertex `0`. -/
def branchCase3Graph : SimpleGraph (Fin 5) where
  Adj a b :=
    ((a == 0 && b == 2) || (a == 2 && b == 0) ||
     (a == 2 && b == 1) || (a == 1 && b == 2) ||
     (a == 0 && b == 3) || (a == 3 && b == 0) ||
     (a == 3 && b == 4) || (a == 4 && b == 3)) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Case 4 branch graph on `Fin 5`: edges `0 - 1`, `1 - 2 - 3`, and `1 - 4` attached at `0`. -/
def branchCase4Graph : SimpleGraph (Fin 5) where
  Adj a b :=
    ((a == 0 && b == 1) || (a == 1 && b == 0) ||
     (a == 1 && b == 2) || (a == 2 && b == 1) ||
     (a == 2 && b == 3) || (a == 3 && b == 2) ||
     (a == 1 && b == 4) || (a == 4 && b == 1)) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Case 5 branch graph on `Fin 5`: `P_5` (`1 - 0 - 2 - 3 - 4`) attached at `0`. -/
def branchCase5Graph : SimpleGraph (Fin 5) where
  Adj a b :=
    ((a == 0 && b == 1) || (a == 1 && b == 0) ||
     (a == 0 && b == 2) || (a == 2 && b == 0) ||
     (a == 2 && b == 3) || (a == 3 && b == 2) ||
     (a == 3 && b == 4) || (a == 4 && b == 3)) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Case 6 branch graph on `Fin 7`: `P_7` (`3 - 2 - 1 - 0 - 4 - 5 - 6`) attached at central vertex
`0`. -/
def branchCase6Graph : SimpleGraph (Fin 7) where
  Adj a b :=
    ((a == 0 && b == 1) || (a == 1 && b == 0) ||
     (a == 1 && b == 2) || (a == 2 && b == 1) ||
     (a == 2 && b == 3) || (a == 3 && b == 2) ||
     (a == 0 && b == 4) || (a == 4 && b == 0) ||
     (a == 4 && b == 5) || (a == 5 && b == 4) ||
     (a == 5 && b == 6) || (a == 6 && b == 5)) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Case 7 branch graph on `Fin 7`: edges `0 - 1`, `1 - 2 - 3`, and `1 - 4 - 5 - 6` attached at `0`.
-/
def branchCase7Graph : SimpleGraph (Fin 7) where
  Adj a b :=
    ((a == 0 && b == 1) || (a == 1 && b == 0) ||
     (a == 1 && b == 2) || (a == 2 && b == 1) ||
     (a == 2 && b == 3) || (a == 3 && b == 2) ||
     (a == 1 && b == 4) || (a == 4 && b == 1) ||
     (a == 4 && b == 5) || (a == 5 && b == 4) ||
     (a == 5 && b == 6) || (a == 6 && b == 5)) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

@[reducible]
instance instDecidableRelBranchCase1Graph : DecidableRel branchCase1Graph.Adj :=
  inferInstanceAs (DecidableRel (pathGraph 5).Adj)

@[reducible]
instance instDecidableRelBranchCase2Graph : DecidableRel branchCase2Graph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable
    (((a == 0 && (b == 1 || b == 2)) || (b == 0 && (a == 1 || a == 2))) = true))

@[reducible]
instance instDecidableRelBranchCase3Graph : DecidableRel branchCase3Graph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable
    (((a == 0 && b == 2) || (a == 2 && b == 0) ||
      (a == 2 && b == 1) || (a == 1 && b == 2) ||
      (a == 0 && b == 3) || (a == 3 && b == 0) ||
      (a == 3 && b == 4) || (a == 4 && b == 3)) = true))

@[reducible]
instance instDecidableRelBranchCase4Graph : DecidableRel branchCase4Graph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable
    (((a == 0 && b == 1) || (a == 1 && b == 0) ||
      (a == 1 && b == 2) || (a == 2 && b == 1) ||
      (a == 2 && b == 3) || (a == 3 && b == 2) ||
      (a == 1 && b == 4) || (a == 4 && b == 1)) = true))

@[reducible]
instance instDecidableRelBranchCase5Graph : DecidableRel branchCase5Graph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable
    (((a == 0 && b == 1) || (a == 1 && b == 0) ||
      (a == 0 && b == 2) || (a == 2 && b == 0) ||
      (a == 2 && b == 3) || (a == 3 && b == 2) ||
      (a == 3 && b == 4) || (a == 4 && b == 3)) = true))

@[reducible]
instance instDecidableRelBranchCase6Graph : DecidableRel branchCase6Graph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable
    (((a == 0 && b == 1) || (a == 1 && b == 0) ||
      (a == 1 && b == 2) || (a == 2 && b == 1) ||
      (a == 2 && b == 3) || (a == 3 && b == 2) ||
      (a == 0 && b == 4) || (a == 4 && b == 0) ||
      (a == 4 && b == 5) || (a == 5 && b == 4) ||
      (a == 5 && b == 6) || (a == 6 && b == 5)) = true))

@[reducible]
instance instDecidableRelBranchCase7Graph : DecidableRel branchCase7Graph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable
    (((a == 0 && b == 1) || (a == 1 && b == 0) ||
      (a == 1 && b == 2) || (a == 2 && b == 1) ||
      (a == 2 && b == 3) || (a == 3 && b == 2) ||
      (a == 1 && b == 4) || (a == 4 && b == 1) ||
      (a == 4 && b == 5) || (a == 5 && b == 4) ||
      (a == 5 && b == 6) || (a == 6 && b == 5)) = true))

private theorem gameCordialityNumber_le_of_two_pair_branch {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v : V} {S : Finset V}
    (hBr : IsBranchAt G v S) (hCard : #S = 4)
    {H : SimpleGraph (Fin 5)} [DecidableRel H.Adj]
    (e : G.induce ((insert v S : Finset V) : Set V) ≃g H)
    (he0 : e ⟨v, Finset.mem_insert_self v S⟩ = 0)
    (a₁ a₂ b₁ b₂ : Fin 5)
    (ha₁ : a₁ ∈ branchTailBoard 4) (ha₂ : a₂ ∈ branchTailBoard 4)
    (hb₁ : b₁ ∈ branchTailBoard 4) (hb₂ : b₂ ∈ branchTailBoard 4)
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂)
    (hDisj₁ : a₁ ≠ b₁) (hDisj₂ : a₁ ≠ b₂) (hDisj₃ : a₂ ≠ b₁) (hDisj₄ : a₂ ≠ b₂)
    (hDisc : ∀ W : Finset (Fin 5), W ⊆ branchTailBoard 4 → #W = 2 →
      ((a₁ ∈ W ∨ a₂ ∈ W) ∧ (b₁ ∈ W ∨ b₂ ∈ W)) →
      (2 * (#(H.edgeBoundaryFinset W) : ℤ) - (#H.edgeFinset : ℤ)).natAbs ≤ 4 / 2 ∧
      (2 * (#(H.edgeBoundaryFinset (insert 0 W)) : ℤ) - (#H.edgeFinset : ℤ)).natAbs ≤ 4 / 2) :
    gameCordialityNumber G ≤
      gameCordialityNumber (G.induce ((Finset.univ \ S : Finset V) : Set V)) + 2 := by
  let ℱ₀ : Set (Finset (Fin 5)) := {W | (a₁ ∈ W ∨ a₂ ∈ W) ∧ (b₁ ∈ W ∨ b₂ ∈ W)}
  refine gameCordialityNumber_le_of_branch_model hBr hCard ⟨2, rfl⟩ e he0 (ℱ₀ := ℱ₀)
    (tail_makerWins_two_pairs 4 a₁ a₂ b₁ b₂ ha₁ hb₁ hb₂ hDisj₁.symm hDisj₂.symm hb)
    (tail_secondMakerWinsPass_two_pairs 4 a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂ ha hb
      hDisj₁ hDisj₂ hDisj₃ hDisj₄) ?_
  intro W hSub hWCard hMem
  rw [edgeBoundaryDiscrepancy_eq_natAbs_fin, edgeBoundaryDiscrepancy_eq_natAbs_fin]
  exact hDisc W hSub hWCard hMem

/-- **Case 1** (`\label{Case:1}`, Section 3, p. 5 of `arXiv:2403.18060v1`): a branch isomorphic to
`branchCase1Graph` ($P_5$ attached at endpoint `0`) yields `c_g(G) ≤ c_g(G - S) + 2`. -/
theorem gameCordialityNumber_le_of_branch_case1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v : V} {S : Finset V}
    (hBr : IsBranchAt G v S) (hCard : #S = 4)
    (e : G.induce ((insert v S : Finset V) : Set V) ≃g branchCase1Graph)
    (he0 : e ⟨v, Finset.mem_insert_self v S⟩ = 0) :
    gameCordialityNumber G ≤
      gameCordialityNumber (G.induce ((Finset.univ \ S : Finset V) : Set V)) + 2 :=
  gameCordialityNumber_le_of_two_pair_branch hBr hCard e he0 1 3 2 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) fun W hSub hWCard hMem ↦ by
      revert hSub hWCard hMem; revert W; decide

/-- **Case 2** (`\label{Case:2}`, Section 3, p. 6 of `arXiv:2403.18060v1`): a branch isomorphic to
`branchCase2Graph` ($P_3$ attached at central vertex `0`) yields `c_g(G) ≤ c_g(G - S) + 1`. -/
theorem gameCordialityNumber_le_of_branch_case2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v : V} {S : Finset V}
    (hBr : IsBranchAt G v S) (hCard : #S = 2)
    (e : G.induce ((insert v S : Finset V) : Set V) ≃g branchCase2Graph)
    (he0 : e ⟨v, Finset.mem_insert_self v S⟩ = 0) :
    gameCordialityNumber G ≤
      gameCordialityNumber (G.induce ((Finset.univ \ S : Finset V) : Set V)) + 1 := by
  let ℱ₀ : Set (Finset (Fin 3)) := {W | (1 : Fin 3) ∈ W ∨ (2 : Fin 3) ∈ W}
  have hUp : IsUpperSet ℱ₀ := fun _ _ hSub h ↦
    h.elim (fun h1 ↦ Or.inl (hSub h1)) (fun h2 ↦ Or.inr (hSub h2))
  refine gameCordialityNumber_le_of_branch_model hBr hCard ⟨1, rfl⟩ e he0 (ℱ₀ := ℱ₀) ?_ ?_ ?_
  · rw [Combinatorics.terminalMakerWins_def]
    exact Combinatorics.TerminalMakerWinsFrom.makerStep 1 (by decide) <|
      Combinatorics.TerminalMakerWinsFrom.of_mem hUp (Or.inl (Finset.mem_insert_self _ _))
  · rw [Combinatorics.secondTerminalMakerWinsPass_nonempty_iff ⟨1, by decide⟩]
    intro r _
    fin_cases r
    · exact (Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep 1 (by decide) <|
        tail_makerWinsAnyPassFrom_of_disjoint (branchTailBoard 2) ∅ ℱ₀ hUp
          (Finset.disjoint_empty_right _) (Finset.empty_subset _)
          (Or.inl (Finset.mem_insert_self _ _))).mono_family
        fun _ h ↦ by simp only [Set.mem_ofPred_eq] at h; exact h.2
    · exact (Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep 2 (by decide) <|
        tail_makerWinsAnyPassFrom_of_disjoint (branchTailBoard 2) ∅ ℱ₀ hUp
          (Finset.disjoint_empty_right _) (Finset.empty_subset _)
          (Or.inr (Finset.mem_insert_self _ _))).mono_family
        fun _ h ↦ by simp only [Set.mem_ofPred_eq] at h; exact h.2
    · exact (Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep 1 (by decide) <|
        tail_makerWinsAnyPassFrom_of_disjoint (branchTailBoard 2) ∅ ℱ₀ hUp
          (Finset.disjoint_empty_right _) (Finset.empty_subset _)
          (Or.inl (Finset.mem_insert_self _ _))).mono_family
        fun _ h ↦ by simp only [Set.mem_ofPred_eq] at h; exact h.2
  · intro W hSub hWCard hMem
    rw [edgeBoundaryDiscrepancy_eq_natAbs_fin, edgeBoundaryDiscrepancy_eq_natAbs_fin]
    revert hSub hWCard hMem; revert W; decide

/-- **Case 3** (`\label{Case:3}`, Section 3, p. 6 of `arXiv:2403.18060v1`): a branch isomorphic to
`branchCase3Graph` ($P_5 = v_1 v_2 v v_3 v_4$ attached at central vertex `0`) yields
`c_g(G) ≤ c_g(G - S) + 2`. -/
theorem gameCordialityNumber_le_of_branch_case3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v : V} {S : Finset V}
    (hBr : IsBranchAt G v S) (hCard : #S = 4)
    (e : G.induce ((insert v S : Finset V) : Set V) ≃g branchCase3Graph)
    (he0 : e ⟨v, Finset.mem_insert_self v S⟩ = 0) :
    gameCordialityNumber G ≤
      gameCordialityNumber (G.induce ((Finset.univ \ S : Finset V) : Set V)) + 2 :=
  gameCordialityNumber_le_of_two_pair_branch hBr hCard e he0 2 3 1 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) fun W hSub hWCard hMem ↦ by
      revert hSub hWCard hMem; revert W; decide

/-- **Case 4** (`\label{Case:4}`, Section 3, p. 7 of `arXiv:2403.18060v1`): a branch isomorphic to
`branchCase4Graph` (edges `0 - 1`, `1 - 2 - 3`, `1 - 4` attached at `0`) yields
`c_g(G) ≤ c_g(G - S) + 2`. -/
theorem gameCordialityNumber_le_of_branch_case4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v : V} {S : Finset V}
    (hBr : IsBranchAt G v S) (hCard : #S = 4)
    (e : G.induce ((insert v S : Finset V) : Set V) ≃g branchCase4Graph)
    (he0 : e ⟨v, Finset.mem_insert_self v S⟩ = 0) :
    gameCordialityNumber G ≤
      gameCordialityNumber (G.induce ((Finset.univ \ S : Finset V) : Set V)) + 2 :=
  gameCordialityNumber_le_of_two_pair_branch hBr hCard e he0 4 2 1 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) fun W hSub hWCard hMem ↦ by
      revert hSub hWCard hMem; revert W; decide

/-- **Case 5** (`\label{Case:5}`, Section 3, p. 7 of `arXiv:2403.18060v1`): a branch isomorphic to
`branchCase5Graph` ($P_5 = v_1 v v_2 v_3 v_4$ attached at `0`) yields
`c_g(G) ≤ c_g(G - S) + 2`. -/
theorem gameCordialityNumber_le_of_branch_case5 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v : V} {S : Finset V}
    (hBr : IsBranchAt G v S) (hCard : #S = 4)
    (e : G.induce ((insert v S : Finset V) : Set V) ≃g branchCase5Graph)
    (he0 : e ⟨v, Finset.mem_insert_self v S⟩ = 0) :
    gameCordialityNumber G ≤
      gameCordialityNumber (G.induce ((Finset.univ \ S : Finset V) : Set V)) + 2 :=
  gameCordialityNumber_le_of_two_pair_branch hBr hCard e he0 1 2 3 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) fun W hSub hWCard hMem ↦ by
      revert hSub hWCard hMem; revert W; decide

private abbrev case6WinFamily : Set (Finset (Fin 7)) :=
  {W | ((1 : Fin 7) ∈ W ∧ (5 : Fin 7) ∈ W ∧ ((4 : Fin 7) ∈ W ∨ (6 : Fin 7) ∈ W)) ∨
    ((1 : Fin 7) ∈ W ∧ (2 : Fin 7) ∈ W ∧
      ((4 : Fin 7) ∈ W ∨ (5 : Fin 7) ∈ W ∨ (6 : Fin 7) ∈ W))}

private abbrev case6PassFamily : Set (Finset (Fin 7)) :=
  {W | (Disjoint W {1} ∧ (3 : Fin 7) ∈ W ∧ ((4 : Fin 7) ∈ W ∨ (6 : Fin 7) ∈ W)) ∨
    (Disjoint W {3} ∧ (1 : Fin 7) ∈ W ∧ ((2 : Fin 7) ∈ W ∨ (5 : Fin 7) ∈ W)) ∨
    ((5 : Fin 7) ∈ W ∧ ((1 : Fin 7) ∈ W ∨ (3 : Fin 7) ∈ W) ∧
      ((4 : Fin 7) ∈ W ∨ (6 : Fin 7) ∈ W)) ∨
    (Disjoint W {6} ∧ (4 : Fin 7) ∈ W ∧ ((1 : Fin 7) ∈ W ∨ (3 : Fin 7) ∈ W) ∧
      ((2 : Fin 7) ∈ W ∨ (5 : Fin 7) ∈ W)) ∨
    (Disjoint W {4} ∧ (6 : Fin 7) ∈ W ∧ ((1 : Fin 7) ∈ W ∨ (3 : Fin 7) ∈ W) ∧
      ((2 : Fin 7) ∈ W ∨ (5 : Fin 7) ∈ W)) ∨
    ((2 : Fin 7) ∈ W ∧ ((4 : Fin 7) ∈ W ∨ (6 : Fin 7) ∈ W) ∧
      ((1 : Fin 7) ∈ W ∨ (3 : Fin 7) ∈ W))}

private lemma makerWins_branchTailBoard_six_case6 :
    Combinatorics.TerminalMakerWins (branchTailBoard 6) case6WinFamily := by
  let 𝒢₁ : Set (Finset (Fin 7)) :=
    {A | (1 : Fin 7) ∈ A ∧ (5 : Fin 7) ∈ A ∧ ((4 : Fin 7) ∈ A ∨ (6 : Fin 7) ∈ A)}
  let 𝒢₂ : Set (Finset (Fin 7)) :=
    {A | (1 : Fin 7) ∈ A ∧ (2 : Fin 7) ∈ A ∧
      ((4 : Fin 7) ∈ A ∨ (5 : Fin 7) ∈ A ∨ (6 : Fin 7) ∈ A)}
  have hUp₁ : IsUpperSet 𝒢₁ := fun _ _ hSub ⟨h1, h5, h46⟩ ↦
    ⟨hSub h1, hSub h5, h46.elim (fun h ↦ Or.inl (hSub h)) (fun h ↦ Or.inr (hSub h))⟩
  have hUp₂ : IsUpperSet 𝒢₂ := fun _ _ hSub ⟨h1, h2, h456⟩ ↦
    ⟨hSub h1, hSub h2, h456.elim (fun h ↦ Or.inl (hSub h))
      (fun h ↦ Or.inr (h.elim (fun h5 ↦ Or.inl (hSub h5)) (fun h6 ↦ Or.inr (hSub h6))))⟩
  rw [Combinatorics.terminalMakerWins_def]
  refine Combinatorics.TerminalMakerWinsFrom.makerStep 1 (by decide) ?_
  refine Combinatorics.TerminalMakerWinsFrom.breakerStep ⟨2, by decide⟩ fun r hr ↦ ?_
  rw [← Combinatorics.terminalMakerWinsAnyPassFrom_canPass_false_iff]
  by_cases hr2 : r = 2
  · subst hr2
    exact (Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep 5 (by decide) <|
      tail_makerWinsAnyPassFrom_false_hit_empty (branchTailBoard 6) 𝒢₁ hUp₁ 4 6
        (by decide) (by decide) (by decide)
        ⟨by decide, by decide, Or.inl (by decide)⟩
        ⟨by decide, by decide, Or.inr (by decide)⟩).mono_family
      fun _ h ↦ by simp only [Set.mem_ofPred_eq] at h ⊢; exact Or.inl h
  · have h2Mem : (2 : Fin 7) ∈ branchTailBoard 6 \ ({1} ∪ insert r ∅) := by
      revert hr hr2; revert r; decide
    refine (Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep (ℱ := 𝒢₂) 2 h2Mem ?_).mono_family
      fun _ h ↦ by simp only [𝒢₂, Set.mem_ofPred_eq] at h ⊢; exact Or.inr h
    by_cases hr4 : r = 4
    · subst hr4
      exact tail_makerWinsAnyPassFrom_false_hit_empty (branchTailBoard 6) 𝒢₂ hUp₂ 5 6
        (by decide) (by decide) (by decide)
        ⟨by decide, by decide, Or.inr (Or.inl (by decide))⟩
        ⟨by decide, by decide, Or.inr (Or.inr (by decide))⟩
    · by_cases hr5 : r = 5
      · subst hr5
        exact tail_makerWinsAnyPassFrom_false_hit_empty (branchTailBoard 6) 𝒢₂ hUp₂ 4 6
          (by decide) (by decide) (by decide)
          ⟨by decide, by decide, Or.inl (by decide)⟩
          ⟨by decide, by decide, Or.inr (Or.inr (by decide))⟩
      · have h4Mem : (4 : Fin 7) ∈ branchTailBoard 6 \ (insert 2 {1} ∪ insert r ∅) := by
          revert hr hr2 hr4 hr5; revert r; decide
        have h5Mem : (5 : Fin 7) ∈ branchTailBoard 6 \ (insert 2 {1} ∪ insert r ∅) := by
          revert hr hr2 hr4 hr5; revert r; decide
        exact tail_makerWinsAnyPassFrom_false_hit_empty (branchTailBoard 6) 𝒢₂ hUp₂ 4 5
          (by decide) h4Mem h5Mem
          ⟨by decide, by decide, Or.inl (by decide)⟩
          ⟨by decide, by decide, Or.inr (Or.inl (by decide))⟩

private lemma tail_makerWinsAnyPassFrom_two_pairs_disjoint (d u a₁ a₂ b₁ b₂ : Fin 7)
    (hu : u ∈ branchTailBoard 6 \ (∅ ∪ {d}))
    (ha₁ : a₁ ∈ branchTailBoard 6 \ (insert u ∅ ∪ {d}))
    (ha₂ : a₂ ∈ branchTailBoard 6 \ (insert u ∅ ∪ {d}))
    (hb₁ : b₁ ∈ branchTailBoard 6 \ (insert u ∅ ∪ {d}))
    (hb₂ : b₂ ∈ branchTailBoard 6 \ (insert u ∅ ∪ {d}))
    (haa : a₁ ≠ a₂) (hbb : b₁ ≠ b₂)
    (hab11 : a₁ ≠ b₁) (hab12 : a₁ ≠ b₂) (hab21 : a₂ ≠ b₁) (hab22 : a₂ ≠ b₂) :
    Combinatorics.TerminalMakerWinsAnyPassFrom (branchTailBoard 6)
      {S | Disjoint S {d} ∧ u ∈ S ∧ (a₁ ∈ S ∨ a₂ ∈ S) ∧ (b₁ ∈ S ∨ b₂ ∈ S)}
      true true ∅ {d} := by
  let 𝒢 : Set (Finset (Fin 7)) :=
    {S | u ∈ S ∧ (a₁ ∈ S ∨ a₂ ∈ S) ∧ (b₁ ∈ S ∨ b₂ ∈ S)}
  have hUp : IsUpperSet 𝒢 := fun _ _ hSub ⟨hU, ha, hb⟩ ↦
    ⟨hSub hU,
     ha.elim (fun h ↦ Or.inl (hSub h)) (fun h ↦ Or.inr (hSub h)),
     hb.elim (fun h ↦ Or.inl (hSub h)) (fun h ↦ Or.inr (hSub h))⟩
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.notMem_empty, or_false, not_or] at hu ha₁ ha₂ hb₁ hb₂
  have hb₁' : b₁ ∈ branchTailBoard 6 \ (insert a₁ (insert u ∅) ∪ {d}) := by
    simp [Finset.mem_sdiff, hb₁, hab11.symm]
  have hb₂' : b₂ ∈ branchTailBoard 6 \ (insert a₁ (insert u ∅) ∪ {d}) := by
    simp [Finset.mem_sdiff, hb₂, hab12.symm]
  refine Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep u (by simp [Finset.mem_sdiff, hu]) ?_
  refine Combinatorics.TerminalMakerWinsAnyPassFrom.breakerCanPass
    ⟨a₁, by simp [Finset.mem_sdiff, ha₁]⟩ ?_ fun r hr ↦ ?_
  · exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep
      a₁ (by simp [Finset.mem_sdiff, ha₁]) <|
      tail_makerWinsAnyPassFrom_false_hit_pair (branchTailBoard 6) {d} 𝒢 hUp b₁ b₂ hbb hb₁' hb₂'
        (Finset.disjoint_singleton_right.mpr (by
          simp only [Finset.mem_insert, Finset.notMem_empty, not_or]
          exact ⟨Ne.symm ha₁.2.2, Ne.symm hu.2.2, not_false⟩))
        (Finset.Subset.refl _)
        ⟨by simp, Or.inl (by simp), Or.inl (by simp)⟩
        ⟨by simp, Or.inl (by simp), Or.inr (by simp)⟩
  · by_cases hra₁ : r = a₁
    · subst hra₁
      have ha₂r : a₂ ∈ branchTailBoard 6 \ (insert u ∅ ∪ insert r {d}) := by
        simp [Finset.mem_sdiff, ha₂, haa.symm]
      have hb₁r : b₁ ∈ branchTailBoard 6 \ (insert a₂ (insert u ∅) ∪ insert r {d}) := by
        simp [Finset.mem_sdiff, hb₁, hab21.symm, hab11.symm]
      have hb₂r : b₂ ∈ branchTailBoard 6 \ (insert a₂ (insert u ∅) ∪ insert r {d}) := by
        simp [Finset.mem_sdiff, hb₂, hab22.symm, hab12.symm]
      exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep a₂ ha₂r <|
        tail_makerWinsAnyPassFrom_false_hit_pair (branchTailBoard 6) {d} 𝒢 hUp b₁ b₂ hbb hb₁r hb₂r
          (Finset.disjoint_singleton_right.mpr (by
            simp only [Finset.mem_insert, Finset.notMem_empty, not_or]
            exact ⟨Ne.symm ha₂.2.2, Ne.symm hu.2.2, not_false⟩))
          (Finset.subset_insert r {d})
          ⟨by simp, Or.inr (by simp), Or.inl (by simp)⟩
          ⟨by simp, Or.inr (by simp), Or.inr (by simp)⟩
    · by_cases hra₂ : r = a₂
      · subst hra₂
        have ha₁r : a₁ ∈ branchTailBoard 6 \ (insert u ∅ ∪ insert r {d}) := by
          simp [Finset.mem_sdiff, ha₁, haa]
        have hb₁r : b₁ ∈ branchTailBoard 6 \ (insert a₁ (insert u ∅) ∪ insert r {d}) := by
          simp [Finset.mem_sdiff, hb₁, hab11.symm, hab21.symm]
        have hb₂r : b₂ ∈ branchTailBoard 6 \ (insert a₁ (insert u ∅) ∪ insert r {d}) := by
          simp [Finset.mem_sdiff, hb₂, hab12.symm, hab22.symm]
        exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep a₁ ha₁r <|
          tail_makerWinsAnyPassFrom_false_hit_pair (branchTailBoard 6) {d} 𝒢 hUp b₁ b₂ hbb hb₁r hb₂r
            (Finset.disjoint_singleton_right.mpr (by
              simp only [Finset.mem_insert, Finset.notMem_empty, not_or]
              exact ⟨Ne.symm ha₁.2.2, Ne.symm hu.2.2, not_false⟩))
            (Finset.subset_insert r {d})
            ⟨by simp, Or.inl (by simp), Or.inl (by simp)⟩
            ⟨by simp, Or.inl (by simp), Or.inr (by simp)⟩
      · by_cases hrb₁ : r = b₁
        · subst hrb₁
          have hb₂r : b₂ ∈ branchTailBoard 6 \ (insert u ∅ ∪ insert r {d}) := by
            simp [Finset.mem_sdiff, hb₂, hbb.symm]
          have ha₁r : a₁ ∈ branchTailBoard 6 \ (insert b₂ (insert u ∅) ∪ insert r {d}) := by
            simp [Finset.mem_sdiff, ha₁, hab12, hab11]
          have ha₂r : a₂ ∈ branchTailBoard 6 \ (insert b₂ (insert u ∅) ∪ insert r {d}) := by
            simp [Finset.mem_sdiff, ha₂, hab22, hab21]
          exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep b₂ hb₂r <|
            tail_makerWinsAnyPassFrom_false_hit_pair (branchTailBoard 6) {d} 𝒢 hUp
              a₁ a₂ haa ha₁r ha₂r
              (Finset.disjoint_singleton_right.mpr (by
                simp only [Finset.mem_insert, Finset.notMem_empty, not_or]
                exact ⟨Ne.symm hb₂.2.2, Ne.symm hu.2.2, not_false⟩))
              (Finset.subset_insert r {d})
              ⟨by simp, Or.inl (by simp), Or.inr (by simp)⟩
              ⟨by simp, Or.inr (by simp), Or.inr (by simp)⟩
        · have hb₁r : b₁ ∈ branchTailBoard 6 \ (insert u ∅ ∪ insert r {d}) := by
            simp [Finset.mem_sdiff, hb₁, Ne.symm hrb₁]
          have ha₁r : a₁ ∈ branchTailBoard 6 \ (insert b₁ (insert u ∅) ∪ insert r {d}) := by
            simp [Finset.mem_sdiff, ha₁, hab11, Ne.symm hra₁]
          have ha₂r : a₂ ∈ branchTailBoard 6 \ (insert b₁ (insert u ∅) ∪ insert r {d}) := by
            simp [Finset.mem_sdiff, ha₂, hab21, Ne.symm hra₂]
          exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep b₁ hb₁r <|
            tail_makerWinsAnyPassFrom_false_hit_pair (branchTailBoard 6) {d} 𝒢 hUp
              a₁ a₂ haa ha₁r ha₂r
              (Finset.disjoint_singleton_right.mpr (by
                simp only [Finset.mem_insert, Finset.notMem_empty, not_or]
                exact ⟨Ne.symm hb₁.2.2, Ne.symm hu.2.2, not_false⟩))
              (Finset.subset_insert r {d})
              ⟨by simp, Or.inl (by simp), Or.inl (by simp)⟩
              ⟨by simp, Or.inr (by simp), Or.inl (by simp)⟩

private lemma secondMakerWinsPass_branchTailBoard_six_case6 :
    Combinatorics.SecondTerminalMakerWinsPass (branchTailBoard 6) case6PassFamily := by
  have hUpPair : ∀ u v w : Fin 7, IsUpperSet
      {A : Finset (Fin 7) | u ∈ A ∧ (v ∈ A ∨ w ∈ A)} := fun u v w _ _ hSub ⟨hu, hvw⟩ ↦
    ⟨hSub hu, hvw.elim (fun h ↦ Or.inl (hSub h)) (fun h ↦ Or.inr (hSub h))⟩
  rw [Combinatorics.secondTerminalMakerWinsPass_nonempty_iff ⟨1, by decide⟩]
  intro r hr
  fin_cases r
  · exact absurd hr (by decide)
  · refine (Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep 3 (by decide) <|
      tail_makerWinsAnyPassFrom_false_hit_pair (branchTailBoard 6) {1} _ (hUpPair 3 4 6) 4 6
        (by decide) (by decide) (by decide) (by decide) (by decide)
        ⟨by decide, Or.inl (by decide)⟩ ⟨by decide, Or.inr (by decide)⟩).mono_family
      fun A hA ↦ by simp only [Set.mem_ofPred_eq] at hA ⊢; exact Or.inl ⟨hA.1, hA.2⟩
  · exact (tail_makerWinsAnyPassFrom_two_pairs_disjoint 2 5 1 3 4 6
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mono_family
      fun A hA ↦ by simp only [Set.mem_ofPred_eq] at hA ⊢; exact Or.inr (Or.inr (Or.inl hA.2))
  · refine (Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep 1 (by decide) <|
      tail_makerWinsAnyPassFrom_false_hit_pair (branchTailBoard 6) {3} _ (hUpPair 1 2 5) 2 5
        (by decide) (by decide) (by decide) (by decide) (by decide)
        ⟨by decide, Or.inl (by decide)⟩ ⟨by decide, Or.inr (by decide)⟩).mono_family
      fun A hA ↦ by simp only [Set.mem_ofPred_eq] at hA ⊢; exact Or.inr (Or.inl ⟨hA.1, hA.2⟩)
  · exact (tail_makerWinsAnyPassFrom_two_pairs_disjoint 4 6 1 3 2 5
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mono_family
      fun A hA ↦ by
        simp only [Set.mem_ofPred_eq] at hA ⊢
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hA))))
  · exact (tail_makerWinsAnyPassFrom_two_pairs_disjoint 5 2 4 6 1 3
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mono_family
      fun A hA ↦ by
        simp only [Set.mem_ofPred_eq] at hA ⊢
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hA.2))))
  · exact (tail_makerWinsAnyPassFrom_two_pairs_disjoint 6 4 1 3 2 5
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mono_family
      fun A hA ↦ by
        simp only [Set.mem_ofPred_eq] at hA ⊢
        exact Or.inr (Or.inr (Or.inr (Or.inl hA)))

/-- **Case 6** (`\label{Case:6}`, Section 3, pp. 8–9 of `arXiv:2403.18060v1`): a branch isomorphic
to `branchCase6Graph` ($P_7 = v_1 v_2 v_3 v v_4 v_5 v_6$ attached at central vertex `0`) yields
`c_g(G) ≤ c_g(G - S) + 3`. -/
theorem gameCordialityNumber_le_of_branch_case6 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v : V} {S : Finset V}
    (hBr : IsBranchAt G v S) (hCard : #S = 6)
    (e : G.induce ((insert v S : Finset V) : Set V) ≃g branchCase6Graph)
    (he0 : e ⟨v, Finset.mem_insert_self v S⟩ = 0) :
    gameCordialityNumber G ≤
      gameCordialityNumber (G.induce ((Finset.univ \ S : Finset V) : Set V)) + 3 := by
  let ℱ₀ : Set (Finset (Fin 7)) := case6WinFamily ∪ case6PassFamily
  refine gameCordialityNumber_le_of_branch_model hBr hCard ⟨3, rfl⟩ e he0 (ℱ₀ := ℱ₀) ?_ ?_ ?_
  · exact makerWins_branchTailBoard_six_case6.mono_family Set.subset_union_left
  · exact secondMakerWinsPass_branchTailBoard_six_case6.mono_family Set.subset_union_right
  · intro W hSub hWCard hMem
    rw [edgeBoundaryDiscrepancy_eq_natAbs_fin, edgeBoundaryDiscrepancy_eq_natAbs_fin]
    have hMemPow : W ∈ (branchTailBoard 6).powerset.filter (fun U ↦ #U = 3) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSub, hWCard⟩
    have hAll : ∀ U ∈ (branchTailBoard 6).powerset.filter (fun U ↦ #U = 3),
        (U ∈ case6WinFamily ∨ U ∈ case6PassFamily) →
          (2 * (#(branchCase6Graph.edgeBoundaryFinset U) : ℤ) -
            (#branchCase6Graph.edgeFinset : ℤ)).natAbs ≤ 3 ∧
          (2 * (#(branchCase6Graph.edgeBoundaryFinset (insert 0 U)) : ℤ) -
            (#branchCase6Graph.edgeFinset : ℤ)).natAbs ≤ 3 := by
      simp only [Set.mem_ofPred_eq, Finset.disjoint_singleton_right]
      decide
    exact hAll W hMemPow hMem

/-- **Case 7** (`\label{Case:7}`, Section 3, p. 10 of `arXiv:2403.18060v1`): a branch isomorphic to
`branchCase7Graph` (edges `0 - 1`, `1 - 2 - 3`, `1 - 4 - 5 - 6` attached at `0`) yields
`c_g(G) ≤ c_g(G - S) + 3`. -/
theorem gameCordialityNumber_le_of_branch_case7 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v : V} {S : Finset V}
    (hBr : IsBranchAt G v S) (hCard : #S = 6)
    (e : G.induce ((insert v S : Finset V) : Set V) ≃g branchCase7Graph)
    (he0 : e ⟨v, Finset.mem_insert_self v S⟩ = 0) :
    gameCordialityNumber G ≤
      gameCordialityNumber (G.induce ((Finset.univ \ S : Finset V) : Set V)) + 3 := by
  let σ : Fin 7 ≃ Fin 7 := Equiv.swap 1 3
  let ℱ₁ : Set (Finset (Fin 7)) :=
    {W | ((3 : Fin 7) ∈ W ∧ (5 : Fin 7) ∈ W ∧ ((4 : Fin 7) ∈ W ∨ (6 : Fin 7) ∈ W)) ∨
      ((3 : Fin 7) ∈ W ∧ (2 : Fin 7) ∈ W ∧
        ((4 : Fin 7) ∈ W ∨ (5 : Fin 7) ∈ W ∨ (6 : Fin 7) ∈ W))}
  let ℱ₂ : Set (Finset (Fin 7)) :=
    {W | (Disjoint W {3} ∧ (1 : Fin 7) ∈ W ∧ ((4 : Fin 7) ∈ W ∨ (6 : Fin 7) ∈ W)) ∨
      (Disjoint W {1} ∧ (3 : Fin 7) ∈ W ∧ ((2 : Fin 7) ∈ W ∨ (5 : Fin 7) ∈ W)) ∨
      ((5 : Fin 7) ∈ W ∧ ((3 : Fin 7) ∈ W ∨ (1 : Fin 7) ∈ W) ∧
        ((4 : Fin 7) ∈ W ∨ (6 : Fin 7) ∈ W)) ∨
      (Disjoint W {6} ∧ (4 : Fin 7) ∈ W ∧ ((3 : Fin 7) ∈ W ∨ (1 : Fin 7) ∈ W) ∧
        ((2 : Fin 7) ∈ W ∨ (5 : Fin 7) ∈ W)) ∨
      (Disjoint W {4} ∧ (6 : Fin 7) ∈ W ∧ ((3 : Fin 7) ∈ W ∨ (1 : Fin 7) ∈ W) ∧
        ((2 : Fin 7) ∈ W ∨ (5 : Fin 7) ∈ W)) ∨
      ((2 : Fin 7) ∈ W ∧ ((4 : Fin 7) ∈ W ∨ (6 : Fin 7) ∈ W) ∧
        ((3 : Fin 7) ∈ W ∨ (1 : Fin 7) ∈ W))}
  have hMapBoard : (branchTailBoard 6).map σ.toEmbedding = branchTailBoard 6 := by
    ext x; fin_cases x <;> decide
  have hmem : ∀ (W : Finset (Fin 7)) (a : Fin 7),
      σ a ∈ W.map σ.toEmbedding ↔ a ∈ W := fun W a ↦ by simp [σ]
  have hdisj : ∀ (W : Finset (Fin 7)) (a : Fin 7),
      Disjoint (W.map σ.toEmbedding) {σ a} ↔ Disjoint W {a} := fun W a ↦ by
    simp [Finset.disjoint_singleton_right]
  have hσ1 : σ 1 = 3 := by decide
  have hσ2 : σ 2 = 2 := by decide
  have hσ3 : σ 3 = 1 := by decide
  have hσ4 : σ 4 = 4 := by decide
  have hσ5 : σ 5 = 5 := by decide
  have hσ6 : σ 6 = 6 := by decide
  have hWin : Combinatorics.TerminalMakerWins (branchTailBoard 6) ℱ₁ := by
    rw [← hMapBoard]
    refine (Combinatorics.terminalMakerWins_map_iff (B := branchTailBoard 6) σ.toEmbedding
      (fun W _ ↦ ?_)).mpr makerWins_branchTailBoard_six_case6
    have hm1 : (3 : Fin 7) ∈ W.map σ.toEmbedding ↔ (1 : Fin 7) ∈ W := by simpa [hσ1] using hmem W 1
    have hm2 : (2 : Fin 7) ∈ W.map σ.toEmbedding ↔ (2 : Fin 7) ∈ W := by simpa [hσ2] using hmem W 2
    have hm4 : (4 : Fin 7) ∈ W.map σ.toEmbedding ↔ (4 : Fin 7) ∈ W := by simpa [hσ4] using hmem W 4
    have hm5 : (5 : Fin 7) ∈ W.map σ.toEmbedding ↔ (5 : Fin 7) ∈ W := by simpa [hσ5] using hmem W 5
    have hm6 : (6 : Fin 7) ∈ W.map σ.toEmbedding ↔ (6 : Fin 7) ∈ W := by simpa [hσ6] using hmem W 6
    simp only [ℱ₁, case6WinFamily, Set.mem_ofPred_eq, hm1, hm2, hm4, hm5, hm6]
  have hPass : Combinatorics.SecondTerminalMakerWinsPass (branchTailBoard 6) ℱ₂ := by
    rw [← hMapBoard]
    refine (Combinatorics.secondTerminalMakerWinsPass_map_iff (B := branchTailBoard 6) σ
      (fun W _ ↦ ?_)).mpr secondMakerWinsPass_branchTailBoard_six_case6
    have hm1 : (3 : Fin 7) ∈ W.map σ.toEmbedding ↔ (1 : Fin 7) ∈ W := by simpa [hσ1] using hmem W 1
    have hm2 : (2 : Fin 7) ∈ W.map σ.toEmbedding ↔ (2 : Fin 7) ∈ W := by simpa [hσ2] using hmem W 2
    have hm3 : (1 : Fin 7) ∈ W.map σ.toEmbedding ↔ (3 : Fin 7) ∈ W := by simpa [hσ3] using hmem W 3
    have hm4 : (4 : Fin 7) ∈ W.map σ.toEmbedding ↔ (4 : Fin 7) ∈ W := by simpa [hσ4] using hmem W 4
    have hm5 : (5 : Fin 7) ∈ W.map σ.toEmbedding ↔ (5 : Fin 7) ∈ W := by simpa [hσ5] using hmem W 5
    have hm6 : (6 : Fin 7) ∈ W.map σ.toEmbedding ↔ (6 : Fin 7) ∈ W := by simpa [hσ6] using hmem W 6
    have hd1 : Disjoint (W.map σ.toEmbedding) {3} ↔ Disjoint W {1} := by simpa [hσ1] using hdisj W 1
    have hd3 : Disjoint (W.map σ.toEmbedding) {1} ↔ Disjoint W {3} := by simpa [hσ3] using hdisj W 3
    have hd4 : Disjoint (W.map σ.toEmbedding) {4} ↔ Disjoint W {4} := by simpa [hσ4] using hdisj W 4
    have hd6 : Disjoint (W.map σ.toEmbedding) {6} ↔ Disjoint W {6} := by simpa [hσ6] using hdisj W 6
    simp only [ℱ₂, case6PassFamily, Set.mem_ofPred_eq, hm1, hm2, hm3, hm4, hm5, hm6,
      hd1, hd3, hd4, hd6]
  let ℱ₀ : Set (Finset (Fin 7)) := ℱ₁ ∪ ℱ₂
  refine gameCordialityNumber_le_of_branch_model hBr hCard ⟨3, rfl⟩ e he0 (ℱ₀ := ℱ₀)
    (hWin.mono_family Set.subset_union_left)
    (hPass.mono_family Set.subset_union_right) ?_
  intro W hSub hWCard hMem
  rw [edgeBoundaryDiscrepancy_eq_natAbs_fin, edgeBoundaryDiscrepancy_eq_natAbs_fin]
  have hMemPow : W ∈ (branchTailBoard 6).powerset.filter (fun U ↦ #U = 3) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSub, hWCard⟩
  have hAll : ∀ U ∈ (branchTailBoard 6).powerset.filter (fun U ↦ #U = 3),
      (U ∈ ℱ₁ ∨ U ∈ ℱ₂) →
        (2 * (#(branchCase7Graph.edgeBoundaryFinset U) : ℤ) -
          (#branchCase7Graph.edgeFinset : ℤ)).natAbs ≤ 3 ∧
        (2 * (#(branchCase7Graph.edgeBoundaryFinset (insert 0 U)) : ℤ) -
          (#branchCase7Graph.edgeFinset : ℤ)).natAbs ≤ 3 := by
    simp only [ℱ₁, ℱ₂, Set.mem_ofPred_eq, Finset.disjoint_singleton_right]
    decide
  exact hAll W hMemPow hMem

end Cases

end Papers.arxiv_2403_18060
