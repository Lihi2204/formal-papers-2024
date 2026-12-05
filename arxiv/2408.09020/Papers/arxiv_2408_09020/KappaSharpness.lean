/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Camino Balbuena, Peter Dankelmann, "On the
   Edge-Connectivity of the Square of a Graph", arXiv:2408.09020,
   https://arxiv.org/abs/2408.09020. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09020.KappaBound

import Mathlib.Tactic.FinCases

/-!
# Sharpness Constructions (`arXiv:2408.09020`)

Sharpness constructions in Camino Balbuena and Peter Dankelmann, *"On the Edge-Connectivity of
the Square of a Graph"* (`arXiv:2408.09020`, `main.tex` L422–645) under standard Lean axioms:
not-complete square lower bound sharpness (`coroSharp*`, `coro_not_complete_sharp`) and the
even/odd `κ`-connectivity square lower bound sharpness graphs (`evenKappaSharpGraph`,
`oddKappaSharpGraph`).

## Source correspondence

`main.tex`: `\label{coro:bound-in-terms-of-kappa}` &
`\label{fig:graph-G4}` (L426, L435–530: `evenKappaSharpGraph*`,
`coro_bound_in_terms_of_kappa_sharp_even`); odd `κ` & `\label{fig:graph-G5}` (L533–623:
`oddKappaSharpGraph*`); not-complete square lower bound sharpness (L642–645: `coroSharp*`,
`coro_not_complete_sharp`).

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2408_09020

private lemma degree_eq_of_eq {V : Type*} {G H : SimpleGraph V} {x : V}
    {iG : Fintype ↑(G.neighborSet x)} [iH : Fintype ↑(H.neighborSet x)] (h : G = H) :
    @SimpleGraph.degree V G x iG = @SimpleGraph.degree V H x iH := by
  subst h; congr; exact Subsingleton.elim _ _

private lemma minDegree_eq_of_eq {V : Type*} [Fintype V] {G H : SimpleGraph V}
    {iG : DecidableRel G.Adj} [iH : DecidableRel H.Adj] (h : G = H) :
    @SimpleGraph.minDegree V G _ iG = @SimpleGraph.minDegree V H _ iH := by subst h; congr

private lemma card_edgeBoundaryFinset_eq_of_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} {iG : DecidableRel G.Adj} [iH : DecidableRel H.Adj] (h : G = H)
    (L : Finset V) : (@SimpleGraph.edgeBoundaryFinset V G _ _ iG L).card =
      (@SimpleGraph.edgeBoundaryFinset V H _ _ iH L).card := by subst h; congr

private lemma edgeConnectivity_le_card_edgeBoundaryFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L : Finset V} (hL : L.Nonempty) (hLc : Lᶜ.Nonempty) :
    G.edgeConnectivity ≤ ((G.edgeBoundaryFinset L).card : ℕ∞) := by
  by_contra hgt; rw [not_le] at hgt
  exact Nat.not_succ_le_self _ ((SimpleGraph.isEdgeConnected_iff_le_edgeConnectivity.mpr
    (by push_cast; exact Order.add_one_le_of_lt hgt)).le_card_edgeBoundaryFinset hL hLc)

/-! ### 1. Not-Complete Square Lower Bound Sharpness (`K_1 + K_δ + K_1 + K_δ`) -/

section CorollaryTwoSharpness

/-- Block-size sequence `![1, d, 1, d]` for `K_1 + K_d + K_1 + K_d` (`main.tex` L643). -/
def coroSharpSeq (d : ℕ) : Fin 4 → ℕ := ![1, d, 1, d]

/-- Definitional unfolding of `coroSharpSeq`. -/
theorem coroSharpSeq_def (d : ℕ) : coroSharpSeq d = ![1, d, 1, d] := by rfl

/-- Entrywise evaluation of `coroSharpSeq`. -/
@[simp, grind =] theorem coroSharpSeq_apply (d : ℕ) (i : Fin 4) :
    coroSharpSeq d i = ![1, d, 1, d] i := by rfl

/-- All blocks of `coroSharpSeq d` are positive whenever `1 ≤ d`. -/
theorem coroSharpSeq_pos (d : ℕ) (hd : 1 ≤ d) (i : Fin 4) : 0 < coroSharpSeq d i := by
  fin_cases i <;> simp <;> omega

/-- Sharpness graph `K_1 + K_d + K_1 + K_d` for the not-complete square lower bound
(`main.tex` L643). -/
def coroSharpGraph (d : ℕ) : SimpleGraph (Σ i : Fin 4, Fin (coroSharpSeq d i)) :=
  cliqueSeq (coroSharpSeq d)

/-- Definitional unfolding of `coroSharpGraph`. -/
theorem coroSharpGraph_def (d : ℕ) : coroSharpGraph d = cliqueSeq (coroSharpSeq d) := by rfl

/-- Adjacency characterization in `coroSharpGraph d`. -/
@[simp, grind =] theorem coroSharpGraph_adj (d : ℕ) (x y : Σ i : Fin 4, Fin (coroSharpSeq d i)) :
    (coroSharpGraph d).Adj x y ↔ (cliqueSeq (coroSharpSeq d)).Adj x y := Iff.rfl

/-- Decidable adjacency for `coroSharpGraph d`. -/
instance instDecidableRelCoroSharpGraphAdj (d : ℕ) : DecidableRel (coroSharpGraph d).Adj :=
  fun x y ↦ decidable_of_iff _ (coroSharpGraph_adj d x y).symm

/-- Decidable adjacency for `(coroSharpGraph d).graphPower 2`. -/
instance instDecidableRelCoroSharpGraphSquareAdj (d : ℕ) :
    DecidableRel ((coroSharpGraph d).graphPower 2).Adj := fun x y ↦ decidable_of_iff
  (x ≠ y ∧ ((coroSharpGraph d).Adj x y ∨ ∃ w : Σ i : Fin 4, Fin (coroSharpSeq d i),
    (coroSharpGraph d).Adj x w ∧ (coroSharpGraph d).Adj w y)) graphPower_two_adj_iff.symm

/-- `coroSharpGraph d` is connected for all `1 ≤ d`. -/
theorem coroSharpGraph_connected (d : ℕ) (hd : 1 ≤ d) : (coroSharpGraph d).Connected :=
  cliqueSeq_connected (by decide) (coroSharpSeq_pos d hd)

/-- `coroSharpGraph d` is not complete for `1 ≤ d`. -/
theorem coroSharpGraph_not_top (d : ℕ) (hd : 1 ≤ d) : coroSharpGraph d ≠ ⊤ := fun heq ↦ by
  have h : (⊤ : SimpleGraph (Σ i : Fin 4, Fin (coroSharpSeq d i))).Adj
      ⟨0, ⟨0, coroSharpSeq_pos d hd 0⟩⟩ ⟨2, ⟨0, coroSharpSeq_pos d hd 2⟩⟩ := by simp
  rw [← heq, coroSharpGraph_adj, cliqueSeq_adj] at h; simp at h

/-- Minimum degree of `coroSharpGraph d` is `d` for `1 ≤ d` (`main.tex` L643). -/
theorem coroSharpGraph_minDegree (d : ℕ) (hd : 1 ≤ d) [DecidableRel (coroSharpGraph d).Adj] :
    (coroSharpGraph d).minDegree = d := by
  have hpos := coroSharpSeq_pos d hd
  have : Nonempty (Σ i : Fin 4, Fin (coroSharpSeq d i)) := ⟨⟨0, ⟨0, hpos 0⟩⟩⟩
  refine le_antisymm (le_trans (SimpleGraph.minDegree_le_degree _ ⟨0, ⟨0, hpos 0⟩⟩)
    (by rw [degree_eq_of_eq (coroSharpGraph_def d), cliqueSeq_degree]; simp))
    (SimpleGraph.le_minDegree_of_forall_le_degree _ _ fun ⟨i, _⟩ ↦ by
      rw [degree_eq_of_eq (coroSharpGraph_def d), cliqueSeq_degree]
      fin_cases i <;> simp only [coroSharpSeq_apply] <;> dsimp <;> omega)

/-- Minimum degree of `(coroSharpGraph d).graphPower 2` is `d + 1` (`main.tex` L644). -/
theorem coroSharpGraph_square_minDegree (d : ℕ) (hd : 1 ≤ d)
    [DecidableRel ((coroSharpGraph d).graphPower 2).Adj] :
    ((coroSharpGraph d).graphPower 2).minDegree = d + 1 := by
  have hpos := coroSharpSeq_pos d hd
  have : Nonempty (Σ i : Fin 4, Fin (coroSharpSeq d i)) := ⟨⟨0, ⟨0, hpos 0⟩⟩⟩
  have hsq := congrArg (·.graphPower 2) (coroSharpGraph_def d)
  refine le_antisymm (le_trans (SimpleGraph.minDegree_le_degree _ ⟨0, ⟨0, hpos 0⟩⟩)
    (by rw [degree_eq_of_eq hsq, cliqueSeq_graphPower_two_degree hpos]; simp))
    (SimpleGraph.le_minDegree_of_forall_le_degree _ _ fun ⟨i, _⟩ ↦ by
      rw [degree_eq_of_eq hsq, cliqueSeq_graphPower_two_degree hpos]
      fin_cases i <;> simp only [coroSharpSeq_apply] <;> dsimp <;> omega)

/-- Edge-connectivity of `(coroSharpGraph d).graphPower 2` is `d + 1` (`main.tex` L644). -/
theorem coroSharpGraph_square_edgeConnectivity (d : ℕ) (hd : 1 ≤ d) :
    ((coroSharpGraph d).graphPower 2).edgeConnectivity = ((d + 1 : ℕ) : ℕ∞) := by
  have hpos := coroSharpSeq_pos d hd
  have : Nontrivial (Σ i : Fin 4, Fin (coroSharpSeq d i)) :=
    ⟨⟨⟨0, ⟨0, hpos 0⟩⟩, ⟨2, ⟨0, hpos 2⟩⟩, by simp⟩⟩
  have hge := coro_not_complete_square_edgeConnectivity_ge
    (coroSharpGraph_connected d hd) (coroSharpGraph_not_top d hd)
  have hle := SimpleGraph.edgeConnectivity_le_minDegree (G := (coroSharpGraph d).graphPower 2)
  rw [coroSharpGraph_minDegree d hd] at hge; rw [coroSharpGraph_square_minDegree d hd] at hle
  exact le_antisymm hle hge

/-- **Sharpness of the not-complete square lower bound (`main.tex` L629–645)**: for `1 ≤ d`,
there exists a finite connected non-complete `G` with `δ(G) = d`, `δ(G²) = d + 1`, and
`λ(G²) = d + 1`. -/
theorem coro_not_complete_sharp (d : ℕ) (hd : 1 ≤ d) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (_ : DecidableRel (G.graphPower 2).Adj), G.Connected ∧ G ≠ ⊤ ∧ G.minDegree = d ∧
      (G.graphPower 2).minDegree = d + 1 ∧
      (G.graphPower 2).edgeConnectivity = ((d + 1 : ℕ) : ℕ∞) :=
  ⟨_, inferInstance, coroSharpGraph d, inferInstance, inferInstance, coroSharpGraph_connected d hd,
    coroSharpGraph_not_top d hd, coroSharpGraph_minDegree d hd,
    coroSharpGraph_square_minDegree d hd, coroSharpGraph_square_edgeConnectivity d hd⟩

end CorollaryTwoSharpness

/-! ### 2. Six-Block Sharpness Construction `G(κ)` for `κ`-Connectivity Bound -/

section KappaSharpConstruction

/-- Vertex set `V⁰ ⊕ (V¹ ∪ V² ∪ V³ ∪ V⁴) ⊕ V⁵` for the 6-block graph `G(κ)`. -/
abbrev KappaSharpVert (κ : ℕ) : Type := Fin (2 * κ ^ 2) ⊕ (Fin 4 × Fin κ) ⊕ Fin (2 * κ ^ 2)

/-- Six-block graph `G(κ)` parameterized by `missing` on `V¹..V⁴` and diagonal flag `addDiag`
(`main.tex` L436–446, L535–547). -/
def kappaSharpGraph (κ : ℕ) (missing : Fin κ → Fin κ → Bool) (addDiag : Bool) :
    SimpleGraph (KappaSharpVert κ) where
  Adj x y := match x, y with
    | .inl a, .inl b | .inr (.inr a), .inr (.inr b) => a ≠ b
    | .inl _, .inr (.inl (i, _)) | .inr (.inl (i, _)), .inl _ => i = 0
    | .inr (.inr _), .inr (.inl (i, _)) | .inr (.inl (i, _)), .inr (.inr _) => i = 3
    | .inr (.inl (i, u)), .inr (.inl (j, v)) =>
      (i = j ∧ u ≠ v ∧ (missing u v || missing v u) = false) ∨
      (i.1 + 1 = j.1 ∧ (u = v ∨ addDiag = true ∧ ((i = 0 ∧ j = 1 ∧ u.1 + 1 = κ ∧ v.1 + 2 = κ) ∨
        (i = 2 ∧ j = 3 ∧ u.1 + 2 = κ ∧ v.1 + 1 = κ)))) ∨
      (j.1 + 1 = i.1 ∧ (u = v ∨ addDiag = true ∧ ((j = 0 ∧ i = 1 ∧ v.1 + 1 = κ ∧ u.1 + 2 = κ) ∨
        (j = 2 ∧ i = 3 ∧ v.1 + 2 = κ ∧ u.1 + 1 = κ))))
    | _, _ => False
  symm := ⟨fun x y h ↦ by
    rcases x with a | ⟨i, u⟩ | a <;> rcases y with b | ⟨j, v⟩ | b <;> dsimp only at h ⊢
    all_goals try first | exact h | exact h.symm
    rcases h with ⟨rfl, hne, hm⟩ | ⟨hij, h⟩ | ⟨hji, h⟩
    · exact Or.inl ⟨rfl, hne.symm, by simpa [Bool.or_comm] using hm⟩
    · exact Or.inr (Or.inr ⟨hij, h.imp Eq.symm id⟩)
    · exact Or.inr (Or.inl ⟨hji, h.imp Eq.symm id⟩)⟩
  loopless := ⟨fun x h ↦ by
    rcases x with a | ⟨i, u⟩ | a <;> dsimp only at h
    · exact h rfl
    · rcases h with ⟨_, hne, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> [exact hne rfl; omega; omega]
    · exact h rfl⟩

/-- Definitional unfolding of `kappaSharpGraph`. -/
theorem kappaSharpGraph_def (κ : ℕ) (missing : Fin κ → Fin κ → Bool) (addDiag : Bool) :
    (kappaSharpGraph κ missing addDiag).Adj = fun x y ↦ match x, y with
      | .inl a, .inl b | .inr (.inr a), .inr (.inr b) => a ≠ b
      | .inl _, .inr (.inl (i, _)) | .inr (.inl (i, _)), .inl _ => i = 0
      | .inr (.inr _), .inr (.inl (i, _)) | .inr (.inl (i, _)), .inr (.inr _) => i = 3
      | .inr (.inl (i, u)), .inr (.inl (j, v)) =>
        (i = j ∧ u ≠ v ∧ (missing u v || missing v u) = false) ∨
        (i.1 + 1 = j.1 ∧ (u = v ∨ addDiag = true ∧ ((i = 0 ∧ j = 1 ∧ u.1 + 1 = κ ∧ v.1 + 2 = κ) ∨
          (i = 2 ∧ j = 3 ∧ u.1 + 2 = κ ∧ v.1 + 1 = κ)))) ∨
        (j.1 + 1 = i.1 ∧ (u = v ∨ addDiag = true ∧ ((j = 0 ∧ i = 1 ∧ v.1 + 1 = κ ∧ u.1 + 2 = κ) ∨
          (j = 2 ∧ i = 3 ∧ v.1 + 2 = κ ∧ u.1 + 1 = κ))))
      | _, _ => False := by rfl

section AdjSimp
variable {κ : ℕ} {m : Fin κ → Fin κ → Bool} {d : Bool}
@[simp] theorem kappaSharpGraph_adj_inl_inl (a b : Fin (2 * κ ^ 2)) :
    (kappaSharpGraph κ m d).Adj (Sum.inl a) (Sum.inl b) ↔ a ≠ b := Iff.rfl
@[simp] theorem kappaSharpGraph_adj_inl_mid (a : Fin (2 * κ ^ 2)) (i : Fin 4) (u : Fin κ) :
    (kappaSharpGraph κ m d).Adj (Sum.inl a) (Sum.inr (Sum.inl (i, u))) ↔ i = 0 := Iff.rfl
@[simp] theorem kappaSharpGraph_adj_mid_inl (i : Fin 4) (u : Fin κ) (a : Fin (2 * κ ^ 2)) :
    (kappaSharpGraph κ m d).Adj (Sum.inr (Sum.inl (i, u))) (Sum.inl a) ↔ i = 0 := Iff.rfl
@[simp] theorem kappaSharpGraph_adj_inl_inr (a b : Fin (2 * κ ^ 2)) :
    (kappaSharpGraph κ m d).Adj (Sum.inl a) (Sum.inr (Sum.inr b)) ↔ False := Iff.rfl
@[simp] theorem kappaSharpGraph_adj_inr_inl (a b : Fin (2 * κ ^ 2)) :
    (kappaSharpGraph κ m d).Adj (Sum.inr (Sum.inr a)) (Sum.inl b) ↔ False := Iff.rfl
@[simp] theorem kappaSharpGraph_adj_inr_inr (a b : Fin (2 * κ ^ 2)) :
    (kappaSharpGraph κ m d).Adj (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inr b)) ↔ a ≠ b := Iff.rfl
@[simp] theorem kappaSharpGraph_adj_inr_mid (a : Fin (2 * κ ^ 2)) (i : Fin 4) (u : Fin κ) :
    (kappaSharpGraph κ m d).Adj (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inl (i, u))) ↔ i = 3 := Iff.rfl
@[simp] theorem kappaSharpGraph_adj_mid_inr (i : Fin 4) (u : Fin κ) (a : Fin (2 * κ ^ 2)) :
    (kappaSharpGraph κ m d).Adj (Sum.inr (Sum.inl (i, u))) (Sum.inr (Sum.inr a)) ↔ i = 3 := Iff.rfl
end AdjSimp

@[simp] theorem kappaSharpGraph_adj_mid_mid (κ : ℕ) (m : Fin κ → Fin κ → Bool) (d : Bool)
    (i j : Fin 4) (u v : Fin κ) :
    (kappaSharpGraph κ m d).Adj (Sum.inr (Sum.inl (i, u))) (Sum.inr (Sum.inl (j, v))) ↔
      (i = j ∧ u ≠ v ∧ (m u v || m v u) = false) ∨
      (i.1 + 1 = j.1 ∧ (u = v ∨ d = true ∧ ((i = 0 ∧ j = 1 ∧ u.1 + 1 = κ ∧ v.1 + 2 = κ) ∨
        (i = 2 ∧ j = 3 ∧ u.1 + 2 = κ ∧ v.1 + 1 = κ)))) ∨
      (j.1 + 1 = i.1 ∧ (u = v ∨ d = true ∧ ((j = 0 ∧ i = 1 ∧ v.1 + 1 = κ ∧ u.1 + 2 = κ) ∨
        (j = 2 ∧ i = 3 ∧ v.1 + 2 = κ ∧ u.1 + 1 = κ)))) := Iff.rfl

/-- Decidable adjacency for `kappaSharpGraph`. -/
instance instDecidableRelKappaSharpGraphAdj (κ : ℕ) (m : Fin κ → Fin κ → Bool) (d : Bool) :
    DecidableRel (kappaSharpGraph κ m d).Adj := fun x y ↦ by
  rcases x with a | ⟨i, u⟩ | a <;> rcases y with b | ⟨j, v⟩ | b <;> first
    | exact decidable_of_iff (a ≠ b) (kappaSharpGraph_adj_inl_inl a b).symm
    | exact decidable_of_iff (j = 0) (kappaSharpGraph_adj_inl_mid a j v).symm
    | exact decidable_of_iff False (kappaSharpGraph_adj_inl_inr a b).symm
    | exact decidable_of_iff (i = 0) (kappaSharpGraph_adj_mid_inl i u b).symm
    | exact decidable_of_iff _ (kappaSharpGraph_adj_mid_mid κ m d i j u v).symm
    | exact decidable_of_iff (i = 3) (kappaSharpGraph_adj_mid_inr i u b).symm
    | exact decidable_of_iff False (kappaSharpGraph_adj_inr_inl a b).symm
    | exact decidable_of_iff (j = 3) (kappaSharpGraph_adj_inr_mid a j v).symm
    | exact decidable_of_iff (a ≠ b) (kappaSharpGraph_adj_inr_inr a b).symm

/-- Decidable adjacency for `(kappaSharpGraph κ m d).graphPower 2`. -/
instance instDecidableRelKappaSharpGraphSquareAdj (κ : ℕ) (m : Fin κ → Fin κ → Bool)
    (d : Bool) : DecidableRel ((kappaSharpGraph κ m d).graphPower 2).Adj := fun x y ↦
  decidable_of_iff (x ≠ y ∧ ((kappaSharpGraph κ m d).Adj x y ∨ ∃ w : KappaSharpVert κ,
    (kappaSharpGraph κ m d).Adj x w ∧ (kappaSharpGraph κ m d).Adj w y))
    graphPower_two_adj_iff.symm

/-- Perfect matching `M = {u_1 u_2, ..., u_{κ-1} u_κ}` removed from `K_κ` for even `κ`. -/
def evenMissing {κ : ℕ} (r s : Fin κ) : Bool := decide (r.1 / 2 = s.1 / 2 ∧ r ≠ s)

/-- Definitional unfolding of `evenMissing`. -/
theorem evenMissing_def (κ : ℕ) :
    @evenMissing κ = fun r s ↦ decide (r.1 / 2 = s.1 / 2 ∧ r ≠ s) := by rfl

/-- Evaluation of `evenMissing`. -/
@[simp, grind =] theorem evenMissing_apply {κ : ℕ} (r s : Fin κ) :
    evenMissing r s = decide (r.1 / 2 = s.1 / 2 ∧ r ≠ s) := by rfl

/-- Minimum edge-cover `M_0` removed from `K_κ` for odd `κ` (`main.tex` L535–538). -/
def oddMissing (κ : ℕ) (r s : Fin κ) : Bool :=
  decide (r.1 / 2 = s.1 / 2 ∧ r ≠ s) || decide (r.1 + 2 = κ ∧ s.1 + 1 = κ)

/-- Definitional unfolding of `oddMissing`. -/
theorem oddMissing_def (κ : ℕ) : oddMissing κ = fun r s ↦
    decide (r.1 / 2 = s.1 / 2 ∧ r ≠ s) || decide (r.1 + 2 = κ ∧ s.1 + 1 = κ) := by rfl

/-- Evaluation of `oddMissing`. -/
@[simp, grind =] theorem oddMissing_apply (κ : ℕ) (r s : Fin κ) : oddMissing κ r s =
    (decide (r.1 / 2 = s.1 / 2 ∧ r ≠ s) || decide (r.1 + 2 = κ ∧ s.1 + 1 = κ)) := by rfl

/-- Sharpness graph `G(κ)` for even `κ ≥ 2` (`main.tex` L436–446, `fig:graph-G4`). -/
def evenKappaSharpGraph (κ : ℕ) : SimpleGraph (KappaSharpVert κ) :=
  kappaSharpGraph κ evenMissing false

/-- Definitional unfolding of `evenKappaSharpGraph`. -/
theorem evenKappaSharpGraph_def (κ : ℕ) :
    evenKappaSharpGraph κ = kappaSharpGraph κ evenMissing false := by rfl

/-- Adjacency characterization in `evenKappaSharpGraph κ`. -/
@[simp, grind =] theorem evenKappaSharpGraph_adj (κ : ℕ) (x y : KappaSharpVert κ) :
    (evenKappaSharpGraph κ).Adj x y ↔ (kappaSharpGraph κ evenMissing false).Adj x y := Iff.rfl

/-- Decidable adjacency for `evenKappaSharpGraph κ`. -/
instance instDecidableRelEvenKappaSharpGraphAdj (κ : ℕ) :
    DecidableRel (evenKappaSharpGraph κ).Adj :=
  fun x y ↦ decidable_of_iff _ (evenKappaSharpGraph_adj κ x y).symm

/-- Decidable adjacency for `(evenKappaSharpGraph κ).graphPower 2`. -/
instance instDecidableRelEvenKappaSharpGraphSquareAdj (κ : ℕ) :
    DecidableRel ((evenKappaSharpGraph κ).graphPower 2).Adj := fun x y ↦ decidable_of_iff
  (x ≠ y ∧ ((evenKappaSharpGraph κ).Adj x y ∨ ∃ w : KappaSharpVert κ,
    (evenKappaSharpGraph κ).Adj x w ∧ (evenKappaSharpGraph κ).Adj w y))
  graphPower_two_adj_iff.symm

/-- Sharpness graph `G(κ)` for odd `κ ≥ 3` (`main.tex` L535–547, `fig:graph-G5`). -/
def oddKappaSharpGraph (κ : ℕ) : SimpleGraph (KappaSharpVert κ) :=
  kappaSharpGraph κ (oddMissing κ) true

/-- Definitional unfolding of `oddKappaSharpGraph`. -/
theorem oddKappaSharpGraph_def (κ : ℕ) :
    oddKappaSharpGraph κ = kappaSharpGraph κ (oddMissing κ) true := by rfl

/-- Adjacency characterization in `oddKappaSharpGraph κ`. -/
@[simp, grind =] theorem oddKappaSharpGraph_adj (κ : ℕ) (x y : KappaSharpVert κ) :
    (oddKappaSharpGraph κ).Adj x y ↔ (kappaSharpGraph κ (oddMissing κ) true).Adj x y := Iff.rfl

/-- Decidable adjacency for `oddKappaSharpGraph κ`. -/
instance instDecidableRelOddKappaSharpGraphAdj (κ : ℕ) :
    DecidableRel (oddKappaSharpGraph κ).Adj :=
  fun x y ↦ decidable_of_iff _ (oddKappaSharpGraph_adj κ x y).symm

/-- Decidable adjacency for `(oddKappaSharpGraph κ).graphPower 2`. -/
instance instDecidableRelOddKappaSharpGraphSquareAdj (κ : ℕ) :
    DecidableRel ((oddKappaSharpGraph κ).graphPower 2).Adj := fun x y ↦ decidable_of_iff
  (x ≠ y ∧ ((oddKappaSharpGraph κ).Adj x y ∨ ∃ w : KappaSharpVert κ,
    (oddKappaSharpGraph κ).Adj x w ∧ (oddKappaSharpGraph κ).Adj w y))
  graphPower_two_adj_iff.symm

/-- Left half `V⁰ ∪ V¹ ∪ V²` of `KappaSharpVert κ` (`main.tex` L450). -/
def kappaSharpLeft (κ : ℕ) : Finset (KappaSharpVert κ) := Finset.univ.filter fun x ↦ (match x with
  | .inl _ => true | .inr (.inl (i, _)) => decide (i.1 < 2)
  | .inr (.inr _) => false : Bool) = true

/-- Definitional unfolding of `kappaSharpLeft`. -/
theorem kappaSharpLeft_def (κ : ℕ) : kappaSharpLeft κ = Finset.univ.filter fun x ↦ (match x with
  | .inl _ => true | .inr (.inl (i, _)) => decide (i.1 < 2)
  | .inr (.inr _) => false : Bool) = true := by rfl

/-- Membership characterization in `kappaSharpLeft κ`. -/
@[simp, grind =] theorem mem_kappaSharpLeft {κ : ℕ} (x : KappaSharpVert κ) :
    x ∈ kappaSharpLeft κ ↔ match x with
      | .inl _ => True | .inr (.inl (i, _)) => i.1 < 2 | .inr (.inr _) => False := by
  rcases x with a | ⟨i, r⟩ | b <;> [simp [kappaSharpLeft_def];
    (fin_cases i <;> simp [kappaSharpLeft_def]); simp [kappaSharpLeft_def]]

/-! ### 3. Symmetry, Minimum Square Degree, and `κ`-Vertex-Connectivity -/

private def flipVert (κ : ℕ) : KappaSharpVert κ → KappaSharpVert κ
  | .inl a => .inr (.inr a) | .inr (.inl (i, u)) => .inr (.inl (Fin.rev i, u))
  | .inr (.inr b) => .inl b

@[simp] private lemma flipVert_flipVert (κ : ℕ) (x : KappaSharpVert κ) :
    flipVert κ (flipVert κ x) = x := by rcases x with a | ⟨i, u⟩ | b <;> simp [flipVert]

private lemma flipVert_mem_kappaSharpLeft_iff {κ : ℕ} (x : KappaSharpVert κ) :
    flipVert κ x ∈ kappaSharpLeft κ ↔ x ∉ kappaSharpLeft κ := by
  rcases x with a | ⟨i, r⟩ | b <;> [simp [flipVert];
    (fin_cases i <;> simp [flipVert, Fin.rev]); simp [flipVert]]

private def kappaSharpFlip (κ : ℕ) (m : Fin κ → Fin κ → Bool) (d : Bool) :
    kappaSharpGraph κ m d ≃g kappaSharpGraph κ m d where
  toFun := flipVert κ; invFun := flipVert κ
  left_inv := flipVert_flipVert κ; right_inv := flipVert_flipVert κ
  map_rel_iff' {x y} := by
    rcases x with a | ⟨i, u⟩ | a <;> rcases y with b | ⟨j, v⟩ | b <;> first
      | (simp [flipVert]; done) | (fin_cases i <;> simp [flipVert]; done)
      | (fin_cases j <;> simp [flipVert]; done)
      | (simp only [kappaSharpGraph_adj_mid_mid];
         fin_cases i <;> fin_cases j <;> simp [flipVert, or_comm, and_comm])

private lemma exists_disjoint_of_card_lt {α β : Type*} {T : Finset α} {B : α → Finset β}
    {F : Finset β} (hdisj : ∀ ⦃a b⦄, a ≠ b → Disjoint (B a) (B b)) (hcard : F.card < T.card) :
    ∃ t ∈ T, Disjoint (B t) F := by
  classical
  by_contra hnone; push Not at hnone
  have hne : ∀ t ∈ T, (B t ∩ F).Nonempty :=
    fun t ht ↦ not_disjoint_iff_nonempty_inter.mp (hnone t ht)
  let pick : T → F := fun t ↦ ⟨(hne t.1 t.2).choose, (mem_inter.mp (hne t.1 t.2).choose_spec).2⟩
  have hle := Fintype.card_le_of_injective pick fun t₁ t₂ h ↦ by
    by_contra hne_t
    have hv : (hne t₁.1 t₁.2).choose = (hne t₂.1 t₂.2).choose := congrArg Subtype.val h
    exact disjoint_left.mp (hdisj fun e ↦ hne_t (Subtype.ext e))
      (mem_inter.mp (hne t₁.1 t₁.2).choose_spec).1
      (hv ▸ (mem_inter.mp (hne t₂.1 t₂.2).choose_spec).1)
  simp only [Fintype.card_coe] at hle; omega

private lemma exists_notMem_of_inj {n : ℕ} {α : Type*} (F : Finset α) (h : F.card < n)
    (f : Fin n → α) (hf : Function.Injective f) : ∃ a : Fin n, f a ∉ F := by
  classical
  by_contra hall; push Not at hall
  have hle := card_le_card (image_subset_iff (s := univ).mpr fun a _ ↦ hall a)
  rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin] at hle; omega

private lemma kappaSharpGraph_induce_reach_left {κ : ℕ} (hκ : 2 ≤ κ)
    (m : Fin κ → Fin κ → Bool) (d : Bool)
    (hmiss : ∀ r : Fin κ, ∃ s₀ : Fin κ, ∀ s : Fin κ, s ≠ r → s ≠ s₀ →
      (m r s || m s r) = false ∨ (d = true ∧ r.1 + 2 = κ ∧ s.1 + 1 = κ))
    (F : Finset (KappaSharpVert κ)) (hF : F.card < κ) :
    ∃ a₀ : Fin (2 * κ ^ 2), ∃ ha₀ : Sum.inl a₀ ∉ (F : Set (KappaSharpVert κ)),
      (∃ b₀ : Fin (2 * κ ^ 2), ∃ hb₀ : Sum.inr (Sum.inr b₀) ∉ (F : Set (KappaSharpVert κ)),
        ((kappaSharpGraph κ m d).induce (F : Set (KappaSharpVert κ))ᶜ).Reachable
          ⟨Sum.inl a₀, ha₀⟩ ⟨Sum.inr (Sum.inr b₀), hb₀⟩) ∧
      (∀ x ∈ kappaSharpLeft κ, ∀ hx : x ∉ (F : Set (KappaSharpVert κ)),
        ((kappaSharpGraph κ m d).induce (F : Set (KappaSharpVert κ))ᶜ).Reachable
          ⟨x, hx⟩ ⟨Sum.inl a₀, ha₀⟩) := by
  let G := kappaSharpGraph κ m d; let H := G.induce (F : Set (KappaSharpVert κ))ᶜ
  obtain ⟨a₀, ha₀⟩ := exists_notMem_of_inj F (by nlinarith) Sum.inl Sum.inl_injective
  obtain ⟨b₀, hb₀⟩ := exists_notMem_of_inj F (by nlinarith)
    (fun b ↦ Sum.inr (Sum.inr b)) (fun _ _ h ↦ by cases h; rfl)
  obtain ⟨r₀, _, hr₀⟩ := exists_disjoint_of_card_lt (T := (univ : Finset (Fin κ)))
    (B := fun r ↦ univ.image fun i : Fin 4 ↦ Sum.inr (Sum.inl (i, r))) (F := F)
    (fun _ _ hne ↦ disjoint_left.mpr fun _ h1 h2 ↦ by
      obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, h⟩ := mem_image.mp h2
      cases h; exact hne rfl) (by simpa using hF)
  have hr₀' (i : Fin 4) : Sum.inr (Sum.inl (i, r₀)) ∉ F :=
    disjoint_left.mp hr₀ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
  have reach {u v : KappaSharpVert κ} (hu : u ∉ F) (hv : v ∉ F) (h : G.Adj u v) :
      H.Reachable ⟨u, hu⟩ ⟨v, hv⟩ := SimpleGraph.Adj.reachable h
  have hab : H.Reachable ⟨Sum.inl a₀, ha₀⟩ ⟨Sum.inr (Sum.inr b₀), hb₀⟩ :=
    ((reach ha₀ (hr₀' 0) (by simp [G])).trans <| (reach (hr₀' 0) (hr₀' 1) (by simp [G])).trans <|
      reach (hr₀' 1) (hr₀' 2) (by simp [G])).trans <|
      (reach (hr₀' 2) (hr₀' 3) (by simp [G])).trans (reach (hr₀' 3) hb₀ (by simp [G]))
  refine ⟨a₀, ha₀, ⟨b₀, hb₀, hab⟩, fun x hleft hx ↦ ?_⟩
  rcases x with a | ⟨i, r⟩ | b
  · exact if ha : a = a₀ then ha ▸ .rfl else reach hx ha₀ (by simp [G, ha])
  · have hi : i = 0 ∨ i = 1 := by rw [mem_kappaSharpLeft] at hleft; fin_cases i <;> simp at hleft ⊢
    rcases hi with rfl | rfl; · exact reach hx ha₀ (by simp [G])
    obtain ⟨s₀, hs₀⟩ := hmiss r
    let B : Option (Fin κ) → Finset (KappaSharpVert κ)
      | none => {Sum.inr (Sum.inl (2, r)), Sum.inr (Sum.inl (3, r))}
      | some s => insert (Sum.inr (Sum.inl (0, s)))
          (if s ≠ r ∧ (m r s || m s r) = false then {Sum.inr (Sum.inl (1, s))} else ∅)
    let tag : KappaSharpVert κ → Option (Fin κ)
      | .inr (.inl (0, s)) | .inr (.inl (1, s)) => some s | _ => none
    have htag : ∀ t z, z ∈ B t → tag z = t := by
      rintro (_ | s) z hz <;> simp only [B, mem_insert, mem_singleton] at hz
      · rcases hz with rfl | rfl <;> rfl
      · rcases hz with rfl | hz; · rfl
        split_ifs at hz <;> simp only [mem_singleton, notMem_empty] at hz; subst hz; rfl
    have hTcard : (univ.erase (some s₀)).card = κ := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_option, Fintype.card_fin]; omega
    obtain ⟨t, htT, htdisj⟩ := exists_disjoint_of_card_lt (B := B) (F := F)
      (fun _ _ hne ↦ disjoint_left.mpr fun z h1 h2 ↦ hne ((htag _ _ h1).symm.trans (htag _ _ h2)))
      (by rw [hTcard]; exact hF)
    rcases t with _ | s
    · have h2 : Sum.inr (Sum.inl (2, r)) ∉ F := disjoint_left.mp htdisj (by simp [B])
      have h3 : Sum.inr (Sum.inl (3, r)) ∉ F := disjoint_left.mp htdisj (by simp [B])
      exact ((reach hx h2 (by simp [G])).trans <|
        (reach h2 h3 (by simp [G])).trans (reach h3 hb₀ (by simp [G]))).trans hab.symm
    · have h0s : Sum.inr (Sum.inl (0, s)) ∉ F := disjoint_left.mp htdisj (mem_insert_self _ _)
      by_cases hsr : s = r
      · subst hsr; exact (reach hx h0s (by simp [G])).trans (reach h0s ha₀ (by simp [G]))
      · rcases hs₀ s hsr (fun h ↦ (mem_erase.mp htT).1 (congrArg some h)) with
          hnotm | ⟨hd, hr2, hs1⟩
        · have h1s : Sum.inr (Sum.inl (1, s)) ∉ F :=
            disjoint_left.mp htdisj (mem_insert_of_mem (by simp [hsr, hnotm]))
          exact (reach hx h1s (by simp [G, Ne.symm hsr, hnotm])).trans <|
            (reach h1s h0s (by simp [G])).trans (reach h0s ha₀ (by simp [G]))
        · exact (reach hx h0s (by simp [G, hd, hr2, hs1])).trans (reach h0s ha₀ (by simp [G]))
  · rw [mem_kappaSharpLeft] at hleft; exact False.elim hleft

/-- General `κ`-vertex-connectivity for `kappaSharpGraph κ m d` (`2 ≤ κ`). -/
theorem kappaSharpGraph_isVertexConnected {κ : ℕ} (hκ : 2 ≤ κ)
    (m : Fin κ → Fin κ → Bool) (d : Bool)
    (hmiss : ∀ r : Fin κ, ∃ s₀ : Fin κ, ∀ s : Fin κ, s ≠ r → s ≠ s₀ →
      (m r s || m s r) = false ∨ (d = true ∧ r.1 + 2 = κ ∧ s.1 + 1 = κ)) :
    (kappaSharpGraph κ m d).IsVertexConnected κ := by
  rw [SimpleGraph.isVertexConnected_iff]; refine ⟨?_, fun S hS ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card]
    have hcard : Fintype.card (KappaSharpVert κ) = 4 * κ ^ 2 + 4 * κ := by
      simp [Fintype.card_sum, Fintype.card_prod]; ring
    exact_mod_cast (by nlinarith : κ + 1 ≤ Fintype.card (KappaSharpVert κ))
  · classical
    lift S to Finset (KappaSharpVert κ) using
      Set.encard_lt_top_iff.1 (hS.trans (ENat.natCast_lt_top κ))
    have hF : S.card < κ := by rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt] at hS; exact hS
    obtain ⟨a₀, ha₀, ⟨b₀, hb₀, hab⟩, hleft⟩ := kappaSharpGraph_induce_reach_left hκ m d hmiss S hF
    let S' := S.image (flipVert κ)
    obtain ⟨a₀', ha₀', _, hleft'⟩ :=
      kappaSharpGraph_induce_reach_left hκ m d hmiss S' (lt_of_le_of_lt card_image_le hF)
    have hnotS' {w} (hw : flipVert κ w ∉ S) : w ∉ (S' : Set _) := fun hm ↦ by
      obtain ⟨u, hu, huw⟩ := mem_image.mp hm; exact hw (by rw [← huw, flipVert_flipVert]; exact hu)
    have hreach (z : KappaSharpVert κ) (hz : z ∉ (S : Set _)) :
        ((kappaSharpGraph κ m d).induce (S : Set _)ᶜ).Reachable ⟨z, hz⟩ ⟨Sum.inl a₀, ha₀⟩ := by
      by_cases hzl : z ∈ kappaSharpLeft κ; · exact hleft z hzl hz
      have hfz := hnotS' (w := flipVert κ z) (by simpa using hz)
      have hfb₀ := hnotS' (w := Sum.inl b₀) hb₀
      have hab' : ((kappaSharpGraph κ m d).induce (S' : Set _)ᶜ).Reachable
          ⟨Sum.inl a₀', ha₀'⟩ ⟨Sum.inl b₀, hfb₀⟩ :=
        if heq : a₀' = b₀ then heq ▸ .rfl else SimpleGraph.Adj.reachable (by simp [heq])
      obtain ⟨p⟩ := (hleft' _ ((flipVert_mem_kappaSharpLeft_iff z).mpr hzl) hfz).trans hab'
      let f : (kappaSharpGraph κ m d).induce (S' : Set _)ᶜ →g
          (kappaSharpGraph κ m d).induce (S : Set _)ᶜ :=
        ⟨fun w ↦ ⟨flipVert κ w.1, fun hw ↦
          w.2 (mem_image.mpr ⟨flipVert κ w.1, hw, flipVert_flipVert κ w.1⟩)⟩,
          fun huv ↦ (kappaSharpFlip κ m d).map_rel_iff.mpr huv⟩
      have h : f ⟨flipVert κ z, hfz⟩ = ⟨z, hz⟩ ∧
          f ⟨Sum.inl b₀, hfb₀⟩ = ⟨Sum.inr (Sum.inr b₀), hb₀⟩ :=
        ⟨Subtype.ext (flipVert_flipVert κ z), rfl⟩
      exact (h.1 ▸ h.2 ▸ (p.map f).reachable).trans hab.symm
    exact (hreach x hx).trans (hreach y hy).symm

/-- Shared square minimum-degree lower bound `δ(G(κ)²) ≥ 2 * κ^2` for `1 ≤ κ` (`main.tex`
L458–459). -/
theorem kappaSharpGraph_square_minDegree_ge (κ : ℕ) (hκ : 1 ≤ κ)
    (m : Fin κ → Fin κ → Bool) (d : Bool)
    [DecidableRel ((kappaSharpGraph κ m d).graphPower 2).Adj] :
    2 * κ ^ 2 ≤ ((kappaSharpGraph κ m d).graphPower 2).minDegree := by
  let G := kappaSharpGraph κ m d; let H := G.graphPower 2
  have hne : Nonempty (KappaSharpVert κ) := ⟨Sum.inl ⟨0, by positivity⟩⟩
  have hleft_card : ∀ (y : KappaSharpVert κ) (inst : Fintype ↑(H.neighborSet y)),
      y ∈ kappaSharpLeft κ → 2 * κ ^ 2 ≤ (@SimpleGraph.neighborFinset _ H y inst).card := by
    intro y inst hy; rcases y with a | ⟨i, r⟩ | b
    · let g : Fin (2 * κ ^ 2) → KappaSharpVert κ :=
        fun b ↦ if b = a then Sum.inr (Sum.inl (0, ⟨0, hκ⟩)) else Sum.inl b
      have hsub : univ.image g ⊆ @SimpleGraph.neighborFinset _ H (Sum.inl a) inst := fun z hz ↦ by
        rw [SimpleGraph.mem_neighborFinset]; obtain ⟨b, _, rfl⟩ := mem_image.mp hz
        dsimp only [g]; split_ifs with hba
        · exact le_graphPower_two G (by simp [G])
        · exact le_graphPower_two G (by simp [G, Ne.symm hba])
      have hcard := card_le_card hsub
      rw [card_image_of_injective _ (fun b₁ b₂ h ↦ by
        dsimp only [g] at h; split_ifs at h with h1 h2 h2 <;> simp_all),
        card_univ, Fintype.card_fin] at hcard
      exact hcard
    · have hi : i = 0 ∨ i = 1 := by rw [mem_kappaSharpLeft] at hy; fin_cases i <;> simp at hy ⊢
      have hsub : univ.image (Sum.inl : Fin (2 * κ ^ 2) → KappaSharpVert κ) ⊆
          @SimpleGraph.neighborFinset _ H (Sum.inr (Sum.inl (i, r))) inst := fun z hz ↦ by
        rw [SimpleGraph.mem_neighborFinset]; obtain ⟨a, _, rfl⟩ := mem_image.mp hz
        rcases hi with rfl | rfl; · exact le_graphPower_two G (by simp [G])
        exact graphPower_two_adj_iff.mpr
          ⟨by simp, Or.inr ⟨Sum.inr (Sum.inl (0, r)), by simp [G], by simp [G]⟩⟩
      simpa [card_image_of_injective _ Sum.inl_injective] using card_le_card hsub
    · rw [mem_kappaSharpLeft] at hy; exact False.elim hy
  refine SimpleGraph.le_minDegree_of_forall_le_degree H (2 * κ ^ 2) fun x ↦ ?_
  by_cases hxl : x ∈ kappaSharpLeft κ
  · rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact hleft_card x _ hxl
  · dsimp only [G, H]; have hdeg := (((kappaSharpFlip κ m d).graphPower 2).degree_eq x).symm
    rw [SimpleGraph.Iso.graphPower_apply] at hdeg
    rw [degree_eq_of_eq (iH := inferInstance) rfl, hdeg,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    exact hleft_card (flipVert κ x) _ ((flipVert_mem_kappaSharpLeft_iff x).mpr hxl)

/-! ### 4. Central Cut Characterization and Cardinality -/

private lemma sum_kappaSharpLeft {κ : ℕ} (f : KappaSharpVert κ → ℕ) :
    ∑ x ∈ kappaSharpLeft κ, f x = (∑ a : Fin (2 * κ ^ 2), f (Sum.inl a)) +
      ((∑ r : Fin κ, f (Sum.inr (Sum.inl (0, r)))) +
       (∑ r : Fin κ, f (Sum.inr (Sum.inl (1, r))))) := by
  classical
  rw [← univ_inter (kappaSharpLeft κ), ← sum_ite_mem,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_four]
  simp [mem_kappaSharpLeft]

private lemma kappaSharpGraph_not_adj_not_mem_left {κ : ℕ} (m : Fin κ → Fin κ → Bool) (d : Bool)
    {x y : KappaSharpVert κ} (hy : y ∉ kappaSharpLeft κ)
    (hx : (∃ a, x = Sum.inl a) ∨ (∃ r, x = Sum.inr (Sum.inl (0, r)))) :
    ¬ (kappaSharpGraph κ m d).Adj x y := fun hadj ↦ by
  rcases hx with ⟨a, rfl⟩ | ⟨r, rfl⟩ <;> rcases y with b | ⟨j, s⟩ | b <;> first
    | (simp at hy; done) | (simp at hadj; done)
    | (rw [mem_kappaSharpLeft] at hy; fin_cases j <;> simp at hy hadj)

private lemma kappaSharpGraph_adj_one_not_mem_left {κ : ℕ} (m : Fin κ → Fin κ → Bool) (d : Bool)
    (t : Fin κ) {y : KappaSharpVert κ} (hy : y ∉ kappaSharpLeft κ) :
    (kappaSharpGraph κ m d).Adj (Sum.inr (Sum.inl (1, t))) y ↔ y = Sum.inr (Sum.inl (2, t)) := by
  refine ⟨fun hadj ↦ ?_, fun h ↦ by subst h; simp⟩
  rcases y with b | ⟨j, s⟩ | b
  · simp at hy
  · rw [mem_kappaSharpLeft] at hy; fin_cases j <;> first
      | (simp at hy; done) | (simp at hadj; done)
      | (obtain rfl : t = s := (by simpa [kappaSharpGraph_adj_mid_mid] using hadj); dsimp)
  · simp at hadj

private lemma kappaSharpGraph_square_adj_inl_not_mem_left {κ : ℕ}
    (m : Fin κ → Fin κ → Bool) (d : Bool) (a : Fin (2 * κ ^ 2)) {y : KappaSharpVert κ}
    (hy : y ∉ kappaSharpLeft κ) : ¬ ((kappaSharpGraph κ m d).graphPower 2).Adj (Sum.inl a) y := by
  rw [graphPower_two_adj_iff]; rintro ⟨_, hadj | ⟨w, h1, h2⟩⟩
  · exact kappaSharpGraph_not_adj_not_mem_left m d hy (Or.inl ⟨a, rfl⟩) hadj
  · rcases w with b | ⟨i, t⟩ | b
    · exact kappaSharpGraph_not_adj_not_mem_left m d hy (Or.inl ⟨b, rfl⟩) h2
    · obtain rfl : i = 0 := by simpa using h1
      exact kappaSharpGraph_not_adj_not_mem_left m d hy (Or.inr ⟨t, rfl⟩) h2
    · simp at h1

private lemma kappaSharpGraph_square_adj_zero_not_mem_left {κ : ℕ}
    (m : Fin κ → Fin κ → Bool) (d : Bool) (r : Fin κ) {y : KappaSharpVert κ}
    (hy : y ∉ kappaSharpLeft κ) :
    ((kappaSharpGraph κ m d).graphPower 2).Adj (Sum.inr (Sum.inl (0, r))) y ↔
      ∃ s : Fin κ, y = Sum.inr (Sum.inl (2, s)) ∧
        (r = s ∨ (d = true ∧ r.1 + 1 = κ ∧ s.1 + 2 = κ)) := by
  rw [graphPower_two_adj_iff]; constructor
  · rintro ⟨_, hadj | ⟨w, h1, h2⟩⟩
    · exact False.elim (kappaSharpGraph_not_adj_not_mem_left m d hy (Or.inr ⟨r, rfl⟩) hadj)
    · rcases w with b | ⟨i, t⟩ | b
      · exact False.elim (kappaSharpGraph_not_adj_not_mem_left m d hy (Or.inl ⟨b, rfl⟩) h2)
      · rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp at h1 ⊢) with rfl | rfl
        · exact False.elim (kappaSharpGraph_not_adj_not_mem_left m d hy (Or.inr ⟨t, rfl⟩) h2)
        · obtain rfl := (kappaSharpGraph_adj_one_not_mem_left m d t hy).mp h2
          exact ⟨t, rfl, by simpa [kappaSharpGraph_adj_mid_mid] using h1⟩
      · simp at h1
  · rintro ⟨s, rfl, rfl | ⟨rfl, hr, hs⟩⟩
    · exact ⟨by simp, Or.inr ⟨Sum.inr (Sum.inl (1, r)), by simp, by simp⟩⟩
    · exact ⟨by simp, Or.inr ⟨Sum.inr (Sum.inl (1, s)), by simp [hr, hs], by simp⟩⟩

private lemma kappaSharpGraph_square_adj_one_not_mem_left {κ : ℕ}
    (m : Fin κ → Fin κ → Bool) (hm : ∀ r : Fin κ, m r r = false) (d : Bool) (r : Fin κ)
    {y : KappaSharpVert κ} (hy : y ∉ kappaSharpLeft κ) :
    ((kappaSharpGraph κ m d).graphPower 2).Adj (Sum.inr (Sum.inl (1, r))) y ↔
      (∃ s : Fin κ, y = Sum.inr (Sum.inl (2, s)) ∧ (m r s || m s r) = false) ∨
      (∃ s : Fin κ, y = Sum.inr (Sum.inl (3, s)) ∧
        (r = s ∨ (d = true ∧ r.1 + 2 = κ ∧ s.1 + 1 = κ))) := by
  rw [graphPower_two_adj_iff]; constructor
  · rintro ⟨_, hadj | ⟨w, h1, h2⟩⟩
    · obtain rfl := (kappaSharpGraph_adj_one_not_mem_left m d r hy).mp hadj
      exact Or.inl ⟨r, rfl, by simp [hm r]⟩
    · rcases w with b | ⟨i, t⟩ | b; · simp at h1
      · rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp at h1 ⊢) with rfl | rfl | rfl
        · exact False.elim (kappaSharpGraph_not_adj_not_mem_left m d hy (Or.inr ⟨t, rfl⟩) h2)
        · obtain rfl := (kappaSharpGraph_adj_one_not_mem_left m d t hy).mp h2
          exact Or.inl ⟨t, rfl, (by simpa [kappaSharpGraph_adj_mid_mid] using h1 :
            r ≠ t ∧ (m r t || m t r) = false).2⟩
        · obtain rfl : r = t := by simpa using h1
          rcases y with b | ⟨j, s⟩ | b; · simp at hy
          · rw [mem_kappaSharpLeft] at hy; fin_cases j <;> first
              | (simp at hy; done)
              | exact Or.inl ⟨s, rfl, (by simpa [kappaSharpGraph_adj_mid_mid] using h2 :
                  r ≠ s ∧ (m r s || m s r) = false).2⟩
              | exact Or.inr ⟨s, rfl, by simpa [kappaSharpGraph_adj_mid_mid] using h2⟩
          · simp at h2
      · simp at h1
  · rintro (⟨s, rfl, hmiss⟩ | ⟨s, rfl, rfl | ⟨rfl, hr, hs⟩⟩)
    · exact if hrs : r = s then hrs ▸ ⟨by simp, Or.inl (by simp)⟩
        else ⟨by simp, Or.inr ⟨Sum.inr (Sum.inl (1, s)), by simp [hrs, hmiss], by simp⟩⟩
    · exact ⟨by simp, Or.inr ⟨Sum.inr (Sum.inl (2, r)), by simp, by simp⟩⟩
    · exact ⟨by simp, Or.inr ⟨Sum.inr (Sum.inl (2, r)), by simp, by simp [hr, hs]⟩⟩

private lemma sum_filter_diag_add_eq {κ : ℕ} (d : Bool) (a b : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (haκ : a ≤ κ) (hbκ : b ≤ κ) (hab : a ≠ b) :
    (∑ r : Fin κ, (univ.filter fun s : Fin κ ↦
      r = s ∨ (d = true ∧ r.1 + a = κ ∧ s.1 + b = κ)).card) = κ + (if d = true then 1 else 0) := by
  classical
  let ra : Fin κ := ⟨κ - a, by omega⟩; let sb : Fin κ := ⟨κ - b, by omega⟩
  have hterm (r : Fin κ) : (univ.filter fun s : Fin κ ↦
      r = s ∨ (d = true ∧ r.1 + a = κ ∧ s.1 + b = κ)).card =
      1 + if d = true ∧ r = ra then 1 else 0 := by
    rw [filter_or, card_union_of_disjoint (disjoint_filter.mpr fun s _ h1 ⟨_, h2, h3⟩ ↦ by
        subst h1; omega),
      show (univ.filter fun s : Fin κ ↦ r = s) = {r} by ext s; simp [eq_comm],
      show (univ.filter fun s : Fin κ ↦ d = true ∧ r.1 + a = κ ∧ s.1 + b = κ) =
          if d = true ∧ r = ra then {sb} else ∅ by
        split_ifs with h <;> ext s <;> simp only [mem_filter, mem_univ, true_and, mem_singleton,
          notMem_empty, iff_false, not_and]
        · exact ⟨fun ⟨_, _, hs⟩ ↦ Fin.ext (by dsimp [sb]; omega),
            fun hs ↦ ⟨h.1, by rw [h.2]; dsimp [ra]; omega, by rw [hs]; dsimp [sb]; omega⟩⟩
        · intro hd hr _; exact h ⟨hd, Fin.ext (by dsimp [ra]; omega)⟩,
      card_singleton]
    by_cases hc : d = true ∧ r = ra <;> simp [hc]
  simp_rw [hterm, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  cases d <;> simp [sum_ite_eq']

private lemma card_sdiff_kappaSharpLeft_eq_two_filters {κ : ℕ} {G : SimpleGraph (KappaSharpVert κ)}
    (x : KappaSharpVert κ) {inst : Fintype ↑(G.neighborSet x)}
    (P₂ P₃ : Fin κ → Prop) [DecidablePred P₂] [DecidablePred P₃]
    (hiff : ∀ y ∉ kappaSharpLeft κ, G.Adj x y ↔
      (∃ s : Fin κ, y = Sum.inr (Sum.inl (2, s)) ∧ P₂ s) ∨
      (∃ s : Fin κ, y = Sum.inr (Sum.inl (3, s)) ∧ P₃ s)) :
    (@SimpleGraph.neighborFinset _ G x inst \ kappaSharpLeft κ).card =
      (univ.filter P₂).card + (univ.filter P₃).card := by
  classical
  let A := (univ.filter P₂).image (fun s ↦ Sum.inr (Sum.inl (2, s)) : Fin κ → KappaSharpVert κ)
  let B := (univ.filter P₃).image (fun s ↦ Sum.inr (Sum.inl (3, s)) : Fin κ → KappaSharpVert κ)
  have hsplit : @SimpleGraph.neighborFinset _ G x inst \ kappaSharpLeft κ = A ∪ B := by
    ext y; rw [mem_sdiff, SimpleGraph.mem_neighborFinset, mem_union]
    refine ⟨fun ⟨hy1, hy2⟩ ↦ ?_, fun hy ↦ ?_⟩
    · rcases (hiff y hy2).mp hy1 with ⟨s, rfl, hs⟩ | ⟨s, rfl, hs⟩
      · exact Or.inl (mem_image.mpr ⟨s, mem_filter.mpr ⟨mem_univ _, hs⟩, rfl⟩)
      · exact Or.inr (mem_image.mpr ⟨s, mem_filter.mpr ⟨mem_univ _, hs⟩, rfl⟩)
    · rcases hy with hy | hy <;> obtain ⟨s, hs, h⟩ := mem_image.mp hy <;> subst h
      · exact ⟨(hiff _ (by simp)).mpr (Or.inl ⟨s, rfl, (mem_filter.mp hs).2⟩), by simp⟩
      · exact ⟨(hiff _ (by simp)).mpr (Or.inr ⟨s, rfl, (mem_filter.mp hs).2⟩), by simp⟩
  rw [hsplit, card_union_of_disjoint (disjoint_left.mpr fun _ hA hB ↦ by
      obtain ⟨_, _, rfl⟩ := mem_image.mp hA; obtain ⟨_, _, h⟩ := mem_image.mp hB; cases h),
    card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
    card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl)]

private lemma kappaSharpGraph_square_cut_card_formula {κ : ℕ} (hκ : 2 ≤ κ)
    (m : Fin κ → Fin κ → Bool) (hm : ∀ r : Fin κ, m r r = false) (d : Bool) :
    (((kappaSharpGraph κ m d).graphPower 2).edgeBoundaryFinset (kappaSharpLeft κ)).card =
      2 * κ + (∑ r : Fin κ, (univ.filter fun s : Fin κ ↦ (m r s || m s r) = false).card) +
        (if d = true then 2 else 0) := by
  classical
  let H := (kappaSharpGraph κ m d).graphPower 2
  rw [SimpleGraph.card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff, sum_kappaSharpLeft]
  have hs0 : (∑ a : Fin (2 * κ ^ 2), ((@SimpleGraph.neighborFinset _ H (Sum.inl a)
      (Subtype.fintype _)) \ kappaSharpLeft κ).card) = 0 :=
    sum_eq_zero fun a _ ↦ card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
      rw [mem_sdiff, SimpleGraph.mem_neighborFinset] at hy
      exact kappaSharpGraph_square_adj_inl_not_mem_left m d a hy.2 hy.1)
  have hs1 : (∑ r : Fin κ, ((@SimpleGraph.neighborFinset _ H (Sum.inr (Sum.inl (0, r)))
      (Subtype.fintype _)) \ kappaSharpLeft κ).card) = ∑ r : Fin κ, (univ.filter
      fun s : Fin κ ↦ r = s ∨ (d = true ∧ r.1 + 1 = κ ∧ s.1 + 2 = κ)).card :=
    sum_congr rfl fun r _ ↦ by
      simpa using card_sdiff_kappaSharpLeft_eq_two_filters (G := H) (Sum.inr (Sum.inl (0, r)))
        (fun s ↦ r = s ∨ (d = true ∧ r.1 + 1 = κ ∧ s.1 + 2 = κ)) (fun _ ↦ False) fun _ hy ↦ by
        dsimp only [H]; rw [kappaSharpGraph_square_adj_zero_not_mem_left m d r hy]; simp
  have hs2 : (∑ r : Fin κ, ((@SimpleGraph.neighborFinset _ H (Sum.inr (Sum.inl (1, r)))
      (Subtype.fintype _)) \ kappaSharpLeft κ).card) = ∑ r : Fin κ,
      ((univ.filter fun s : Fin κ ↦ (m r s || m s r) = false).card +
      (univ.filter fun s : Fin κ ↦ r = s ∨ (d = true ∧ r.1 + 2 = κ ∧ s.1 + 1 = κ)).card) :=
    sum_congr rfl fun r _ ↦ card_sdiff_kappaSharpLeft_eq_two_filters _ _ _ fun _ hy ↦
      kappaSharpGraph_square_adj_one_not_mem_left m hm d r hy
  rw [hs0, zero_add, hs1, hs2, sum_add_distrib,
    sum_filter_diag_add_eq d 1 2 (by omega) (by omega) (by omega) (by omega) (by omega),
    sum_filter_diag_add_eq d 2 1 (by omega) (by omega) (by omega) (by omega) (by omega)]
  cases d <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] <;> omega

private lemma kappaSharp_square_not_isMaximallyEdgeConnected_of_cut {κ : ℕ}
    (G : SimpleGraph (KappaSharpVert κ)) [DecidableRel (G.graphPower 2).Adj] (c : ℕ)
    (hcut : ((G.graphPower 2).edgeBoundaryFinset (kappaSharpLeft κ)).card = c)
    (hmin : 2 * κ ^ 2 ≤ (G.graphPower 2).minDegree) (hlt : c < 2 * κ ^ 2) (hpos : 1 ≤ κ) :
    ¬ (G.graphPower 2).IsMaximallyEdgeConnected := by
  rw [SimpleGraph.not_isMaximallyEdgeConnected_iff]
  have hle : (G.graphPower 2).edgeConnectivity ≤ (c : ℕ∞) := by
    rw [← hcut]; exact edgeConnectivity_le_card_edgeBoundaryFinset _
      ⟨Sum.inl ⟨0, by positivity⟩, by simp⟩ ⟨Sum.inr (Sum.inr ⟨0, by positivity⟩), by simp⟩
  exact lt_of_le_of_lt hle (by exact_mod_cast lt_of_lt_of_le hlt hmin)

private lemma card_edgeBoundaryFinset_ge_of_clique_split {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A C : Finset V} (hclique : G.IsClique (C : Set V))
    (hAC : (A ∩ C).Nonempty) (hAcC : (Aᶜ ∩ C).Nonempty) :
    C.card - 1 ≤ (G.edgeBoundaryFinset A).card := by
  have ha : 1 ≤ (A ∩ C).card := hAC.card_pos
  have hb : 1 ≤ (Aᶜ ∩ C).card := hAcC.card_pos
  have hsum : (A ∩ C).card + (Aᶜ ∩ C).card = C.card := by
    rw [inter_comm A C, inter_comm Aᶜ C, ← sdiff_eq_inter_compl]
    exact card_inter_add_card_sdiff C A
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hb
  have hmul : C.card - 1 ≤ (A ∩ C).card * (Aᶜ ∩ C).card := by
    rw [← hsum, hk, hm]; simp only [Nat.mul_add, Nat.add_mul, mul_one, one_mul]; omega
  refine hmul.trans ?_
  rw [← card_product]
  refine card_le_card_of_injOn (fun p ↦ s(p.1, p.2)) (fun ⟨x, y⟩ hp ↦ ?_)
    (fun ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ h ↦ ?_)
  · simp only [coe_product, Set.mem_prod, mem_coe, mem_inter, mem_compl] at hp
    exact SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mpr
      ⟨hclique hp.1.2 hp.2.2 (fun h ↦ by subst h; exact hp.2.1 hp.1.1), Or.inl ⟨hp.1.1, hp.2.1⟩⟩
  · simp only [coe_product, Set.mem_prod, mem_coe, mem_inter, mem_compl] at hp₁ hp₂
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hp₁.1.1 hp₂.2.1

private lemma card_edgeBoundaryFinset_ge_of_adj_opposite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A S : Finset V} {z : V}
    (hopp : (z ∈ A ∧ S ⊆ Aᶜ) ∨ (z ∉ A ∧ S ⊆ A)) (hadj : ∀ s ∈ S, G.Adj z s) :
    S.card ≤ (G.edgeBoundaryFinset A).card := by
  refine card_le_card_of_injOn (fun s ↦ s(z, s)) (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ h ↦ ?_)
  · rcases hopp with ⟨hz, hS⟩ | ⟨hz, hS⟩
    · exact SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mpr
        ⟨hadj s hs, Or.inl ⟨hz, mem_compl.mp (hS hs)⟩⟩
    · exact SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mpr ⟨hadj s hs, Or.inr ⟨hS hs, hz⟩⟩
  · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · rcases hopp with ⟨hz, hS⟩ | ⟨hz, hS⟩
      · have hs1 := mem_compl.mp (hS hs₁); rw [h2] at hs1; exact absurd hz hs1
      · have hs2 := hS hs₂; rw [← h1] at hs2; exact absurd hs2 hz

private lemma kappaSharpGraph_square_le_edgeConnectivity_of_cut {κ : ℕ} (hκ : 1 ≤ κ)
    (m : Fin κ → Fin κ → Bool) (d : Bool) (c : ℕ)
    (hcut : (((kappaSharpGraph κ m d).graphPower 2).edgeBoundaryFinset (kappaSharpLeft κ)).card = c)
    (hc : c ≤ 2 * κ ^ 2) :
    (c : ℕ∞) ≤ ((kappaSharpGraph κ m d).graphPower 2).edgeConnectivity := by
  let G := kappaSharpGraph κ m d; let H := G.graphPower 2
  let e : H ≃g H := (kappaSharpFlip κ m d).graphPower 2
  have hflip_inj : Function.Injective (flipVert κ) :=
    fun x y h ↦ by simpa using congrArg (flipVert κ) h
  let V₀ : Finset (KappaSharpVert κ) := univ.image Sum.inl
  let C₀ : Finset (KappaSharpVert κ) := V₀ ∪ univ.image fun r : Fin κ ↦ Sum.inr (Sum.inl (0, r))
  let V₅ : Finset (KappaSharpVert κ) := V₀.image (flipVert κ)
  let C₅ : Finset (KappaSharpVert κ) := C₀.image (flipVert κ)
  have hV₀_card : V₀.card = 2 * κ ^ 2 := by
    rw [card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_fin]
  have hC₀_card : C₀.card = 2 * κ ^ 2 + κ := by
    rw [card_union_of_disjoint (disjoint_left.mpr fun _ h1 h2 ↦ by
        obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, h⟩ := mem_image.mp h2; cases h),
      hV₀_card, card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl), card_univ,
      Fintype.card_fin]
  have hC₀_clique : H.IsClique (C₀ : Set (KappaSharpVert κ)) := by
    intro x hx y hy hne
    simp only [mem_coe, C₀, V₀, mem_union, mem_image, mem_univ, true_and] at hx hy
    rcases hx with ⟨a, rfl⟩ | ⟨r, rfl⟩ <;> rcases hy with ⟨b, rfl⟩ | ⟨s, rfl⟩
    · exact le_graphPower_two G (by simp [G, show a ≠ b from fun h ↦ hne (congrArg Sum.inl h)])
    · exact le_graphPower_two G (by simp [G])
    · exact le_graphPower_two G (by simp [G])
    · exact graphPower_two_adj_iff.mpr
        ⟨hne, Or.inr ⟨Sum.inl ⟨0, by positivity⟩, by simp [G], by simp [G]⟩⟩
  have hC₅_clique : H.IsClique (C₅ : Set (KappaSharpVert κ)) := by
    intro x hx y hy hne
    obtain ⟨u, hu, rfl⟩ := mem_image.mp (mem_coe.mp hx)
    obtain ⟨v, hv, rfl⟩ := mem_image.mp (mem_coe.mp hy)
    exact (e.map_adj_iff).mpr (hC₀_clique hu hv fun h ↦ hne (congrArg (flipVert κ) h))
  have hadj_one_V₀ (r : Fin κ) : ∀ s ∈ V₀, H.Adj (Sum.inr (Sum.inl (1, r))) s := by
    intro s hs; obtain ⟨a, _, rfl⟩ := mem_image.mp hs
    exact graphPower_two_adj_iff.mpr
      ⟨by simp, Or.inr ⟨Sum.inr (Sum.inl (0, r)), by simp [G], by simp [G]⟩⟩
  have hadj_two_V₅ (r : Fin κ) : ∀ s ∈ V₅, H.Adj (Sum.inr (Sum.inl (2, r))) s := by
    intro s hs; obtain ⟨u, hu, rfl⟩ := mem_image.mp hs
    have hflip1 : flipVert κ (Sum.inr (Sum.inl (1, r))) = Sum.inr (Sum.inl (2, r)) := rfl
    rw [← hflip1]; exact (e.map_adj_iff).mpr (hadj_one_V₀ r u hu)
  have hsplit_of_not {C B : Finset (KappaSharpVert κ)} (hnot : ¬ (C ⊆ B ∨ C ⊆ Bᶜ)) :
      (B ∩ C).Nonempty ∧ (Bᶜ ∩ C).Nonempty := by
    rw [not_or] at hnot
    obtain ⟨x, hxC, hxB⟩ := not_subset.mp hnot.1
    obtain ⟨y, hyC, hyBc⟩ := not_subset.mp hnot.2
    exact ⟨⟨y, mem_inter.mpr ⟨by simpa using hyBc, hyC⟩⟩,
      ⟨x, mem_inter.mpr ⟨mem_compl.mpr hxB, hxC⟩⟩⟩
  have hmain : ∀ B : Finset (KappaSharpVert κ), B.Nonempty → Bᶜ.Nonempty → C₀ ⊆ B →
      c ≤ (H.edgeBoundaryFinset B).card := by
    intro B _ hBc hC₀B
    have hV₀B : V₀ ⊆ B := Subset.trans subset_union_left hC₀B
    by_cases hV₂ : ∀ r : Fin κ, Sum.inr (Sum.inl (1, r)) ∈ B
    · by_cases hC₅_sub : C₅ ⊆ B ∨ C₅ ⊆ Bᶜ
      · rcases hC₅_sub with hC₅B | hC₅Bc
        · have hV₅B : V₅ ⊆ B := Subset.trans (image_subset_image subset_union_left) hC₅B
          obtain ⟨z, hz⟩ := hBc
          have hz' : z ∉ B := mem_compl.mp hz
          rcases z with a | ⟨i, r⟩ | b
          · exact False.elim (hz' (hV₀B (mem_image.mpr ⟨a, mem_univ _, rfl⟩)))
          · fin_cases i
            · exact False.elim (hz' (hC₀B (mem_union_right _ (mem_image.mpr ⟨r, mem_univ _, rfl⟩))))
            · exact False.elim (hz' (hV₂ r))
            · have hle := card_edgeBoundaryFinset_ge_of_adj_opposite
                (Or.inr ⟨hz', hV₅B⟩) (hadj_two_V₅ r)
              rw [card_image_of_injective _ hflip_inj, hV₀_card] at hle; omega
            · exact False.elim (hz' (hC₅B (mem_image.mpr ⟨Sum.inr (Sum.inl (0, r)),
                mem_union_right _ (mem_image.mpr ⟨r, mem_univ _, rfl⟩), rfl⟩)))
          · exact False.elim (hz' (hV₅B (mem_image.mpr ⟨Sum.inl b, mem_image.mpr
              ⟨b, mem_univ _, rfl⟩, rfl⟩)))
        · have hV₅Bc : V₅ ⊆ Bᶜ := Subset.trans (image_subset_image subset_union_left) hC₅Bc
          by_cases hV₃ : ∃ r : Fin κ, Sum.inr (Sum.inl (2, r)) ∈ B
          · obtain ⟨r, hr⟩ := hV₃
            have hle := card_edgeBoundaryFinset_ge_of_adj_opposite (Or.inl ⟨hr, hV₅Bc⟩)
              (hadj_two_V₅ r)
            rw [card_image_of_injective _ hflip_inj, hV₀_card] at hle; omega
          · push Not at hV₃
            have heq : B = kappaSharpLeft κ := by
              ext x; rcases x with a | ⟨i, r⟩ | b
              · simp [hV₀B (mem_image.mpr ⟨a, mem_univ _, rfl⟩)]
              · fin_cases i
                · simp [hC₀B (mem_union_right _ (mem_image.mpr ⟨r, mem_univ _, rfl⟩))]
                · simp [hV₂ r]
                · simpa using hV₃ r
                · have h3 : Sum.inr (Sum.inl (3, r)) ∈ Bᶜ := hC₅Bc (mem_image.mpr
                    ⟨Sum.inr (Sum.inl (0, r)),
                      mem_union_right _ (mem_image.mpr ⟨r, mem_univ _, rfl⟩), rfl⟩)
                  simpa using mem_compl.mp h3
              · have hb : Sum.inr (Sum.inr b) ∈ Bᶜ := hV₅Bc (mem_image.mpr
                  ⟨Sum.inl b, mem_image.mpr ⟨b, mem_univ _, rfl⟩, rfl⟩)
                simpa using mem_compl.mp hb
            rw [heq]; dsimp only [H, G]; exact le_of_eq hcut.symm
      · have hsp := hsplit_of_not hC₅_sub
        have hle := card_edgeBoundaryFinset_ge_of_clique_split hC₅_clique hsp.1 hsp.2
        rw [card_image_of_injective _ hflip_inj, hC₀_card] at hle; omega
    · push Not at hV₂; obtain ⟨r, hr⟩ := hV₂
      have hle := card_edgeBoundaryFinset_ge_of_adj_opposite (Or.inr ⟨hr, hV₀B⟩) (hadj_one_V₀ r)
      rw [hV₀_card] at hle; omega
  rw [← SimpleGraph.isEdgeConnected_iff_le_edgeConnectivity,
    SimpleGraph.isEdgeConnected_iff_forall_card_edgeBoundaryFinset]
  intro A hA hAc; change c ≤ (H.edgeBoundaryFinset A).card
  by_cases hC₀_sub : C₀ ⊆ A ∨ C₀ ⊆ Aᶜ
  · rcases hC₀_sub with hC₀A | hC₀Ac
    · exact hmain A hA hAc hC₀A
    · rw [← SimpleGraph.edgeBoundaryFinset_compl]; exact hmain Aᶜ hAc (by simpa using hA) hC₀Ac
  · have hsp := hsplit_of_not hC₀_sub
    have hle := card_edgeBoundaryFinset_ge_of_clique_split hC₀_clique hsp.1 hsp.2
    rw [hC₀_card] at hle; omega

/-! ### 5. Even-`κ` and Odd-`κ` Sharpness -/

private lemma div_two_eq_iff {κ : ℕ} (r s : Fin κ) :
    (r.1 / 2 = s.1 / 2 ∧ r ≠ s) ↔ s.1 = if r.1 % 2 = 0 then r.1 + 1 else r.1 - 1 := by
  constructor
  · rintro ⟨hd, hne⟩; have : r.1 ≠ s.1 := fun h ↦ hne (Fin.ext h); split_ifs <;> omega
  · intro hs; refine ⟨by split_ifs at hs <;> omega, fun h ↦ ?_⟩
    have := congrArg Fin.val h; split_ifs at hs <;> omega

section EvenKappa

private lemma evenMissing_symm {κ : ℕ} (r s : Fin κ) : evenMissing s r = evenMissing r s := by
  simp only [evenMissing_apply, eq_comm, ne_comm]

private lemma evenMissing_bad_iff (κ : ℕ) (heven : Even κ) (r : Fin κ) :
    ∃ s₀ : Fin κ, ∀ s : Fin κ, (evenMissing r s || evenMissing s r) = true ↔ s = s₀ := by
  obtain ⟨k, hk⟩ := heven
  let s₀ : Fin κ := ⟨if r.1 % 2 = 0 then r.1 + 1 else r.1 - 1, by split_ifs <;> omega⟩
  refine ⟨s₀, fun s ↦ ?_⟩
  rw [evenMissing_symm r s, Bool.or_self, evenMissing_apply, decide_eq_true_eq, div_two_eq_iff]
  exact ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩

/-- `evenKappaSharpGraph κ` is `κ`-vertex-connected for even `κ ≥ 2` (`main.tex` L448). -/
theorem evenKappaSharpGraph_isVertexConnected (κ : ℕ) (hκ : 2 ≤ κ) (heven : Even κ) :
    (evenKappaSharpGraph κ).IsVertexConnected κ := by
  rw [evenKappaSharpGraph_def]
  exact kappaSharpGraph_isVertexConnected hκ evenMissing false fun r ↦ by
    obtain ⟨s₀, hs₀⟩ := evenMissing_bad_iff κ heven r
    exact ⟨s₀, fun s _ hss₀ ↦ Or.inl (by rw [← Bool.not_eq_true]; exact (hs₀ s).not.mpr hss₀)⟩

/-- Minimum degree of `(evenKappaSharpGraph κ).graphPower 2` is at least `2 * κ^2` for `1 ≤ κ`. -/
theorem evenKappaSharpGraph_square_minDegree_ge (κ : ℕ) (hκ : 1 ≤ κ) :
    2 * κ ^ 2 ≤ ((evenKappaSharpGraph κ).graphPower 2).minDegree := by
  rw [minDegree_eq_of_eq (congrArg (·.graphPower 2) (evenKappaSharpGraph_def κ))]
  exact kappaSharpGraph_square_minDegree_ge κ hκ evenMissing false

/-- Central cut `kappaSharpLeft κ` in `(evenKappaSharpGraph κ).graphPower 2` has card
`κ * (κ + 1)` (`main.tex` L450–457). -/
theorem evenKappaSharpGraph_square_cut_card (κ : ℕ) (hκ : 2 ≤ κ) (heven : Even κ) :
    (((evenKappaSharpGraph κ).graphPower 2).edgeBoundaryFinset (kappaSharpLeft κ)).card =
      κ * (κ + 1) := by
  classical
  rw [card_edgeBoundaryFinset_eq_of_eq (congrArg (·.graphPower 2) (evenKappaSharpGraph_def κ)),
    kappaSharpGraph_square_cut_card_formula hκ evenMissing (fun r ↦ by simp) false]
  have hmid (r : Fin κ) : (univ.filter fun s : Fin κ ↦
      (evenMissing r s || evenMissing s r) = false).card = κ - 1 := by
    obtain ⟨s₀, hs₀⟩ := evenMissing_bad_iff κ heven r
    rw [show (univ.filter fun s : Fin κ ↦ (evenMissing r s || evenMissing s r) = false) =
        univ.erase s₀ by ext s; rw [mem_filter, mem_erase, ← Bool.not_eq_true, ne_eq, hs₀ s]; simp,
      card_erase_of_mem (mem_univ s₀), card_univ, Fintype.card_fin]
  simp only [hmid, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Bool.false_eq_true,
    ↓reduceIte, add_zero]
  cases κ with | zero => omega | succ k => simp only [Nat.add_sub_cancel]; ring

/-- For even `κ ≥ 2`, `(evenKappaSharpGraph κ).graphPower 2` is not maximally edge-connected. -/
theorem evenKappaSharpGraph_square_not_isMaximallyEdgeConnected (κ : ℕ) (hκ : 2 ≤ κ)
    (heven : Even κ) :
    ¬ ((evenKappaSharpGraph κ).graphPower 2).IsMaximallyEdgeConnected :=
  kappaSharp_square_not_isMaximallyEdgeConnected_of_cut (evenKappaSharpGraph κ) (κ * (κ + 1))
    (evenKappaSharpGraph_square_cut_card κ hκ heven)
    (evenKappaSharpGraph_square_minDegree_ge κ (by omega)) (by nlinarith) (by omega)

/-- **Sharpness of the `κ`-connectivity square lower bound for even `κ ≥ 2` (`main.tex` L426,
L435–462)**:
`λ((evenKappaSharpGraph κ)²) = κ * (κ + 1)`. -/
theorem coro_bound_in_terms_of_kappa_sharp_even (κ : ℕ) (hκ : 2 ≤ κ) (heven : Even κ) :
    ((evenKappaSharpGraph κ).graphPower 2).edgeConnectivity = ((κ * (κ + 1) : ℕ) : ℕ∞) := by
  classical
  have hge := (coro_bound_in_terms_of_kappa hκ
    (evenKappaSharpGraph_isVertexConnected κ hκ heven)).resolve_left
    (evenKappaSharpGraph_square_not_isMaximallyEdgeConnected κ hκ heven)
  refine le_antisymm ?_ hge
  rw [← evenKappaSharpGraph_square_cut_card κ hκ heven]
  exact edgeConnectivity_le_card_edgeBoundaryFinset _
    ⟨Sum.inl ⟨0, by positivity⟩, by simp⟩ ⟨Sum.inr (Sum.inr ⟨0, by positivity⟩), by simp⟩

end EvenKappa

section OddKappa

private lemma oddMissing_bad_iff (κ : ℕ) (hκ : 3 ≤ κ) (hodd : Odd κ) (r : Fin κ) :
    ∃ s₀ : Fin κ, (r.1 + 2 = κ → s₀ ≠ ⟨κ - 1, by omega⟩) ∧
      ∀ s : Fin κ, (oddMissing κ r s || oddMissing κ s r) = true ↔
        s = s₀ ∨ (r.1 + 2 = κ ∧ s.1 + 1 = κ) := by
  obtain ⟨k, hk⟩ := hodd
  let s₀ : Fin κ := ⟨if r.1 + 1 = κ then κ - 2 else if r.1 % 2 = 0 then r.1 + 1 else r.1 - 1,
    by split_ifs <;> omega⟩
  refine ⟨s₀, fun hr2 h ↦ by
    have := congrArg Fin.val h; dsimp [s₀] at this; split_ifs at this <;> omega, fun s ↦ ?_⟩
  simp only [oddMissing_apply, Bool.or_eq_true, decide_eq_true_eq]
  have hsymm : (s.1 / 2 = r.1 / 2 ∧ s ≠ r) ↔ (r.1 / 2 = s.1 / 2 ∧ r ≠ s) := by rw [eq_comm, ne_comm]
  rw [hsymm, div_two_eq_iff]; constructor
  · rintro ((h | ⟨_, _⟩) | (h | ⟨_, _⟩))
    · left; apply Fin.ext; dsimp [s₀]; split_ifs at * <;> omega
    · exact Or.inr ⟨‹_›, ‹_›⟩
    · left; apply Fin.ext; dsimp [s₀]; split_ifs at * <;> omega
    · left; apply Fin.ext; dsimp [s₀]; split_ifs at *; omega
  · rintro (rfl | ⟨hr2, hs1⟩)
    · by_cases hr1 : r.1 + 1 = κ
      · right; right; exact ⟨by dsimp [s₀]; split_ifs; omega, hr1⟩
      · left; left; dsimp [s₀]; split_ifs <;> rfl
    · left; right; exact ⟨hr2, hs1⟩

/-- `oddKappaSharpGraph κ` is `κ`-vertex-connected for odd `κ ≥ 3` (`main.tex` L548). -/
theorem oddKappaSharpGraph_isVertexConnected (κ : ℕ) (hκ : 3 ≤ κ) (hodd : Odd κ) :
    (oddKappaSharpGraph κ).IsVertexConnected κ := by
  rw [oddKappaSharpGraph_def]
  refine kappaSharpGraph_isVertexConnected (by omega) (oddMissing κ) true fun r ↦ ?_
  obtain ⟨s₀, _, hs_iff⟩ := oddMissing_bad_iff κ hκ hodd r
  refine ⟨s₀, fun s _ hss₀ ↦ ?_⟩
  by_cases hdiag : r.1 + 2 = κ ∧ s.1 + 1 = κ
  · exact Or.inr ⟨rfl, hdiag.1, hdiag.2⟩
  · exact Or.inl (by rw [← Bool.not_eq_true, hs_iff s]; rintro (h | h) <;> contradiction)

/-- Minimum degree of `(oddKappaSharpGraph κ).graphPower 2` is at least `2 * κ^2` for `1 ≤ κ`. -/
theorem oddKappaSharpGraph_square_minDegree_ge (κ : ℕ) (hκ : 1 ≤ κ) :
    2 * κ ^ 2 ≤ ((oddKappaSharpGraph κ).graphPower 2).minDegree := by
  rw [minDegree_eq_of_eq (congrArg (·.graphPower 2) (oddKappaSharpGraph_def κ))]
  exact kappaSharpGraph_square_minDegree_ge κ hκ (oddMissing κ) true

/-- Central cut `kappaSharpLeft κ` in `(oddKappaSharpGraph κ).graphPower 2` has card
`κ * (κ + 1) + 1` (`main.tex` L549–550). -/
theorem oddKappaSharpGraph_square_cut_card (κ : ℕ) (hκ : 3 ≤ κ) (hodd : Odd κ) :
    (((oddKappaSharpGraph κ).graphPower 2).edgeBoundaryFinset (kappaSharpLeft κ)).card =
      κ * (κ + 1) + 1 := by
  classical
  have hm (r : Fin κ) : oddMissing κ r r = false := by simp [oddMissing_apply]; omega
  rw [card_edgeBoundaryFinset_eq_of_eq (congrArg (·.graphPower 2) (oddKappaSharpGraph_def κ)),
    kappaSharpGraph_square_cut_card_formula (by omega) (oddMissing κ) hm true]
  let r₂ : Fin κ := ⟨κ - 2, by omega⟩; let s₁ : Fin κ := ⟨κ - 1, by omega⟩
  have hmid (r : Fin κ) : (univ.filter fun s : Fin κ ↦
      (oddMissing κ r s || oddMissing κ s r) = false).card + (if r = r₂ then 1 else 0) = κ - 1 := by
    obtain ⟨s₀, hne01, hs_iff⟩ := oddMissing_bad_iff κ hκ hodd r
    by_cases hr : r = r₂
    · have hr2 : r.1 + 2 = κ := by subst hr; dsimp [r₂]; omega
      rw [show (univ.filter fun s : Fin κ ↦ (oddMissing κ r s || oddMissing κ s r) = false) =
          (univ.erase s₀).erase s₁ by
        ext s; simp only [mem_filter, mem_erase, ← Bool.not_eq_true, hs_iff s, not_or, hr2,
          mem_univ, ne_eq, true_and, and_true, Fin.ext_iff]; dsimp [s₁]
        exact ⟨fun ⟨h0, hs⟩ ↦ ⟨by omega, h0⟩, fun ⟨h1, h0⟩ ↦ ⟨h0, by omega⟩⟩,
        card_erase_of_mem (mem_erase.mpr ⟨(hne01 hr2).symm, mem_univ _⟩),
        card_erase_of_mem (mem_univ s₀), card_univ, Fintype.card_fin,
        ite_eq_left_iff.mpr fun h ↦ absurd hr h]; omega
    · have hr2 : r.1 + 2 ≠ κ := fun h ↦ hr (Fin.ext (by dsimp [r₂]; omega))
      rw [show (univ.filter fun s : Fin κ ↦ (oddMissing κ r s || oddMissing κ s r) = false) =
          univ.erase s₀ by
        ext s; rw [mem_filter, mem_erase, ← Bool.not_eq_true, hs_iff s]; simp [hr2],
        card_erase_of_mem (mem_univ s₀), card_univ, Fintype.card_fin,
        ite_eq_right_iff.mpr fun h ↦ absurd h hr, add_zero]
  have hsum : (∑ r : Fin κ, (univ.filter fun s : Fin κ ↦
      (oddMissing κ r s || oddMissing κ s r) = false).card) + 1 = κ * (κ - 1) := by
    simpa [sum_add_distrib, sum_ite_eq'] using sum_congr rfl fun r (_ : r ∈ univ) ↦ hmid r
  have hge : 1 ≤ κ * (κ - 1) := Nat.mul_pos (by omega) (by omega)
  rw [show (∑ r : Fin κ, (univ.filter fun s : Fin κ ↦
      (oddMissing κ r s || oddMissing κ s r) = false).card) = κ * (κ - 1) - 1 by omega]
  simp only [↓reduceIte]; zify [hge, show 1 ≤ κ by omega]; ring

/-- For odd `κ ≥ 3`, `(oddKappaSharpGraph κ).graphPower 2` is not maximally edge-connected. -/
theorem oddKappaSharpGraph_square_not_isMaximallyEdgeConnected (κ : ℕ) (hκ : 3 ≤ κ)
    (hodd : Odd κ) :
    ¬ ((oddKappaSharpGraph κ).graphPower 2).IsMaximallyEdgeConnected :=
  kappaSharp_square_not_isMaximallyEdgeConnected_of_cut (oddKappaSharpGraph κ) (κ * (κ + 1) + 1)
    (oddKappaSharpGraph_square_cut_card κ hκ hodd)
    (oddKappaSharpGraph_square_minDegree_ge κ (by omega)) (by nlinarith) (by omega)

/-- Edge-connectivity of `(oddKappaSharpGraph κ).graphPower 2` is `κ * (κ + 1) + 1` for odd
`κ ≥ 3` (`main.tex` L533–534, L549–550, `fig:graph-G5`). -/
theorem oddKappaSharpGraph_square_edgeConnectivity (κ : ℕ) (hκ : 3 ≤ κ) (hodd : Odd κ) :
    ((oddKappaSharpGraph κ).graphPower 2).edgeConnectivity =
      ((κ * (κ + 1) + 1 : ℕ) : ℕ∞) := by
  have hle : ((oddKappaSharpGraph κ).graphPower 2).edgeConnectivity ≤
      ((κ * (κ + 1) + 1 : ℕ) : ℕ∞) := by
    rw [← oddKappaSharpGraph_square_cut_card κ hκ hodd]
    exact edgeConnectivity_le_card_edgeBoundaryFinset _
      ⟨Sum.inl ⟨0, by positivity⟩, by simp⟩ ⟨Sum.inr (Sum.inr ⟨0, by positivity⟩), by simp⟩
  have hcut : (((kappaSharpGraph κ (oddMissing κ) true).graphPower 2).edgeBoundaryFinset
      (kappaSharpLeft κ)).card = κ * (κ + 1) + 1 := by
    rw [← card_edgeBoundaryFinset_eq_of_eq (congrArg (·.graphPower 2) (oddKappaSharpGraph_def κ))]
    exact oddKappaSharpGraph_square_cut_card κ hκ hodd
  have hge := kappaSharpGraph_square_le_edgeConnectivity_of_cut (by omega)
    (oddMissing κ) true (κ * (κ + 1) + 1) hcut (by nlinarith)
  rw [← oddKappaSharpGraph_def κ] at hge
  exact le_antisymm hle hge

/-- **Odd-`κ` construction properties (`main.tex` L533–550, `fig:graph-G5`)**: for odd `κ ≥ 3`,
`oddKappaSharpGraph κ` is `κ`-vertex-connected, its square is not maximally edge-connected, and
`λ((oddKappaSharpGraph κ)²) = κ * (κ + 1) + 1`. -/
theorem oddKappaSharpGraph_properties (κ : ℕ) (hκ : 3 ≤ κ) (hodd : Odd κ) :
    (oddKappaSharpGraph κ).IsVertexConnected κ ∧
      ¬ ((oddKappaSharpGraph κ).graphPower 2).IsMaximallyEdgeConnected ∧
      ((oddKappaSharpGraph κ).graphPower 2).edgeConnectivity =
        ((κ * (κ + 1) + 1 : ℕ) : ℕ∞) :=
  ⟨oddKappaSharpGraph_isVertexConnected κ hκ hodd,
    oddKappaSharpGraph_square_not_isMaximallyEdgeConnected κ hκ hodd,
    oddKappaSharpGraph_square_edgeConnectivity κ hκ hodd⟩

end OddKappa

end KappaSharpConstruction

end Papers.arxiv_2408_09020
