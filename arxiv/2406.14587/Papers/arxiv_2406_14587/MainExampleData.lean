module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Butyrin, Vladimir Gurvich, Anton
   Lutsenko, Mariya Naumova, Maxim Peskin, "A counterexample to conjecture "Catch 22"",
   arXiv:2406.14587, https://arxiv.org/abs/2406.14587. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.GraphicalGame.RankConditions

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Three-Player Counterexample Structure, Normal-Form Bridge, and Preference Profile

This module constructs the nine-vertex, three-player deterministic graphical game structure
`mainGame` from Section 4 ("Main example") of Butyrin, Gurvich, Lutsenko, Naumova, and Peskin
(`arXiv:2406.14587v1`) under standard Lean axioms:

1. **Graphical game structure and strategy spaces**: 9-position, 15-edge digraph `MainVertex`
   controlled by 3 players with `12 × 4 × 4 = 192` stationary strategy profiles (`mainStratEquiv0`,
   `mainStratEquiv1`, `mainStratEquiv2`, `mainStratEquiv`).
2. **Strongly connected components and normal-form bridge**: decomposition into 6 strongly
   connected components (transient `{s1}`, terminals `a1 = {a1}`, `a2 = {a2}`, and inner 2-cycles
   `c1 = {u1, u2}`, `c2 = {v1, u3}`, `c3 = {v2, v3}`), outcome equivalence
   `mainOutcomeEquiv : MainOutcome ≃ mainGame.Outcome`, computable transition/evaluation
   (`mainStep`, `mainEval`), and normal-form bridge `mainGame_normalForm_eq`.
3. **Preference profile**: strict preference profile `mainPref` (transported from `mainPref0` on
   `MainOutcome`) together with `_le_iff`/`_lt_iff` characterizations and terminal swap involution
   `swapTerminals`.

## Source correspondence

- `arXiv:2406.14587v1` (`main.tex`, Section 4, lines 764–855,
  Figure 1).

## Formalization Notes

- None in Figure 1 or the preference chains; Figure 2's normal-form table discrepancy (`a_1 ↔ a_2`
  swap) is formalized in `Papers/arxiv_2406_14587/Catch22Counterexample.lean`.
-/

public section

namespace Papers.arxiv_2406_14587

open Finset Function GameTheory Relation

/-! ### 1. Graphical Game Structure and Strategy Spaces -/

/-- The nine vertices of the counterexample digraph: initial `s1`, player-controlled cycle
positions `u1, v1, u2, v2, u3, v3`, and dead-end terminals `a1, a2`. -/
inductive MainVertex : Type
  | s1 | u1 | v1 | u2 | v2 | u3 | v3 | a1 | a2
  deriving DecidableEq, Repr

/-- Bijection between `MainVertex` and `Fin 9`. -/
def mainVertexEquivFin : MainVertex ≃ Fin 9 where
  toFun
    | .s1 => 0 | .u1 => 1 | .v1 => 2 | .u2 => 3 | .v2 => 4
    | .u3 => 5 | .v3 => 6 | .a1 => 7 | .a2 => 8
  invFun
    | 0 => .s1 | 1 => .u1 | 2 => .v1 | 3 => .u2 | 4 => .v2
    | 5 => .u3 | 6 => .v3 | 7 => .a1 | 8 => .a2
  left_inv v := by cases v <;> rfl
  right_inv k := by fin_cases k <;> rfl

/-- `Fintype` instance on `MainVertex` induced by `mainVertexEquivFin`. -/
instance instFintypeMainVertex : Fintype MainVertex :=
  Fintype.ofEquiv (Fin 9) mainVertexEquivFin.symm

theorem card_mainVertex : Fintype.card MainVertex = 9 :=
  (Fintype.card_congr mainVertexEquivFin).trans (Fintype.card_fin 9)

/-- Adjacency predicate of the counterexample digraph (`15` directed arcs). -/
@[expose] def mainAdj : MainVertex → MainVertex → Bool
  | .s1, .u2 | .s1, .v1 | .s1, .v2 => true
  | .u1, .u2 | .u1, .v1 => true
  | .u2, .u1 | .u2, .u3 => true
  | .v1, .u3 | .v1, .v2 => true
  | .u3, .v1 | .u3, .v3 => true
  | .v2, .v3 | .v2, .a1 => true
  | .v3, .v2 | .v3, .a2 => true
  | _, _ => false

/-- Thin `PLift`-valued quiver on `MainVertex` induced by `mainAdj`. -/
instance instQuiverMainVertex : Quiver.{0} MainVertex where
  Hom u v := PLift (mainAdj u v = true)

instance instFiniteHomMainVertex (u v : MainVertex) : Finite (u ⟶ v) :=
  @Finite.of_subsingleton _ ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩

private theorem not_nonempty_hom_a1 : ¬ Nonempty (Σ w : MainVertex, MainVertex.a1 ⟶ w) := by
  rintro ⟨w, ⟨hw⟩⟩; cases w <;> simp_all [mainAdj]

private theorem not_nonempty_hom_a2 : ¬ Nonempty (Σ w : MainVertex, MainVertex.a2 ⟶ w) := by
  rintro ⟨w, ⟨hw⟩⟩; cases w <;> simp_all [mainAdj]

private theorem isEmpty_hom_a1 : IsEmpty (Σ w : MainVertex, MainVertex.a1 ⟶ w) :=
  ⟨fun h ↦ not_nonempty_hom_a1 ⟨h⟩⟩

private theorem isEmpty_hom_a2 : IsEmpty (Σ w : MainVertex, MainVertex.a2 ⟶ w) :=
  ⟨fun h ↦ not_nonempty_hom_a2 ⟨h⟩⟩

/-- Player ownership of non-terminal positions: player `0` controls `{s1, u1, v1}`, player `1`
controls `{u2, v2}`, and player `2` controls `{u3, v3}`. -/
def mainPlayerOf : {v : MainVertex // Nonempty (Σ w : MainVertex, v ⟶ w)} → Fin 3
  | ⟨.s1, _⟩ | ⟨.u1, _⟩ | ⟨.v1, _⟩ => 0
  | ⟨.u2, _⟩ | ⟨.v2, _⟩ => 1
  | ⟨.u3, _⟩ | ⟨.v3, _⟩ => 2
  | ⟨.a1, h⟩ => False.elim (not_nonempty_hom_a1 h)
  | ⟨.a2, h⟩ => False.elim (not_nonempty_hom_a2 h)

/-- Three-player deterministic graphical game structure of the counterexample, starting at `s1`. -/
def mainGame : GraphicalGame (Fin 3) MainVertex where
  playerOf := mainPlayerOf
  init := .s1

private theorem nonempty_hom_of (u v : MainVertex) (h : mainAdj u v = true) :
    Nonempty (Σ w : MainVertex, u ⟶ w) := ⟨⟨v, PLift.up h⟩⟩

private theorem psigma_hom_ext {u : MainVertex} {p q : Σ' w : MainVertex, u ⟶ w} (h : p.1 = q.1) :
    p = q := by
  rcases p with ⟨w₁, ⟨h₁⟩⟩; rcases q with ⟨w₂, ⟨h₂⟩⟩; cases h; rfl

private theorem mainGame_s1_target (s : mainGame.Strategy 0) :
    (s ⟨⟨.s1, nonempty_hom_of .s1 .u2 rfl⟩, rfl⟩).1 = .u2 ∨
    (s ⟨⟨.s1, nonempty_hom_of .s1 .u2 rfl⟩, rfl⟩).1 = .v1 ∨
    (s ⟨⟨.s1, nonempty_hom_of .s1 .u2 rfl⟩, rfl⟩).1 = .v2 := by
  have h := (s ⟨⟨.s1, nonempty_hom_of .s1 .u2 rfl⟩, rfl⟩).2.down
  cases hw : (s ⟨⟨.s1, nonempty_hom_of .s1 .u2 rfl⟩, rfl⟩).1 <;> simp_all [mainAdj]

private theorem mainGame_u1_target (s : mainGame.Strategy 0) :
    (s ⟨⟨.u1, nonempty_hom_of .u1 .u2 rfl⟩, rfl⟩).1 = .u2 ∨
    (s ⟨⟨.u1, nonempty_hom_of .u1 .u2 rfl⟩, rfl⟩).1 = .v1 := by
  have h := (s ⟨⟨.u1, nonempty_hom_of .u1 .u2 rfl⟩, rfl⟩).2.down
  cases hw : (s ⟨⟨.u1, nonempty_hom_of .u1 .u2 rfl⟩, rfl⟩).1 <;> simp_all [mainAdj]

private theorem mainGame_v1_target (s : mainGame.Strategy 0) :
    (s ⟨⟨.v1, nonempty_hom_of .v1 .u3 rfl⟩, rfl⟩).1 = .u3 ∨
    (s ⟨⟨.v1, nonempty_hom_of .v1 .u3 rfl⟩, rfl⟩).1 = .v2 := by
  have h := (s ⟨⟨.v1, nonempty_hom_of .v1 .u3 rfl⟩, rfl⟩).2.down
  cases hw : (s ⟨⟨.v1, nonempty_hom_of .v1 .u3 rfl⟩, rfl⟩).1 <;> simp_all [mainAdj]

private theorem mainGame_u2_target (s : mainGame.Strategy 1) :
    (s ⟨⟨.u2, nonempty_hom_of .u2 .u1 rfl⟩, rfl⟩).1 = .u1 ∨
    (s ⟨⟨.u2, nonempty_hom_of .u2 .u1 rfl⟩, rfl⟩).1 = .u3 := by
  have h := (s ⟨⟨.u2, nonempty_hom_of .u2 .u1 rfl⟩, rfl⟩).2.down
  cases hw : (s ⟨⟨.u2, nonempty_hom_of .u2 .u1 rfl⟩, rfl⟩).1 <;> simp_all [mainAdj]

private theorem mainGame_v2_target (s : mainGame.Strategy 1) :
    (s ⟨⟨.v2, nonempty_hom_of .v2 .v3 rfl⟩, rfl⟩).1 = .v3 ∨
    (s ⟨⟨.v2, nonempty_hom_of .v2 .v3 rfl⟩, rfl⟩).1 = .a1 := by
  have h := (s ⟨⟨.v2, nonempty_hom_of .v2 .v3 rfl⟩, rfl⟩).2.down
  cases hw : (s ⟨⟨.v2, nonempty_hom_of .v2 .v3 rfl⟩, rfl⟩).1 <;> simp_all [mainAdj]

private theorem mainGame_u3_target (s : mainGame.Strategy 2) :
    (s ⟨⟨.u3, nonempty_hom_of .u3 .v1 rfl⟩, rfl⟩).1 = .v1 ∨
    (s ⟨⟨.u3, nonempty_hom_of .u3 .v1 rfl⟩, rfl⟩).1 = .v3 := by
  have h := (s ⟨⟨.u3, nonempty_hom_of .u3 .v1 rfl⟩, rfl⟩).2.down
  cases hw : (s ⟨⟨.u3, nonempty_hom_of .u3 .v1 rfl⟩, rfl⟩).1 <;> simp_all [mainAdj]

private theorem mainGame_v3_target (s : mainGame.Strategy 2) :
    (s ⟨⟨.v3, nonempty_hom_of .v3 .v2 rfl⟩, rfl⟩).1 = .v2 ∨
    (s ⟨⟨.v3, nonempty_hom_of .v3 .v2 rfl⟩, rfl⟩).1 = .a2 := by
  have h := (s ⟨⟨.v3, nonempty_hom_of .v3 .v2 rfl⟩, rfl⟩).2.down
  cases hw : (s ⟨⟨.v3, nonempty_hom_of .v3 .v2 rfl⟩, rfl⟩).1 <;> simp_all [mainAdj]

/-- Equivalence between player `0`'s stationary strategies in `mainGame` and `Fin 12`. -/
def mainStratEquiv0 : mainGame.Strategy 0 ≃ Fin 12 where
  toFun s :=
    let ds : ℕ :=
      match (s ⟨⟨.s1, nonempty_hom_of .s1 .u2 rfl⟩, rfl⟩).1 with
      | .u2 => 0 | .v1 => 4 | _ => 8
    let du : ℕ :=
      match (s ⟨⟨.u1, nonempty_hom_of .u1 .u2 rfl⟩, rfl⟩).1 with
      | .u2 => 0 | _ => 2
    let dv : ℕ :=
      match (s ⟨⟨.v1, nonempty_hom_of .v1 .u3 rfl⟩, rfl⟩).1 with
      | .u3 => 0 | _ => 1
    ⟨ds + du + dv, by
      rcases mainGame_s1_target s with hs | hs | hs <;>
        rcases mainGame_u1_target s with hu | hu <;>
        rcases mainGame_v1_target s with hv | hv <;>
        simp [ds, du, dv, hs, hu, hv]⟩
  invFun k v := match v with
    | ⟨⟨.s1, _⟩, _⟩ =>
      match k.1 / 4 with
      | 0 => ⟨.u2, PLift.up rfl⟩
      | 1 => ⟨.v1, PLift.up rfl⟩
      | _ => ⟨.v2, PLift.up rfl⟩
    | ⟨⟨.u1, _⟩, _⟩ =>
      if (k.1 / 2) % 2 = 0 then ⟨.u2, PLift.up rfl⟩ else ⟨.v1, PLift.up rfl⟩
    | ⟨⟨.v1, _⟩, _⟩ =>
      if k.1 % 2 = 0 then ⟨.u3, PLift.up rfl⟩ else ⟨.v2, PLift.up rfl⟩
    | ⟨⟨.u2, _⟩, hp⟩ | ⟨⟨.v2, _⟩, hp⟩ | ⟨⟨.u3, _⟩, hp⟩ | ⟨⟨.v3, _⟩, hp⟩ =>
      False.elim (by cases hp)
    | ⟨⟨.a1, h⟩, _⟩ => False.elim (not_nonempty_hom_a1 h)
    | ⟨⟨.a2, h⟩, _⟩ => False.elim (not_nonempty_hom_a2 h)
  left_inv s := by
    funext ⟨⟨v, hv⟩, hp⟩
    cases v with
    | s1 | u1 | v1 =>
      apply psigma_hom_ext
      rcases mainGame_s1_target s with hs | hs | hs <;>
        rcases mainGame_u1_target s with hu | hu <;>
        rcases mainGame_v1_target s with hv1 | hv1 <;>
        simp [hs, hu, hv1]
    | u2 | v2 | u3 | v3 => exact False.elim (by cases hp)
    | a1 => exact False.elim (not_nonempty_hom_a1 hv)
    | a2 => exact False.elim (not_nonempty_hom_a2 hv)
  right_inv k := by fin_cases k <;> rfl

/-- Equivalence between player `1`'s stationary strategies in `mainGame` and `Fin 4`. -/
def mainStratEquiv1 : mainGame.Strategy 1 ≃ Fin 4 where
  toFun s :=
    let du : ℕ :=
      match (s ⟨⟨.u2, nonempty_hom_of .u2 .u1 rfl⟩, rfl⟩).1 with
      | .u1 => 0 | _ => 2
    let dv : ℕ :=
      match (s ⟨⟨.v2, nonempty_hom_of .v2 .v3 rfl⟩, rfl⟩).1 with
      | .v3 => 0 | _ => 1
    ⟨du + dv, by
      rcases mainGame_u2_target s with hu | hu <;>
        rcases mainGame_v2_target s with hv | hv <;>
        simp [du, dv, hu, hv]⟩
  invFun k v := match v with
    | ⟨⟨.u2, _⟩, _⟩ =>
      if k.1 / 2 = 0 then ⟨.u1, PLift.up rfl⟩ else ⟨.u3, PLift.up rfl⟩
    | ⟨⟨.v2, _⟩, _⟩ =>
      if k.1 % 2 = 0 then ⟨.v3, PLift.up rfl⟩ else ⟨.a1, PLift.up rfl⟩
    | ⟨⟨.s1, _⟩, hp⟩ | ⟨⟨.u1, _⟩, hp⟩ | ⟨⟨.v1, _⟩, hp⟩ | ⟨⟨.u3, _⟩, hp⟩ | ⟨⟨.v3, _⟩, hp⟩ =>
      False.elim (by cases hp)
    | ⟨⟨.a1, h⟩, _⟩ => False.elim (not_nonempty_hom_a1 h)
    | ⟨⟨.a2, h⟩, _⟩ => False.elim (not_nonempty_hom_a2 h)
  left_inv s := by
    funext ⟨⟨v, hv⟩, hp⟩
    cases v with
    | u2 =>
      apply psigma_hom_ext
      rcases mainGame_u2_target s with hu | hu <;>
        rcases mainGame_v2_target s with hv2 | hv2 <;>
        simp [hu, hv2]
    | v2 =>
      apply psigma_hom_ext
      rcases mainGame_u2_target s with hu | hu <;>
        rcases mainGame_v2_target s with hv2 | hv2 <;>
        simp [hu, hv2]
    | s1 | u1 | v1 | u3 | v3 => exact False.elim (by cases hp)
    | a1 => exact False.elim (not_nonempty_hom_a1 hv)
    | a2 => exact False.elim (not_nonempty_hom_a2 hv)
  right_inv k := by fin_cases k <;> rfl

/-- Equivalence between player `2`'s stationary strategies in `mainGame` and `Fin 4`. -/
def mainStratEquiv2 : mainGame.Strategy 2 ≃ Fin 4 where
  toFun s :=
    let du : ℕ :=
      match (s ⟨⟨.u3, nonempty_hom_of .u3 .v1 rfl⟩, rfl⟩).1 with
      | .v1 => 0 | _ => 2
    let dv : ℕ :=
      match (s ⟨⟨.v3, nonempty_hom_of .v3 .v2 rfl⟩, rfl⟩).1 with
      | .v2 => 0 | _ => 1
    ⟨du + dv, by
      rcases mainGame_u3_target s with hu | hu <;>
        rcases mainGame_v3_target s with hv | hv <;>
        simp [du, dv, hu, hv]⟩
  invFun k v := match v with
    | ⟨⟨.u3, _⟩, _⟩ =>
      if k.1 / 2 = 0 then ⟨.v1, PLift.up rfl⟩ else ⟨.v3, PLift.up rfl⟩
    | ⟨⟨.v3, _⟩, _⟩ =>
      if k.1 % 2 = 0 then ⟨.v2, PLift.up rfl⟩ else ⟨.a2, PLift.up rfl⟩
    | ⟨⟨.s1, _⟩, hp⟩ | ⟨⟨.u1, _⟩, hp⟩ | ⟨⟨.v1, _⟩, hp⟩ | ⟨⟨.u2, _⟩, hp⟩ | ⟨⟨.v2, _⟩, hp⟩ =>
      False.elim (by cases hp)
    | ⟨⟨.a1, h⟩, _⟩ => False.elim (not_nonempty_hom_a1 h)
    | ⟨⟨.a2, h⟩, _⟩ => False.elim (not_nonempty_hom_a2 h)
  left_inv s := by
    funext ⟨⟨v, hv⟩, hp⟩
    cases v with
    | u3 =>
      apply psigma_hom_ext
      rcases mainGame_u3_target s with hu | hu <;>
        rcases mainGame_v3_target s with hv3 | hv3 <;>
        simp [hu, hv3]
    | v3 =>
      apply psigma_hom_ext
      rcases mainGame_u3_target s with hu | hu <;>
        rcases mainGame_v3_target s with hv3 | hv3 <;>
        simp [hu, hv3]
    | s1 | u1 | v1 | u2 | v2 => exact False.elim (by cases hp)
    | a1 => exact False.elim (not_nonempty_hom_a1 hv)
    | a2 => exact False.elim (not_nonempty_hom_a2 hv)
  right_inv k := by fin_cases k <;> rfl

/-- Equivalence between `mainGame.StrategyProfile` and `Fin 12 × Fin 4 × Fin 4`. -/
def mainStratEquiv : mainGame.StrategyProfile ≃ (Fin 12 × Fin 4 × Fin 4) where
  toFun x := (mainStratEquiv0 (x 0), mainStratEquiv1 (x 1), mainStratEquiv2 (x 2))
  invFun p i := match i with
    | 0 => mainStratEquiv0.symm p.1
    | 1 => mainStratEquiv1.symm p.2.1
    | 2 => mainStratEquiv2.symm p.2.2
  left_inv x := by funext i; fin_cases i <;> simp
  right_inv p := by rcases p with ⟨p1, p2, p3⟩; simp

@[simp] theorem mainStratEquiv_update_0 (x : mainGame.StrategyProfile) (y : mainGame.Strategy 0) :
    mainStratEquiv (Function.update x 0 y) =
      (mainStratEquiv0 y, (mainStratEquiv x).2.1, (mainStratEquiv x).2.2) := by
  simp [mainStratEquiv]

@[simp] theorem mainStratEquiv_update_1 (x : mainGame.StrategyProfile) (y : mainGame.Strategy 1) :
    mainStratEquiv (Function.update x 1 y) =
      ((mainStratEquiv x).1, mainStratEquiv1 y, (mainStratEquiv x).2.2) := by
  simp [mainStratEquiv]

@[simp] theorem mainStratEquiv_update_2 (x : mainGame.StrategyProfile) (y : mainGame.Strategy 2) :
    mainStratEquiv (Function.update x 2 y) =
      ((mainStratEquiv x).1, (mainStratEquiv x).2.1, mainStratEquiv2 y) := by
  simp [mainStratEquiv]

theorem card_mainGame_strategy_0 (inst : Fintype (mainGame.Strategy 0)) :
    @Fintype.card (mainGame.Strategy 0) inst = 12 :=
  (@Fintype.card_congr _ _ inst _ mainStratEquiv0).trans (Fintype.card_fin 12)

theorem card_mainGame_strategy_1 (inst : Fintype (mainGame.Strategy 1)) :
    @Fintype.card (mainGame.Strategy 1) inst = 4 :=
  (@Fintype.card_congr _ _ inst _ mainStratEquiv1).trans (Fintype.card_fin 4)

theorem card_mainGame_strategy_2 (inst : Fintype (mainGame.Strategy 2)) :
    @Fintype.card (mainGame.Strategy 2) inst = 4 :=
  (@Fintype.card_congr _ _ inst _ mainStratEquiv2).trans (Fintype.card_fin 4)

theorem card_mainGame_strategyProfile (inst : Fintype mainGame.StrategyProfile) :
    @Fintype.card mainGame.StrategyProfile inst = 192 := by
  refine (@Fintype.card_congr _ _ inst _ mainStratEquiv).trans ?_
  simp only [Fintype.card_prod, Fintype.card_fin]

/-! ### 2. Strongly Connected Components, Outcomes, and Normal-Form Bridge -/

private def mainLayer : MainVertex → ℕ
  | .s1 => 0
  | .u1 | .u2 => 1
  | .v1 | .u3 => 2
  | .v2 | .v3 => 3
  | .a1 => 4
  | .a2 => 5

private theorem mainLayer_le_of_adj {u v : MainVertex} (h : mainGame.toDigraph.Adj u v) :
    mainLayer u ≤ mainLayer v := by
  rw [mainGame.toDigraph_adj] at h
  rcases h with ⟨⟨hadj⟩⟩
  cases u <;> cases v <;> simp_all [mainAdj, mainLayer]

private theorem mainLayer_le_of_reflTransGen {u v : MainVertex}
    (h : ReflTransGen mainGame.toDigraph.Adj u v) : mainLayer u ≤ mainLayer v := by
  induction h with
  | refl => exact le_rfl
  | tail _ hxy ih => exact ih.trans (mainLayer_le_of_adj hxy)

private theorem mainLayer_eq_of_toSCC_eq {u v : MainVertex}
    (h : mainGame.toDigraph.toSCC u = mainGame.toDigraph.toSCC v) :
    mainLayer u = mainLayer v := by
  rw [Digraph.toSCC_eq_iff] at h
  exact le_antisymm (mainLayer_le_of_reflTransGen h.1) (mainLayer_le_of_reflTransGen h.2)

private theorem toSCC_s1_transient :
    mainGame.IsTransientSCC (mainGame.toDigraph.toSCC .s1) := by
  rw [GraphicalGame.isTransientSCC_iff]
  refine ⟨.s1, ?_, nonempty_hom_of .s1 .u2 rfl, ⟨fun ⟨h⟩ ↦ by cases h⟩⟩
  ext u; simp only [Digraph.SCC.mem_carrier, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hml := mainLayer_eq_of_toSCC_eq h
  cases u <;> simp_all [mainLayer]

private theorem adj_sym_pair {a b : MainVertex} (hab : mainAdj a b = true)
    (hba : mainAdj b a = true) :
    ReflTransGen mainGame.toDigraph.Adj b a ∧ ReflTransGen mainGame.toDigraph.Adj a b :=
  ⟨.single (mainGame.toDigraph_adj.mpr ⟨PLift.up hba⟩),
   .single (mainGame.toDigraph_adj.mpr ⟨PLift.up hab⟩)⟩

private theorem not_isTransientSCC_of_pair {a : MainVertex} (b : MainVertex) (hne : a ≠ b)
    (hab : mainAdj a b = true) (hba : mainAdj b a = true) :
    ¬ mainGame.IsTransientSCC (mainGame.toDigraph.toSCC a) := by
  rw [GraphicalGame.isTransientSCC_iff]
  intro ⟨w, hcar, _, _⟩
  have hwa : a ∈ (mainGame.toDigraph.toSCC a).carrier := rfl
  rw [hcar, Set.mem_singleton_iff] at hwa; subst hwa
  have hzb : b ∈ (mainGame.toDigraph.toSCC a).carrier :=
    Digraph.toSCC_eq_iff.mpr (adj_sym_pair hab hba)
  rw [hcar, Set.mem_singleton_iff] at hzb
  exact hne hzb.symm

private theorem not_isTransientSCC_of_ne_s1 {v : MainVertex} (hv : v ≠ .s1) :
    ¬ mainGame.IsTransientSCC (mainGame.toDigraph.toSCC v) := by
  cases v with
  | s1 => exact (hv rfl).elim
  | u1 => exact not_isTransientSCC_of_pair .u2 (by decide) rfl rfl
  | u2 => exact not_isTransientSCC_of_pair .u1 (by decide) rfl rfl
  | v1 => exact not_isTransientSCC_of_pair .u3 (by decide) rfl rfl
  | u3 => exact not_isTransientSCC_of_pair .v1 (by decide) rfl rfl
  | v2 => exact not_isTransientSCC_of_pair .v3 (by decide) rfl rfl
  | v3 => exact not_isTransientSCC_of_pair .v2 (by decide) rfl rfl
  | a1 =>
    exact mainGame.not_isTransientSCC_of_isSink
      (mainGame.isSink_toSCC_of_isEmpty .a1 isEmpty_hom_a1)
  | a2 =>
    exact mainGame.not_isTransientSCC_of_isSink
      (mainGame.isSink_toSCC_of_isEmpty .a2 isEmpty_hom_a2)

/-- The five outcomes of `mainGame`: terminal positions `a1, a2` and cyclic components
`c1 = {u1, u2}`, `c2 = {v1, u3}`, `c3 = {v2, v3}`. -/
inductive MainOutcome : Type
  | a1 | a2 | c1 | c2 | c3
  deriving DecidableEq, Repr

/-- Bijection between `MainOutcome` and `Fin 5`. -/
def mainOutcomeEquivFin : MainOutcome ≃ Fin 5 where
  toFun | .a1 => 0 | .a2 => 1 | .c1 => 2 | .c2 => 3 | .c3 => 4
  invFun | 0 => .a1 | 1 => .a2 | 2 => .c1 | 3 => .c2 | 4 => .c3
  left_inv m := by cases m <;> rfl
  right_inv k := by fin_cases k <;> rfl

/-- `Fintype` instance on `MainOutcome` induced by `mainOutcomeEquivFin`. -/
instance instFintypeMainOutcome : Fintype MainOutcome :=
  Fintype.ofEquiv (Fin 5) mainOutcomeEquivFin.symm

/-- Canonical vertex representative for each symbolic outcome in `MainOutcome`. -/
def mainOutcomeToVertex : MainOutcome → MainVertex
  | .a1 => .a1
  | .a2 => .a2
  | .c1 => .u1
  | .c2 => .v1
  | .c3 => .v2

/-- Projection mapping each vertex of `MainVertex` to its symbolic outcome class. -/
@[expose] def vertexToMainOutcome : MainVertex → MainOutcome
  | .s1 | .a1 => .a1
  | .a2 => .a2
  | .u1 | .u2 => .c1
  | .v1 | .u3 => .c2
  | .v2 | .v3 => .c3

private theorem vertexToMainOutcome_eq_of_toSCC_eq {u v : MainVertex}
    (h : mainGame.toDigraph.toSCC u = mainGame.toDigraph.toSCC v) :
    vertexToMainOutcome u = vertexToMainOutcome v := by
  have hml := mainLayer_eq_of_toSCC_eq h
  cases u <;> cases v <;> simp_all [mainLayer, vertexToMainOutcome]

/-- Bijection between the five symbolic outcomes `MainOutcome` and `mainGame.Outcome`. -/
noncomputable def mainOutcomeEquiv : MainOutcome ≃ mainGame.Outcome where
  toFun m :=
    ⟨mainGame.toDigraph.toSCC (mainOutcomeToVertex m),
      not_isTransientSCC_of_ne_s1 (by cases m <;> decide)⟩
  invFun ω := Quotient.liftOn ω.1 vertexToMainOutcome fun _ _ h ↦
    vertexToMainOutcome_eq_of_toSCC_eq (Digraph.toSCC_eq_iff.mpr
      ⟨Digraph.nonempty_arrowWalk_iff_reflTransGen.mp h.1,
       Digraph.nonempty_arrowWalk_iff_reflTransGen.mp h.2⟩)
  left_inv m := by cases m <;> rfl
  right_inv := by
    rintro ⟨C, hnt⟩
    obtain ⟨v, rfl⟩ := mainGame.toDigraph.toSCC_surjective C
    cases v with
    | s1 => exact False.elim (hnt toSCC_s1_transient)
    | u1 | v1 | v2 | a1 | a2 => rfl
    | u2 => exact Subtype.ext (Digraph.toSCC_eq_iff.mpr (adj_sym_pair rfl rfl))
    | u3 => exact Subtype.ext (Digraph.toSCC_eq_iff.mpr (adj_sym_pair rfl rfl))
    | v3 => exact Subtype.ext (Digraph.toSCC_eq_iff.mpr (adj_sym_pair rfl rfl))

private theorem mainOutcomeEquiv_symm_eq (ω : mainGame.Outcome) {v : MainVertex}
    (h : ω.1 = mainGame.toDigraph.toSCC v) :
    mainOutcomeEquiv.symm ω = vertexToMainOutcome v := by
  rcases ω with ⟨C, hnt⟩; cases h; rfl

theorem mainOutcome_a1_isTerminal : (mainOutcomeEquiv .a1).IsTerminal :=
  GraphicalGame.Outcome.isTerminal_iff.mpr (mainGame.isSink_toSCC_of_isEmpty .a1 isEmpty_hom_a1)

theorem mainOutcome_a2_isTerminal : (mainOutcomeEquiv .a2).IsTerminal :=
  GraphicalGame.Outcome.isTerminal_iff.mpr (mainGame.isSink_toSCC_of_isEmpty .a2 isEmpty_hom_a2)

private theorem not_isSink_toSCC_of_edge {u w : MainVertex} (hadj : mainAdj u w = true)
    (hl : mainLayer u ≠ mainLayer w) : ¬ (mainGame.toDigraph.toSCC u).IsSink := by
  intro hsink
  have hw := hsink.mem_carrier_of_adj (Digraph.SCC.mem_carrier_self _ u)
    (mainGame.toDigraph_adj.mpr ⟨PLift.up hadj⟩)
  exact hl (mainLayer_eq_of_toSCC_eq hw.symm)

theorem mainOutcome_c1_isInner : (mainOutcomeEquiv .c1).IsInner :=
  GraphicalGame.Outcome.isInner_iff.mpr
    (not_isSink_toSCC_of_edge (u := .u1) (w := .v1) rfl (by decide))

theorem mainOutcome_c2_isInner : (mainOutcomeEquiv .c2).IsInner :=
  GraphicalGame.Outcome.isInner_iff.mpr
    (not_isSink_toSCC_of_edge (u := .v1) (w := .v2) rfl (by decide))

theorem mainOutcome_c3_isInner : (mainOutcomeEquiv .c3).IsInner :=
  GraphicalGame.Outcome.isInner_iff.mpr
    (not_isSink_toSCC_of_edge (u := .v2) (w := .a1) rfl (by decide))

theorem mainOutcome_isTerminal_iff (m : MainOutcome) :
    (mainOutcomeEquiv m).IsTerminal ↔ m = .a1 ∨ m = .a2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · cases m with
    | a1 => exact Or.inl rfl
    | a2 => exact Or.inr rfl
    | c1 => exact False.elim (GraphicalGame.Outcome.isTerminal_iff_not_isInner.mp h
        mainOutcome_c1_isInner)
    | c2 => exact False.elim (GraphicalGame.Outcome.isTerminal_iff_not_isInner.mp h
        mainOutcome_c2_isInner)
    | c3 => exact False.elim (GraphicalGame.Outcome.isTerminal_iff_not_isInner.mp h
        mainOutcome_c3_isInner)
  · rcases h with rfl | rfl; exacts [mainOutcome_a1_isTerminal, mainOutcome_a2_isTerminal]

@[simp] theorem mainOutcome_val_isSink_iff (m : MainOutcome) :
    (mainOutcomeEquiv m).1.IsSink ↔ m = .a1 ∨ m = .a2 :=
  GraphicalGame.Outcome.isTerminal_iff.symm.trans (mainOutcome_isTerminal_iff m)

theorem mainOutcome_isInner_iff (m : MainOutcome) :
    (mainOutcomeEquiv m).IsInner ↔ m = .c1 ∨ m = .c2 ∨ m = .c3 := by
  rw [GraphicalGame.Outcome.isInner_iff_not_isTerminal, mainOutcome_isTerminal_iff]
  cases m <;> decide

/-- Computable one-step transition induced by indexed strategy profile `(p1, p2, p3)`. -/
@[expose] def mainStep (p : Fin 12 × Fin 4 × Fin 4) : MainVertex → MainVertex
  | .s1 => match p.1.1 / 4 with | 0 => .u2 | 1 => .v1 | _ => .v2
  | .u1 => if (p.1.1 / 2) % 2 = 0 then .u2 else .v1
  | .v1 => if p.1.1 % 2 = 0 then .u3 else .v2
  | .u2 => if p.2.1.1 / 2 = 0 then .u1 else .u3
  | .v2 => if p.2.1.1 % 2 = 0 then .v3 else .a1
  | .u3 => if p.2.2.1 / 2 = 0 then .v1 else .v3
  | .v3 => if p.2.2.1 % 2 = 0 then .v2 else .a2
  | .a1 => .a1
  | .a2 => .a2

/-- Computable normal-form outcome of `mainGame` at indexed strategy profile `p`. -/
@[expose] def mainEval (p : Fin 12 × Fin 4 × Fin 4) : MainOutcome :=
  vertexToMainOutcome ((mainStep p)^[9] .s1)

private theorem mainGame_step_eq (x : mainGame.StrategyProfile) (v : MainVertex) :
    mainGame.step x v = mainStep (mainStratEquiv x) v := by
  have hx0 : x 0 = mainStratEquiv0.symm (mainStratEquiv x).1 :=
    (mainStratEquiv0.symm_apply_apply (x 0)).symm
  have hx1 : x 1 = mainStratEquiv1.symm (mainStratEquiv x).2.1 :=
    (mainStratEquiv1.symm_apply_apply (x 1)).symm
  have hx2 : x 2 = mainStratEquiv2.symm (mainStratEquiv x).2.2 :=
    (mainStratEquiv2.symm_apply_apply (x 2)).symm
  cases v with
  | s1 =>
    rw [mainGame.step_eq_of_playerOf x (nonempty_hom_of .s1 .u2 rfl) (i := 0) rfl, hx0]
    dsimp [mainStratEquiv0, mainStep]
    cases (mainStratEquiv x).1.1 / 4 with
    | zero => rfl
    | succ n => cases n <;> rfl
  | u1 =>
    rw [mainGame.step_eq_of_playerOf x (nonempty_hom_of .u1 .u2 rfl) (i := 0) rfl, hx0]
    dsimp [mainStratEquiv0, mainStep]; split_ifs <;> rfl
  | v1 =>
    rw [mainGame.step_eq_of_playerOf x (nonempty_hom_of .v1 .u3 rfl) (i := 0) rfl, hx0]
    dsimp [mainStratEquiv0, mainStep]; split_ifs <;> rfl
  | u2 =>
    rw [mainGame.step_eq_of_playerOf x (nonempty_hom_of .u2 .u1 rfl) (i := 1) rfl, hx1]
    dsimp [mainStratEquiv1, mainStep]; split_ifs <;> rfl
  | v2 =>
    rw [mainGame.step_eq_of_playerOf x (nonempty_hom_of .v2 .v3 rfl) (i := 1) rfl, hx1]
    dsimp [mainStratEquiv1, mainStep]; split_ifs <;> rfl
  | u3 =>
    rw [mainGame.step_eq_of_playerOf x (nonempty_hom_of .u3 .v1 rfl) (i := 2) rfl, hx2]
    dsimp [mainStratEquiv2, mainStep]; split_ifs <;> rfl
  | v3 =>
    rw [mainGame.step_eq_of_playerOf x (nonempty_hom_of .v3 .v2 rfl) (i := 2) rfl, hx2]
    dsimp [mainStratEquiv2, mainStep]; split_ifs <;> rfl
  | a1 => exact mainGame.step_of_isEmpty x isEmpty_hom_a1
  | a2 => exact mainGame.step_of_isEmpty x isEmpty_hom_a2

private theorem mainGame_play_eq (x : mainGame.StrategyProfile) (t : ℕ) :
    mainGame.play x t = (mainStep (mainStratEquiv x))^[t] .s1 := by
  induction t with
  | zero => rw [mainGame.play_zero]; rfl
  | succ t ih =>
    rw [mainGame.play_succ, Function.iterate_succ_apply', ← ih, mainGame_step_eq]

/-- Bridge theorem identifying `mainGame.normalForm x` with `mainEval (mainStratEquiv x)`. -/
theorem mainGame_normalForm_eq (x : mainGame.StrategyProfile) :
    mainOutcomeEquiv.symm (mainGame.normalForm x) = mainEval (mainStratEquiv x) := by
  rw [mainOutcomeEquiv_symm_eq _ (mainGame.normalForm_val x), card_mainVertex, mainGame_play_eq]
  rfl

/-! ### 3. Preference Profile and Terminal Swap -/

/-- Numerical rank index (from worst `0` to best `4`) of each player's preference order. -/
@[expose] def mainOrderRank : Fin 3 → MainOutcome → Fin 5
  | 0, .c1 => 0 | 0, .a1 => 1 | 0, .c2 => 2 | 0, .c3 => 3 | 0, .a2 => 4
  | 1, .a2 => 0 | 1, .c1 => 1 | 1, .c2 => 2 | 1, .a1 => 3 | 1, .c3 => 4
  | 2, .c3 => 0 | 2, .c1 => 1 | 2, .a2 => 2 | 2, .c2 => 3 | 2, .a1 => 4

private theorem mainOrderRank_injective (i : Fin 3) : Injective (mainOrderRank i) := by
  fin_cases i <;> intro x y h <;> cases x <;> cases y <;> simp_all [mainOrderRank]

/-- Strict linear preference profile on `MainOutcome`. -/
@[instance_reducible]
def mainPref0 (i : Fin 3) : LinearOrder MainOutcome :=
  LinearOrder.lift' (mainOrderRank i) (mainOrderRank_injective i)

@[simp] theorem mainPref0_le_iff (i : Fin 3) {x y : MainOutcome} :
    (mainPref0 i).le x y ↔ mainOrderRank i x ≤ mainOrderRank i y := by rfl

@[simp] theorem mainPref0_lt_iff (i : Fin 3) {x y : MainOutcome} :
    (mainPref0 i).lt x y ↔ mainOrderRank i x < mainOrderRank i y := by rfl

/-- Strict linear preference profile transported to `mainGame.Outcome`. -/
@[instance_reducible]
noncomputable def mainPref (i : Fin 3) : LinearOrder mainGame.Outcome :=
  transferLinearOrder mainOutcomeEquiv.symm (mainPref0 i)

theorem mainPref_le (i : Fin 3) {ω₁ ω₂ : mainGame.Outcome} :
    (mainPref i).le ω₁ ω₂ ↔
      mainOrderRank i (mainOutcomeEquiv.symm ω₁) ≤ mainOrderRank i (mainOutcomeEquiv.symm ω₂) := by
  simp

theorem mainPref_lt (i : Fin 3) {ω₁ ω₂ : mainGame.Outcome} :
    (mainPref i).lt ω₁ ω₂ ↔
      mainOrderRank i (mainOutcomeEquiv.symm ω₁) < mainOrderRank i (mainOutcomeEquiv.symm ω₂) := by
  simp

theorem mainPref_le_iff (i : Fin 3) {x y : MainOutcome} :
    (mainPref i).le (mainOutcomeEquiv x) (mainOutcomeEquiv y) ↔
      mainOrderRank i x ≤ mainOrderRank i y := by simp

theorem mainPref_lt_iff (i : Fin 3) {x y : MainOutcome} :
    (mainPref i).lt (mainOutcomeEquiv x) (mainOutcomeEquiv y) ↔
      mainOrderRank i x < mainOrderRank i y := by simp

/-- Involution on `MainOutcome` transposing terminal outcomes `a1 ↔ a2` and fixing `c1, c2, c3`. -/
@[expose] def swapTerminals : MainOutcome → MainOutcome
  | .a1 => .a2 | .a2 => .a1
  | .c1 => .c1 | .c2 => .c2 | .c3 => .c3

@[simp] theorem swapTerminals_swapTerminals (m : MainOutcome) :
    swapTerminals (swapTerminals m) = m := by
  cases m <;> rfl

end Papers.arxiv_2406_14587

end
