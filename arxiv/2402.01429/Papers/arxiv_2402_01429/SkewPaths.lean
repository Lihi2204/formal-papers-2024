module

/- Source paper attribution (adapted work):
   Adapted from: Helmut Prodinger, "Prefixes of Stanley's Catalan paths with odd returns to the
   x-axis -- standard version and skew Catalan-Stanley paths", arXiv:2402.01429 (v1),
   https://arxiv.org/abs/2402.01429. Copyright (c) 2024 Helmut Prodinger, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author is implied.
-/

public import Mathlib.Algebra.BigOperators.Fin

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Skew Dyck Paths, Skew Stanley-Dyck Prefixes, and the 5-Layer Automaton

Formalization of Section 3 of Helmut Prodinger, *Prefixes of Stanley's Catalan paths with odd
returns to the $x$-axis -- standard version and skew Catalan-Stanley paths* (`arXiv:2402.01429v1`,
lines 424–655): skew Dyck steps `(U, D, R)` without `(U, R)`/`(R, U)` overlaps, the 3-layer
automaton (`figskew`), the Stanley odd-return restriction, the 5-layer state partition
`(E, F, G, H, K)`, the exact finite-set recurrences, and completable prefixes (showing
`IsSkewEState 1` is the dead-end family, first appearing at length `7` with count `2`).

## Main declarations

- `Combinatorics.SkewDyckStep`, `dxGeom`, `dy`: step alphabet (`U`, `D`, `R`) and displacements.
- `Combinatorics.skewUpCount`, `skewDownCount`, `skewHeight`, `NoSkewOverlap`,
  `IsSkewDyckPrefix`, `IsSkewDyckWord`: step counts, height, non-overlap, prefixes, and words.
- `Combinatorics.SkewDyckLayer`, `skewDyckStepState`, `skewDyckRun`, `skewDyckRun_eq_some_iff`,
  `isSkewDyckPrefix_iff_isSome_skewDyckRun`: 3-layer automaton (`up`, `down`, `red`).
- `Combinatorics.skewTrailingDownLen`, `IsSkewStanleyOddReturns`, `IsSkewStanleyPrefix`,
  `IsSkewStanleyWord`: trailing `.D`/`.R` run length and Stanley odd-return prefixes/words.
- `Combinatorics.IsSkewEState`–`IsSkewKState`, `skewESet`–`skewKSet`, `skewECount`–`skewKCount`,
  `skewStanleyPrefixCount_eq_sum`, `skewStanleyWordCount_eq_succ`: 5-layer state partition,
  finite sets, vanishing bounds, exhaustive partition, and `H_0 + K_0`.
- `Combinatorics.skewECount_succ`, `skewFCount_succ`, `skewGCount_zero`, `skewGCount_one_succ`,
  `skewGCount_succ_succ`, `skewHCount_succ`, `skewKCount_succ`: exact 5-layer recurrences.
- `Combinatorics.isCompletable_skewStanleyPrefix_iff`, `skewECount_one_seven`,
  `not_completable_witness₁`, `not_completable_witness₂`: completable prefixes and witnesses.

## Source correspondence

`main.tex` (`arXiv:2402.01429v1`, Section 3, lines 424–655):
- Lines 426–428: `SkewDyckStep`, `dxGeom`, `dy`, `NoSkewOverlap`, `IsSkewDyckPrefix`,
  `IsSkewDyckWord`.
- `\label{figskew}` (lines 429–517): `SkewDyckLayer`, `skewDyckStepState`, `skewDyckRun`,
  `skewDyckRun_eq_some_iff`, `isSkewDyckPrefix_iff_isSome_skewDyckRun`,
  `isSkewDyckWord_iff_skewDyckRun`.
- Figure 3 (lines 520–647): `IsSkewEState`–`IsSkewKState`, `skewStanleyPrefixCount_eq_sum`,
  `skewStanleyWordCount_eq_succ`.
- Lines 649–655: `skewECount_succ`, `skewFCount_succ`, `skewGCount_zero`, `skewGCount_one_succ`,
  `skewGCount_succ_succ`, `skewHCount_succ`, `skewKCount_succ`.
- Dead-end `e_1`: `isCompletable_skewStanleyPrefix_iff`, `skewECount_one_seven`,
  `isSkewEState_one_witness₁`, `isSkewEState_one_witness₂`.
-/

@[expose] public section

namespace Papers.arxiv_2402_01429

namespace Combinatorics

section Steps

/-- A step in a skew Dyck path: up `U = (1, 1)`, black down `D = (1, -1)`, or red/skew
south-west step `R` (drawn as `(1, -1)` without `UR`/`RU` overlaps, geometrically `(-1, -1)`). -/
inductive SkewDyckStep | U : SkewDyckStep | D : SkewDyckStep | R : SkewDyckStep
  deriving DecidableEq, Repr, Inhabited

/-- Every `SkewDyckStep` is `U`, `D`, or `R`. -/
lemma SkewDyckStep.trichotomy (s : SkewDyckStep) : s = .U ∨ s = .D ∨ s = .R := by cases s <;> simp

instance : Fintype SkewDyckStep where
  elems := {SkewDyckStep.U, SkewDyckStep.D, SkewDyckStep.R}
  complete s := by cases s <;> simp

@[simp, grind =] lemma card_skewDyckStep : Fintype.card SkewDyckStep = 3 := rfl

/-- Geometric horizontal displacement of a `SkewDyckStep` (`U ↦ 1`, `D ↦ 1`, `R ↦ -1`). -/
def dxGeom : SkewDyckStep → ℤ | .U => 1 | .D => 1 | .R => -1
lemma dxGeom_def (s : SkewDyckStep) :
    dxGeom s = match s with | .U => 1 | .D => 1 | .R => -1 := by cases s <;> rfl
@[simp, grind =] lemma dxGeom_U : dxGeom .U = 1 := rfl
@[simp, grind =] lemma dxGeom_D : dxGeom .D = 1 := rfl
@[simp, grind =] lemma dxGeom_R : dxGeom .R = -1 := rfl

/-- Vertical displacement of a `SkewDyckStep` (`U ↦ 1`, `D ↦ -1`, `R ↦ -1`). -/
def dy : SkewDyckStep → ℤ | .U => 1 | .D => -1 | .R => -1
lemma dy_def (s : SkewDyckStep) :
    dy s = match s with | .U => 1 | .D => -1 | .R => -1 := by cases s <;> rfl
@[simp, grind =] lemma dy_U : dy .U = 1 := rfl
@[simp, grind =] lemma dy_D : dy .D = -1 := rfl
@[simp, grind =] lemma dy_R : dy .R = -1 := rfl

end Steps

section CountsAndHeight

/-- Number of up-steps (`SkewDyckStep.U`) in a skew Dyck word. -/
def skewUpCount (w : List SkewDyckStep) : ℕ := w.count SkewDyckStep.U
lemma skewUpCount_def (w : List SkewDyckStep) : skewUpCount w = w.count SkewDyckStep.U := rfl
@[simp, grind =] lemma skewUpCount_nil : skewUpCount [] = 0 := rfl
@[simp, grind =] lemma skewUpCount_cons (s : SkewDyckStep) (w : List SkewDyckStep) :
    skewUpCount (s :: w) = skewUpCount w + if s = .U then 1 else 0 := by
  cases s <;> simp [skewUpCount]
@[simp, grind =] lemma skewUpCount_append (u v : List SkewDyckStep) :
    skewUpCount (u ++ v) = skewUpCount u + skewUpCount v := List.count_append
@[simp, grind =] lemma skewUpCount_replicate_D (k : ℕ) :
    skewUpCount (List.replicate k .D) = 0 := by simp [skewUpCount, List.count_replicate]

/-- Number of down-steps (both black `.D` and red `.R`) in a skew Dyck word. -/
def skewDownCount (w : List SkewDyckStep) : ℕ := w.count SkewDyckStep.D + w.count SkewDyckStep.R
lemma skewDownCount_def (w : List SkewDyckStep) :
    skewDownCount w = w.count SkewDyckStep.D + w.count SkewDyckStep.R := rfl
@[simp, grind =] lemma skewDownCount_nil : skewDownCount [] = 0 := rfl
@[simp, grind =] lemma skewDownCount_cons (s : SkewDyckStep) (w : List SkewDyckStep) :
    skewDownCount (s :: w) = skewDownCount w + if s = .U then 0 else 1 := by
  cases s <;> simp [skewDownCount] <;> omega
@[simp, grind =] lemma skewDownCount_append (u v : List SkewDyckStep) :
    skewDownCount (u ++ v) = skewDownCount u + skewDownCount v := by
  simp only [skewDownCount, List.count_append]; omega
@[simp, grind =] lemma skewDownCount_replicate_D (k : ℕ) :
    skewDownCount (List.replicate k .D) = k := by simp [skewDownCount, List.count_replicate]

/-- Up-steps and down-steps partition all entries of a word. -/
lemma skewUpCount_add_skewDownCount (w : List SkewDyckStep) :
    skewUpCount w + skewDownCount w = w.length := by
  induction w with | nil => simp | cons s w ih => cases s <;> simp <;> omega

lemma skewUpCount_le_length (w : List SkewDyckStep) : skewUpCount w ≤ w.length := by
  have h := skewUpCount_add_skewDownCount w; omega

/-- Sum of vertical displacements equals up-steps minus down-steps in `ℤ`. -/
lemma sum_map_dy (w : List SkewDyckStep) :
    (w.map dy).sum = (skewUpCount w : ℤ) - (skewDownCount w : ℤ) := by
  induction w with | nil => simp | cons s w ih => cases s <;> simp [ih] <;> omega

/-- Final height `skewUpCount w - skewDownCount w` in `ℕ` (exact when
`skewDownCount w ≤ skewUpCount w`). -/
def skewHeight (w : List SkewDyckStep) : ℕ := skewUpCount w - skewDownCount w
lemma skewHeight_def (w : List SkewDyckStep) :
    skewHeight w = skewUpCount w - skewDownCount w := rfl
@[simp, grind =] lemma skewHeight_nil : skewHeight [] = 0 := rfl
lemma skewHeight_le_length (w : List SkewDyckStep) : skewHeight w ≤ w.length :=
  (Nat.sub_le _ _).trans (skewUpCount_le_length w)
lemma skewHeight_append_singleton_U {w : List SkewDyckStep}
    (h : skewDownCount w ≤ skewUpCount w) : skewHeight (w ++ [.U]) = skewHeight w + 1 := by
  simp [skewHeight]; omega
lemma skewHeight_append_singleton_D (w : List SkewDyckStep) :
    skewHeight (w ++ [.D]) = skewHeight w - 1 := by simp [skewHeight]; omega
lemma skewHeight_append_singleton_R (w : List SkewDyckStep) :
    skewHeight (w ++ [.R]) = skewHeight w - 1 := by simp [skewHeight]; omega

end CountsAndHeight

section PrefixAndWord

/-- A skew step list has no overlap iff it contains no adjacent `(.U, .R)` or `(.R, .U)` pair. -/
def NoSkewOverlap (w : List SkewDyckStep) : Prop :=
  w.IsChain (fun a b ↦ ¬ ((a = .U ∧ b = .R) ∨ (a = .R ∧ b = .U)))

lemma noSkewOverlap_def (w : List SkewDyckStep) :
    NoSkewOverlap w ↔
      w.IsChain (fun a b ↦ ¬ ((a = .U ∧ b = .R) ∨ (a = .R ∧ b = .U))) := Iff.rfl
@[simp] lemma noSkewOverlap_nil : NoSkewOverlap [] := List.IsChain.nil
@[simp] lemma noSkewOverlap_singleton (s : SkewDyckStep) : NoSkewOverlap [s] :=
  List.IsChain.singleton s
lemma noSkewOverlap_cons_cons (a b : SkewDyckStep) (w : List SkewDyckStep) :
    NoSkewOverlap (a :: b :: w) ↔
      ¬ ((a = .U ∧ b = .R) ∨ (a = .R ∧ b = .U)) ∧ NoSkewOverlap (b :: w) := by
  simp [NoSkewOverlap, List.isChain_cons_cons]

/-- Constructive decidability of `NoSkewOverlap`. -/
@[instance_reducible]
def instDecidablePredNoSkewOverlap : DecidablePred NoSkewOverlap
  | [] => isTrue noSkewOverlap_nil
  | [s] => isTrue (noSkewOverlap_singleton s)
  | a :: b :: w =>
    let _ := instDecidablePredNoSkewOverlap (b :: w)
    decidable_of_iff
      ((¬ ((a = .U ∧ b = .R) ∨ (a = .R ∧ b = .U))) ∧ NoSkewOverlap (b :: w))
      (noSkewOverlap_cons_cons a b w).symm

attribute [instance] instDecidablePredNoSkewOverlap

lemma noSkewOverlap_append (u v : List SkewDyckStep) :
    NoSkewOverlap (u ++ v) ↔ NoSkewOverlap u ∧ NoSkewOverlap v ∧
      ∀ x ∈ u.getLast?, ∀ y ∈ v.head?, ¬ ((x = .U ∧ y = .R) ∨ (x = .R ∧ y = .U)) :=
  List.isChain_append
lemma noSkewOverlap_append_singleton (w : List SkewDyckStep) (s : SkewDyckStep) :
    NoSkewOverlap (w ++ [s]) ↔
      NoSkewOverlap w ∧ ∀ x ∈ w.getLast?, ¬ ((x = .U ∧ s = .R) ∨ (x = .R ∧ s = .U)) := by
  simp [noSkewOverlap_append]
lemma NoSkewOverlap.take {w : List SkewDyckStep} (h : NoSkewOverlap w) (i : ℕ) :
    NoSkewOverlap (w.take i) := List.IsChain.take h i
lemma noSkewOverlap_replicate_D (k : ℕ) : NoSkewOverlap (List.replicate k .D) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with | zero => simp | succ m =>
      rw [List.replicate_succ] at ih ⊢; exact (noSkewOverlap_cons_cons .D .D _).mpr ⟨by decide, ih⟩

/-- A word is a skew Dyck prefix if every prefix remains weakly above the `x`-axis and there are
no adjacent `(.U, .R)` or `(.R, .U)` overlaps. -/
def IsSkewDyckPrefix (w : List SkewDyckStep) : Prop :=
  (∀ i, skewDownCount (w.take i) ≤ skewUpCount (w.take i)) ∧ NoSkewOverlap w

lemma isSkewDyckPrefix_def (w : List SkewDyckStep) :
    IsSkewDyckPrefix w ↔
      (∀ i, skewDownCount (w.take i) ≤ skewUpCount (w.take i)) ∧ NoSkewOverlap w := Iff.rfl

lemma isSkewDyckPrefix_iff_bounded (w : List SkewDyckStep) :
    IsSkewDyckPrefix w ↔
      (∀ i : Fin (w.length + 1), skewDownCount (w.take i.1) ≤ skewUpCount (w.take i.1)) ∧
        NoSkewOverlap w := by
  refine ⟨fun ⟨h, hno⟩ ↦ ⟨fun i ↦ h i.1, hno⟩, fun ⟨h, hno⟩ ↦ ⟨fun i ↦ ?_, hno⟩⟩
  by_cases hi : i ≤ w.length
  · exact h ⟨i, Nat.lt_succ_of_le hi⟩
  · rw [List.take_of_length_le (by omega), ← List.take_length (l := w)]
    exact h ⟨w.length, Nat.lt_succ_self w.length⟩

instance : DecidablePred IsSkewDyckPrefix := fun w ↦
  decidable_of_iff _ (isSkewDyckPrefix_iff_bounded w).symm

@[simp] lemma isSkewDyckPrefix_nil : IsSkewDyckPrefix [] := by simp [IsSkewDyckPrefix]
lemma IsSkewDyckPrefix.skewDownCount_le_skewUpCount {w : List SkewDyckStep}
    (h : IsSkewDyckPrefix w) : skewDownCount w ≤ skewUpCount w := by simpa using h.1 w.length
lemma IsSkewDyckPrefix.take {w : List SkewDyckStep} (h : IsSkewDyckPrefix w) (i : ℕ) :
    IsSkewDyckPrefix (w.take i) :=
  ⟨fun k ↦ by rw [List.take_take]; exact h.1 (min k i), h.2.take i⟩
lemma IsSkewDyckPrefix.dropLast {w : List SkewDyckStep} (h : IsSkewDyckPrefix w) :
    IsSkewDyckPrefix w.dropLast := by rw [List.dropLast_eq_take]; exact h.take _

lemma isSkewDyckPrefix_append_singleton (w : List SkewDyckStep) (s : SkewDyckStep) :
    IsSkewDyckPrefix (w ++ [s]) ↔
      IsSkewDyckPrefix w ∧ skewDownCount (w ++ [s]) ≤ skewUpCount (w ++ [s]) ∧
        ∀ x ∈ w.getLast?, ¬ ((x = .U ∧ s = .R) ∨ (x = .R ∧ s = .U)) := by
  constructor
  · intro h
    refine ⟨?_, h.skewDownCount_le_skewUpCount, (noSkewOverlap_append_singleton w s).mp h.2 |>.2⟩
    simpa using h.take w.length
  · rintro ⟨hw, hbal, hno⟩
    refine ⟨fun i ↦ ?_, (noSkewOverlap_append_singleton w s).mpr ⟨hw.2, hno⟩⟩
    by_cases hi : i ≤ w.length
    · rw [List.take_append_of_le_length hi]; exact hw.1 i
    · rw [List.take_of_length_le (by simp; omega)]; exact hbal

lemma IsSkewDyckPrefix.one_le_skewHeight_of_getLast_eq_U {w : List SkewDyckStep}
    (hw : IsSkewDyckPrefix w) (hlast : w.getLast? = some .U) : 1 ≤ skewHeight w := by
  have hne : w ≠ [] := fun hnil ↦ by simp [hnil] at hlast
  have hget : w.getLast hne = .U := Option.some.inj (by simpa [List.getLast?_eq_some_getLast hne]
    using hlast)
  have hdl : w.dropLast ++ [.U] = w := by simpa [hget] using List.dropLast_append_getLast hne
  rw [← hdl, skewHeight_append_singleton_U hw.dropLast.skewDownCount_le_skewUpCount]; omega

/-- A skew Dyck word is a skew Dyck prefix returning to height `0`. -/
def IsSkewDyckWord (w : List SkewDyckStep) : Prop :=
  IsSkewDyckPrefix w ∧ skewUpCount w = skewDownCount w
lemma isSkewDyckWord_def (w : List SkewDyckStep) :
    IsSkewDyckWord w ↔ IsSkewDyckPrefix w ∧ skewUpCount w = skewDownCount w := Iff.rfl
instance : DecidablePred IsSkewDyckWord := fun w ↦
  decidable_of_iff (IsSkewDyckPrefix w ∧ skewUpCount w = skewDownCount w) Iff.rfl

end PrefixAndWord

section ThreeLayerAutomaton

/-- The three state layers of the skew Dyck automaton (`up`, `down`, `red`). -/
inductive SkewDyckLayer | up : SkewDyckLayer | down : SkewDyckLayer | red : SkewDyckLayer
  deriving DecidableEq, Repr, Inhabited

instance : Fintype SkewDyckLayer where
  elems := {.up, .down, .red}
  complete l := by cases l <;> simp

/-- Single-step transition function of the 3-layer automaton on `(layer, height)`. -/
def skewDyckStepState : SkewDyckLayer × ℕ → SkewDyckStep → Option (SkewDyckLayer × ℕ)
  | (.up, i), .U => some (.up, i + 1) | (.up, i + 1), .D => some (.down, i)
  | (.down, i), .U => some (.up, i + 1) | (.down, i + 1), .D => some (.down, i)
  | (.down, i + 1), .R => some (.red, i) | (.red, i + 1), .D => some (.down, i)
  | (.red, i + 1), .R => some (.red, i) | _, _ => none

lemma skewDyckStepState_def (st : SkewDyckLayer × ℕ) (s : SkewDyckStep) :
    skewDyckStepState st s = match st, s with
      | (.up, i), .U => some (.up, i + 1) | (.up, i + 1), .D => some (.down, i)
      | (.down, i), .U => some (.up, i + 1) | (.down, i + 1), .D => some (.down, i)
      | (.down, i + 1), .R => some (.red, i) | (.red, i + 1), .D => some (.down, i)
      | (.red, i + 1), .R => some (.red, i) | _, _ => none := by
  rcases st with ⟨l, i⟩; cases l <;> cases i <;> cases s <;> rfl

/-- Multi-step transition run of the 3-layer skew Dyck automaton. -/
def skewDyckRun : SkewDyckLayer × ℕ → List SkewDyckStep → Option (SkewDyckLayer × ℕ)
  | st, [] => some st
  | st, s :: w => (skewDyckStepState st s).bind (skewDyckRun · w)

@[simp, grind =] lemma skewDyckRun_nil (st : SkewDyckLayer × ℕ) : skewDyckRun st [] = some st := rfl
@[simp, grind =] lemma skewDyckRun_cons (st : SkewDyckLayer × ℕ) (s : SkewDyckStep)
    (w : List SkewDyckStep) :
    skewDyckRun st (s :: w) = (skewDyckStepState st s).bind (skewDyckRun · w) := rfl

lemma skewDyckRun_append_singleton (st : SkewDyckLayer × ℕ) (w : List SkewDyckStep)
    (s : SkewDyckStep) :
    skewDyckRun st (w ++ [s]) = (skewDyckRun st w).bind (skewDyckStepState · s) := by
  induction w generalizing st with
  | nil => cases skewDyckStepState st s <;> simp
  | cons a w ih =>
    simp only [List.cons_append, skewDyckRun_cons]; cases skewDyckStepState st a <;> simp [ih]

/-- Target 3-layer automaton layer determined by the final step of `w`. -/
def skewDyckLayerOf (w : List SkewDyckStep) : SkewDyckLayer :=
  match w.getLast? with
  | none => .up | some .U => .up | some .D => .down | some .R => .red

lemma skewDyckLayerOf_def (w : List SkewDyckStep) :
    skewDyckLayerOf w = match w.getLast? with
      | none => .up | some .U => .up | some .D => .down | some .R => .red := rfl
@[simp, grind =] lemma skewDyckLayerOf_nil : skewDyckLayerOf [] = .up := rfl
@[simp, grind =] lemma skewDyckLayerOf_append_singleton_U (w : List SkewDyckStep) :
    skewDyckLayerOf (w ++ [.U]) = .up := by simp [skewDyckLayerOf]
@[simp, grind =] lemma skewDyckLayerOf_append_singleton_D (w : List SkewDyckStep) :
    skewDyckLayerOf (w ++ [.D]) = .down := by simp [skewDyckLayerOf]
@[simp, grind =] lemma skewDyckLayerOf_append_singleton_R (w : List SkewDyckStep) :
    skewDyckLayerOf (w ++ [.R]) = .red := by simp [skewDyckLayerOf]

private lemma skewDyckRun_step_forward {w : List SkewDyckStep} {s : SkewDyckStep}
    (hws : IsSkewDyckPrefix (w ++ [s])) :
    skewDyckStepState (skewDyckLayerOf w, skewHeight w) s =
      some (skewDyckLayerOf (w ++ [s]), skewHeight (w ++ [s])) := by
  have hsub := (isSkewDyckPrefix_append_singleton w s).mp hws
  have hbal := hsub.1.skewDownCount_le_skewUpCount
  cases s with
  | U =>
    rw [skewHeight_append_singleton_U hbal, skewDyckLayerOf_append_singleton_U]
    rcases hlast : w.getLast? with _ | a
    · simp [skewDyckLayerOf, hlast, skewDyckStepState]
    · cases a
      · simp [skewDyckLayerOf, hlast, skewDyckStepState]
      · simp [skewDyckLayerOf, hlast, skewDyckStepState]
      · exact absurd (hsub.2.2 .R hlast (Or.inr ⟨rfl, rfl⟩)) id
  | D | R =>
    have hpos : 1 ≤ skewHeight w := by
      have h2 := hsub.2.1; simp only [skewHeight]; simp at h2; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : skewHeight w ≠ 0)
    rcases hlast : w.getLast? with _ | a
    · rw [List.getLast?_eq_none_iff] at hlast; subst hlast; simp [skewHeight] at hpos
    · cases a <;>
        first
        | exact absurd (hsub.2.2 .U hlast (Or.inl ⟨rfl, rfl⟩)) id
        | (rw [skewHeight_append_singleton_D, skewDyckLayerOf_append_singleton_D, hk]
           simp [skewDyckLayerOf, hlast, skewDyckStepState])
        | (rw [skewHeight_append_singleton_R, skewDyckLayerOf_append_singleton_R, hk]
           simp [skewDyckLayerOf, hlast, skewDyckStepState])

private lemma skewDyckRun_step_backward {w : List SkewDyckStep} (hw : IsSkewDyckPrefix w)
    {s : SkewDyckStep} {l : SkewDyckLayer} {i : ℕ}
    (hstep : skewDyckStepState (skewDyckLayerOf w, skewHeight w) s = some (l, i)) :
    IsSkewDyckPrefix (w ++ [s]) ∧ skewHeight (w ++ [s]) = i ∧ l = skewDyckLayerOf (w ++ [s]) := by
  have hbal := hw.skewDownCount_le_skewUpCount
  have hpos_of_down : s = .D ∨ s = .R → 1 ≤ skewHeight w := fun hs ↦ by
    cases hht : skewHeight w with
    | zero =>
      rcases hs with rfl | rfl <;>
        cases hly : skewDyckLayerOf w <;> simp [hly, hht, skewDyckStepState] at hstep
    | succ k => omega
  cases s with
  | U =>
    have hpre : IsSkewDyckPrefix (w ++ [.U]) := by
      rw [isSkewDyckPrefix_append_singleton]
      refine ⟨hw, by simp; omega, fun x hx hc ↦ ?_⟩
      rcases hc with ⟨_, h⟩ | ⟨rfl, _⟩; · cases h
      · simp [skewDyckLayerOf, Option.mem_def.mp hx, skewDyckStepState] at hstep
    rw [skewHeight_append_singleton_U hbal, skewDyckLayerOf_append_singleton_U]
    cases hly : skewDyckLayerOf w with
    | up | down =>
      simp only [hly, skewDyckStepState, Option.some.injEq, Prod.mk.injEq] at hstep
      exact ⟨hpre, hstep.2, hstep.1.symm⟩
    | red => simp [hly, skewDyckStepState] at hstep
  | D =>
    have hi0 := hpos_of_down (Or.inl rfl)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : skewHeight w ≠ 0)
    have hpre : IsSkewDyckPrefix (w ++ [.D]) := by
      rw [isSkewDyckPrefix_append_singleton]
      refine ⟨hw, by simp [skewHeight] at hi0 ⊢; omega, by rintro x _ (⟨_, h⟩ | ⟨_, h⟩) <;> cases h⟩
    rw [skewHeight_append_singleton_D, skewDyckLayerOf_append_singleton_D, hk]
    cases hly : skewDyckLayerOf w <;>
      (simp only [hly, hk, skewDyckStepState, Option.some.injEq, Prod.mk.injEq] at hstep
       exact ⟨hpre, by omega, hstep.1.symm⟩)
  | R =>
    have hi0 := hpos_of_down (Or.inr rfl)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : skewHeight w ≠ 0)
    have hpre : IsSkewDyckPrefix (w ++ [.R]) := by
      rw [isSkewDyckPrefix_append_singleton]
      refine ⟨hw, by simp [skewHeight] at hi0 ⊢; omega, fun x hx hc ↦ ?_⟩
      rcases hc with ⟨rfl, _⟩ | ⟨_, h⟩
      · simp [skewDyckLayerOf, Option.mem_def.mp hx, hk, skewDyckStepState] at hstep
      · cases h
    rw [skewHeight_append_singleton_R, skewDyckLayerOf_append_singleton_R, hk]
    cases hly : skewDyckLayerOf w with
    | up => simp [hly, hk, skewDyckStepState] at hstep
    | down | red =>
      simp only [hly, hk, skewDyckStepState, Option.some.injEq, Prod.mk.injEq] at hstep
      exact ⟨hpre, by omega, hstep.1.symm⟩

private lemma skewDyckRun_eq_some_state (w : List SkewDyckStep) :
    (IsSkewDyckPrefix w → skewDyckRun (.up, 0) w = some (skewDyckLayerOf w, skewHeight w)) ∧
    (∀ l i, skewDyckRun (.up, 0) w = some (l, i) →
      IsSkewDyckPrefix w ∧ skewHeight w = i ∧ l = skewDyckLayerOf w) := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ ↦ rfl, fun l i h ↦ ?_⟩
    simp only [skewDyckRun_nil, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨isSkewDyckPrefix_nil, by simp [h.2], h.1.symm⟩
  | append_singleton w s ih =>
    refine ⟨fun hws ↦ ?_, fun l i hrun ↦ ?_⟩
    · rw [skewDyckRun_append_singleton, ih.1 ((isSkewDyckPrefix_append_singleton w s).mp hws).1,
        Option.bind_some]; exact skewDyckRun_step_forward hws
    · rw [skewDyckRun_append_singleton] at hrun
      rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨l₀, i₀⟩, hrun0, hstep⟩
      obtain ⟨hw, rfl, rfl⟩ := ih.2 l₀ i₀ hrun0; exact skewDyckRun_step_backward hw hstep

/-- Exact classification of states reachable in the 3-layer automaton (`figskew`). -/
theorem skewDyckRun_eq_some_iff (w : List SkewDyckStep) (l : SkewDyckLayer) (i : ℕ) :
    skewDyckRun (.up, 0) w = some (l, i) ↔
      IsSkewDyckPrefix w ∧ skewHeight w = i ∧ l = skewDyckLayerOf w :=
  ⟨(skewDyckRun_eq_some_state w).2 l i,
    fun ⟨hw, hi, hl⟩ ↦ hi ▸ hl ▸ (skewDyckRun_eq_some_state w).1 hw⟩

/-- A word is a skew Dyck prefix iff it is accepted by the 3-layer automaton. -/
theorem isSkewDyckPrefix_iff_isSome_skewDyckRun (w : List SkewDyckStep) :
    IsSkewDyckPrefix w ↔ (skewDyckRun (.up, 0) w).isSome := by
  refine ⟨fun hw ↦ by rw [(skewDyckRun_eq_some_state w).1 hw]; rfl, fun h ↦ ?_⟩
  rcases Option.isSome_iff_exists.mp h with ⟨⟨l, i⟩, hrun⟩
  exact ((skewDyckRun_eq_some_iff w l i).mp hrun).1

/-- Up-layer classification of the 3-layer skew Dyck automaton. -/
theorem skewDyckRun_eq_some_up_iff (w : List SkewDyckStep) (i : ℕ) :
    skewDyckRun (.up, 0) w = some (.up, i) ↔
      IsSkewDyckPrefix w ∧ skewHeight w = i ∧
        (if i = 0 then w = [] else w.getLast? = some .U) := by
  rw [skewDyckRun_eq_some_iff]
  refine ⟨fun ⟨hw, rfl, hly⟩ ↦ ⟨hw, rfl, ?_⟩, fun ⟨hw, rfl, hcond⟩ ↦ ⟨hw, rfl, ?_⟩⟩
  · split_ifs with h0
    · by_contra hne
      rcases Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne) with ⟨a, ha⟩
      cases a with
      | U => have hpos := hw.one_le_skewHeight_of_getLast_eq_U ha; omega
      | D | R => simp [skewDyckLayerOf, ha] at hly
    · rcases hlast : w.getLast? with _ | a
      · simp [List.getLast?_eq_none_iff.mp hlast] at h0
      · cases a with | U => rfl | D | R => simp [skewDyckLayerOf, hlast] at hly
  · split_ifs at hcond with h0 <;> simp [skewDyckLayerOf, hcond]

private lemma skewDyckLayerOf_eq_iff {w : List SkewDyckStep} {l : SkewDyckLayer}
    {s : SkewDyckStep} (hl : (l = .down ∧ s = .D) ∨ (l = .red ∧ s = .R)) :
    l = skewDyckLayerOf w ↔ w.getLast? = some s := by
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (rcases hlast : w.getLast? with _ | a; · simp [skewDyckLayerOf, hlast]
     cases a <;> simp [skewDyckLayerOf, hlast])

/-- Down-layer classification of the 3-layer skew Dyck automaton. -/
theorem skewDyckRun_eq_some_down_iff (w : List SkewDyckStep) (i : ℕ) :
    skewDyckRun (.up, 0) w = some (.down, i) ↔
      IsSkewDyckPrefix w ∧ skewHeight w = i ∧ w.getLast? = some .D := by
  rw [skewDyckRun_eq_some_iff, skewDyckLayerOf_eq_iff (Or.inl ⟨rfl, rfl⟩)]

/-- Red-layer classification of the 3-layer skew Dyck automaton. -/
theorem skewDyckRun_eq_some_red_iff (w : List SkewDyckStep) (i : ℕ) :
    skewDyckRun (.up, 0) w = some (.red, i) ↔
      IsSkewDyckPrefix w ∧ skewHeight w = i ∧ w.getLast? = some .R := by
  rw [skewDyckRun_eq_some_iff, skewDyckLayerOf_eq_iff (Or.inr ⟨rfl, rfl⟩)]

/-- A word is a skew Dyck word iff the 3-layer automaton terminates at height `0`. -/
theorem isSkewDyckWord_iff_skewDyckRun (w : List SkewDyckStep) :
    IsSkewDyckWord w ↔ ∃ l, skewDyckRun (.up, 0) w = some (l, 0) := by
  refine ⟨fun ⟨hw, heq⟩ ↦ ⟨skewDyckLayerOf w, (skewDyckRun_eq_some_iff w _ 0).mpr
    ⟨hw, by simp [skewHeight, heq], rfl⟩⟩, fun ⟨l, hrun⟩ ↦ ?_⟩
  obtain ⟨hw, hht, _⟩ := (skewDyckRun_eq_some_iff w l 0).mp hrun
  have hbal := hw.skewDownCount_le_skewUpCount; simp only [skewHeight] at hht; exact ⟨hw, by omega⟩

end ThreeLayerAutomaton

section StanleyCondition

/-- Length of the longest trailing suffix of down-steps (`.D` or `.R`) in `w`. -/
def skewTrailingDownLen (w : List SkewDyckStep) : ℕ :=
  w.foldl (fun acc s ↦ match s with | .U => 0 | .D | .R => acc + 1) 0

lemma skewTrailingDownLen_def (w : List SkewDyckStep) :
    skewTrailingDownLen w =
      w.foldl (fun acc s ↦ match s with | .U => 0 | .D | .R => acc + 1) 0 := rfl
@[simp, grind =] lemma skewTrailingDownLen_nil : skewTrailingDownLen [] = 0 := rfl
@[simp, grind =] lemma skewTrailingDownLen_append_singleton_U (w : List SkewDyckStep) :
    skewTrailingDownLen (w ++ [.U]) = 0 := by simp [skewTrailingDownLen]
@[simp, grind =] lemma skewTrailingDownLen_append_singleton_D (w : List SkewDyckStep) :
    skewTrailingDownLen (w ++ [.D]) = skewTrailingDownLen w + 1 := by simp [skewTrailingDownLen]
@[simp, grind =] lemma skewTrailingDownLen_append_singleton_R (w : List SkewDyckStep) :
    skewTrailingDownLen (w ++ [.R]) = skewTrailingDownLen w + 1 := by simp [skewTrailingDownLen]

lemma skewTrailingDownLen_append_replicate_D (w : List SkewDyckStep) (k : ℕ) :
    skewTrailingDownLen (w ++ List.replicate k .D) = skewTrailingDownLen w + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, skewTrailingDownLen_append_singleton_D, ih]
    omega

lemma skewTrailingDownLen_eq_zero_iff (w : List SkewDyckStep) :
    skewTrailingDownLen w = 0 ↔ w = [] ∨ w.getLast? = some .U := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w s _ => cases s <;> simp

/-- `skewTrailingDownLen w` is the exact length of the longest suffix of `w` without `.U`. -/
lemma le_skewTrailingDownLen_iff (w : List SkewDyckStep) (k : ℕ) :
    k ≤ skewTrailingDownLen w ↔ k ≤ w.length ∧ ∀ x ∈ w.drop (w.length - k), x ≠ .U := by
  induction w using List.reverseRecOn generalizing k with
  | nil => simp
  | append_singleton w s ih =>
    have hdown : s ≠ .U → (k ≤ skewTrailingDownLen w + 1 ↔
        k ≤ w.length + 1 ∧ ∀ x ∈ (w ++ [s]).drop (w.length + 1 - k), x ≠ .U) := fun hs ↦ by
      cases k with
      | zero => simp
      | succ k =>
        have hdrop : (w ++ [s]).drop (w.length + 1 - (k + 1)) = w.drop (w.length - k) ++ [s] := by
          by_cases hkw : k ≤ w.length
          · rw [show w.length + 1 - (k + 1) = w.length - k by omega,
              List.drop_append_of_le_length (Nat.sub_le _ _)]
          · simp [show w.length + 1 - (k + 1) = 0 by omega, show w.length - k = 0 by omega]
        rw [Nat.add_le_add_iff_right, ih k, hdrop]
        refine ⟨fun ⟨hkw, hmem⟩ ↦ ⟨by omega, fun x hx ↦ ?_⟩,
          fun ⟨hkw, hmem⟩ ↦ ⟨by omega, fun x hx ↦ hmem x (List.mem_append_left _ hx)⟩⟩
        rcases List.mem_append.mp hx with hx | hx; · exact hmem x hx
        · simp only [List.mem_singleton] at hx; exact hx ▸ hs
    cases s with
    | U =>
      simp only [skewTrailingDownLen_append_singleton_U, Nat.le_zero, List.length_append,
        List.length_singleton]
      refine ⟨fun hk ↦ by simp [hk], fun ⟨hk, hmem⟩ ↦ ?_⟩
      by_contra hk0
      have hU : SkewDyckStep.U ∈ (w ++ [SkewDyckStep.U]).drop (w.length + 1 - k) := by
        rw [List.drop_append_of_le_length (by omega)]; simp
      exact hmem SkewDyckStep.U hU rfl
    | D => simpa using hdown (by decide)
    | R => simpa using hdown (by decide)

/-- Stanley's odd-return restriction: every nonempty prefix returning to height `0` ends with a
maximal run of down-steps (`.D`/`.R`) of odd length. -/
def IsSkewStanleyOddReturns (w : List SkewDyckStep) : Prop :=
  ∀ j, 0 < j → j ≤ w.length →
    skewUpCount (w.take j) = skewDownCount (w.take j) → Odd (skewTrailingDownLen (w.take j))

lemma isSkewStanleyOddReturns_def (w : List SkewDyckStep) :
    IsSkewStanleyOddReturns w ↔ ∀ j, 0 < j → j ≤ w.length →
      skewUpCount (w.take j) = skewDownCount (w.take j) →
      Odd (skewTrailingDownLen (w.take j)) := Iff.rfl

lemma isSkewStanleyOddReturns_iff_bounded (w : List SkewDyckStep) :
    IsSkewStanleyOddReturns w ↔ ∀ j : Fin (w.length + 1), 0 < j.1 →
      skewUpCount (w.take j.1) = skewDownCount (w.take j.1) →
      Odd (skewTrailingDownLen (w.take j.1)) :=
  ⟨fun h j hj ↦ h j.1 hj (Nat.lt_succ_iff.mp j.2),
    fun h j hj1 hj2 ↦ h ⟨j, Nat.lt_succ_of_le hj2⟩ hj1⟩

instance : DecidablePred IsSkewStanleyOddReturns := fun w ↦
  decidable_of_iff _ (isSkewStanleyOddReturns_iff_bounded w).symm

@[simp] lemma isSkewStanleyOddReturns_nil : IsSkewStanleyOddReturns [] := by
  intro j hj1 hj2; simp at hj2; omega

lemma IsSkewStanleyOddReturns.take {w : List SkewDyckStep}
    (h : IsSkewStanleyOddReturns w) (i : ℕ) : IsSkewStanleyOddReturns (w.take i) := by
  intro j hj1 hj2 heq; rw [List.length_take] at hj2
  rw [List.take_take, min_eq_left (le_trans hj2 (Nat.min_le_left _ _))] at heq ⊢
  exact h j hj1 (le_trans hj2 (Nat.min_le_right _ _)) heq

/-- A skew Stanley-Dyck prefix is a skew Dyck prefix satisfying Stanley's odd-return condition at
all returns to the `x`-axis so far. -/
def IsSkewStanleyPrefix (w : List SkewDyckStep) : Prop :=
  IsSkewDyckPrefix w ∧ IsSkewStanleyOddReturns w
lemma isSkewStanleyPrefix_def (w : List SkewDyckStep) :
    IsSkewStanleyPrefix w ↔ IsSkewDyckPrefix w ∧ IsSkewStanleyOddReturns w := Iff.rfl
instance : DecidablePred IsSkewStanleyPrefix := fun w ↦
  decidable_of_iff (IsSkewDyckPrefix w ∧ IsSkewStanleyOddReturns w) Iff.rfl
@[simp] lemma isSkewStanleyPrefix_nil : IsSkewStanleyPrefix [] :=
  ⟨isSkewDyckPrefix_nil, isSkewStanleyOddReturns_nil⟩
lemma IsSkewStanleyPrefix.take {w : List SkewDyckStep} (h : IsSkewStanleyPrefix w) (i : ℕ) :
    IsSkewStanleyPrefix (w.take i) := ⟨h.1.take i, h.2.take i⟩
lemma IsSkewStanleyPrefix.skewDownCount_le_skewUpCount {w : List SkewDyckStep}
    (h : IsSkewStanleyPrefix w) : skewDownCount w ≤ skewUpCount w :=
  h.1.skewDownCount_le_skewUpCount

/-- Fundamental `snoc` characterization of `IsSkewStanleyPrefix`. -/
lemma isSkewStanleyPrefix_append_singleton (w : List SkewDyckStep) (s : SkewDyckStep) :
    IsSkewStanleyPrefix (w ++ [s]) ↔
      IsSkewStanleyPrefix w ∧ skewDownCount (w ++ [s]) ≤ skewUpCount (w ++ [s]) ∧
        (∀ x ∈ w.getLast?, ¬ ((x = .U ∧ s = .R) ∨ (x = .R ∧ s = .U))) ∧
        (skewUpCount (w ++ [s]) = skewDownCount (w ++ [s]) →
          Odd (skewTrailingDownLen (w ++ [s]))) := by
  constructor
  · rintro ⟨hp, ho⟩
    have hsub := (isSkewDyckPrefix_append_singleton w s).mp hp
    refine ⟨⟨hsub.1, by simpa using ho.take w.length⟩, hsub.2.1, hsub.2.2, fun heq ↦ ?_⟩
    have htake := ho (w.length + 1) (by omega) (by simp)
    rw [show (w ++ [s]).take (w.length + 1) = w ++ [s] by simp] at htake; exact htake heq
  · rintro ⟨⟨hp, ho⟩, hbal, hno, hodd⟩
    refine ⟨(isSkewDyckPrefix_append_singleton w s).mpr ⟨hp, hbal, hno⟩, fun j hj1 hj2 heq ↦ ?_⟩
    rw [List.length_append, List.length_singleton] at hj2
    rcases lt_or_eq_of_le hj2 with hlt | rfl
    · have hjw : j ≤ w.length := Nat.lt_succ_iff.mp hlt
      rw [List.take_append_of_le_length hjw] at heq ⊢; exact ho j hj1 hjw heq
    · rw [show (w ++ [s]).take (w.length + 1) = w ++ [s] by simp] at heq ⊢; exact hodd heq

/-- A skew Stanley-Dyck word is a skew Stanley-Dyck prefix returning to height `0`. -/
def IsSkewStanleyWord (w : List SkewDyckStep) : Prop :=
  IsSkewStanleyPrefix w ∧ skewUpCount w = skewDownCount w
lemma isSkewStanleyWord_def (w : List SkewDyckStep) :
    IsSkewStanleyWord w ↔ IsSkewStanleyPrefix w ∧ skewUpCount w = skewDownCount w := Iff.rfl
instance : DecidablePred IsSkewStanleyWord := fun w ↦
  decidable_of_iff (IsSkewStanleyPrefix w ∧ skewUpCount w = skewDownCount w) Iff.rfl
@[simp] lemma isSkewStanleyWord_nil : IsSkewStanleyWord [] := ⟨isSkewStanleyPrefix_nil, rfl⟩

end StanleyCondition

section FiveLayerStates

/-- State predicate for layer `e_i` (`1 ≤ i`) in Figure 3: height `i`, last step `.R`, and
`Even (i + skewTrailingDownLen w)`. -/
def IsSkewEState (i : ℕ) (w : List SkewDyckStep) : Prop :=
  1 ≤ i ∧ IsSkewStanleyPrefix w ∧ skewHeight w = i ∧
    w.getLast? = some SkewDyckStep.R ∧ Even (i + skewTrailingDownLen w)
/-- State predicate for layer `f_i` (`1 ≤ i`) in Figure 3: height `i`, last step `.D`, and
`Even (i + skewTrailingDownLen w)`. -/
def IsSkewFState (i : ℕ) (w : List SkewDyckStep) : Prop :=
  1 ≤ i ∧ IsSkewStanleyPrefix w ∧ skewHeight w = i ∧
    w.getLast? = some SkewDyckStep.D ∧ Even (i + skewTrailingDownLen w)
/-- State predicate for layer `g_i` (`i ≥ 0`) in Figure 3: `w = []` when `i = 0`, otherwise
height `i` and last step `.U`. -/
def IsSkewGState (i : ℕ) (w : List SkewDyckStep) : Prop :=
  IsSkewStanleyPrefix w ∧ skewHeight w = i ∧
    (if i = 0 then w = [] else w.getLast? = some SkewDyckStep.U)
/-- State predicate for layer `h_i` (`i ≥ 0`) in Figure 3: height `i`, last step `.D`, and
`Odd (i + skewTrailingDownLen w)`. -/
def IsSkewHState (i : ℕ) (w : List SkewDyckStep) : Prop :=
  IsSkewStanleyPrefix w ∧ skewHeight w = i ∧
    w.getLast? = some SkewDyckStep.D ∧ Odd (i + skewTrailingDownLen w)
/-- State predicate for layer `k_i` (`i ≥ 0`) in Figure 3: height `i`, last step `.R`, and
`Odd (i + skewTrailingDownLen w)`. -/
def IsSkewKState (i : ℕ) (w : List SkewDyckStep) : Prop :=
  IsSkewStanleyPrefix w ∧ skewHeight w = i ∧
    w.getLast? = some SkewDyckStep.R ∧ Odd (i + skewTrailingDownLen w)

lemma isSkewEState_def (i : ℕ) (w : List SkewDyckStep) :
    IsSkewEState i w ↔ 1 ≤ i ∧ IsSkewStanleyPrefix w ∧ skewHeight w = i ∧
      w.getLast? = some SkewDyckStep.R ∧ Even (i + skewTrailingDownLen w) := Iff.rfl
lemma isSkewFState_def (i : ℕ) (w : List SkewDyckStep) :
    IsSkewFState i w ↔ 1 ≤ i ∧ IsSkewStanleyPrefix w ∧ skewHeight w = i ∧
      w.getLast? = some SkewDyckStep.D ∧ Even (i + skewTrailingDownLen w) := Iff.rfl
lemma isSkewGState_def (i : ℕ) (w : List SkewDyckStep) :
    IsSkewGState i w ↔ IsSkewStanleyPrefix w ∧ skewHeight w = i ∧
      (if i = 0 then w = [] else w.getLast? = some SkewDyckStep.U) := Iff.rfl
lemma isSkewHState_def (i : ℕ) (w : List SkewDyckStep) :
    IsSkewHState i w ↔ IsSkewStanleyPrefix w ∧ skewHeight w = i ∧
      w.getLast? = some SkewDyckStep.D ∧ Odd (i + skewTrailingDownLen w) := Iff.rfl
lemma isSkewKState_def (i : ℕ) (w : List SkewDyckStep) :
    IsSkewKState i w ↔ IsSkewStanleyPrefix w ∧ skewHeight w = i ∧
      w.getLast? = some SkewDyckStep.R ∧ Odd (i + skewTrailingDownLen w) := Iff.rfl

instance (i : ℕ) : DecidablePred (IsSkewEState i) := fun w ↦
  decidable_of_iff _ (isSkewEState_def i w).symm
instance (i : ℕ) : DecidablePred (IsSkewFState i) := fun w ↦
  decidable_of_iff _ (isSkewFState_def i w).symm
instance (i : ℕ) : DecidablePred (IsSkewGState i) := fun w ↦
  decidable_of_iff _ (isSkewGState_def i w).symm
instance (i : ℕ) : DecidablePred (IsSkewHState i) := fun w ↦
  decidable_of_iff _ (isSkewHState_def i w).symm
instance (i : ℕ) : DecidablePred (IsSkewKState i) := fun w ↦
  decidable_of_iff _ (isSkewKState_def i w).symm

private lemma isSkewStanleyPrefix_append_U {w : List SkewDyckStep}
    (hw : IsSkewStanleyPrefix w) (hneR : w.getLast? ≠ some .R) :
    IsSkewStanleyPrefix (w ++ [.U]) := by
  rw [isSkewStanleyPrefix_append_singleton]
  have hbal := hw.skewDownCount_le_skewUpCount
  refine ⟨hw, by simp; omega, fun x hx hc ↦ ?_, fun heq ↦ by simp at heq; omega⟩
  rcases hc with ⟨_, hc⟩ | ⟨rfl, _⟩; · cases hc
  · exact hneR hx

private lemma isSkewStanleyPrefix_append_down_of_height {i : ℕ} {w : List SkewDyckStep}
    {s : SkewDyckStep} (hs : s = .D ∨ s = .R) (hw : IsSkewStanleyPrefix w)
    (hht : skewHeight w = i + 1) (hnoR : s = .R → w.getLast? ≠ some .U)
    (hodd0 : i = 0 → Odd (1 + skewTrailingDownLen w)) : IsSkewStanleyPrefix (w ++ [s]) := by
  rw [isSkewStanleyPrefix_append_singleton]
  refine ⟨hw, ?_, ?_, ?_⟩
  · have hbal := hw.skewDownCount_le_skewUpCount
    rcases hs with rfl | rfl <;> simp [skewHeight] at hht ⊢ <;> omega
  · rintro x hx (⟨rfl, hc⟩ | ⟨rfl, hc⟩)
    · rcases hs with rfl | rfl; · cases hc
      · exact hnoR rfl (Option.mem_def.mp hx)
    · rcases hs with rfl | rfl <;> cases hc
  · intro heq
    have hi0 : i = 0 := by rcases hs with rfl | rfl <;> simp [skewHeight] at hht heq ⊢ <;> omega
    rcases hs with rfl | rfl
    · rw [skewTrailingDownLen_append_singleton_D, add_comm]; exact hodd0 hi0
    · rw [skewTrailingDownLen_append_singleton_R, add_comm]; exact hodd0 hi0

private lemma down_step_inv {i : ℕ} {w : List SkewDyckStep} {s : SkewDyckStep}
    (hs : s = .D ∨ s = .R) (hpre : IsSkewStanleyPrefix (w ++ [s]))
    (hht : skewHeight (w ++ [s]) = i) :
    IsSkewStanleyPrefix w ∧ skewHeight w = i + 1 ∧ (s = .R → w.getLast? ≠ some .U) ∧
      i + skewTrailingDownLen (w ++ [s]) = (i + 1) + skewTrailingDownLen w ∧
      ∃ a, w.getLast? = some a := by
  obtain ⟨hw, hbal', hno, _⟩ := (isSkewStanleyPrefix_append_singleton w s).mp hpre
  have hhtw : skewHeight w = i + 1 := by
    rcases hs with rfl | rfl <;>
      (try rw [skewHeight_append_singleton_D] at hht) <;>
      (try rw [skewHeight_append_singleton_R] at hht) <;>
      (simp at hbal'; simp only [skewHeight] at hht ⊢; omega)
  have hne : w ≠ [] := fun hnil ↦ by simp [hnil] at hhtw
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne)
  refine ⟨hw, hhtw, fun hR hlast ↦ ?_, ?_, a, ha⟩
  · subst hR; exact hno .U hlast (Or.inl ⟨rfl, rfl⟩)
  · rcases hs with rfl | rfl <;> simp <;> omega

private lemma isSkewEState_append_singleton (i : ℕ) (hi : 1 ≤ i)
    (w : List SkewDyckStep) (s : SkewDyckStep) :
    IsSkewEState i (w ++ [s]) ↔ s = .R ∧ (IsSkewEState (i + 1) w ∨ IsSkewFState (i + 1) w) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_, hpre, hht, hlast, heven⟩
    have hs : s = .R := by simpa using hlast
    subst hs
    obtain ⟨hw, hhtw, hnoU, hsum, a, ha⟩ := down_step_inv (Or.inr rfl) hpre hht
    rw [hsum] at heven
    cases a with
    | U => exact absurd ha (hnoU rfl)
    | D => exact ⟨rfl, Or.inr ⟨by omega, hw, hhtw, ha, heven⟩⟩
    | R => exact ⟨rfl, Or.inl ⟨by omega, hw, hhtw, ha, heven⟩⟩
  · rintro ⟨rfl, ⟨_, hw, hht, hlast, heven⟩ | ⟨_, hw, hht, hlast, heven⟩⟩ <;>
      refine ⟨hi, isSkewStanleyPrefix_append_down_of_height (Or.inr rfl) hw hht
        (fun _ ↦ by simp [hlast]) (fun hi0 ↦ by omega),
        by rw [skewHeight_append_singleton_R, hht]; omega, by simp, ?_⟩ <;>
      (rw [skewTrailingDownLen_append_singleton_R]
       rwa [show i + (skewTrailingDownLen w + 1) = (i + 1) + skewTrailingDownLen w by omega])

private lemma isSkewFState_append_singleton (i : ℕ) (hi : 1 ≤ i)
    (w : List SkewDyckStep) (s : SkewDyckStep) :
    IsSkewFState i (w ++ [s]) ↔ s = .D ∧
      (IsSkewEState (i + 1) w ∨ IsSkewFState (i + 1) w ∨ (Odd i ∧ IsSkewGState (i + 1) w)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_, hpre, hht, hlast, heven⟩
    have hs : s = .D := by simpa using hlast
    subst hs
    obtain ⟨hw, hhtw, _, hsum, a, ha⟩ := down_step_inv (Or.inl rfl) hpre hht
    rw [hsum] at heven
    cases a with
    | U =>
      rw [(skewTrailingDownLen_eq_zero_iff w).mpr (Or.inr ha), add_zero] at heven
      exact ⟨rfl, Or.inr (Or.inr ⟨(Nat.even_or_odd i).resolve_left fun hev ↦
        absurd heven (Nat.not_even_iff_odd.mpr hev.add_one), hw, hhtw, by simp [ha]⟩)⟩
    | D => exact ⟨rfl, Or.inr (Or.inl ⟨by omega, hw, hhtw, ha, heven⟩)⟩
    | R => exact ⟨rfl, Or.inl ⟨by omega, hw, hhtw, ha, heven⟩⟩
  · rintro ⟨rfl, hcases⟩
    have hcom : ∀ (hw : IsSkewStanleyPrefix w) (hht : skewHeight w = i + 1)
        (hev : Even ((i + 1) + skewTrailingDownLen w)), IsSkewFState i (w ++ [.D]) :=
      fun hw hht hev ↦ ⟨hi, isSkewStanleyPrefix_append_down_of_height (Or.inl rfl) hw hht
        (fun hc ↦ by cases hc) (fun hi0 ↦ by omega),
        by rw [skewHeight_append_singleton_D, hht]; omega, by simp,
        (by rw [skewTrailingDownLen_append_singleton_D]
            rwa [show i + (skewTrailingDownLen w + 1) = (i + 1) + skewTrailingDownLen w by omega])⟩
    rcases hcases with ⟨_, hw, hht, _, heven⟩ | ⟨_, hw, hht, _, heven⟩ | ⟨hodd, hw, hht, hcond⟩
    · exact hcom hw hht heven
    · exact hcom hw hht heven
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hcond
      have ht0 := (skewTrailingDownLen_eq_zero_iff w).mpr (Or.inr hcond)
      exact hcom hw hht (by rw [ht0, add_zero]; exact hodd.add_one)

private lemma isSkewGState_one_append_singleton (w : List SkewDyckStep) (s : SkewDyckStep) :
    IsSkewGState 1 (w ++ [s]) ↔ s = .U ∧ (w = [] ∨ IsSkewHState 0 w) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hpre, hht, hcond⟩
    simp only [one_ne_zero, ↓reduceIte] at hcond
    have hs : s = .U := by simpa using hcond
    subst hs
    obtain ⟨hw, _, hno, _⟩ := (isSkewStanleyPrefix_append_singleton w .U).mp hpre
    have hbal := hw.skewDownCount_le_skewUpCount
    have hhtw : skewHeight w = 0 := by rw [skewHeight_append_singleton_U hbal] at hht; omega
    by_cases hnil : w = []
    · exact ⟨rfl, Or.inl hnil⟩
    · refine ⟨rfl, Or.inr ⟨hw, hhtw, ?_, ?_⟩⟩
      · rcases Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hnil) with ⟨a, ha⟩
        cases a with
        | U => have hpos := hw.1.one_le_skewHeight_of_getLast_eq_U ha; omega
        | D => exact ha
        | R => exact absurd (hno .R ha (Or.inr ⟨rfl, rfl⟩)) id
      · have heq : skewUpCount (w.take w.length) = skewDownCount (w.take w.length) := by
          simp only [List.take_length]; simp only [skewHeight] at hhtw; omega
        simpa using hw.2 w.length (List.length_pos_iff.mpr hnil) (le_refl _) heq
  · rintro ⟨rfl, rfl | ⟨hw, hht, hlast, _⟩⟩
    · exact ⟨isSkewStanleyPrefix_append_U isSkewStanleyPrefix_nil (by simp),
        by simp [skewHeight], by simp⟩
    · exact ⟨isSkewStanleyPrefix_append_U hw (by simp [hlast]),
        by rw [skewHeight_append_singleton_U hw.skewDownCount_le_skewUpCount, hht], by simp⟩

private lemma isSkewGState_succ_succ_append_singleton {i : ℕ} (hi : 1 ≤ i)
    (w : List SkewDyckStep) (s : SkewDyckStep) :
    IsSkewGState (i + 1) (w ++ [s]) ↔
      s = .U ∧ (IsSkewFState i w ∨ IsSkewGState i w ∨ IsSkewHState i w) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hpre, hht, hcond⟩
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hcond
    have hs : s = .U := by simpa using hcond
    subst hs
    obtain ⟨hw, _, hno, _⟩ := (isSkewStanleyPrefix_append_singleton w .U).mp hpre
    have hhtw : skewHeight w = i := by
      rw [skewHeight_append_singleton_U hw.skewDownCount_le_skewUpCount] at hht; omega
    have hne : w ≠ [] := fun hnil ↦ by simp [hnil] at hhtw; omega
    rcases Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne) with ⟨a, ha⟩
    cases a with
    | U => exact ⟨rfl, Or.inr (Or.inl ⟨hw, hhtw, by simp [show i ≠ 0 by omega, ha]⟩)⟩
    | D =>
      rcases Nat.even_or_odd (i + skewTrailingDownLen w) with hev | hod
      · exact ⟨rfl, Or.inl ⟨hi, hw, hhtw, ha, hev⟩⟩
      · exact ⟨rfl, Or.inr (Or.inr ⟨hw, hhtw, ha, hod⟩)⟩
    | R => exact absurd (hno .R ha (Or.inr ⟨rfl, rfl⟩)) id
  · rintro ⟨rfl, hcases⟩
    have hcom : ∀ (hw : IsSkewStanleyPrefix w) (hht : skewHeight w = i)
        (hnotR : w.getLast? ≠ some .R), IsSkewGState (i + 1) (w ++ [.U]) := fun hw hht hnR ↦
      ⟨isSkewStanleyPrefix_append_U hw hnR,
        by rw [skewHeight_append_singleton_U hw.skewDownCount_le_skewUpCount, hht], by simp⟩
    rcases hcases with ⟨_, hw, hht, hlast, _⟩ | ⟨hw, hht, hcond⟩ | ⟨hw, hht, hlast, _⟩
    · exact hcom hw hht (by simp [hlast])
    · simp only [show i ≠ 0 by omega, ↓reduceIte] at hcond; exact hcom hw hht (by simp [hcond])
    · exact hcom hw hht (by simp [hlast])

private lemma isSkewHState_append_singleton (i : ℕ) (w : List SkewDyckStep) (s : SkewDyckStep) :
    IsSkewHState i (w ++ [s]) ↔ s = .D ∧
      (IsSkewHState (i + 1) w ∨ (Even i ∧ IsSkewGState (i + 1) w) ∨ IsSkewKState (i + 1) w) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hpre, hht, hlast, hodd⟩
    have hs : s = .D := by simpa using hlast
    subst hs
    obtain ⟨hw, hhtw, _, hsum, a, ha⟩ := down_step_inv (Or.inl rfl) hpre hht
    rw [hsum] at hodd
    cases a with
    | U =>
      rw [(skewTrailingDownLen_eq_zero_iff w).mpr (Or.inr ha), add_zero] at hodd
      exact ⟨rfl, Or.inr (Or.inl ⟨(Nat.even_or_odd i).resolve_right fun hod ↦
        absurd hodd (Nat.not_odd_iff_even.mpr hod.add_one), hw, hhtw, by simp [ha]⟩)⟩
    | D => exact ⟨rfl, Or.inl ⟨hw, hhtw, ha, hodd⟩⟩
    | R => exact ⟨rfl, Or.inr (Or.inr ⟨hw, hhtw, ha, hodd⟩)⟩
  · rintro ⟨rfl, hcases⟩
    have hcom : ∀ (hw : IsSkewStanleyPrefix w) (hht : skewHeight w = i + 1)
        (hoddw : Odd ((i + 1) + skewTrailingDownLen w)), IsSkewHState i (w ++ [.D]) :=
      fun hw hht hoddw ↦ ⟨isSkewStanleyPrefix_append_down_of_height (Or.inl rfl) hw hht
        (fun hc ↦ by cases hc) (fun hi0 ↦ by simpa [hi0] using hoddw),
        by rw [skewHeight_append_singleton_D, hht]; omega, by simp,
        (by rw [skewTrailingDownLen_append_singleton_D]
            rwa [show i + (skewTrailingDownLen w + 1) = (i + 1) + skewTrailingDownLen w by omega])⟩
    rcases hcases with ⟨hw, hht, _, hoddw⟩ | ⟨hev, hw, hht, hcond⟩ | ⟨hw, hht, _, hoddw⟩
    · exact hcom hw hht hoddw
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hcond
      have ht0 := (skewTrailingDownLen_eq_zero_iff w).mpr (Or.inr hcond)
      exact hcom hw hht (by rw [ht0, add_zero]; exact hev.add_one)
    · exact hcom hw hht hoddw

private lemma isSkewKState_append_singleton (i : ℕ) (w : List SkewDyckStep) (s : SkewDyckStep) :
    IsSkewKState i (w ++ [s]) ↔ s = .R ∧ (IsSkewHState (i + 1) w ∨ IsSkewKState (i + 1) w) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hpre, hht, hlast, hodd⟩
    have hs : s = .R := by simpa using hlast
    subst hs
    obtain ⟨hw, hhtw, hnoU, hsum, a, ha⟩ := down_step_inv (Or.inr rfl) hpre hht
    rw [hsum] at hodd
    cases a with
    | U => exact absurd ha (hnoU rfl)
    | D => exact ⟨rfl, Or.inl ⟨hw, hhtw, ha, hodd⟩⟩
    | R => exact ⟨rfl, Or.inr ⟨hw, hhtw, ha, hodd⟩⟩
  · rintro ⟨rfl, ⟨hw, hht, hlast, hoddw⟩ | ⟨hw, hht, hlast, hoddw⟩⟩ <;>
      refine ⟨isSkewStanleyPrefix_append_down_of_height (Or.inr rfl) hw hht
        (fun _ ↦ by simp [hlast]) (fun hi0 ↦ by simpa [hi0] using hoddw),
        by rw [skewHeight_append_singleton_R, hht]; omega, by simp, ?_⟩ <;>
      (rw [skewTrailingDownLen_append_singleton_R]
       rwa [show i + (skewTrailingDownLen w + 1) = (i + 1) + skewTrailingDownLen w by omega])

end FiveLayerStates

section SetsAndCounts

/-- Finite set of all `SkewDyckStep` lists of exact length `n`. -/
def skewWordsOfLength : ℕ → Finset (List SkewDyckStep)
  | 0 => {[]}
  | n + 1 => (skewWordsOfLength n).biUnion fun w ↦ {.U :: w, .D :: w, .R :: w}

@[simp, grind =] lemma mem_skewWordsOfLength {n : ℕ} {w : List SkewDyckStep} :
    w ∈ skewWordsOfLength n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [skewWordsOfLength]
  | succ n ih =>
    simp only [skewWordsOfLength, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, ih]
    refine ⟨by rintro ⟨u, hu, rfl | rfl | rfl⟩ <;> simp [hu], fun hlen ↦ ?_⟩
    cases w with
    | nil => simp at hlen
    | cons s u => cases s <;> exact ⟨u, by simpa using hlen, by simp⟩

/-- Finite set of length-`n` words in state `e_i` (`IsSkewEState i`). -/
def skewESet (i n : ℕ) : Finset (List SkewDyckStep) := (skewWordsOfLength n).filter (IsSkewEState i)
/-- Finite set of length-`n` words in state `f_i` (`IsSkewFState i`). -/
def skewFSet (i n : ℕ) : Finset (List SkewDyckStep) := (skewWordsOfLength n).filter (IsSkewFState i)
/-- Finite set of length-`n` words in state `g_i` (`IsSkewGState i`). -/
def skewGSet (i n : ℕ) : Finset (List SkewDyckStep) := (skewWordsOfLength n).filter (IsSkewGState i)
/-- Finite set of length-`n` words in state `h_i` (`IsSkewHState i`). -/
def skewHSet (i n : ℕ) : Finset (List SkewDyckStep) := (skewWordsOfLength n).filter (IsSkewHState i)
/-- Finite set of length-`n` words in state `k_i` (`IsSkewKState i`). -/
def skewKSet (i n : ℕ) : Finset (List SkewDyckStep) := (skewWordsOfLength n).filter (IsSkewKState i)
/-- Finite set of all length-`n` skew Stanley-Dyck prefixes (`IsSkewStanleyPrefix`). -/
def skewStanleyPrefixSet (n : ℕ) : Finset (List SkewDyckStep) :=
  (skewWordsOfLength n).filter IsSkewStanleyPrefix
/-- Finite set of all length-`n` skew Stanley-Dyck words (`IsSkewStanleyWord`). -/
def skewStanleyWordSet (n : ℕ) : Finset (List SkewDyckStep) :=
  (skewWordsOfLength n).filter IsSkewStanleyWord

lemma skewESet_def (i n : ℕ) : skewESet i n = (skewWordsOfLength n).filter (IsSkewEState i) := rfl
lemma skewFSet_def (i n : ℕ) : skewFSet i n = (skewWordsOfLength n).filter (IsSkewFState i) := rfl
lemma skewGSet_def (i n : ℕ) : skewGSet i n = (skewWordsOfLength n).filter (IsSkewGState i) := rfl
lemma skewHSet_def (i n : ℕ) : skewHSet i n = (skewWordsOfLength n).filter (IsSkewHState i) := rfl
lemma skewKSet_def (i n : ℕ) : skewKSet i n = (skewWordsOfLength n).filter (IsSkewKState i) := rfl
lemma skewStanleyPrefixSet_def (n : ℕ) :
    skewStanleyPrefixSet n = (skewWordsOfLength n).filter IsSkewStanleyPrefix := rfl
lemma skewStanleyWordSet_def (n : ℕ) :
    skewStanleyWordSet n = (skewWordsOfLength n).filter IsSkewStanleyWord := rfl

@[simp, grind =] lemma mem_skewESet {i n : ℕ} {w : List SkewDyckStep} :
    w ∈ skewESet i n ↔ w.length = n ∧ IsSkewEState i w := by simp [skewESet_def]
@[simp, grind =] lemma mem_skewFSet {i n : ℕ} {w : List SkewDyckStep} :
    w ∈ skewFSet i n ↔ w.length = n ∧ IsSkewFState i w := by simp [skewFSet_def]
@[simp, grind =] lemma mem_skewGSet {i n : ℕ} {w : List SkewDyckStep} :
    w ∈ skewGSet i n ↔ w.length = n ∧ IsSkewGState i w := by simp [skewGSet_def]
@[simp, grind =] lemma mem_skewHSet {i n : ℕ} {w : List SkewDyckStep} :
    w ∈ skewHSet i n ↔ w.length = n ∧ IsSkewHState i w := by simp [skewHSet_def]
@[simp, grind =] lemma mem_skewKSet {i n : ℕ} {w : List SkewDyckStep} :
    w ∈ skewKSet i n ↔ w.length = n ∧ IsSkewKState i w := by simp [skewKSet_def]
@[simp, grind =] lemma mem_skewStanleyPrefixSet {n : ℕ} {w : List SkewDyckStep} :
    w ∈ skewStanleyPrefixSet n ↔ w.length = n ∧ IsSkewStanleyPrefix w := by
  simp [skewStanleyPrefixSet_def]
@[simp, grind =] lemma mem_skewStanleyWordSet {n : ℕ} {w : List SkewDyckStep} :
    w ∈ skewStanleyWordSet n ↔ w.length = n ∧ IsSkewStanleyWord w := by
  simp [skewStanleyWordSet_def]

/-- Number of length-`n` words in state `e_i` (`IsSkewEState i`). -/
def skewECount (i n : ℕ) : ℕ := (skewESet i n).card
/-- Number of length-`n` words in state `f_i` (`IsSkewFState i`). -/
def skewFCount (i n : ℕ) : ℕ := (skewFSet i n).card
/-- Number of length-`n` words in state `g_i` (`IsSkewGState i`). -/
def skewGCount (i n : ℕ) : ℕ := (skewGSet i n).card
/-- Number of length-`n` words in state `h_i` (`IsSkewHState i`). -/
def skewHCount (i n : ℕ) : ℕ := (skewHSet i n).card
/-- Number of length-`n` words in state `k_i` (`IsSkewKState i`). -/
def skewKCount (i n : ℕ) : ℕ := (skewKSet i n).card
/-- Number of length-`n` skew Stanley-Dyck prefixes. -/
def skewStanleyPrefixCount (n : ℕ) : ℕ := (skewStanleyPrefixSet n).card
/-- Number of length-`n` skew Stanley-Dyck words. -/
def skewStanleyWordCount (n : ℕ) : ℕ := (skewStanleyWordSet n).card

lemma skewECount_def (i n : ℕ) : skewECount i n = (skewESet i n).card := rfl
lemma skewFCount_def (i n : ℕ) : skewFCount i n = (skewFSet i n).card := rfl
lemma skewGCount_def (i n : ℕ) : skewGCount i n = (skewGSet i n).card := rfl
lemma skewHCount_def (i n : ℕ) : skewHCount i n = (skewHSet i n).card := rfl
lemma skewKCount_def (i n : ℕ) : skewKCount i n = (skewKSet i n).card := rfl
lemma skewStanleyPrefixCount_def (n : ℕ) :
    skewStanleyPrefixCount n = (skewStanleyPrefixSet n).card := rfl
lemma skewStanleyWordCount_def (n : ℕ) : skewStanleyWordCount n = (skewStanleyWordSet n).card := rfl

private lemma card_filter_eq_zero_of_lt {P : List SkewDyckStep → Prop} [DecidablePred P]
    {i n : ℕ} (h : n < i) (hht : ∀ w, P w → skewHeight w = i) :
    ((skewWordsOfLength n).filter P).card = 0 := by
  have hempty : (skewWordsOfLength n).filter P = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
      rw [Finset.mem_filter, mem_skewWordsOfLength] at hw
      have h1 := hht w hw.2; have h2 := skewHeight_le_length w; omega
  simp [hempty]

lemma skewECount_eq_zero_of_lt {i n : ℕ} (h : n < i) : skewECount i n = 0 :=
  card_filter_eq_zero_of_lt h (fun _ hw ↦ hw.2.2.1)
lemma skewFCount_eq_zero_of_lt {i n : ℕ} (h : n < i) : skewFCount i n = 0 :=
  card_filter_eq_zero_of_lt h (fun _ hw ↦ hw.2.2.1)
lemma skewGCount_eq_zero_of_lt {i n : ℕ} (h : n < i) : skewGCount i n = 0 :=
  card_filter_eq_zero_of_lt h (fun _ hw ↦ hw.2.1)
lemma skewHCount_eq_zero_of_lt {i n : ℕ} (h : n < i) : skewHCount i n = 0 :=
  card_filter_eq_zero_of_lt h (fun _ hw ↦ hw.2.1)
lemma skewKCount_eq_zero_of_lt {i n : ℕ} (h : n < i) : skewKCount i n = 0 :=
  card_filter_eq_zero_of_lt h (fun _ hw ↦ hw.2.1)

private def stateCell (n : ℕ) : Fin 5 × ℕ → Finset (List SkewDyckStep)
  | (0, i) => skewESet (i + 1) n | (1, i) => skewFSet (i + 1) n
  | (2, i) => skewGSet i n | (3, i) => skewHSet i n | (4, i) => skewKSet i n

private def skewStateKey (w : List SkewDyckStep) : Fin 5 × ℕ :=
  match w.getLast? with
  | none => (2, 0) | some .U => (2, skewHeight w)
  | some .D =>
    if Even (skewHeight w + skewTrailingDownLen w) then (1, skewHeight w - 1) else (3, skewHeight w)
  | some .R =>
    if Even (skewHeight w + skewTrailingDownLen w) then (0, skewHeight w - 1) else (4, skewHeight w)

private lemma one_le_skewHeight_of_even_return {w : List SkewDyckStep}
    (hpre : IsSkewStanleyPrefix w) (hne : w ≠ [])
    (hev : Even (skewHeight w + skewTrailingDownLen w)) : 1 ≤ skewHeight w := by
  by_contra h0
  have hz : skewHeight w = 0 := by omega
  have hbal := hpre.skewDownCount_le_skewUpCount
  have heq : skewUpCount (w.take w.length) = skewDownCount (w.take w.length) := by
    simp only [List.take_length]; simp only [skewHeight] at hz; omega
  have hod := hpre.2 w.length (List.length_pos_iff.mpr hne) (le_refl _) heq
  rw [hz, zero_add] at hev; exact absurd hev (Nat.not_even_iff_odd.mpr (by simpa using hod))

private lemma mem_stateCell_imp_prefix {n : ℕ} {p : Fin 5 × ℕ} {w : List SkewDyckStep}
    (hw : w ∈ stateCell n p) : w ∈ skewStanleyPrefixSet n := by
  rcases p with ⟨tag, i⟩
  fin_cases tag <;> simp only [stateCell, mem_skewESet, mem_skewFSet, mem_skewGSet, mem_skewHSet,
    mem_skewKSet, isSkewEState_def, isSkewFState_def, isSkewGState_def, isSkewHState_def,
    isSkewKState_def] at hw <;> exact mem_skewStanleyPrefixSet.mpr (by tauto)

private lemma mem_stateCell_iff_key {n : ℕ} {p : Fin 5 × ℕ} {w : List SkewDyckStep}
    (hw : w ∈ skewStanleyPrefixSet n) : w ∈ stateCell n p ↔ p = skewStateKey w := by
  rcases mem_skewStanleyPrefixSet.mp hw with ⟨hlen, hpre⟩
  constructor
  · rcases p with ⟨tag, i⟩; intro hmem
    fin_cases tag <;> simp only [stateCell, mem_skewESet, mem_skewFSet, mem_skewGSet, mem_skewHSet,
      mem_skewKSet, IsSkewEState, IsSkewFState, IsSkewGState, IsSkewHState, IsSkewKState] at hmem
    · rcases hmem with ⟨_, _, _, hht, hlast, hev⟩; simp [skewStateKey, hlast, hht, hev]
    · rcases hmem with ⟨_, _, _, hht, hlast, hev⟩; simp [skewStateKey, hlast, hht, hev]
    · rcases hmem with ⟨_, _, hht, hcond⟩
      split_ifs at hcond with hi0 <;> simp [skewStateKey, hcond, hht, hi0]
    · rcases hmem with ⟨_, _, hht, hlast, hod⟩
      simp [skewStateKey, hlast, hht, Nat.not_even_iff_odd.mpr hod]
    · rcases hmem with ⟨_, _, hht, hlast, hod⟩
      simp [skewStateKey, hlast, hht, Nat.not_even_iff_odd.mpr hod]
  · intro hp; subst hp
    by_cases hnil : w = []
    · subst hnil; simp [skewStateKey, stateCell, IsSkewGState, hlen.symm]
    · rcases Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hnil) with ⟨a, ha⟩
      cases a with
      | U =>
        have hpos := hpre.1.one_le_skewHeight_of_getLast_eq_U ha
        simp [skewStateKey, ha, stateCell, IsSkewGState, hlen, hpre, show skewHeight w ≠ 0 by omega]
      | D =>
        rcases Nat.even_or_odd (skewHeight w + skewTrailingDownLen w) with hev | hod
        · have hpos := one_le_skewHeight_of_even_return hpre hnil hev
          simp [skewStateKey, ha, hev, stateCell, IsSkewFState, hlen, hpre,
            Nat.sub_add_cancel hpos, hpos]
        · simp [skewStateKey, ha, Nat.not_even_iff_odd.mpr hod, stateCell, IsSkewHState,
            hlen, hpre, hod]
      | R =>
        rcases Nat.even_or_odd (skewHeight w + skewTrailingDownLen w) with hev | hod
        · have hpos := one_le_skewHeight_of_even_return hpre hnil hev
          simp [skewStateKey, ha, hev, stateCell, IsSkewEState, hlen, hpre,
            Nat.sub_add_cancel hpos, hpos]
        · simp [skewStateKey, ha, Nat.not_even_iff_odd.mpr hod, stateCell, IsSkewKState,
            hlen, hpre, hod]

/-- Exhaustive disjoint partition of all length-`n` skew Stanley-Dyck prefixes across the five
automaton layers `(E, F, G, H, K)`. -/
theorem skewStanleyPrefixCount_eq_sum (n : ℕ) :
    skewStanleyPrefixCount n = ∑ i ∈ Finset.range (n + 1),
      (skewECount (i + 1) n + skewFCount (i + 1) n +
        skewGCount i n + skewHCount i n + skewKCount i n) := by
  have hpart : skewStanleyPrefixSet n =
      ((Finset.univ : Finset (Fin 5)) ×ˢ Finset.range (n + 1)).biUnion (stateCell n) := by
    ext w; refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · have hle : skewHeight w ≤ n := by
        simpa [(mem_skewStanleyPrefixSet.mp hw).1] using skewHeight_le_length w
      have hkey2 : (skewStateKey w).2 < n + 1 := by
        rcases hlast : w.getLast? with _ | a
        · simp [skewStateKey, hlast]
        · cases a <;> (simp only [skewStateKey, hlast]; try split_ifs) <;> omega
      exact Finset.mem_biUnion.mpr ⟨skewStateKey w,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hkey2⟩,
        (mem_stateCell_iff_key hw).mpr rfl⟩
    · rcases Finset.mem_biUnion.mp hw with ⟨p, _, hwp⟩; exact mem_stateCell_imp_prefix hwp
  have hdisj : Set.PairwiseDisjoint
      (↑((Finset.univ : Finset (Fin 5)) ×ˢ Finset.range (n + 1)) : Set (Fin 5 × ℕ))
      (stateCell n) := fun p _ q _ hpq ↦ Finset.disjoint_left.mpr fun w hwp hwq ↦ by
    have hw := mem_stateCell_imp_prefix hwp
    rw [mem_stateCell_iff_key hw] at hwp hwq; exact hpq (hwp.trans hwq.symm)
  rw [skewStanleyPrefixCount_def, hpart, Finset.card_biUnion hdisj, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_five]
  simp only [stateCell, skewECount_def, skewFCount_def, skewGCount_def, skewHCount_def,
    skewKCount_def, add_assoc]

/-- There is a unique skew Stanley-Dyck word of length `0` (the empty word). -/
@[simp] lemma skewStanleyWordCount_zero : skewStanleyWordCount 0 = 1 := by
  have hset : skewStanleyWordSet 0 = {[]} := by
    ext w; simp only [mem_skewStanleyWordSet, List.length_eq_zero_iff, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ isSkewStanleyWord_nil⟩⟩
  rw [skewStanleyWordCount_def, hset, Finset.card_singleton]

/-- Every positive-length skew Stanley-Dyck word belongs uniquely to `H_0` or `K_0`. -/
theorem skewStanleyWordCount_eq_succ (n : ℕ) :
    skewStanleyWordCount (n + 1) = skewHCount 0 (n + 1) + skewKCount 0 (n + 1) := by
  have hset : skewStanleyWordSet (n + 1) = (skewHSet 0 (n + 1)).disjUnion (skewKSet 0 (n + 1))
      (Finset.disjoint_left.mpr fun w hwH hwK ↦ by
        have h1 := (mem_skewHSet.mp hwH).2.2.2.1; have h2 := (mem_skewKSet.mp hwK).2.2.2.1
        simp [h1] at h2) := by
    ext w; simp only [mem_skewStanleyWordSet, Finset.mem_disjUnion, mem_skewHSet, mem_skewKSet]
    refine ⟨?_, ?_⟩
    · rintro ⟨hlen, hpre, heq⟩
      have hne : w ≠ [] := List.ne_nil_of_length_eq_add_one hlen
      have hht : skewHeight w = 0 := by simp [skewHeight, heq]
      have heqt : skewUpCount (w.take w.length) = skewDownCount (w.take w.length) := by
        simpa using heq
      have hodd : Odd (0 + skewTrailingDownLen w) := by
        simpa using hpre.2 w.length (List.length_pos_iff.mpr hne) (le_refl _) heqt
      rcases Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne) with ⟨a, ha⟩
      cases a with
      | U => have hpos := hpre.1.one_le_skewHeight_of_getLast_eq_U ha; omega
      | D => exact Or.inl ⟨hlen, hpre, hht, ha, hodd⟩
      | R => exact Or.inr ⟨hlen, hpre, hht, ha, hodd⟩
    · rintro (⟨hlen, hpre, hht, _⟩ | ⟨hlen, hpre, hht, _⟩) <;>
        (have hbal := hpre.skewDownCount_le_skewUpCount; simp only [skewHeight] at hht
         exact ⟨hlen, hpre, by omega⟩)
  rw [skewStanleyWordCount_def, hset, Finset.card_disjUnion, skewHCount_def, skewKCount_def]

end SetsAndCounts

section Recurrences

private lemma snoc_inj {u v : List SkewDyckStep} {s t : SkewDyckStep}
    (h : u ++ [s] = v ++ [t]) : u = v ∧ s = t := by
  have hr := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append] at hr
  exact ⟨List.reverse_injective (List.cons.inj hr).2, (List.cons.inj hr).1⟩

private lemma card_filter_snoc (P Q : List SkewDyckStep → Prop)
    [DecidablePred P] [DecidablePred Q] (s : SkewDyckStep) (n : ℕ)
    (h : ∀ u t, P (u ++ [t]) ↔ t = s ∧ Q u) :
    ((skewWordsOfLength (n + 1)).filter P).card = ((skewWordsOfLength n).filter Q).card := by
  have hset : (skewWordsOfLength (n + 1)).filter P =
      ((skewWordsOfLength n).filter Q).map ⟨(· ++ [s]), List.append_left_injective [s]⟩ := by
    ext w; cases w using List.reverseRecOn with
    | nil => simp
    | append_singleton u t =>
      simp only [Finset.mem_filter, mem_skewWordsOfLength, List.length_append,
        List.length_singleton, Nat.add_right_cancel_iff, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      rw [h u t]
      refine ⟨fun ⟨hlen, rfl, hQ⟩ ↦ ⟨u, ⟨hlen, hQ⟩, rfl⟩, fun ⟨v, ⟨hlen, hQ⟩, heq⟩ ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := snoc_inj heq; exact ⟨hlen, rfl, hQ⟩
  rw [hset, Finset.card_map]

private lemma card_filter_or_disjoint {P Q : List SkewDyckStep → Prop}
    [DecidablePred P] [DecidablePred Q] (S : Finset (List SkewDyckStep))
    (hdisj : ∀ w, P w → Q w → False) :
    (S.filter (fun w ↦ P w ∨ Q w)).card = (S.filter P).card + (S.filter Q).card := by
  rw [Finset.filter_or]
  exact Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun w h1 h2 ↦
    hdisj w (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)

private lemma card_filter_or3_disjoint {P Q R : List SkewDyckStep → Prop}
    [DecidablePred P] [DecidablePred Q] [DecidablePred R] (S : Finset (List SkewDyckStep))
    (hpq : ∀ w, P w → Q w → False) (hpr : ∀ w, P w → R w → False)
    (hqr : ∀ w, Q w → R w → False) :
    (S.filter (fun w ↦ P w ∨ Q w ∨ R w)).card =
      (S.filter P).card + (S.filter Q).card + (S.filter R).card := by
  rw [card_filter_or_disjoint _ (fun w hp hqr' ↦ hqr'.elim (hpq w hp) (hpr w hp)),
    card_filter_or_disjoint _ hqr, add_assoc]

private lemma disj_by_last {P Q : List SkewDyckStep → Prop} {a b : SkewDyckStep} (hab : a ≠ b)
    (hp : ∀ w, P w → w.getLast? = some a) (hq : ∀ w, Q w → w.getLast? = some b) :
    ∀ w, P w → Q w → False := fun w h1 h2 ↦ by
  have ha := hp w h1; have hb := hq w h2; simp [ha, hab] at hb

/-- Recurrence for `skewECount` (`e_i = z e_{i+1} + z f_{i+1}` for `1 ≤ i`). -/
theorem skewECount_succ {i : ℕ} (hi : 1 ≤ i) (n : ℕ) :
    skewECount i (n + 1) = skewECount (i + 1) n + skewFCount (i + 1) n := by
  rw [skewECount_def, skewESet_def,
    card_filter_snoc (IsSkewEState i) (fun w ↦ IsSkewEState (i + 1) w ∨ IsSkewFState (i + 1) w)
      .R n (isSkewEState_append_singleton i hi),
    card_filter_or_disjoint _ (disj_by_last (by decide)
      (fun _ h ↦ h.2.2.2.1) (fun _ h ↦ h.2.2.2.1))]
  rfl

/-- Recurrence for `skewFCount` (`f_i = z e_{i+1} + z f_{i+1} + [i odd] z g_{i+1}` for `1 ≤ i`).
-/
theorem skewFCount_succ {i : ℕ} (hi : 1 ≤ i) (n : ℕ) :
    skewFCount i (n + 1) = skewECount (i + 1) n + skewFCount (i + 1) n +
      if Odd i then skewGCount (i + 1) n else 0 := by
  have hGl : ∀ w, Odd i ∧ IsSkewGState (i + 1) w → w.getLast? = some .U := fun _ ⟨_, h⟩ ↦ by
    have h2 := h.2.2; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h2
    exact h2
  rw [skewFCount_def, skewFSet_def,
    card_filter_snoc (IsSkewFState i)
      (fun w ↦ IsSkewEState (i + 1) w ∨ IsSkewFState (i + 1) w ∨ (Odd i ∧ IsSkewGState (i + 1) w))
      .D n (isSkewFState_append_singleton i hi),
    card_filter_or3_disjoint _
      (disj_by_last (by decide) (fun _ h ↦ h.2.2.2.1) (fun _ h ↦ h.2.2.2.1))
      (disj_by_last (by decide) (fun _ h ↦ h.2.2.2.1) hGl)
      (disj_by_last (by decide) (fun _ h ↦ h.2.2.2.1) hGl)]
  have hG : ((skewWordsOfLength n).filter (fun w ↦ Odd i ∧ IsSkewGState (i + 1) w)).card =
      if Odd i then skewGCount (i + 1) n else 0 := by
    by_cases hodd : Odd i <;> simp [hodd, skewGCount_def, skewGSet_def]
  rw [hG, skewECount_def, skewESet_def, skewFCount_def, skewFSet_def]

/-- Exact value of `skewGCount 0 n` (`g_0 = 1`). -/
theorem skewGCount_zero (n : ℕ) : skewGCount 0 n = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn
    have hset : skewGSet 0 0 = {[]} := by
      ext w; simp only [mem_skewGSet, isSkewGState_def, List.length_eq_zero_iff, ↓reduceIte,
        Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ isSkewStanleyPrefix_nil, h ▸ rfl, h⟩⟩
    simp [skewGCount_def, hset]
  · have hset : skewGSet 0 n = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
      rcases mem_skewGSet.mp hw with ⟨hlen, _, _, hcond⟩
      simp only [↓reduceIte] at hcond; subst hcond; exact hn hlen.symm
    simp [skewGCount_def, hset, hn]

/-- Recurrence for `skewGCount 1` (`g_1 = z + z h_0`). -/
theorem skewGCount_one_succ (n : ℕ) :
    skewGCount 1 (n + 1) = (if n = 0 then 1 else 0) + skewHCount 0 n := by
  rw [skewGCount_def, skewGSet_def,
    card_filter_snoc (IsSkewGState 1) (fun w ↦ w = [] ∨ IsSkewHState 0 w) .U n
      isSkewGState_one_append_singleton,
    card_filter_or_disjoint _ (fun w hnil hH ↦ by subst hnil; simp [isSkewHState_def] at hH)]
  have hnilCard :
      ((skewWordsOfLength n).filter (fun w ↦ w = [])).card = if n = 0 then 1 else 0 := by
    by_cases hn : n = 0
    · subst hn; have hs : (skewWordsOfLength 0).filter (fun w ↦ w = []) = {[]} := by
        ext w; simp only [Finset.mem_filter, mem_skewWordsOfLength, List.length_eq_zero_iff,
          Finset.mem_singleton]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h⟩⟩
      simp [hs]
    · have he : (skewWordsOfLength n).filter (fun w ↦ w = []) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
          rcases Finset.mem_filter.mp hw with ⟨hw1, rfl⟩
          exact hn (mem_skewWordsOfLength.mp hw1).symm
      simp [hn, he]
  rw [hnilCard, skewHCount_def, skewHSet_def]

/-- Recurrence for `skewGCount (i + 1)` (`g_{i+1} = z f_i + z g_i + z h_i` for `1 ≤ i`). -/
theorem skewGCount_succ_succ {i : ℕ} (hi : 1 ≤ i) (n : ℕ) :
    skewGCount (i + 1) (n + 1) = skewFCount i n + skewGCount i n + skewHCount i n := by
  have hGl : ∀ w, IsSkewGState i w → w.getLast? = some .U := fun _ hG ↦ by
    have h := hG.2.2; simp only [show i ≠ 0 by omega, ↓reduceIte] at h; exact h
  rw [skewGCount_def, skewGSet_def,
    card_filter_snoc (IsSkewGState (i + 1))
      (fun w ↦ IsSkewFState i w ∨ IsSkewGState i w ∨ IsSkewHState i w)
      .U n (isSkewGState_succ_succ_append_singleton hi),
    card_filter_or3_disjoint _
      (disj_by_last (by decide) (fun _ h ↦ h.2.2.2.1) hGl)
      (fun _ hF hH ↦ absurd hH.2.2.2 (Nat.not_odd_iff_even.mpr hF.2.2.2.2))
      (disj_by_last (by decide) hGl (fun _ h ↦ h.2.2.1))]
  rfl

/-- Recurrence for `skewHCount` (`h_i = z h_{i+1} + [i even] z g_{i+1} + z k_{i+1}`). -/
theorem skewHCount_succ (i n : ℕ) :
    skewHCount i (n + 1) = skewHCount (i + 1) n +
      (if Even i then skewGCount (i + 1) n else 0) + skewKCount (i + 1) n := by
  have hGl : ∀ w, Even i ∧ IsSkewGState (i + 1) w → w.getLast? = some .U := fun _ ⟨_, h⟩ ↦ by
    have h2 := h.2.2; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h2
    exact h2
  rw [skewHCount_def, skewHSet_def,
    card_filter_snoc (IsSkewHState i)
      (fun w ↦ IsSkewHState (i + 1) w ∨ (Even i ∧ IsSkewGState (i + 1) w) ∨ IsSkewKState (i + 1) w)
      .D n (isSkewHState_append_singleton i),
    card_filter_or3_disjoint _
      (disj_by_last (by decide) (fun _ h ↦ h.2.2.1) hGl)
      (disj_by_last (by decide) (fun _ h ↦ h.2.2.1) (fun _ h ↦ h.2.2.1))
      (disj_by_last (by decide) hGl (fun _ h ↦ h.2.2.1))]
  have hG : ((skewWordsOfLength n).filter (fun w ↦ Even i ∧ IsSkewGState (i + 1) w)).card =
      if Even i then skewGCount (i + 1) n else 0 := by
    by_cases hev : Even i <;> simp [hev, skewGCount_def, skewGSet_def]
  rw [hG, skewHCount_def, skewHSet_def, skewKCount_def, skewKSet_def]

/-- Recurrence for `skewKCount` (`k_i = z h_{i+1} + z k_{i+1}`). -/
theorem skewKCount_succ (i n : ℕ) :
    skewKCount i (n + 1) = skewHCount (i + 1) n + skewKCount (i + 1) n := by
  rw [skewKCount_def, skewKSet_def,
    card_filter_snoc (IsSkewKState i) (fun w ↦ IsSkewHState (i + 1) w ∨ IsSkewKState (i + 1) w)
      .R n (isSkewKState_append_singleton i),
    card_filter_or_disjoint _ (disj_by_last (by decide)
      (fun _ h ↦ h.2.2.1) (fun _ h ↦ h.2.2.1))]
  rfl

end Recurrences

section CompletableAndWitnesses

private lemma isSkewStanleyWord_append_replicate_D {w : List SkewDyckStep}
    (hw : IsSkewStanleyPrefix w)
    (hodd : skewHeight w = 0 ∨ Odd (skewHeight w + skewTrailingDownLen w)) :
    IsSkewStanleyWord (w ++ List.replicate (skewHeight w) .D) := by
  have hbal := hw.skewDownCount_le_skewUpCount
  refine ⟨⟨⟨fun k ↦ ?_, ?_⟩, ?_⟩, ?_⟩
  · by_cases hk : k ≤ w.length
    · rw [List.take_append_of_le_length hk]; exact hw.1.1 k
    · rw [List.take_append, List.take_of_length_le (by omega), List.take_replicate]
      simp only [skewDownCount_append, skewUpCount_append, skewDownCount_replicate_D,
        skewUpCount_replicate_D, add_zero]
      have hm : min (k - w.length) (skewHeight w) ≤ skewUpCount w - skewDownCount w := by
        simp [skewHeight]
      omega
  · rw [noSkewOverlap_append]
    refine ⟨hw.1.2, noSkewOverlap_replicate_D _, fun x _ y hy ↦ ?_⟩
    have hyD : y = SkewDyckStep.D := (List.mem_replicate.mp (List.mem_of_mem_head? hy)).2
    subst hyD; rintro (⟨_, hc⟩ | ⟨_, hc⟩) <;> cases hc
  · intro j hj1 hj2 heq; rw [List.length_append, List.length_replicate] at hj2
    by_cases hjw : j ≤ w.length
    · rw [List.take_append_of_le_length hjw] at heq ⊢; exact hw.2 j hj1 hjw heq
    · rw [List.take_append, List.take_of_length_le (by omega), List.take_replicate,
        min_eq_left (by omega)] at heq ⊢
      simp only [skewUpCount_append, skewUpCount_replicate_D, add_zero, skewDownCount_append,
        skewDownCount_replicate_D] at heq
      have hjeq : j - w.length = skewHeight w := by simp only [skewHeight] at heq ⊢; omega
      rw [hjeq, skewTrailingDownLen_append_replicate_D]
      rcases hodd with hz | hod
      · omega
      · rwa [add_comm]
  · simp only [skewUpCount_append, skewUpCount_replicate_D, add_zero, skewDownCount_append,
      skewDownCount_replicate_D, skewHeight]; omega

private lemma exists_completable_of_getLast_ne_R {w : List SkewDyckStep}
    (hw : IsSkewStanleyPrefix w) (hneR : w.getLast? ≠ some .R) :
    ∃ s, IsSkewStanleyWord (w ++ s) := by
  by_cases hcond : skewHeight w = 0 ∨ Odd (skewHeight w + skewTrailingDownLen w)
  · exact ⟨List.replicate (skewHeight w) .D, isSkewStanleyWord_append_replicate_D hw hcond⟩
  · have hw1 := isSkewStanleyPrefix_append_U hw hneR
    have hht1 := skewHeight_append_singleton_U hw.skewDownCount_le_skewUpCount
    rcases Nat.even_or_odd (skewHeight w + 1) with hev | hod
    · have hw2 := isSkewStanleyPrefix_append_U hw1 (by simp)
      have hht2 : skewHeight ((w ++ [.U]) ++ [.U]) = skewHeight w + 2 := by
        rw [skewHeight_append_singleton_U hw1.skewDownCount_le_skewUpCount, hht1]
      have hod2 : Odd (skewHeight ((w ++ [.U]) ++ [.U]) +
          skewTrailingDownLen ((w ++ [.U]) ++ [.U])) := by
        rw [hht2, skewTrailingDownLen_append_singleton_U, add_zero]; exact hev.add_one
      have hword := isSkewStanleyWord_append_replicate_D hw2 (Or.inr hod2)
      rw [hht2, List.append_assoc] at hword
      exact ⟨[.U, .U] ++ List.replicate (skewHeight w + 2) .D,
        by simpa [List.append_assoc] using hword⟩
    · have hod1 : Odd (skewHeight (w ++ [.U]) + skewTrailingDownLen (w ++ [.U])) := by
        rw [hht1, skewTrailingDownLen_append_singleton_U, add_zero]; exact hod
      have hword := isSkewStanleyWord_append_replicate_D hw1 (Or.inr hod1)
      rw [hht1, List.append_assoc] at hword
      exact ⟨[.U] ++ List.replicate (skewHeight w + 1) .D, hword⟩

private lemma take_append_cons (w s' : List SkewDyckStep) (s₀ : SkewDyckStep) :
    (w ++ s₀ :: s').take (w.length + 1) = w ++ [s₀] := by
  simp [List.take_append, List.take_of_length_le]

/-- A skew Stanley-Dyck prefix can be completed to a skew Stanley-Dyck word if and only if it is
not in the dead-end state `IsSkewEState 1`. -/
theorem isCompletable_skewStanleyPrefix_iff (w : List SkewDyckStep)
    (hw : IsSkewStanleyPrefix w) : (∃ s, IsSkewStanleyWord (w ++ s)) ↔ ¬ IsSkewEState 1 w := by
  constructor
  · rintro ⟨s, hs⟩ ⟨_, _, hht, hlast, heven⟩
    have hbal := hw.skewDownCount_le_skewUpCount
    have hu : skewUpCount w = skewDownCount w + 1 := by simp only [skewHeight] at hht; omega
    cases s with
    | nil =>
      have hwd : skewUpCount w = skewDownCount w := by simpa using hs.2
      omega
    | cons s₀ s' =>
      have htk := take_append_cons w s' s₀
      have hpre1 : IsSkewStanleyPrefix (w ++ [s₀]) := by simpa [htk] using hs.1.take (w.length + 1)
      have hno := (isSkewStanleyPrefix_append_singleton w s₀).mp hpre1 |>.2.2.1
      have hdown : s₀ = .D ∨ s₀ = .R → False := fun hd ↦ by
        have heq : skewUpCount ((w ++ s₀ :: s').take (w.length + 1)) =
            skewDownCount ((w ++ s₀ :: s').take (w.length + 1)) := by
          rw [htk]; rcases hd with rfl | rfl <;> simp [hu]
        have hod := hs.1.2 (w.length + 1) (by omega) (by simp) heq
        rw [htk] at hod
        rcases hd with rfl | rfl <;>
          (try rw [skewTrailingDownLen_append_singleton_D, add_comm] at hod) <;>
          (try rw [skewTrailingDownLen_append_singleton_R, add_comm] at hod) <;>
          exact absurd heven (Nat.not_even_iff_odd.mpr hod)
      cases s₀ <;>
        first | exact hno .R hlast (Or.inr ⟨rfl, rfl⟩) | exact hdown (Or.inl rfl) |
          exact hdown (Or.inr rfl)
  · intro hne
    by_cases hR : w.getLast? = some .R
    · by_cases hcond : skewHeight w = 0 ∨ Odd (skewHeight w + skewTrailingDownLen w)
      · exact ⟨List.replicate (skewHeight w) .D, isSkewStanleyWord_append_replicate_D hw hcond⟩
      · have hne0 : skewHeight w ≠ 0 := by tauto
        have hev : Even (skewHeight w + skewTrailingDownLen w) :=
          (Nat.even_or_odd _).resolve_right fun h ↦ hcond (Or.inr h)
        have hne1 : skewHeight w ≠ 1 := fun h1 ↦ hne ⟨le_refl 1, hw, h1, hR, h1 ▸ hev⟩
        have hge2 : 2 ≤ skewHeight w := by omega
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : skewHeight w ≠ 0)
        have hw1 := isSkewStanleyPrefix_append_down_of_height (i := k) (Or.inl rfl) hw
          (by simpa [Nat.succ_eq_add_one] using hk) (fun hc ↦ by cases hc) (fun hk0 ↦ by omega)
        obtain ⟨s, hs⟩ := exists_completable_of_getLast_ne_R hw1 (by simp)
        exact ⟨.D :: s, by simpa [List.append_assoc] using hs⟩
    · exact exists_completable_of_getLast_ne_R hw hR

private lemma count_eq_zero_of_le_getLast {P : List SkewDyckStep → Prop} [DecidablePred P]
    {i n : ℕ} (hle : n ≤ i) (hs : SkewDyckStep) (hsne : hs ≠ .U)
    (hspec : ∀ w, P w → skewHeight w = i ∧ w.getLast? = some hs) :
    ((skewWordsOfLength n).filter P).card = 0 := by
  have hempty : (skewWordsOfLength n).filter P = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
      rw [Finset.mem_filter, mem_skewWordsOfLength] at hw
      obtain ⟨hht, hlast⟩ := hspec w hw.2; have hsum := skewUpCount_add_skewDownCount w
      have hd0 : skewDownCount w = 0 := by simp only [skewHeight] at hht; omega
      have hpos : 0 < w.count hs := List.count_pos_iff.mpr (List.mem_of_getLast? hlast)
      cases hs with | U => exact hsne rfl | D | R => simp [skewDownCount] at hd0; omega
  simp [hempty]

private lemma skewFCount_self (i : ℕ) : skewFCount i i = 0 :=
  count_eq_zero_of_le_getLast (le_refl i) .D (by decide) fun _ h ↦ ⟨h.2.2.1, h.2.2.2.1⟩
private lemma skewHCount_self (i : ℕ) : skewHCount i i = 0 :=
  count_eq_zero_of_le_getLast (le_refl i) .D (by decide) fun _ h ↦ ⟨h.2.1, h.2.2.1⟩

private lemma count_one_seven_of_rec (E F G H : ℕ → ℕ → ℕ)
    (he53 : E 5 3 = 0) (hf53 : F 5 3 = 0)
    (hE : ∀ i n, 1 ≤ i → E i (n + 1) = E (i + 1) n + F (i + 1) n)
    (hF : ∀ i n, 1 ≤ i →
      F i (n + 1) = E (i + 1) n + F (i + 1) n + if Odd i then G (i + 1) n else 0)
    (hG1 : ∀ n, G 1 (n + 1) = (if n = 0 then 1 else 0) + H 0 n)
    (hGs : ∀ i n, 1 ≤ i → G (i + 1) (n + 1) = F i n + G i n + H i n)
    (hFs : ∀ i, F i i = 0) (hHs : ∀ i, H i i = 0) : E 1 7 = 2 := by
  have := hE 4 3 (by omega); have := hF 4 3 (by omega); have := hG1 0
  have := hGs 1 1 (by omega); have := hGs 2 2 (by omega); have := hGs 3 3 (by omega)
  have := hE 3 4 (by omega); have := hF 3 4 (by omega)
  have := hE 2 5 (by omega); have := hF 2 5 (by omega); have := hE 1 6 (by omega)
  have := hFs 1; have := hFs 2; have := hFs 3
  have := hHs 0; have := hHs 1; have := hHs 2; have := hHs 3
  have h2 : ¬ Odd 2 := by decide
  have h3 : Odd 3 := by decide
  have h4 : ¬ Odd 4 := by decide
  simp only [Nat.reduceAdd, h2, h3, h4, ↓reduceIte] at *; omega

/-- Exact count of length-`7` skew Stanley-Dyck prefixes in the dead-end state `e_1`, computed
via the 5-layer recurrences. -/
theorem skewECount_one_seven : skewECount 1 7 = 2 :=
  count_one_seven_of_rec skewECount skewFCount skewGCount skewHCount
    (skewECount_eq_zero_of_lt (by omega)) (skewFCount_eq_zero_of_lt (by omega))
    (fun _ n hi ↦ skewECount_succ hi n) (fun _ n hi ↦ skewFCount_succ hi n)
    skewGCount_one_succ (fun _ n hi ↦ skewGCount_succ_succ hi n)
    skewFCount_self skewHCount_self

private lemma isSkewFState_three_witness : IsSkewFState 3 [.U, .U, .U, .U, .D] :=
  (isSkewFState_append_singleton 3 (by omega) [.U, .U, .U, .U] .D).mpr ⟨rfl, Or.inr (Or.inr
    ⟨by decide, (isSkewGState_succ_succ_append_singleton (by omega) [.U, .U, .U] .U).mpr
      ⟨rfl, Or.inr (Or.inl ((isSkewGState_succ_succ_append_singleton (by omega) [.U, .U] .U).mpr
        ⟨rfl, Or.inr (Or.inl ((isSkewGState_succ_succ_append_singleton (by omega) [.U] .U).mpr
          ⟨rfl, Or.inr (Or.inl ((isSkewGState_one_append_singleton [] .U).mpr
            ⟨rfl, Or.inl rfl⟩))⟩))⟩))⟩⟩)⟩

/-- The first minimal non-completable skew Stanley-Dyck prefix of length `7`. -/
theorem isSkewEState_one_witness₁ : IsSkewEState 1 [.U, .U, .U, .U, .D, .D, .R] :=
  (isSkewEState_append_singleton 1 (by omega) [.U, .U, .U, .U, .D, .D] .R).mpr ⟨rfl, Or.inr
    ((isSkewFState_append_singleton 2 (by omega) [.U, .U, .U, .U, .D] .D).mpr
      ⟨rfl, Or.inr (Or.inl isSkewFState_three_witness)⟩)⟩

/-- The second minimal non-completable skew Stanley-Dyck prefix of length `7`. -/
theorem isSkewEState_one_witness₂ : IsSkewEState 1 [.U, .U, .U, .U, .D, .R, .R] :=
  (isSkewEState_append_singleton 1 (by omega) [.U, .U, .U, .U, .D, .R] .R).mpr ⟨rfl, Or.inl
    ((isSkewEState_append_singleton 2 (by omega) [.U, .U, .U, .U, .D] .R).mpr
      ⟨rfl, Or.inr isSkewFState_three_witness⟩)⟩

/-- `[.U, .U, .U, .U, .D, .D, .R]` admits no completion to a skew Stanley-Dyck word. -/
theorem not_completable_witness₁ :
    ¬ ∃ s, IsSkewStanleyWord ([.U, .U, .U, .U, .D, .D, .R] ++ s) :=
  (isCompletable_skewStanleyPrefix_iff _ isSkewEState_one_witness₁.2.1).not.mpr
    (not_not.mpr isSkewEState_one_witness₁)

/-- `[.U, .U, .U, .U, .D, .R, .R]` admits no completion to a skew Stanley-Dyck word. -/
theorem not_completable_witness₂ :
    ¬ ∃ s, IsSkewStanleyWord ([.U, .U, .U, .U, .D, .R, .R] ++ s) :=
  (isCompletable_skewStanleyPrefix_iff _ isSkewEState_one_witness₂.2.1).not.mpr
    (not_not.mpr isSkewEState_one_witness₂)

/-- The two length-`7` witnesses exhaust `skewESet 1 7`. -/
theorem skewESet_one_seven :
    skewESet 1 7 = {[.U, .U, .U, .U, .D, .D, .R], [.U, .U, .U, .U, .D, .R, .R]} := by
  have hsub : ({[.U, .U, .U, .U, .D, .D, .R], [.U, .U, .U, .U, .D, .R, .R]} :
      Finset (List SkewDyckStep)) ⊆ skewESet 1 7 := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rw [mem_skewESet]
    rcases hw with rfl | rfl
    · exact ⟨rfl, isSkewEState_one_witness₁⟩
    · exact ⟨rfl, isSkewEState_one_witness₂⟩
  have hne : ([SkewDyckStep.U, .U, .U, .U, .D, .D, .R] : List SkewDyckStep) ≠
      [.U, .U, .U, .U, .D, .R, .R] := by simp
  exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq <|
    (skewECount_def 1 7).symm.trans (skewECount_one_seven.trans (Finset.card_pair hne).symm))).symm

end CompletableAndWitnesses

end Combinatorics

end Papers.arxiv_2402_01429
