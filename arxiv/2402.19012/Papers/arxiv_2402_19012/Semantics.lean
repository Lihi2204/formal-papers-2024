module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Palazzo, Luca Roversi,
   "Algorithmically Expressive, Always-Terminating Model for Reversible Computation",
   arXiv:2402.19012, https://arxiv.org/abs/2402.19012. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19012.Defs

import Mathlib.Tactic.Linarith

/-!
# Operational Semantics of `For_est` (`arXiv:2402.19012`, Section 2, Definitions 7–8, Figure 3)

This module formalizes the big-step operational semantics `EvalFExt` (Figure 3, Definition 7),
its derivation-size step-counted counterpart `EvalFExtStep`, the restricted semantics `EvalF` and
`EvalFStep` on `For_est` terms (Definition 8), determinism (Remark 2.2), and abstraction-preserving
introduction, inversion, and loop-induction principles for downstream proofs.
-/

namespace Papers.arxiv_2402_19012

public section

universe u

variable {V : Type u}

/-- Forward `loop until` subterm appearing in the `then` branch of rule `FromTo` (Figure 3). -/
def forwardLoopTerm (i : V) (e_in : BExpr V) (e_v : AExpr V) (e_out : BExpr V)
    (P : ForestTerm V) : FExtTerm V :=
  .loopUntil (.or (.eq (.var i) e_v) e_out.toExt)
    (.seq P.toExt (.seq (.inc i (.const 1)) (.assert (.not e_in.toExt))))

/-- Backward `loop until` subterm appearing in the `else` branch of rule `FromTo` (Figure 3). -/
def backwardLoopTerm (i : V) (e_in : BExpr V) (e_v : AExpr V) (e_out : BExpr V)
    (P : ForestTerm V) : FExtTerm V :=
  .loopUntil (.or (.eq (.var i) e_v) e_out.toExt)
    (.seq (.dec i (.const 1)) (.seq P.inv.toExt (.assert (.not e_in.toExt))))

/-- The `if (e_u <= e_v) { ... } else { ... }` expansion in the premise of rule `FromTo`
(Figure 3, `main.tex:746-756`). -/
def fromToExpansion (i : V) (e_u : AExpr V) (e_in : BExpr V)
    (e_v : AExpr V) (e_out : BExpr V) (P : ForestTerm V) : FExtTerm V :=
  .ite (.le e_u e_v)
    (.seq (.assert (.and (.le e_u (.var i)) (.le (.var i) e_v)))
      (.seq (.assert (.or (.eq (.var i) e_u) e_in.toExt))
        (forwardLoopTerm i e_in e_v e_out P)))
    (.seq (.assert (.and (.le e_v (.var i)) (.le (.var i) e_u)))
      (.seq (.assert (.or (.eq (.var i) e_u) e_in.toExt))
        (backwardLoopTerm i e_in e_v e_out P)))

/-- Big-step operational semantics on $\mathcal{F}_{\mathrm{ext}}$ (Definition 7, Figure 3).
Every inference rule of Figure 3 corresponds to a constructor below. -/
inductive EvalFExt [DecidableEq V] : Config V → FExtTerm V → Config V → Prop where
  /-- Rule `Inc`. -/
  | inc (σ : State V) (x : V) (e : AExpr V) :
      EvalFExt (some σ) (.inc x e) (some (Function.update σ x (σ x + evalA σ e)))
  /-- Rule `Dec`. -/
  | dec (σ : State V) (x : V) (e : AExpr V) :
      EvalFExt (some σ) (.dec x e) (some (Function.update σ x (σ x - evalA σ e)))
  /-- Rule `IfTrue`. -/
  | ifTrue {σ : State V} {b : FExtBExpr V} {P Q : FExtTerm V} {c : Config V}
      (hb : evalExtB σ b = 1) (hP : EvalFExt (some σ) P c) :
      EvalFExt (some σ) (.ite b P Q) c
  /-- Rule `IfFalse`. -/
  | ifFalse {σ : State V} {b : FExtBExpr V} {P Q : FExtTerm V} {c : Config V}
      (hb : evalExtB σ b = 0) (hQ : EvalFExt (some σ) Q c) :
      EvalFExt (some σ) (.ite b P Q) c
  /-- Rule `Skip`. -/
  | skip (σ : State V) : EvalFExt (some σ) .skip (some σ)
  /-- Rule `Seq`. -/
  | seq {σ : State V} {P Q : FExtTerm V} {c₁ c₂ : Config V}
      (hP : EvalFExt (some σ) P c₁) (hQ : EvalFExt c₁ Q c₂) :
      EvalFExt (some σ) (.seq P Q) c₂
  /-- Rule `FromTo`. -/
  | fromTo {σ : State V} {i : V} {e_u : AExpr V} {e_in : BExpr V}
      {e_v : AExpr V} {e_out : BExpr V} {P : ForestTerm V} {c : Config V}
      (h : EvalFExt (some σ) (fromToExpansion i e_u e_in e_v e_out P) c) :
      EvalFExt (some σ) (.fromTo i e_u e_in e_v e_out P) c
  /-- Rule `Assert1`. -/
  | assert1 {σ : State V} {b : FExtBExpr V} (hb : evalExtB σ b = 1) :
      EvalFExt (some σ) (.assert b) (some σ)
  /-- Rule `Assert0`. -/
  | assert0 {σ : State V} {b : FExtBExpr V} (hb : evalExtB σ b = 0) :
      EvalFExt (some σ) (.assert b) none
  /-- Rule `Prop`. -/
  | prop (P : FExtTerm V) : EvalFExt none P none
  /-- Rule `LoopBase`. -/
  | loopBase {σ : State V} {b : FExtBExpr V} {P : FExtTerm V} {c : Config V}
      (hb : evalExtB σ b = 1) (hskip : EvalFExt (some σ) .skip c) :
      EvalFExt (some σ) (.loopUntil b P) c
  /-- Rule `LoopRec`. -/
  | loopRec {σ : State V} {b : FExtBExpr V} {P : FExtTerm V} {c : Config V}
      (hb : evalExtB σ b = 0) (hrec : EvalFExt (some σ) (.seq P (.loopUntil b P)) c) :
      EvalFExt (some σ) (.loopUntil b P) c

/-- Step-counted big-step operational semantics on $\mathcal{F}_{\mathrm{ext}}$, counting every
inference rule application in Figure 3. -/
inductive EvalFExtStep [DecidableEq V] :
    Config V → FExtTerm V → Config V → ℕ → Prop where
  /-- Rule `Inc` (1 step). -/
  | inc (σ : State V) (x : V) (e : AExpr V) :
      EvalFExtStep (some σ) (.inc x e) (some (Function.update σ x (σ x + evalA σ e))) 1
  /-- Rule `Dec` (1 step). -/
  | dec (σ : State V) (x : V) (e : AExpr V) :
      EvalFExtStep (some σ) (.dec x e) (some (Function.update σ x (σ x - evalA σ e))) 1
  /-- Rule `IfTrue`. -/
  | ifTrue {σ : State V} {b : FExtBExpr V} {P Q : FExtTerm V} {c : Config V} {t : ℕ}
      (hb : evalExtB σ b = 1) (hP : EvalFExtStep (some σ) P c t) :
      EvalFExtStep (some σ) (.ite b P Q) c (t + 1)
  /-- Rule `IfFalse`. -/
  | ifFalse {σ : State V} {b : FExtBExpr V} {P Q : FExtTerm V} {c : Config V} {t : ℕ}
      (hb : evalExtB σ b = 0) (hQ : EvalFExtStep (some σ) Q c t) :
      EvalFExtStep (some σ) (.ite b P Q) c (t + 1)
  /-- Rule `Skip` (1 step). -/
  | skip (σ : State V) : EvalFExtStep (some σ) .skip (some σ) 1
  /-- Rule `Seq`. -/
  | seq {σ : State V} {P Q : FExtTerm V} {c₁ c₂ : Config V} {t₁ t₂ : ℕ}
      (hP : EvalFExtStep (some σ) P c₁ t₁) (hQ : EvalFExtStep c₁ Q c₂ t₂) :
      EvalFExtStep (some σ) (.seq P Q) c₂ (t₁ + t₂ + 1)
  /-- Rule `FromTo`. -/
  | fromTo {σ : State V} {i : V} {e_u : AExpr V} {e_in : BExpr V}
      {e_v : AExpr V} {e_out : BExpr V} {P : ForestTerm V} {c : Config V} {t : ℕ}
      (h : EvalFExtStep (some σ) (fromToExpansion i e_u e_in e_v e_out P) c t) :
      EvalFExtStep (some σ) (.fromTo i e_u e_in e_v e_out P) c (t + 1)
  /-- Rule `Assert1` (1 step). -/
  | assert1 {σ : State V} {b : FExtBExpr V} (hb : evalExtB σ b = 1) :
      EvalFExtStep (some σ) (.assert b) (some σ) 1
  /-- Rule `Assert0` (1 step). -/
  | assert0 {σ : State V} {b : FExtBExpr V} (hb : evalExtB σ b = 0) :
      EvalFExtStep (some σ) (.assert b) none 1
  /-- Rule `Prop` (1 step). -/
  | prop (P : FExtTerm V) : EvalFExtStep none P none 1
  /-- Rule `LoopBase`. -/
  | loopBase {σ : State V} {b : FExtBExpr V} {P : FExtTerm V} {c : Config V} {t : ℕ}
      (hb : evalExtB σ b = 1) (hskip : EvalFExtStep (some σ) .skip c t) :
      EvalFExtStep (some σ) (.loopUntil b P) c (t + 1)
  /-- Rule `LoopRec`. -/
  | loopRec {σ : State V} {b : FExtBExpr V} {P : FExtTerm V} {c : Config V} {t : ℕ}
      (hb : evalExtB σ b = 0) (hrec : EvalFExtStep (some σ) (.seq P (.loopUntil b P)) c t) :
      EvalFExtStep (some σ) (.loopUntil b P) c (t + 1)

/-- Operational semantics of a `For_est` term `P ∈ ℱ` starting from a state `σ ∈ Σ`
(Definition 8). -/
def EvalF [DecidableEq V] (σ : State V) (P : ForestTerm V) (c : Config V) : Prop :=
  EvalFExt (some σ) P.toExt c

/-- Step-counted operational semantics of a `For_est` term `P ∈ ℱ` starting from `σ ∈ Σ`. -/
def EvalFStep [DecidableEq V] (σ : State V) (P : ForestTerm V) (c : Config V) (t : ℕ) : Prop :=
  EvalFExtStep (some σ) P.toExt c t

/-- Equivalence between `EvalFExt` and existence of a step count in `EvalFExtStep`. -/
theorem evalFExt_iff_exists_step [DecidableEq V] {c₁ c₂ : Config V} {P : FExtTerm V} :
    EvalFExt c₁ P c₂ ↔ ∃ t, EvalFExtStep c₁ P c₂ t := by
  constructor
  · intro h
    induction h with
    | inc σ x e => exact ⟨1, .inc σ x e⟩
    | dec σ x e => exact ⟨1, .dec σ x e⟩
    | ifTrue hb _ ih =>
        rcases ih with ⟨t, ht⟩
        exact ⟨t + 1, .ifTrue hb ht⟩
    | ifFalse hb _ ih =>
        rcases ih with ⟨t, ht⟩
        exact ⟨t + 1, .ifFalse hb ht⟩
    | skip σ => exact ⟨1, .skip σ⟩
    | seq _ _ ihP ihQ =>
        rcases ihP with ⟨t₁, ht₁⟩
        rcases ihQ with ⟨t₂, ht₂⟩
        exact ⟨t₁ + t₂ + 1, .seq ht₁ ht₂⟩
    | fromTo _ ih =>
        rcases ih with ⟨t, ht⟩
        exact ⟨t + 1, .fromTo ht⟩
    | assert1 hb => exact ⟨1, .assert1 hb⟩
    | assert0 hb => exact ⟨1, .assert0 hb⟩
    | prop P => exact ⟨1, .prop P⟩
    | loopBase hb _ ih =>
        rcases ih with ⟨t, ht⟩
        exact ⟨t + 1, .loopBase hb ht⟩
    | loopRec hb _ ih =>
        rcases ih with ⟨t, ht⟩
        exact ⟨t + 1, .loopRec hb ht⟩
  · rintro ⟨t, h⟩
    induction h with
    | inc σ x e => exact .inc σ x e
    | dec σ x e => exact .dec σ x e
    | ifTrue hb _ ih => exact .ifTrue hb ih
    | ifFalse hb _ ih => exact .ifFalse hb ih
    | skip σ => exact .skip σ
    | seq _ _ ihP ihQ => exact .seq ihP ihQ
    | fromTo _ ih => exact .fromTo ih
    | assert1 hb => exact .assert1 hb
    | assert0 hb => exact .assert0 hb
    | prop P => exact .prop P
    | loopBase hb _ ih => exact .loopBase hb ih
    | loopRec hb _ ih => exact .loopRec hb ih

/-- Equivalence between `EvalF` and existence of a step count in `EvalFStep`. -/
theorem evalF_iff_exists_step [DecidableEq V] {σ : State V} {P : ForestTerm V} {c : Config V} :
    EvalF σ P c ↔ ∃ t, EvalFStep σ P c t :=
  evalFExt_iff_exists_step

/-- Extracting `EvalF` from `EvalFStep`. -/
theorem EvalFStep.toEvalF [DecidableEq V] {σ : State V} {P : ForestTerm V} {c : Config V} {t : ℕ}
    (h : EvalFStep σ P c t) : EvalF σ P c :=
  evalF_iff_exists_step.mpr ⟨t, h⟩

/-- Determinism of the step-counted operational semantics (Remark 2.2): both outcome configuration
and derivation size are uniquely determined. -/
theorem evalFExtStep_deterministic [DecidableEq V] {c₀ c₁ c₂ : Config V} {P : FExtTerm V}
    {t₁ t₂ : ℕ} (h₁ : EvalFExtStep c₀ P c₁ t₁) (h₂ : EvalFExtStep c₀ P c₂ t₂) :
    c₁ = c₂ ∧ t₁ = t₂ := by
  induction h₁ generalizing c₂ t₂ with
  | inc σ x e =>
      cases h₂
      exact ⟨rfl, rfl⟩
  | dec σ x e =>
      cases h₂
      exact ⟨rfl, rfl⟩
  | ifTrue hb _ ih =>
      cases h₂ with
      | ifTrue _ hP₂ =>
          rcases ih hP₂ with ⟨hc, ht⟩
          exact ⟨hc, by omega⟩
      | ifFalse hb₂ _ =>
          rw [hb] at hb₂
          omega
  | ifFalse hb _ ih =>
      cases h₂ with
      | ifTrue hb₂ _ =>
          rw [hb] at hb₂
          omega
      | ifFalse _ hQ₂ =>
          rcases ih hQ₂ with ⟨hc, ht⟩
          exact ⟨hc, by omega⟩
  | skip σ =>
      cases h₂
      exact ⟨rfl, rfl⟩
  | seq _ _ ihP ihQ =>
      cases h₂ with
      | seq hP₂ hQ₂ =>
          rcases ihP hP₂ with ⟨rfl, ht₁⟩
          rcases ihQ hQ₂ with ⟨hc, ht₂⟩
          exact ⟨hc, by omega⟩
  | fromTo _ ih =>
      cases h₂ with
      | fromTo h₂' =>
          rcases ih h₂' with ⟨hc, ht⟩
          exact ⟨hc, by omega⟩
  | assert1 hb =>
      cases h₂ with
      | assert1 _ => exact ⟨rfl, rfl⟩
      | assert0 hb₂ =>
          rw [hb] at hb₂
          omega
  | assert0 hb =>
      cases h₂ with
      | assert1 hb₂ =>
          rw [hb] at hb₂
          omega
      | assert0 _ => exact ⟨rfl, rfl⟩
  | prop P =>
      cases h₂
      exact ⟨rfl, rfl⟩
  | loopBase hb _ ih =>
      cases h₂ with
      | loopBase _ hskip₂ =>
          rcases ih hskip₂ with ⟨hc, ht⟩
          exact ⟨hc, by omega⟩
      | loopRec hb₂ _ =>
          rw [hb] at hb₂
          omega
  | loopRec hb _ ih =>
      cases h₂ with
      | loopBase hb₂ _ =>
          rw [hb] at hb₂
          omega
      | loopRec _ hrec₂ =>
          rcases ih hrec₂ with ⟨hc, ht⟩
          exact ⟨hc, by omega⟩

/-- Determinism of the big-step operational semantics `EvalFExt` (Remark 2.2). -/
theorem evalFExt_deterministic [DecidableEq V] {c₀ c₁ c₂ : Config V} {P : FExtTerm V}
    (h₁ : EvalFExt c₀ P c₁) (h₂ : EvalFExt c₀ P c₂) : c₁ = c₂ := by
  rcases evalFExt_iff_exists_step.mp h₁ with ⟨t₁, ht₁⟩
  rcases evalFExt_iff_exists_step.mp h₂ with ⟨t₂, ht₂⟩
  exact (evalFExtStep_deterministic ht₁ ht₂).1

/-- Determinism of `EvalF` (Remark 2.2). -/
theorem evalF_deterministic [DecidableEq V] {σ : State V} {P : ForestTerm V} {c₁ c₂ : Config V}
    (h₁ : EvalF σ P c₁) (h₂ : EvalF σ P c₂) : c₁ = c₂ :=
  evalFExt_deterministic h₁ h₂

/-! ## Introduction & Inversion API for `EvalF` and `EvalFStep` -/

/-- `skip` evaluates to the same state in 1 step. -/
theorem evalFStep_skip [DecidableEq V] (σ : State V) : EvalFStep σ .skip (some σ) 1 := by
  rw [EvalFStep, ForestTerm.toExt_skip]
  exact .skip σ

/-- `skip` evaluates to the same state. -/
theorem evalF_skip [DecidableEq V] (σ : State V) : EvalF σ .skip (some σ) := by
  rw [EvalF, ForestTerm.toExt_skip]
  exact .skip σ

/-- Inversion for `EvalF σ .skip c`. -/
theorem evalF_skip_inv [DecidableEq V] {σ : State V} {c : Config V}
    (h : EvalF σ .skip c) : c = some σ := by
  rw [EvalF, ForestTerm.toExt_skip] at h
  cases h
  rfl

/-- `x += e` updates `x` to `σ x + evalA σ e` in 1 step. -/
theorem evalFStep_inc [DecidableEq V] (σ : State V) (x : V) (e : AExpr V) :
    EvalFStep σ (.inc x e) (some (Function.update σ x (σ x + evalA σ e))) 1 := by
  rw [EvalFStep, ForestTerm.toExt_inc]
  exact .inc σ x e

/-- `x += e` updates `x` to `σ x + evalA σ e`. -/
theorem evalF_inc [DecidableEq V] (σ : State V) (x : V) (e : AExpr V) :
    EvalF σ (.inc x e) (some (Function.update σ x (σ x + evalA σ e))) := by
  rw [EvalF, ForestTerm.toExt_inc]
  exact .inc σ x e

/-- Inversion for `EvalF σ (.inc x e) c`. -/
theorem evalF_inc_inv [DecidableEq V] {σ : State V} {x : V} {e : AExpr V} {c : Config V}
    (h : EvalF σ (.inc x e) c) : c = some (Function.update σ x (σ x + evalA σ e)) := by
  rw [EvalF, ForestTerm.toExt_inc] at h
  cases h
  rfl

/-- `x -= e` updates `x` to `σ x - evalA σ e` in 1 step. -/
theorem evalFStep_dec [DecidableEq V] (σ : State V) (x : V) (e : AExpr V) :
    EvalFStep σ (.dec x e) (some (Function.update σ x (σ x - evalA σ e))) 1 := by
  rw [EvalFStep, ForestTerm.toExt_dec]
  exact .dec σ x e

/-- `x -= e` updates `x` to `σ x - evalA σ e`. -/
theorem evalF_dec [DecidableEq V] (σ : State V) (x : V) (e : AExpr V) :
    EvalF σ (.dec x e) (some (Function.update σ x (σ x - evalA σ e))) := by
  rw [EvalF, ForestTerm.toExt_dec]
  exact .dec σ x e

/-- Inversion for `EvalF σ (.dec x e) c`. -/
theorem evalF_dec_inv [DecidableEq V] {σ : State V} {x : V} {e : AExpr V} {c : Config V}
    (h : EvalF σ (.dec x e) c) : c = some (Function.update σ x (σ x - evalA σ e)) := by
  rw [EvalF, ForestTerm.toExt_dec] at h
  cases h
  rfl

/-- Sequential composition for `EvalF` when the first term succeeds. -/
theorem evalF_seq_some [DecidableEq V] {σ μ : State V} {P Q : ForestTerm V} {c : Config V}
    (hP : EvalF σ P (some μ)) (hQ : EvalF μ Q c) : EvalF σ (.seq P Q) c := by
  rw [EvalF, ForestTerm.toExt_seq]
  exact .seq hP hQ

/-- Sequential composition for `EvalF` when the first term fails. -/
theorem evalF_seq_none [DecidableEq V] {σ : State V} {P Q : ForestTerm V}
    (hP : EvalF σ P none) : EvalF σ (.seq P Q) none := by
  rw [EvalF, ForestTerm.toExt_seq]
  exact .seq hP (.prop Q.toExt)

/-- Sequential composition for `EvalFStep` when the first term succeeds. -/
theorem evalFStep_seq_some [DecidableEq V] {σ μ : State V} {P Q : ForestTerm V} {c : Config V}
    {t₁ t₂ : ℕ} (hP : EvalFStep σ P (some μ) t₁) (hQ : EvalFStep μ Q c t₂) :
    EvalFStep σ (.seq P Q) c (t₁ + t₂ + 1) := by
  rw [EvalFStep, ForestTerm.toExt_seq]
  exact .seq hP hQ

/-- Inversion for `EvalF σ (.seq P Q) (some τ)`. -/
theorem evalF_seq_some_inv [DecidableEq V] {σ τ : State V} {P Q : ForestTerm V}
    (h : EvalF σ (.seq P Q) (some τ)) :
    ∃ μ, EvalF σ P (some μ) ∧ EvalF μ Q (some τ) := by
  rw [EvalF, ForestTerm.toExt_seq] at h
  cases h with
  | seq hP hQ =>
      rename_i c₁
      cases c₁ with
      | none => cases hQ
      | some μ => exact ⟨μ, hP, hQ⟩

/-- Selection (`ifTrue`) for `EvalF`. -/
theorem evalF_ite_true [DecidableEq V] {σ : State V} {b : BExpr V} {P Q : ForestTerm V}
    {c : Config V} (hb : evalB σ b = 1) (hP : EvalF σ P c) : EvalF σ (.ite b P Q) c := by
  rw [EvalF, ForestTerm.toExt_ite]
  exact .ifTrue (by simpa only [evalExtB_toExt] using hb) hP

/-- Selection (`ifFalse`) for `EvalF`. -/
theorem evalF_ite_false [DecidableEq V] {σ : State V} {b : BExpr V} {P Q : ForestTerm V}
    {c : Config V} (hb : evalB σ b = 0) (hQ : EvalF σ Q c) : EvalF σ (.ite b P Q) c := by
  rw [EvalF, ForestTerm.toExt_ite]
  exact .ifFalse (by simpa only [evalExtB_toExt] using hb) hQ

/-- Selection (`ifTrue`) for `EvalFStep`. -/
theorem evalFStep_ite_true [DecidableEq V] {σ : State V} {b : BExpr V} {P Q : ForestTerm V}
    {c : Config V} {t : ℕ} (hb : evalB σ b = 1) (hP : EvalFStep σ P c t) :
    EvalFStep σ (.ite b P Q) c (t + 1) := by
  rw [EvalFStep, ForestTerm.toExt_ite]
  exact .ifTrue (by simpa only [evalExtB_toExt] using hb) hP

/-- Selection (`ifFalse`) for `EvalFStep`. -/
theorem evalFStep_ite_false [DecidableEq V] {σ : State V} {b : BExpr V} {P Q : ForestTerm V}
    {c : Config V} {t : ℕ} (hb : evalB σ b = 0) (hQ : EvalFStep σ Q c t) :
    EvalFStep σ (.ite b P Q) c (t + 1) := by
  rw [EvalFStep, ForestTerm.toExt_ite]
  exact .ifFalse (by simpa only [evalExtB_toExt] using hb) hQ

/-- Inversion for `EvalF σ (.ite b P Q) c`. -/
theorem evalF_ite_inv [DecidableEq V] {σ : State V} {b : BExpr V} {P Q : ForestTerm V}
    {c : Config V} (h : EvalF σ (.ite b P Q) c) :
    (evalB σ b = 1 ∧ EvalF σ P c) ∨ (evalB σ b = 0 ∧ EvalF σ Q c) := by
  rw [EvalF, ForestTerm.toExt_ite] at h
  cases h with
  | ifTrue hb hP => exact Or.inl ⟨by simpa only [evalExtB_toExt] using hb, hP⟩
  | ifFalse hb hQ => exact Or.inr ⟨by simpa only [evalExtB_toExt] using hb, hQ⟩

/-! ## Introduction, Failure, Inversion, and Induction API for `fromTo` Loops -/

/-- Forward-branch entry for `fromTo` when both entry assertions hold (`EvalF`). -/
theorem evalF_fromTo_fwd [DecidableEq V] {σ : State V} {i : V} {e_u : AExpr V} {e_in : BExpr V}
    {e_v : AExpr V} {e_out : BExpr V} {P : ForestTerm V} {c : Config V}
    (huv : evalA σ e_u ≤ evalA σ e_v)
    (hlo : evalA σ e_u ≤ σ i) (hhi : σ i ≤ evalA σ e_v)
    (hin : σ i = evalA σ e_u ∨ evalB σ e_in = 1)
    (hloop : EvalFExt (some σ) (forwardLoopTerm i e_in e_v e_out P) c) :
    EvalF σ (.fromTo i e_u e_in e_v e_out P) c := by
  rw [EvalF, ForestTerm.toExt_fromTo]
  refine .fromTo (.ifTrue (by simp [huv]) (.seq (.assert1 ?_) (.seq (.assert1 ?_) hloop)))
  · rw [evalExtB_and_eq_one_iff]
    simp [hlo, hhi]
  · rw [evalExtB_or_eq_one_iff]
    simpa [evalExtB_eq, evalExtB_toExt] using hin

/-- Forward-branch entry for `fromTo` when both entry assertions hold (`EvalFStep`). -/
theorem evalFStep_fromTo_fwd [DecidableEq V] {σ : State V} {i : V} {e_u : AExpr V}
    {e_in : BExpr V} {e_v : AExpr V} {e_out : BExpr V} {P : ForestTerm V} {c : Config V} {t : ℕ}
    (huv : evalA σ e_u ≤ evalA σ e_v)
    (hlo : evalA σ e_u ≤ σ i) (hhi : σ i ≤ evalA σ e_v)
    (hin : σ i = evalA σ e_u ∨ evalB σ e_in = 1)
    (hloop : EvalFExtStep (some σ) (forwardLoopTerm i e_in e_v e_out P) c t) :
    EvalFStep σ (.fromTo i e_u e_in e_v e_out P) c (t + 6) := by
  rw [EvalFStep, ForestTerm.toExt_fromTo]
  have h1 : evalExtB σ (.and (.le e_u (.var i)) (.le (.var i) e_v)) = 1 := by
    rw [evalExtB_and_eq_one_iff]
    simp [hlo, hhi]
  have h2 : evalExtB σ (.or (.eq (.var i) e_u) e_in.toExt) = 1 := by
    rw [evalExtB_or_eq_one_iff]
    simpa [evalExtB_eq, evalExtB_toExt] using hin
  have hraw : EvalFExtStep (some σ) (.fromTo i e_u e_in e_v e_out P) c
      (1 + (1 + t + 1) + 1 + 1 + 1) :=
    .fromTo (.ifTrue (by simp [huv]) (.seq (.assert1 h1) (.seq (.assert1 h2) hloop)))
  have hEq : 1 + (1 + t + 1) + 1 + 1 + 1 = t + 6 := by omega
  rwa [hEq] at hraw

/-- Backward-branch entry for `fromTo` when `e_v < e_u` and both entry assertions hold (`EvalF`). -/
theorem evalF_fromTo_bwd [DecidableEq V] {σ : State V} {i : V} {e_u : AExpr V} {e_in : BExpr V}
    {e_v : AExpr V} {e_out : BExpr V} {P : ForestTerm V} {c : Config V}
    (hvu : evalA σ e_v < evalA σ e_u)
    (hlo : evalA σ e_v ≤ σ i) (hhi : σ i ≤ evalA σ e_u)
    (hin : σ i = evalA σ e_u ∨ evalB σ e_in = 1)
    (hloop : EvalFExt (some σ) (backwardLoopTerm i e_in e_v e_out P) c) :
    EvalF σ (.fromTo i e_u e_in e_v e_out P) c := by
  rw [EvalF, ForestTerm.toExt_fromTo]
  have hnotle : ¬ evalA σ e_u ≤ evalA σ e_v := by omega
  refine .fromTo (.ifFalse (by simp [hnotle]) (.seq (.assert1 ?_) (.seq (.assert1 ?_) hloop)))
  · rw [evalExtB_and_eq_one_iff]
    simp [hlo, hhi]
  · rw [evalExtB_or_eq_one_iff]
    simpa [evalExtB_eq, evalExtB_toExt] using hin

/-- Backward-branch entry for `fromTo` (`EvalFStep`). -/
theorem evalFStep_fromTo_bwd [DecidableEq V] {σ : State V} {i : V} {e_u : AExpr V}
    {e_in : BExpr V} {e_v : AExpr V} {e_out : BExpr V} {P : ForestTerm V} {c : Config V} {t : ℕ}
    (hvu : evalA σ e_v < evalA σ e_u)
    (hlo : evalA σ e_v ≤ σ i) (hhi : σ i ≤ evalA σ e_u)
    (hin : σ i = evalA σ e_u ∨ evalB σ e_in = 1)
    (hloop : EvalFExtStep (some σ) (backwardLoopTerm i e_in e_v e_out P) c t) :
    EvalFStep σ (.fromTo i e_u e_in e_v e_out P) c (t + 6) := by
  rw [EvalFStep, ForestTerm.toExt_fromTo]
  have hnotle : ¬ evalA σ e_u ≤ evalA σ e_v := by omega
  have h1 : evalExtB σ (.and (.le e_v (.var i)) (.le (.var i) e_u)) = 1 := by
    rw [evalExtB_and_eq_one_iff]
    simp [hlo, hhi]
  have h2 : evalExtB σ (.or (.eq (.var i) e_u) e_in.toExt) = 1 := by
    rw [evalExtB_or_eq_one_iff]
    simpa [evalExtB_eq, evalExtB_toExt] using hin
  have hraw : EvalFExtStep (some σ) (.fromTo i e_u e_in e_v e_out P) c
      (1 + (1 + t + 1) + 1 + 1 + 1) :=
    .fromTo (.ifFalse (by simp [hnotle]) (.seq (.assert1 h1) (.seq (.assert1 h2) hloop)))
  have hEq : 1 + (1 + t + 1) + 1 + 1 + 1 = t + 6 := by omega
  rwa [hEq] at hraw

/-- Forward `fromTo` fails (`none`) when `i` is outside `[e_u, e_v]`. -/
theorem evalF_fromTo_fwd_fail_bounds [DecidableEq V] {σ : State V} {i : V} {e_u : AExpr V}
    {e_in : BExpr V} {e_v : AExpr V} {e_out : BExpr V} {P : ForestTerm V}
    (huv : evalA σ e_u ≤ evalA σ e_v)
    (hout : ¬ (evalA σ e_u ≤ σ i ∧ σ i ≤ evalA σ e_v)) :
    EvalF σ (.fromTo i e_u e_in e_v e_out P) none := by
  rw [EvalF, ForestTerm.toExt_fromTo]
  refine .fromTo (.ifTrue (by simp [huv]) (.seq (.assert0 ?_) (.prop _)))
  rw [evalExtB_and_eq_zero_iff]
  by_cases h1 : evalA σ e_u ≤ σ i
  · right
    have h2 : ¬ σ i ≤ evalA σ e_v := fun h2 => hout ⟨h1, h2⟩
    simp [h2]
  · left
    simp [h1]

/-- Forward `fromTo` fails (`none`) when `i ∈ [e_u, e_v]` but `i = e_u ∨ e_in` is false. -/
theorem evalF_fromTo_fwd_fail_entry [DecidableEq V] {σ : State V} {i : V} {e_u : AExpr V}
    {e_in : BExpr V} {e_v : AExpr V} {e_out : BExpr V} {P : ForestTerm V}
    (huv : evalA σ e_u ≤ evalA σ e_v)
    (hlo : evalA σ e_u ≤ σ i) (hhi : σ i ≤ evalA σ e_v)
    (hneq : σ i ≠ evalA σ e_u) (hin : evalB σ e_in = 0) :
    EvalF σ (.fromTo i e_u e_in e_v e_out P) none := by
  rw [EvalF, ForestTerm.toExt_fromTo]
  refine .fromTo (.ifTrue (by simp [huv]) (.seq (.assert1 ?_) (.seq (.assert0 ?_) (.prop _))))
  · rw [evalExtB_and_eq_one_iff]
    simp [hlo, hhi]
  · rw [evalExtB_or_eq_zero_iff]
    simp [hneq, hin]

/-- Backward `fromTo` fails (`none`) when `i` is outside `[e_v, e_u]`. -/
theorem evalF_fromTo_bwd_fail_bounds [DecidableEq V] {σ : State V} {i : V} {e_u : AExpr V}
    {e_in : BExpr V} {e_v : AExpr V} {e_out : BExpr V} {P : ForestTerm V}
    (hvu : evalA σ e_v < evalA σ e_u)
    (hout : ¬ (evalA σ e_v ≤ σ i ∧ σ i ≤ evalA σ e_u)) :
    EvalF σ (.fromTo i e_u e_in e_v e_out P) none := by
  rw [EvalF, ForestTerm.toExt_fromTo]
  have hnotle : ¬ evalA σ e_u ≤ evalA σ e_v := by omega
  refine .fromTo (.ifFalse (by simp [hnotle]) (.seq (.assert0 ?_) (.prop _)))
  rw [evalExtB_and_eq_zero_iff]
  by_cases h1 : evalA σ e_v ≤ σ i
  · right
    have h2 : ¬ σ i ≤ evalA σ e_u := fun h2 => hout ⟨h1, h2⟩
    simp [h2]
  · left
    simp [h1]

/-- Backward `fromTo` fails (`none`) when `i ∈ [e_v, e_u]` but `i = e_u ∨ e_in` is false. -/
theorem evalF_fromTo_bwd_fail_entry [DecidableEq V] {σ : State V} {i : V} {e_u : AExpr V}
    {e_in : BExpr V} {e_v : AExpr V} {e_out : BExpr V} {P : ForestTerm V}
    (hvu : evalA σ e_v < evalA σ e_u)
    (hlo : evalA σ e_v ≤ σ i) (hhi : σ i ≤ evalA σ e_u)
    (hneq : σ i ≠ evalA σ e_u) (hin : evalB σ e_in = 0) :
    EvalF σ (.fromTo i e_u e_in e_v e_out P) none := by
  rw [EvalF, ForestTerm.toExt_fromTo]
  have hnotle : ¬ evalA σ e_u ≤ evalA σ e_v := by omega
  refine .fromTo (.ifFalse (by simp [hnotle]) (.seq (.assert1 ?_) (.seq (.assert0 ?_) (.prop _))))
  · rw [evalExtB_and_eq_one_iff]
    simp [hlo, hhi]
  · rw [evalExtB_or_eq_zero_iff]
    simp [hneq, hin]

/-- Inversion of `EvalF σ (.fromTo ...) c` when `e_u ≤ e_v` and both entry assertions pass:
the result `c` must come from `forwardLoopTerm`. -/
theorem evalF_fromTo_fwd_inv [DecidableEq V] {σ : State V} {i : V} {e_u : AExpr V}
    {e_in : BExpr V} {e_v : AExpr V} {e_out : BExpr V} {P : ForestTerm V} {c : Config V}
    (huv : evalA σ e_u ≤ evalA σ e_v)
    (hlo : evalA σ e_u ≤ σ i) (hhi : σ i ≤ evalA σ e_v)
    (hin : σ i = evalA σ e_u ∨ evalB σ e_in = 1)
    (h : EvalF σ (.fromTo i e_u e_in e_v e_out P) c) :
    EvalFExt (some σ) (forwardLoopTerm i e_in e_v e_out P) c := by
  rw [EvalF, ForestTerm.toExt_fromTo] at h
  cases h with
  | fromTo hexp =>
      cases hexp with
      | ifTrue _ hbranch =>
          cases hbranch with
          | seq ha1 hrest =>
              cases ha1 with
              | assert1 _ =>
                  cases hrest with
                  | seq ha2 hloop =>
                      cases ha2 with
                      | assert1 _ => exact hloop
                      | assert0 hb2 =>
                          rw [evalExtB_or_eq_zero_iff] at hb2
                          rcases hin with hEq | h1
                          · have := hb2.1
                            simp [hEq] at this
                          · have := hb2.2
                            simp [h1] at this
              | assert0 hb1 =>
                  rw [evalExtB_and_eq_zero_iff] at hb1
                  rcases hb1 with h1 | h2
                  · simp [hlo] at h1
                  · simp [hhi] at h2
      | ifFalse hgt _ =>
          simp [huv] at hgt

/-- Inversion of a successful `EvalF σ (.fromTo ...) (some τ)` into either the forward case
(`e_u ≤ e_v`) or the backward case (`e_v < e_u`). -/
theorem evalF_fromTo_some_inv [DecidableEq V] {σ τ : State V} {i : V} {e_u : AExpr V}
    {e_in : BExpr V} {e_v : AExpr V} {e_out : BExpr V} {P : ForestTerm V}
    (h : EvalF σ (.fromTo i e_u e_in e_v e_out P) (some τ)) :
    (evalA σ e_u ≤ evalA σ e_v ∧
      evalA σ e_u ≤ σ i ∧ σ i ≤ evalA σ e_v ∧
      (σ i = evalA σ e_u ∨ evalB σ e_in = 1) ∧
      EvalFExt (some σ) (forwardLoopTerm i e_in e_v e_out P) (some τ)) ∨
    (evalA σ e_v < evalA σ e_u ∧
      evalA σ e_v ≤ σ i ∧ σ i ≤ evalA σ e_u ∧
      (σ i = evalA σ e_u ∨ evalB σ e_in = 1) ∧
      EvalFExt (some σ) (backwardLoopTerm i e_in e_v e_out P) (some τ)) := by
  rw [EvalF, ForestTerm.toExt_fromTo] at h
  cases h with
  | fromTo hexp =>
      cases hexp with
      | ifTrue hle hbranch =>
          have huv : evalA σ e_u ≤ evalA σ e_v := by
            simp only [evalExtB_le] at hle
            split_ifs at hle with h'
            · exact h'
            · omega
          cases hbranch with
          | seq ha1 hrest =>
              cases ha1 with
              | assert1 hb1 =>
                  rw [evalExtB_and_eq_one_iff] at hb1
                  have hlo : evalA σ e_u ≤ σ i := by
                    have := hb1.1
                    simp only [evalExtB_le, evalA_var] at this
                    split_ifs at this with h'
                    · exact h'
                    · omega
                  have hhi : σ i ≤ evalA σ e_v := by
                    have := hb1.2
                    simp only [evalExtB_le, evalA_var] at this
                    split_ifs at this with h'
                    · exact h'
                    · omega
                  cases hrest with
                  | seq ha2 hloop =>
                      cases ha2 with
                      | assert1 hb2 =>
                          rw [evalExtB_or_eq_one_iff] at hb2
                          have hin : σ i = evalA σ e_u ∨ evalB σ e_in = 1 := by
                            simpa [evalExtB_eq, evalExtB_toExt] using hb2
                          exact Or.inl ⟨huv, hlo, hhi, hin, hloop⟩
                      | assert0 _ =>
                          cases hloop
              | assert0 _ =>
                  cases hrest
      | ifFalse hgt hbranch =>
          have hvu : evalA σ e_v < evalA σ e_u := by
            simp only [evalExtB_le] at hgt
            split_ifs at hgt with h'
            · omega
            · omega
          cases hbranch with
          | seq ha1 hrest =>
              cases ha1 with
              | assert1 hb1 =>
                  rw [evalExtB_and_eq_one_iff] at hb1
                  have hlo : evalA σ e_v ≤ σ i := by
                    have := hb1.1
                    simp only [evalExtB_le, evalA_var] at this
                    split_ifs at this with h'
                    · exact h'
                    · omega
                  have hhi : σ i ≤ evalA σ e_u := by
                    have := hb1.2
                    simp only [evalExtB_le, evalA_var] at this
                    split_ifs at this with h'
                    · exact h'
                    · omega
                  cases hrest with
                  | seq ha2 hloop =>
                      cases ha2 with
                      | assert1 hb2 =>
                          rw [evalExtB_or_eq_one_iff] at hb2
                          have hin : σ i = evalA σ e_u ∨ evalB σ e_in = 1 := by
                            simpa [evalExtB_eq, evalExtB_toExt] using hb2
                          exact Or.inr ⟨hvu, hlo, hhi, hin, hloop⟩
                      | assert0 _ =>
                          cases hloop
              | assert0 _ =>
                  cases hrest

/-- Base-case exit of `forwardLoopTerm` (`EvalFExt`). -/
theorem evalFExt_forwardLoop_base [DecidableEq V] {σ : State V} {i : V} {e_in : BExpr V}
    {e_v : AExpr V} {e_out : BExpr V} {P : ForestTerm V}
    (hexit : σ i = evalA σ e_v ∨ evalB σ e_out = 1) :
    EvalFExt (some σ) (forwardLoopTerm i e_in e_v e_out P) (some σ) := by
  refine .loopBase ?_ (.skip σ)
  rw [evalExtB_or_eq_one_iff]
  simpa [evalExtB_eq, evalExtB_toExt] using hexit

/-- Base-case exit of `forwardLoopTerm` (`EvalFExtStep`, 2 steps). -/
theorem evalFExtStep_forwardLoop_base [DecidableEq V] {σ : State V} {i : V} {e_in : BExpr V}
    {e_v : AExpr V} {e_out : BExpr V} {P : ForestTerm V}
    (hexit : σ i = evalA σ e_v ∨ evalB σ e_out = 1) :
    EvalFExtStep (some σ) (forwardLoopTerm i e_in e_v e_out P) (some σ) 2 := by
  refine .loopBase ?_ (.skip σ)
  rw [evalExtB_or_eq_one_iff]
  simpa [evalExtB_eq, evalExtB_toExt] using hexit

/-- One recursive iteration of `forwardLoopTerm` (`EvalFExt`). -/
theorem evalFExt_forwardLoop_step [DecidableEq V] {σ μ : State V} {i : V} {e_in : BExpr V}
    {e_v : AExpr V} {e_out : BExpr V} {P : ForestTerm V} {c : Config V}
    (hneq : σ i ≠ evalA σ e_v) (hout : evalB σ e_out = 0)
    (hP : EvalF σ P (some μ))
    (hin : evalB (Function.update μ i (μ i + 1)) e_in = 0)
    (hrest : EvalFExt (some (Function.update μ i (μ i + 1)))
      (forwardLoopTerm i e_in e_v e_out P) c) :
    EvalFExt (some σ) (forwardLoopTerm i e_in e_v e_out P) c := by
  have hinc : EvalFExt (some μ) (.inc i (.const 1)) (some (Function.update μ i (μ i + 1))) := by
    simpa only [evalA_const] using EvalFExt.inc μ i (.const 1)
  refine .loopRec ?_ (.seq (.seq hP (.seq hinc (.assert1 ?_))) hrest)
  · rw [evalExtB_or_eq_zero_iff]
    simp [hneq, hout]
  · rw [evalExtB_not_eq_one_iff]
    simpa [evalExtB_toExt] using hin

/-- Failure of `forwardLoopTerm` when the body `P` fails. -/
theorem evalFExt_forwardLoop_fail_body [DecidableEq V] {σ : State V} {i : V} {e_in : BExpr V}
    {e_v : AExpr V} {e_out : BExpr V} {P : ForestTerm V}
    (hneq : σ i ≠ evalA σ e_v) (hout : evalB σ e_out = 0)
    (hP : EvalF σ P none) :
    EvalFExt (some σ) (forwardLoopTerm i e_in e_v e_out P) none := by
  refine .loopRec ?_ (.seq (.seq hP (.prop _)) (.prop _))
  rw [evalExtB_or_eq_zero_iff]
  simp [hneq, hout]

/-- Failure of `forwardLoopTerm` when `assert(!e_in)` fails after incrementing `i`. -/
theorem evalFExt_forwardLoop_fail_assert [DecidableEq V] {σ μ : State V} {i : V} {e_in : BExpr V}
    {e_v : AExpr V} {e_out : BExpr V} {P : ForestTerm V}
    (hneq : σ i ≠ evalA σ e_v) (hout : evalB σ e_out = 0)
    (hP : EvalF σ P (some μ))
    (hin : evalB (Function.update μ i (μ i + 1)) e_in = 1) :
    EvalFExt (some σ) (forwardLoopTerm i e_in e_v e_out P) none := by
  have hinc : EvalFExt (some μ) (.inc i (.const 1)) (some (Function.update μ i (μ i + 1))) := by
    simpa only [evalA_const] using EvalFExt.inc μ i (.const 1)
  refine .loopRec ?_ (.seq (.seq hP (.seq hinc (.assert0 ?_))) (.prop _))
  · rw [evalExtB_or_eq_zero_iff]
    simp [hneq, hout]
  · rw [evalExtB_not_eq_zero_iff]
    simpa [evalExtB_toExt] using hin

/-- One recursive iteration of `forwardLoopTerm` (`EvalFExtStep`). -/
theorem evalFExtStep_forwardLoop_step [DecidableEq V] {σ μ : State V} {i : V} {e_in : BExpr V}
    {e_v : AExpr V} {e_out : BExpr V} {P : ForestTerm V} {c : Config V} {tP trest : ℕ}
    (hneq : σ i ≠ evalA σ e_v) (hout : evalB σ e_out = 0)
    (hP : EvalFStep σ P (some μ) tP)
    (hin : evalB (Function.update μ i (μ i + 1)) e_in = 0)
    (hrest : EvalFExtStep (some (Function.update μ i (μ i + 1)))
      (forwardLoopTerm i e_in e_v e_out P) c trest) :
    EvalFExtStep (some σ) (forwardLoopTerm i e_in e_v e_out P) c (tP + trest + 6) := by
  have hguard : evalExtB σ (.or (.eq (.var i) e_v) e_out.toExt) = 0 := by
    rw [evalExtB_or_eq_zero_iff]
    simp [hneq, hout]
  have hnot : evalExtB (Function.update μ i (μ i + 1)) (.not e_in.toExt) = 1 := by
    rw [evalExtB_not_eq_one_iff]
    simpa [evalExtB_toExt] using hin
  have hinc : EvalFExtStep (some μ) (.inc i (.const 1))
      (some (Function.update μ i (μ i + 1))) 1 := by
    simpa only [evalA_const] using EvalFExtStep.inc μ i (.const 1)
  have hraw : EvalFExtStep (some σ) (forwardLoopTerm i e_in e_v e_out P) c
      (tP + (1 + 1 + 1) + 1 + trest + 1 + 1) :=
    .loopRec hguard (.seq (.seq hP (.seq hinc (.assert1 hnot))) hrest)
  have hEq : tP + (1 + 1 + 1) + 1 + trest + 1 + 1 = tP + trest + 6 := by omega
  rwa [hEq] at hraw

/-- Base-case exit of `backwardLoopTerm` (`EvalFExt`). -/
theorem evalFExt_backwardLoop_base [DecidableEq V] {σ : State V} {i : V} {e_in : BExpr V}
    {e_v : AExpr V} {e_out : BExpr V} {P : ForestTerm V}
    (hexit : σ i = evalA σ e_v ∨ evalB σ e_out = 1) :
    EvalFExt (some σ) (backwardLoopTerm i e_in e_v e_out P) (some σ) := by
  refine .loopBase ?_ (.skip σ)
  rw [evalExtB_or_eq_one_iff]
  simpa [evalExtB_eq, evalExtB_toExt] using hexit

/-- Base-case exit of `backwardLoopTerm` (`EvalFExtStep`, 2 steps). -/
theorem evalFExtStep_backwardLoop_base [DecidableEq V] {σ : State V} {i : V} {e_in : BExpr V}
    {e_v : AExpr V} {e_out : BExpr V} {P : ForestTerm V}
    (hexit : σ i = evalA σ e_v ∨ evalB σ e_out = 1) :
    EvalFExtStep (some σ) (backwardLoopTerm i e_in e_v e_out P) (some σ) 2 := by
  refine .loopBase ?_ (.skip σ)
  rw [evalExtB_or_eq_one_iff]
  simpa [evalExtB_eq, evalExtB_toExt] using hexit

/-- One recursive iteration of `backwardLoopTerm` (`EvalFExt`). -/
theorem evalFExt_backwardLoop_step [DecidableEq V] {σ μ : State V} {i : V} {e_in : BExpr V}
    {e_v : AExpr V} {e_out : BExpr V} {P : ForestTerm V} {c : Config V}
    (hneq : σ i ≠ evalA σ e_v) (hout : evalB σ e_out = 0)
    (hP : EvalF (Function.update σ i (σ i - 1)) P.inv (some μ))
    (hin : evalB μ e_in = 0)
    (hrest : EvalFExt (some μ) (backwardLoopTerm i e_in e_v e_out P) c) :
    EvalFExt (some σ) (backwardLoopTerm i e_in e_v e_out P) c := by
  have hdec : EvalFExt (some σ) (.dec i (.const 1)) (some (Function.update σ i (σ i - 1))) := by
    simpa only [evalA_const] using EvalFExt.dec σ i (.const 1)
  refine .loopRec ?_ (.seq (.seq hdec (.seq hP (.assert1 ?_))) hrest)
  · rw [evalExtB_or_eq_zero_iff]
    simp [hneq, hout]
  · rw [evalExtB_not_eq_one_iff]
    simpa [evalExtB_toExt] using hin

/-- Failure of `backwardLoopTerm` when the inverse body `P.inv` fails. -/
theorem evalFExt_backwardLoop_fail_body [DecidableEq V] {σ : State V} {i : V} {e_in : BExpr V}
    {e_v : AExpr V} {e_out : BExpr V} {P : ForestTerm V}
    (hneq : σ i ≠ evalA σ e_v) (hout : evalB σ e_out = 0)
    (hP : EvalF (Function.update σ i (σ i - 1)) P.inv none) :
    EvalFExt (some σ) (backwardLoopTerm i e_in e_v e_out P) none := by
  have hdec : EvalFExt (some σ) (.dec i (.const 1)) (some (Function.update σ i (σ i - 1))) := by
    simpa only [evalA_const] using EvalFExt.dec σ i (.const 1)
  refine .loopRec ?_ (.seq (.seq hdec (.seq hP (.prop _))) (.prop _))
  rw [evalExtB_or_eq_zero_iff]
  simp [hneq, hout]

/-- Failure of `backwardLoopTerm` when `assert(!e_in)` fails after `P.inv`. -/
theorem evalFExt_backwardLoop_fail_assert [DecidableEq V] {σ μ : State V} {i : V} {e_in : BExpr V}
    {e_v : AExpr V} {e_out : BExpr V} {P : ForestTerm V}
    (hneq : σ i ≠ evalA σ e_v) (hout : evalB σ e_out = 0)
    (hP : EvalF (Function.update σ i (σ i - 1)) P.inv (some μ))
    (hin : evalB μ e_in = 1) :
    EvalFExt (some σ) (backwardLoopTerm i e_in e_v e_out P) none := by
  have hdec : EvalFExt (some σ) (.dec i (.const 1)) (some (Function.update σ i (σ i - 1))) := by
    simpa only [evalA_const] using EvalFExt.dec σ i (.const 1)
  refine .loopRec ?_ (.seq (.seq hdec (.seq hP (.assert0 ?_))) (.prop _))
  · rw [evalExtB_or_eq_zero_iff]
    simp [hneq, hout]
  · rw [evalExtB_not_eq_zero_iff]
    simpa [evalExtB_toExt] using hin

/-- One recursive iteration of `backwardLoopTerm` (`EvalFExtStep`). -/
theorem evalFExtStep_backwardLoop_step [DecidableEq V] {σ μ : State V} {i : V} {e_in : BExpr V}
    {e_v : AExpr V} {e_out : BExpr V} {P : ForestTerm V} {c : Config V} {tP trest : ℕ}
    (hneq : σ i ≠ evalA σ e_v) (hout : evalB σ e_out = 0)
    (hP : EvalFStep (Function.update σ i (σ i - 1)) P.inv (some μ) tP)
    (hin : evalB μ e_in = 0)
    (hrest : EvalFExtStep (some μ) (backwardLoopTerm i e_in e_v e_out P) c trest) :
    EvalFExtStep (some σ) (backwardLoopTerm i e_in e_v e_out P) c (tP + trest + 6) := by
  have hguard : evalExtB σ (.or (.eq (.var i) e_v) e_out.toExt) = 0 := by
    rw [evalExtB_or_eq_zero_iff]
    simp [hneq, hout]
  have hnot : evalExtB μ (.not e_in.toExt) = 1 := by
    rw [evalExtB_not_eq_one_iff]
    simpa [evalExtB_toExt] using hin
  have hdec : EvalFExtStep (some σ) (.dec i (.const 1))
      (some (Function.update σ i (σ i - 1))) 1 := by
    simpa only [evalA_const] using EvalFExtStep.dec σ i (.const 1)
  have hraw : EvalFExtStep (some σ) (backwardLoopTerm i e_in e_v e_out P) c
      (1 + (tP + 1 + 1) + 1 + trest + 1 + 1) :=
    .loopRec hguard (.seq (.seq hdec (.seq hP (.assert1 hnot))) hrest)
  have hEq : 1 + (tP + 1 + 1) + 1 + trest + 1 + 1 = tP + trest + 6 := by omega
  rwa [hEq] at hraw

/-- Induction principle for successful executions of `forwardLoopTerm`. -/
theorem evalFExt_forwardLoop_some_rec [DecidableEq V] {i : V} {e_in : BExpr V}
    {e_v : AExpr V} {e_out : BExpr V} {P : ForestTerm V}
    {motive : State V → State V → Prop}
    (base : ∀ σ, (σ i = evalA σ e_v ∨ evalB σ e_out = 1) → motive σ σ)
    (step : ∀ σ μ τ, σ i ≠ evalA σ e_v → evalB σ e_out = 0 →
      EvalF σ P (some μ) →
      evalB (Function.update μ i (μ i + 1)) e_in = 0 →
      EvalFExt (some (Function.update μ i (μ i + 1)))
        (forwardLoopTerm i e_in e_v e_out P) (some τ) →
      motive (Function.update μ i (μ i + 1)) τ → motive σ τ)
    {σ τ : State V}
    (h : EvalFExt (some σ) (forwardLoopTerm i e_in e_v e_out P) (some τ)) :
    motive σ τ := by
  rcases evalFExt_iff_exists_step.mp h with ⟨t, ht⟩
  clear h
  induction t using Nat.strong_induction_on generalizing σ with
  | ind t ih =>
      cases ht with
      | loopBase hb hskip =>
          cases hskip
          rw [evalExtB_or_eq_one_iff] at hb
          exact base _ (by simpa [evalExtB_eq, evalExtB_toExt] using hb)
      | loopRec hb hrec =>
          rw [evalExtB_or_eq_zero_iff] at hb
          have hneq : σ i ≠ evalA σ e_v := by
            have := hb.1
            simp only [evalExtB_eq, evalA_var] at this
            split_ifs at this with h'
            · omega
            · exact h'
          have hout : evalB σ e_out = 0 := by simpa [evalExtB_toExt] using hb.2
          cases hrec with
          | seq hbody hrest =>
              cases hbody with
              | @seq _ _ _ c₁ _ _ _ hP hinc_ass =>
                  cases c₁ with
                  | none =>
                      cases hinc_ass
                      cases hrest
                  | some μ =>
                      cases hinc_ass with
                      | seq hinc hass =>
                          cases hinc with
                          | inc =>
                              simp only [evalA_const] at hass hrest
                              cases hass with
                              | assert1 hnot =>
                                  have hin : evalB (Function.update μ i (μ i + 1)) e_in = 0 := by
                                    rw [evalExtB_not_eq_one_iff] at hnot
                                    simpa [evalExtB_toExt] using hnot
                                  have hP' : EvalF σ P (some μ) :=
                                    evalFExt_iff_exists_step.mpr ⟨_, hP⟩
                                  have hrest' : EvalFExt (some (Function.update μ i (μ i + 1)))
                                      (forwardLoopTerm i e_in e_v e_out P) (some τ) :=
                                    evalFExt_iff_exists_step.mpr ⟨_, hrest⟩
                                  exact step σ μ τ hneq hout hP' hin hrest'
                                    (ih _ (by omega) hrest)
                              | assert0 _ => cases hrest

/-- Induction principle for successful executions of `backwardLoopTerm`. -/
theorem evalFExt_backwardLoop_some_rec [DecidableEq V] {i : V} {e_in : BExpr V}
    {e_v : AExpr V} {e_out : BExpr V} {P : ForestTerm V}
    {motive : State V → State V → Prop}
    (base : ∀ σ, (σ i = evalA σ e_v ∨ evalB σ e_out = 1) → motive σ σ)
    (step : ∀ σ μ τ, σ i ≠ evalA σ e_v → evalB σ e_out = 0 →
      EvalF (Function.update σ i (σ i - 1)) P.inv (some μ) →
      evalB μ e_in = 0 →
      EvalFExt (some μ) (backwardLoopTerm i e_in e_v e_out P) (some τ) →
      motive μ τ → motive σ τ)
    {σ τ : State V}
    (h : EvalFExt (some σ) (backwardLoopTerm i e_in e_v e_out P) (some τ)) :
    motive σ τ := by
  rcases evalFExt_iff_exists_step.mp h with ⟨t, ht⟩
  clear h
  induction t using Nat.strong_induction_on generalizing σ with
  | ind t ih =>
      cases ht with
      | loopBase hb hskip =>
          cases hskip
          rw [evalExtB_or_eq_one_iff] at hb
          exact base _ (by simpa [evalExtB_eq, evalExtB_toExt] using hb)
      | loopRec hb hrec =>
          rw [evalExtB_or_eq_zero_iff] at hb
          have hneq : σ i ≠ evalA σ e_v := by
            have := hb.1
            simp only [evalExtB_eq, evalA_var] at this
            split_ifs at this with h'
            · omega
            · exact h'
          have hout : evalB σ e_out = 0 := by simpa [evalExtB_toExt] using hb.2
          cases hrec with
          | seq hbody hrest =>
              cases hbody with
              | seq hdec hP_ass =>
                  cases hdec with
                  | dec =>
                      simp only [evalA_const] at hP_ass
                      cases hP_ass with
                      | @seq _ _ _ c₁ _ _ _ hP hass =>
                          cases c₁ with
                          | none =>
                              cases hass
                              cases hrest
                          | some μ =>
                              cases hass with
                              | assert1 hnot =>
                                  have hin : evalB μ e_in = 0 := by
                                    rw [evalExtB_not_eq_one_iff] at hnot
                                    simpa [evalExtB_toExt] using hnot
                                  have hP' : EvalF (Function.update σ i (σ i - 1)) P.inv (some μ) :=
                                    evalFExt_iff_exists_step.mpr ⟨_, hP⟩
                                  have hrest' : EvalFExt (some μ)
                                      (backwardLoopTerm i e_in e_v e_out P) (some τ) :=
                                    evalFExt_iff_exists_step.mpr ⟨_, hrest⟩
                                  exact step σ μ τ hneq hout hP' hin hrest'
                                    (ih _ (by omega) hrest)
                              | assert0 _ => cases hrest

/-- Step-counted induction principle for any outcome `c` (including `none`) of `forwardLoopTerm`
when the body is `skip` and `e_in = .false`, `e_out = .false`, and the guard `i = e_v` never
holds: used to certify non-termination of literal Definition 2 counterexamples. -/
theorem evalFExt_forwardLoop_skip_false_never [DecidableEq V] {i : V} {e_v : AExpr V}
    (hne : ∀ σ : State V, σ i ≠ evalA σ e_v)
    {σ : State V} {c : Config V}
    (h : EvalFExt (some σ) (forwardLoopTerm i .false e_v .false .skip) c) : False := by
  rcases evalFExt_iff_exists_step.mp h with ⟨t, ht⟩
  clear h
  induction t using Nat.strong_induction_on generalizing σ with
  | ind t ih =>
      cases ht with
      | loopBase hb _ =>
          rw [evalExtB_or_eq_one_iff] at hb
          rcases hb with hEq | h0
          · simp only [evalExtB_eq, evalA_var] at hEq
            split_ifs at hEq with h'
            · exact hne σ h'
            · omega
          · simp at h0
      | loopRec _ hrec =>
          cases hrec with
          | seq hbody hrest =>
              cases hbody with
              | seq hskip hinc_ass =>
                  rw [ForestTerm.toExt_skip] at hskip
                  cases hskip with
                  | skip =>
                      cases hinc_ass with
                      | seq hinc hass =>
                          cases hinc with
                          | inc =>
                              cases hass with
                              | assert1 _ =>
                                  exact ih _ (by omega) hrest
                              | assert0 h0 =>
                                  simp at h0

end

end Papers.arxiv_2402_19012
