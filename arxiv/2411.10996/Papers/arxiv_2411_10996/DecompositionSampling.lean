module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Mao, Guangxu Yang, Jiapeng Zhang,
   "Gadgetless Lifting Beats Round Elimination: Improved Lower Bounds for Pointer Chasing",
   arXiv:2411.10996 (v1), https://arxiv.org/abs/2411.10996. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10996.Defs

import CslibFrontier.Computability.Communication.Lifting.Partition
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.1: Decomposition and Sampling Process (`DS`) and Loop Invariants

Formalization of Algorithm 1 (`algo:main`, `Proof.tex:42-91`) and Lemma 3.2 (`lem:invariant`,
`Proof.tex:93-136`) from Mao, Yang, and Zhang (`arXiv:2411.10996`):

1. **Algorithm 1 (`DS`)**: recursive tree-walk decomposition `dsSideStep`, `dsAliceChildren`,
   `dsBobChildren`, `dsSubtreePieces`, `dsPieces`, and genuine probability mass function `dsPMF`
   sampling each terminal rectangle piece `(X × Y, J_A, J_B, bad)` proportionally to `#X * #Y`.
2. **Rectangle partition & expectation laws**: terminal pieces of `DS(Π)` partition
   `[n]^n × [n]^n` into nonempty combinatorial rectangles on each of which `Π.run` is constant.
3. **Lemma 3.2 (`lem_invariant`)**: at `γ = gammaParam n` (`n ≥ 2`), every state visited by
   `DS(Π)` on an Alice-first protocol satisfies all four invariants ($\diamondsuit$),
   ($\clubsuit$), ($\heartsuit$), and ($\spadesuit$) (`pointerAt (r - 1) f_A f_B = z_{r - 1}`,
   matching Algorithm 1's invariant comment `Proof.tex:48` and proof `Proof.tex:117-134`),
   reaching `r = k` at termination on `HasExactRoundsEveryPath (k - 1) true Π`.
4. **Subscript counterexample (`not_lem_invariant_pt_r`)**: concrete `n = 4` witness demonstrating
   that the literal subscript `pt_r(f_A, f_B) = z_r` in `Proof.tex:100` does not hold mid-round
   after iteration 1 (`r = 1`), whereas `pt_{r - 1}(f_A, f_B) = z_{r - 1}` holds throughout.
-/

public section

namespace Papers.arxiv_2411_10996

open Cslib.Communication Finset PaperLib
open scoped BigOperators ENNReal

/-! ### 1. State Carriers and List Summation Helpers -/

/-- State piece maintained and output by the Decomposition and Sampling process `DS(Π)`
(`Proof.tex:44-45`). -/
@[ext]
structure DSPiece (n : ℕ) where
  /-- Binary transcript prefix `v` from the root of `Π`. -/
  path : List Bool
  /-- `1`-indexed round counter `r` (initialized to `1`). -/
  roundIdx : ℕ
  /-- Tracked pointer `z_{r - 1} ∈ Fin n`. -/
  ptr : Fin n
  /-- Alice's rectangle side `X ⊆ [n]^n`. -/
  X : Finset (Func n)
  /-- Bob's rectangle side `Y ⊆ [n]^n`. -/
  Y : Finset (Func n)
  /-- Alice's active coordinate set `J_A ⊆ [n]`. -/
  JA : Finset (Fin n)
  /-- Bob's active coordinate set `J_B ⊆ [n]`. -/
  JB : Finset (Fin n)
  /-- Failure flag `bad`. -/
  bad : Bool

/-- Initial state of Algorithm 1 (`Proof.tex:45`): `v = []`, `r = 1`, `ptr = 0`,
`X = Y = [n]^n`, `J_A = J_B = [n]`, `bad = false`. -/
@[expose, simps]
def dsInitPiece (n : ℕ) [NeZero n] : DSPiece n where
  path := []
  roundIdx := 1
  ptr := 0
  X := Finset.univ
  Y := Finset.univ
  JA := Finset.univ
  JB := Finset.univ
  bad := false

/-- Single-player decomposition piece produced inside one iteration of Algorithm 1. -/
@[ext]
structure SideStepPiece (n : ℕ) where
  /-- Transmitted bit `b ∈ {false, true}` leading to child `u_b`. -/
  branch : Bool
  /-- Decomposed subset `X'` (or `Y'`). -/
  part : Finset (Func n)
  /-- Updated active coordinates `J' = J \ I_j`. -/
  active : Finset (Fin n)
  /-- Updated pointer `ptr'`. -/
  ptr' : Fin n
  /-- Whether the `bad` condition triggered at this step. -/
  raised : Bool

/-- Canonical deterministic evaluation of a function `g : α → Fin n` that is constant on a
nonempty finite set `s` (returning `0` on `∅`). -/
def evalConst {n : ℕ} [NeZero n] {α : Type*} (s : Finset α) (g : α → Fin n) : Fin n :=
  if hs : s.Nonempty then (s.image g).min' (hs.image g) else 0

theorem evalConst_eq_of_forall {n : ℕ} [NeZero n] {α : Type*} {s : Finset α}
    (hs : s.Nonempty) {g : α → Fin n} {z : Fin n} (h : ∀ x ∈ s, g x = z) :
    evalConst s g = z := by
  dsimp only [evalConst]
  simp only [hs, ↓reduceDIte]
  have himg : s.image g = {z} := by
    ext y
    simp only [Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact h x hx
    · rintro rfl
      obtain ⟨x₀, hx₀⟩ := hs
      exact ⟨x₀, hx₀, h x₀ hx₀⟩
  simp [himg]

/-- Whether the root of a protocol tree is an internal `.alice` node. -/
@[expose]
def isAliceNode {X Y Z : Type*} : Protocol X Y Z → Bool
  | .alice _ _ _ => true
  | _ => false

@[simp]
theorem isAliceNode_alice {X Y Z : Type*} (s : X → Bool) (p₀ p₁ : Protocol X Y Z) :
    isAliceNode (.alice s p₀ p₁) = true := rfl

@[simp]
theorem isAliceNode_bob {X Y Z : Type*} (s : Y → Bool) (p₀ p₁ : Protocol X Y Z) :
    isAliceNode (.bob s p₀ p₁) = false := rfl

@[simp]
theorem isAliceNode_output {X Y Z : Type*} (z : Z) :
    isAliceNode (.output z : Protocol X Y Z) = false := rfl

/-- Whether the root of a protocol tree is an internal `.bob` node. -/
@[expose]
def isBobNode {X Y Z : Type*} : Protocol X Y Z → Bool
  | .bob _ _ _ => true
  | _ => false

@[simp]
theorem isBobNode_bob {X Y Z : Type*} (s : Y → Bool) (p₀ p₁ : Protocol X Y Z) :
    isBobNode (.bob s p₀ p₁) = true := rfl

@[simp]
theorem isBobNode_alice {X Y Z : Type*} (s : X → Bool) (p₀ p₁ : Protocol X Y Z) :
    isBobNode (.alice s p₀ p₁) = false := rfl

@[simp]
theorem isBobNode_output {X Y Z : Type*} (z : Z) :
    isBobNode (.output z : Protocol X Y Z) = false := rfl

/-- Summing `h (L[i])` over `Fin L.length` equals `(L.map h).sum`. -/
theorem sum_fin_getElem_eq_map_sum {α M : Type*} [AddCommMonoid M]
    (L : List α) (h : α → M) :
    (∑ i : Fin L.length, h L[i]) = (L.map h).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    change (∑ i : Fin (tl.length + 1), h (a :: tl)[i]) = h a + (tl.map h).sum
    rw [Fin.sum_univ_succ]
    exact congrArg (h a + ·) ih

/-- Summing `h` over `L.flatMap k` equals summing the inner sums over `L`. -/
theorem map_flatMap_sum {α β M : Type*} [AddCommMonoid M]
    (L : List α) (k : α → List β) (h : β → M) :
    ((L.flatMap k).map h).sum = (L.map fun a ↦ ((k a).map h).sum).sum := by
  induction L with
  | nil => simp
  | cons a tl ih => simp [List.flatMap_cons, ih]

/-! ### 2. Algorithm 1 (`DS`): Single-Step and Tree-Walk Definitions -/

/-- Density-restoring stage of Algorithm 1 (Lines 63–68 / 81–87) on a pre-partitioned subset
`U ⊆ [n]^n`. -/
@[expose]
noncomputable def dsRestoreGroup {n : ℕ} [NeZero n] (γ : ℝ) (branch : Bool)
    (ended : Bool) (ptr : Fin n) (J_self J_other : Finset (Fin n))
    (U : Finset (Func n)) : List (SideStepPiece n) :=
  (PaperLib.CommunicationComplexity.greedyDensityPartition γ J_self U).map fun dp ↦
    let p' := if ended then evalConst dp.part (fun f ↦ f ptr) else ptr
    let r' := if ended then decide (p' ∉ J_other) else false
    ⟨branch, dp.part, J_self \ dp.coords, p', r'⟩

/-- Branch stage of Algorithm 1 (Lines 55–68 / 74–87) on `W^b = {f ∈ W : send f = b}`, performing
the optional parity split when `ended = true` before invoking `dsRestoreGroup`. -/
@[expose]
noncomputable def dsBranchStep {n : ℕ} [NeZero n] (γ : ℝ) (branch : Bool)
    (ended : Bool) (ptr : Fin n) (J_self J_other : Finset (Fin n))
    (Wb : Finset (Func n)) : List (SideStepPiece n) :=
  if ended then
    dsRestoreGroup γ branch true ptr J_self J_other
      (Wb.filter fun f ↦ pointerParity (f ptr) = false) ++
    dsRestoreGroup γ branch true ptr J_self J_other
      (Wb.filter fun f ↦ pointerParity (f ptr) = true)
  else
    dsRestoreGroup γ branch false ptr J_self J_other Wb

/-- Full single-player step of Algorithm 1 on `W` (Lines 52–68 for Alice, Lines 71–87 for Bob). -/
@[expose]
noncomputable def dsSideStep {n : ℕ} [NeZero n] (γ : ℝ) (send : Func n → Bool)
    (roundEnds : Bool → Bool) (ptr : Fin n) (J_self J_other : Finset (Fin n))
    (W : Finset (Func n)) : List (SideStepPiece n) :=
  dsBranchStep γ false (roundEnds false) ptr J_self J_other
    (W.filter fun f ↦ send f = false) ++
  dsBranchStep γ true (roundEnds true) ptr J_self J_other
    (W.filter fun f ↦ send f = true)

/-- Child `DSPiece` constructed from a single Alice `SideStepPiece`. -/
@[expose, simps]
def dsAliceStepPiece {n : ℕ} (roundEnds : Bool → Bool) (q : DSPiece n)
    (s : SideStepPiece n) : DSPiece n where
  path := q.path ++ [s.branch]
  roundIdx := if roundEnds s.branch then q.roundIdx + 1 else q.roundIdx
  ptr := s.ptr'
  X := s.part
  Y := q.Y
  JA := s.active
  JB := q.JB
  bad := q.bad || s.raised

/-- Child `DSPiece` constructed from a single Bob `SideStepPiece`. -/
@[expose, simps]
def dsBobStepPiece {n : ℕ} (roundEnds : Bool → Bool) (q : DSPiece n)
    (s : SideStepPiece n) : DSPiece n where
  path := q.path ++ [s.branch]
  roundIdx := if roundEnds s.branch then q.roundIdx + 1 else q.roundIdx
  ptr := s.ptr'
  X := q.X
  Y := s.part
  JA := q.JA
  JB := s.active
  bad := q.bad || s.raised

/-- Immediate child `(branch, piece)` transitions from an `.alice send u₀ u₁` node in `DS`. -/
@[expose]
noncomputable def dsAliceChildren {n : ℕ} [NeZero n] (γ : ℝ) (send : Func n → Bool)
    (u₀ u₁ : Protocol (Func n) (Func n) Bool) (q : DSPiece n) : List (Bool × DSPiece n) :=
  let roundEnds (b : Bool) : Bool := !isAliceNode (cond b u₁ u₀)
  (dsSideStep γ send roundEnds q.ptr q.JA q.JB q.X).map fun s ↦
    (s.branch, dsAliceStepPiece roundEnds q s)

/-- Immediate child `(branch, piece)` transitions from a `.bob send u₀ u₁` node in `DS`. -/
@[expose]
noncomputable def dsBobChildren {n : ℕ} [NeZero n] (γ : ℝ) (send : Func n → Bool)
    (u₀ u₁ : Protocol (Func n) (Func n) Bool) (q : DSPiece n) : List (Bool × DSPiece n) :=
  let roundEnds (b : Bool) : Bool := !isBobNode (cond b u₁ u₀)
  (dsSideStep γ send roundEnds q.ptr q.JB q.JA q.Y).map fun s ↦
    (s.branch, dsBobStepPiece roundEnds q s)

@[simp]
theorem dsRestoreGroup_empty {n : ℕ} [NeZero n] (γ : ℝ) (branch ended : Bool)
    (ptr : Fin n) (J_self J_other : Finset (Fin n)) :
    dsRestoreGroup γ branch ended ptr J_self J_other ∅ = [] := by
  simp [dsRestoreGroup]

theorem map_dsRestoreGroup_active_part {n : ℕ} [NeZero n] {α : Type*} (γ : ℝ)
    (branch ended : Bool) (ptr : Fin n) (J_self J_other : Finset (Fin n))
    (U : Finset (Func n)) (k : Finset (Fin n) → Finset (Func n) → α) :
    ((dsRestoreGroup γ branch ended ptr J_self J_other U).map fun s ↦ k s.active s.part) =
      (PaperLib.CommunicationComplexity.greedyDensityPartition γ J_self U).map fun dp ↦
        k (J_self \ dp.coords) dp.part := by
  simp [dsRestoreGroup, List.map_map]

theorem dsBranchStep_true {n : ℕ} [NeZero n] (γ : ℝ) (branch : Bool) (ptr : Fin n)
    (J_self J_other : Finset (Fin n)) (Wb : Finset (Func n)) :
    dsBranchStep γ branch true ptr J_self J_other Wb =
      dsRestoreGroup γ branch true ptr J_self J_other
        (Wb.filter fun f ↦ pointerParity (f ptr) = false) ++
      dsRestoreGroup γ branch true ptr J_self J_other
        (Wb.filter fun f ↦ pointerParity (f ptr) = true) := rfl

theorem dsBranchStep_false {n : ℕ} [NeZero n] (γ : ℝ) (branch : Bool) (ptr : Fin n)
    (J_self J_other : Finset (Fin n)) (Wb : Finset (Func n)) :
    dsBranchStep γ branch false ptr J_self J_other Wb =
      dsRestoreGroup γ branch false ptr J_self J_other Wb := rfl

theorem map_sum_dsSideStep {n : ℕ} [NeZero n] {M : Type*} [AddCommMonoid M] (γ : ℝ)
    (send : Func n → Bool) (roundEnds : Bool → Bool) (ptr : Fin n)
    (J_self J_other : Finset (Fin n)) (W : Finset (Func n)) (h : SideStepPiece n → M) :
    ((dsSideStep γ send roundEnds ptr J_self J_other W).map h).sum =
      ((dsBranchStep γ false (roundEnds false) ptr J_self J_other
          (W.filter fun f ↦ send f = false)).map h).sum +
      ((dsBranchStep γ true (roundEnds true) ptr J_self J_other
          (W.filter fun f ↦ send f = true)).map h).sum := by
  dsimp only [dsSideStep]
  rw [List.map_append (f := h), List.sum_append]

theorem flatMap_dsAliceChildren {n : ℕ} [NeZero n] {α : Type*} (γ : ℝ) (send : Func n → Bool)
    (u₀ u₁ : Protocol (Func n) (Func n) Bool) (q : DSPiece n) (f : Bool × DSPiece n → List α) :
    (dsAliceChildren γ send u₀ u₁ q).flatMap f =
      (dsSideStep γ send (fun b ↦ !isAliceNode (cond b u₁ u₀)) q.ptr q.JA q.JB q.X).flatMap
        fun s ↦ f (s.branch, dsAliceStepPiece (fun b ↦ !isAliceNode (cond b u₁ u₀)) q s) := by
  dsimp only [dsAliceChildren]
  exact List.flatMap_map _ _
    (dsSideStep γ send (fun b ↦ !isAliceNode (cond b u₁ u₀)) q.ptr q.JA q.JB q.X)

theorem flatMap_dsBobChildren {n : ℕ} [NeZero n] {α : Type*} (γ : ℝ) (send : Func n → Bool)
    (u₀ u₁ : Protocol (Func n) (Func n) Bool) (q : DSPiece n) (f : Bool × DSPiece n → List α) :
    (dsBobChildren γ send u₀ u₁ q).flatMap f =
      (dsSideStep γ send (fun b ↦ !isBobNode (cond b u₁ u₀)) q.ptr q.JB q.JA q.Y).flatMap
        fun s ↦ f (s.branch, dsBobStepPiece (fun b ↦ !isBobNode (cond b u₁ u₀)) q s) := by
  dsimp only [dsBobChildren]
  exact List.flatMap_map _ _
    (dsSideStep γ send (fun b ↦ !isBobNode (cond b u₁ u₀)) q.ptr q.JB q.JA q.Y)

theorem map_dsAliceChildren {n : ℕ} [NeZero n] {α : Type*} (γ : ℝ) (send : Func n → Bool)
    (u₀ u₁ : Protocol (Func n) (Func n) Bool) (q : DSPiece n) (f : Bool × DSPiece n → α) :
    (dsAliceChildren γ send u₀ u₁ q).map f =
      (dsSideStep γ send (fun b ↦ !isAliceNode (cond b u₁ u₀)) q.ptr q.JA q.JB q.X).map
        fun s ↦ f (s.branch, dsAliceStepPiece (fun b ↦ !isAliceNode (cond b u₁ u₀)) q s) := by
  dsimp only [dsAliceChildren]
  exact List.map_map
    (l := dsSideStep γ send (fun b ↦ !isAliceNode (cond b u₁ u₀)) q.ptr q.JA q.JB q.X)

theorem map_dsBobChildren {n : ℕ} [NeZero n] {α : Type*} (γ : ℝ) (send : Func n → Bool)
    (u₀ u₁ : Protocol (Func n) (Func n) Bool) (q : DSPiece n) (f : Bool × DSPiece n → α) :
    (dsBobChildren γ send u₀ u₁ q).map f =
      (dsSideStep γ send (fun b ↦ !isBobNode (cond b u₁ u₀)) q.ptr q.JB q.JA q.Y).map
        fun s ↦ f (s.branch, dsBobStepPiece (fun b ↦ !isBobNode (cond b u₁ u₀)) q s) := by
  dsimp only [dsBobChildren]
  exact List.map_map
    (l := dsSideStep γ send (fun b ↦ !isBobNode (cond b u₁ u₀)) q.ptr q.JB q.JA q.Y)

theorem mem_dsAliceChildren {n : ℕ} [NeZero n] (γ : ℝ) (send : Func n → Bool)
    (u₀ u₁ : Protocol (Func n) (Func n) Bool) (q : DSPiece n) (bq : Bool × DSPiece n) :
    bq ∈ dsAliceChildren γ send u₀ u₁ q ↔
      ∃ s ∈ dsSideStep γ send (fun b ↦ !isAliceNode (cond b u₁ u₀)) q.ptr q.JA q.JB q.X,
        (s.branch, dsAliceStepPiece (fun b ↦ !isAliceNode (cond b u₁ u₀)) q s) = bq := by
  dsimp only [dsAliceChildren]
  exact List.mem_map
    (l := dsSideStep γ send (fun b ↦ !isAliceNode (cond b u₁ u₀)) q.ptr q.JA q.JB q.X)

theorem mem_dsBobChildren {n : ℕ} [NeZero n] (γ : ℝ) (send : Func n → Bool)
    (u₀ u₁ : Protocol (Func n) (Func n) Bool) (q : DSPiece n) (bq : Bool × DSPiece n) :
    bq ∈ dsBobChildren γ send u₀ u₁ q ↔
      ∃ s ∈ dsSideStep γ send (fun b ↦ !isBobNode (cond b u₁ u₀)) q.ptr q.JB q.JA q.Y,
        (s.branch, dsBobStepPiece (fun b ↦ !isBobNode (cond b u₁ u₀)) q s) = bq := by
  dsimp only [dsBobChildren]
  exact List.mem_map
    (l := dsSideStep γ send (fun b ↦ !isBobNode (cond b u₁ u₀)) q.ptr q.JB q.JA q.Y)

/-- Recursive execution of `DS` from subtree `u` and piece `q`. -/
noncomputable def dsSubtreePieces {n : ℕ} [NeZero n] (γ : ℝ) :
    Protocol (Func n) (Func n) Bool → DSPiece n → List (DSPiece n)
  | .output _, q => [q]
  | .alice send u₀ u₁, q =>
    (dsAliceChildren γ send u₀ u₁ q).flatMap fun bq ↦
      if bq.1 then dsSubtreePieces γ u₁ bq.2 else dsSubtreePieces γ u₀ bq.2
  | .bob send u₀ u₁, q =>
    (dsBobChildren γ send u₀ u₁ q).flatMap fun bq ↦
      if bq.1 then dsSubtreePieces γ u₁ bq.2 else dsSubtreePieces γ u₀ bq.2
termination_by u _ => u.depth
decreasing_by
  all_goals simp only [Protocol.depth_alice, Protocol.depth_bob]; omega

@[simp]
theorem dsSubtreePieces_output {n : ℕ} [NeZero n] (γ : ℝ) (out : Bool) (q : DSPiece n) :
    dsSubtreePieces γ (.output out) q = [q] := by
  exact dsSubtreePieces.eq_1 γ q out

theorem dsSubtreePieces_alice {n : ℕ} [NeZero n] (γ : ℝ) (send : Func n → Bool)
    (u₀ u₁ : Protocol (Func n) (Func n) Bool) (q : DSPiece n) :
    dsSubtreePieces γ (.alice send u₀ u₁) q =
      (dsAliceChildren γ send u₀ u₁ q).flatMap fun bq ↦
        if bq.1 then dsSubtreePieces γ u₁ bq.2 else dsSubtreePieces γ u₀ bq.2 := by
  exact dsSubtreePieces.eq_2 γ q send u₀ u₁

theorem dsSubtreePieces_bob {n : ℕ} [NeZero n] (γ : ℝ) (send : Func n → Bool)
    (u₀ u₁ : Protocol (Func n) (Func n) Bool) (q : DSPiece n) :
    dsSubtreePieces γ (.bob send u₀ u₁) q =
      (dsBobChildren γ send u₀ u₁ q).flatMap fun bq ↦
        if bq.1 then dsSubtreePieces γ u₁ bq.2 else dsSubtreePieces γ u₀ bq.2 := by
  exact dsSubtreePieces.eq_3 γ q send u₀ u₁

/-- Full list of terminal pieces produced by `DS(Π)` with density parameter `γ`. -/
@[expose]
noncomputable def dsPieces {n : ℕ} [NeZero n] (γ : ℝ)
    (prot : Protocol (Func n) (Func n) Bool) : List (DSPiece n) :=
  dsSubtreePieces γ prot (dsInitPiece n)

theorem dsPieces_alice {n : ℕ} [NeZero n] (γ : ℝ) (send : Func n → Bool)
    (u₀ u₁ : Protocol (Func n) (Func n) Bool) :
    dsPieces γ (.alice send u₀ u₁) =
      (dsAliceChildren γ send u₀ u₁ (dsInitPiece n)).flatMap fun bq ↦
        if bq.1 then dsSubtreePieces γ u₁ bq.2 else dsSubtreePieces γ u₀ bq.2 :=
  dsSubtreePieces_alice γ send u₀ u₁ (dsInitPiece n)

private theorem mem_dsSideStep_restore {n : ℕ} [NeZero n] {γ : ℝ}
    {send : Func n → Bool} {roundEnds : Bool → Bool} {ptr : Fin n}
    {J_self J_other : Finset (Fin n)} {W : Finset (Func n)} {s : SideStepPiece n}
    (hs : s ∈ dsSideStep γ send roundEnds ptr J_self J_other W) :
    ∃ (b : Bool) (U : Finset (Func n)),
      U ⊆ W ∧
      (roundEnds b = true → ∃ b' : Bool, ∀ f ∈ U, pointerParity (f ptr) = b') ∧
      s ∈ dsRestoreGroup γ b (roundEnds b) ptr J_self J_other U := by
  have hbr : ∀ (b : Bool) (Wb : Finset (Func n)), Wb ⊆ W →
      s ∈ dsBranchStep γ b (roundEnds b) ptr J_self J_other Wb →
      ∃ U ⊆ W, (roundEnds b = true → ∃ b', ∀ f ∈ U, pointerParity (f ptr) = b') ∧
        s ∈ dsRestoreGroup γ b (roundEnds b) ptr J_self J_other U := by
    intro b Wb hWb hsb
    cases hend : roundEnds b
    · rw [hend, dsBranchStep_false] at hsb
      exact ⟨Wb, hWb, fun h ↦ Bool.noConfusion h, hsb⟩
    · rw [hend, dsBranchStep_true] at hsb
      rcases List.mem_append.mp hsb with h0 | h1
      · exact ⟨_, (Finset.filter_subset _ _).trans hWb,
          fun _ ↦ ⟨false, fun _ hf ↦ (Finset.mem_filter.mp hf).2⟩, h0⟩
      · exact ⟨_, (Finset.filter_subset _ _).trans hWb,
          fun _ ↦ ⟨true, fun _ hf ↦ (Finset.mem_filter.mp hf).2⟩, h1⟩
  rcases List.mem_append.mp hs with hsf | hst
  · obtain ⟨U, hU, hp, hm⟩ := hbr false _ (Finset.filter_subset _ _) hsf
    exact ⟨false, U, hU, hp, hm⟩
  · obtain ⟨U, hU, hp, hm⟩ := hbr true _ (Finset.filter_subset _ _) hst
    exact ⟨true, U, hU, hp, hm⟩

theorem mem_dsAliceChildren_dsInitPiece {n : ℕ} [NeZero n] {γ : ℝ}
    {send : Func n → Bool} {u₀ u₁ : Protocol (Func n) (Func n) Bool}
    {bq : Bool × DSPiece n}
    (hbq : bq ∈ dsAliceChildren γ send u₀ u₁ (dsInitPiece n)) :
    bq.2.Y = Finset.univ ∧ bq.2.bad = false := by
  dsimp only [dsAliceChildren, dsInitPiece] at hbq
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hbq
  obtain ⟨_, _, _, _, hrest⟩ := mem_dsSideStep_restore hs
  obtain ⟨dp, _, rfl⟩ := List.mem_map.mp hrest
  simp

/-- Preservation of coordinate-fixing witnesses outside `J` across `dsSideStep` for any `γ`. -/
theorem dsSideStep_fixed_preserved {n : ℕ} [NeZero n] (γ : ℝ) (send : Func n → Bool)
    (roundEnds : Bool → Bool) (ptr : Fin n) (J_self J_other : Finset (Fin n))
    (W : Finset (Func n))
    (hfix : ∃ α₀ : Func n, ∀ f ∈ W, ∀ i ∉ J_self, f i = α₀ i) :
    ∀ s ∈ dsSideStep γ send roundEnds ptr J_self J_other W,
      ∃ α' : Func n, ∀ f ∈ s.part, ∀ i ∉ s.active, f i = α' i := by
  obtain ⟨α₀, hα₀⟩ := hfix
  intro s hs
  obtain ⟨b, U, hUW, _, hrest⟩ := mem_dsSideStep_restore hs
  have hUfix : ∀ x ∈ U, ∀ y ∈ U, ∀ i ∉ J_self, x i = y i := fun x hx y hy i hi ↦ by
    rw [hα₀ x (hUW hx) i hi, hα₀ y (hUW hy) i hi]
  dsimp only [dsRestoreGroup] at hrest
  set G := PaperLib.CommunicationComplexity.greedyDensityPartition γ J_self U
  have hp : PaperLib.CommunicationComplexity.IsDensityRestoringPartition n γ J_self U G :=
    PaperLib.CommunicationComplexity.isDensityRestoringPartition_greedyDensityPartition
      γ J_self U hUfix
  obtain ⟨dp, hdp, rfl⟩ := List.mem_map.mp hrest
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hdp
  let k : Fin G.length := ⟨idx, hidx⟩
  refine ⟨fun j ↦ if j ∈ G[idx].coords then G[idx].assign j else α₀ j, fun f hf j hj ↦ ?_⟩
  by_cases hjc : j ∈ G[idx].coords
  · have hfx := hp.fixed_on_coords k f hf j hjc
    rw [Fin.getElem_fin] at hfx
    simp only [hjc, ↓reduceIte]
    exact hfx
  · have hjJ : j ∉ J_self := fun hJ ↦ hj (Finset.mem_sdiff.mpr ⟨hJ, hjc⟩)
    have hfx := hα₀ f (hUW (hp.part_subset k hf)) j hjJ
    simp only [hjc, ↓reduceIte]
    exact hfx

/-! ### 3. Partition Properties of `dsSideStep` and `dsSubtreePieces` -/

/-- Structural partition properties of any list of `SideStepPiece n` covering `W`. -/
structure IsSidePartition {n : ℕ} (send : Func n → Bool) (J_self : Finset (Fin n))
    (W : Finset (Func n)) (L : List (SideStepPiece n)) : Prop where
  part_nonempty : ∀ s ∈ L, s.part.Nonempty
  part_subset : ∀ s ∈ L, s.part ⊆ W
  branch_eq : ∀ s ∈ L, ∀ f ∈ s.part, send f = s.branch
  active_subset : ∀ s ∈ L, s.active ⊆ J_self
  pairwise_disjoint : L.Pairwise fun s₁ s₂ ↦ Disjoint s₁.part s₂.part
  mem_iff : ∀ f, f ∈ W ↔ ∃ s ∈ L, f ∈ s.part
  sum_card_eq : (L.map fun s ↦ #s.part).sum = #W

theorem dsRestoreGroup_partition {n : ℕ} [NeZero n] (γ : ℝ) (branch ended : Bool)
    (ptr : Fin n) (J_self J_other : Finset (Fin n)) (U : Finset (Func n)) :
    let L := dsRestoreGroup γ branch ended ptr J_self J_other U
    (∀ s ∈ L, s.branch = branch ∧ s.part.Nonempty ∧ s.part ⊆ U ∧ s.active ⊆ J_self) ∧
      L.Pairwise (fun s₁ s₂ ↦ Disjoint s₁.part s₂.part) ∧
      (∀ f, f ∈ U ↔ ∃ s ∈ L, f ∈ s.part) ∧
      (L.map fun s ↦ #s.part).sum = #U := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    PaperLib.CommunicationComplexity.greedyDensityPartition_parts γ J_self U
  set G := PaperLib.CommunicationComplexity.greedyDensityPartition γ J_self U
  dsimp only [dsRestoreGroup]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨dp, hdp, rfl⟩ := List.mem_map.mp hs
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hdp
    obtain ⟨hne, hsub, _⟩ := h1 ⟨idx, hidx⟩
    exact ⟨rfl, hne, hsub, Finset.sdiff_subset⟩
  · exact List.Pairwise.map _ (fun a b hab ↦ hab) h2
  · intro f
    rw [h3 f]
    constructor
    · rintro ⟨i, hfi⟩
      exact ⟨_, List.mem_map_of_mem (List.getElem_mem i.2), hfi⟩
    · rintro ⟨s, hs, hfs⟩
      obtain ⟨dp, hdp, rfl⟩ := List.mem_map.mp hs
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hdp
      exact ⟨⟨idx, hidx⟩, hfs⟩
  · rw [List.map_map, ← sum_fin_getElem_eq_map_sum G]
    exact h4

theorem dsSideStep_isSidePartition {n : ℕ} [NeZero n] (γ : ℝ) (send : Func n → Bool)
    (roundEnds : Bool → Bool) (ptr : Fin n) (J_self J_other : Finset (Fin n))
    (W : Finset (Func n)) :
    IsSidePartition send J_self W (dsSideStep γ send roundEnds ptr J_self J_other W) := by
  have hbranch : ∀ (b : Bool) (Wb : Finset (Func n)),
      (∀ f ∈ Wb, send f = b) →
      let Lb := dsBranchStep γ b (roundEnds b) ptr J_self J_other Wb
      (∀ s ∈ Lb, s.branch = b ∧ s.part.Nonempty ∧ s.part ⊆ Wb ∧ s.active ⊆ J_self) ∧
        Lb.Pairwise (fun s₁ s₂ ↦ Disjoint s₁.part s₂.part) ∧
        (∀ f, f ∈ Wb ↔ ∃ s ∈ Lb, f ∈ s.part) ∧
        (Lb.map fun s ↦ #s.part).sum = #Wb := by
    intro b Wb _
    dsimp only [dsBranchStep]
    split_ifs with hend
    · set W₀ := Wb.filter fun f ↦ pointerParity (f ptr) = false
      set W₁ := Wb.filter fun f ↦ pointerParity (f ptr) = true
      obtain ⟨h1₀, h2₀, h3₀, h4₀⟩ := dsRestoreGroup_partition γ b true ptr J_self J_other W₀
      obtain ⟨h1₁, h2₁, h3₁, h4₁⟩ := dsRestoreGroup_partition γ b true ptr J_self J_other W₁
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro s hs
        rcases List.mem_append.mp hs with hs₀ | hs₁
        · obtain ⟨hb, hne, hsub, hact⟩ := h1₀ s hs₀
          exact ⟨hb, hne, hsub.trans (Finset.filter_subset _ _), hact⟩
        · obtain ⟨hb, hne, hsub, hact⟩ := h1₁ s hs₁
          exact ⟨hb, hne, hsub.trans (Finset.filter_subset _ _), hact⟩
      · refine List.pairwise_append.mpr ⟨h2₀, h2₁, fun s₀ hs₀ s₁ hs₁ ↦ ?_⟩
        refine Finset.disjoint_left.mpr fun f hf₀ hf₁ ↦ ?_
        have hW₀ := (h1₀ s₀ hs₀).2.2.1 hf₀
        have hW₁ := (h1₁ s₁ hs₁).2.2.1 hf₁
        simp only [W₀, W₁, Finset.mem_filter] at hW₀ hW₁
        rw [hW₀.2] at hW₁
        exact Bool.false_ne_true hW₁.2
      · intro f
        constructor
        · intro hf
          cases hp : pointerParity (f ptr)
          · obtain ⟨s, hs, hfs⟩ := (h3₀ f).mp (Finset.mem_filter.mpr ⟨hf, hp⟩)
            exact ⟨s, List.mem_append_left _ hs, hfs⟩
          · obtain ⟨s, hs, hfs⟩ := (h3₁ f).mp (Finset.mem_filter.mpr ⟨hf, hp⟩)
            exact ⟨s, List.mem_append_right _ hs, hfs⟩
        · rintro ⟨s, hs, hfs⟩
          rcases List.mem_append.mp hs with hs₀ | hs₁
          · exact Finset.filter_subset _ _ ((h1₀ s hs₀).2.2.1 hfs)
          · exact Finset.filter_subset _ _ ((h1₁ s hs₁).2.2.1 hfs)
      · rw [List.map_append, List.sum_append, h4₀, h4₁]
        have hcomp := Finset.card_filter_add_card_filter_not
          (s := Wb) (p := fun f ↦ pointerParity (f ptr) = true)
        simpa [W₀, W₁, Bool.not_eq_true, add_comm] using hcomp
    · exact dsRestoreGroup_partition γ b false ptr J_self J_other Wb
  set Wf := W.filter fun f ↦ send f = false
  set Wt := W.filter fun f ↦ send f = true
  obtain ⟨h1f, h2f, h3f, h4f⟩ := hbranch false Wf (fun _ hf ↦ (Finset.mem_filter.mp hf).2)
  obtain ⟨h1t, h2t, h3t, h4t⟩ := hbranch true Wt (fun _ hf ↦ (Finset.mem_filter.mp hf).2)
  dsimp only [dsSideStep]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    rcases List.mem_append.mp hs with hsf | hst
    · exact (h1f s hsf).2.1
    · exact (h1t s hst).2.1
  · intro s hs
    rcases List.mem_append.mp hs with hsf | hst
    · exact ((h1f s hsf).2.2.1).trans (Finset.filter_subset _ _)
    · exact ((h1t s hst).2.2.1).trans (Finset.filter_subset _ _)
  · intro s hs f hf
    rcases List.mem_append.mp hs with hsf | hst
    · rw [(h1f s hsf).1]
      exact (Finset.mem_filter.mp ((h1f s hsf).2.2.1 hf)).2
    · rw [(h1t s hst).1]
      exact (Finset.mem_filter.mp ((h1t s hst).2.2.1 hf)).2
  · intro s hs
    rcases List.mem_append.mp hs with hsf | hst
    · exact (h1f s hsf).2.2.2
    · exact (h1t s hst).2.2.2
  · refine List.pairwise_append.mpr ⟨h2f, h2t, fun sf hsf st hst ↦ ?_⟩
    refine Finset.disjoint_left.mpr fun f hff hft ↦ ?_
    have hWf := (h1f sf hsf).2.2.1 hff
    have hWt := (h1t st hst).2.2.1 hft
    simp only [Wf, Wt, Finset.mem_filter] at hWf hWt
    rw [hWf.2] at hWt
    exact Bool.false_ne_true hWt.2
  · intro f
    constructor
    · intro hf
      cases hb : send f
      · obtain ⟨s, hs, hfs⟩ := (h3f f).mp (Finset.mem_filter.mpr ⟨hf, hb⟩)
        exact ⟨s, List.mem_append_left _ hs, hfs⟩
      · obtain ⟨s, hs, hfs⟩ := (h3t f).mp (Finset.mem_filter.mpr ⟨hf, hb⟩)
        exact ⟨s, List.mem_append_right _ hs, hfs⟩
    · rintro ⟨s, hs, hfs⟩
      rcases List.mem_append.mp hs with hsf | hst
      · exact Finset.filter_subset _ _ ((h1f s hsf).2.2.1 hfs)
      · exact Finset.filter_subset _ _ ((h1t s hst).2.2.1 hfs)
  · rw [List.map_append, List.sum_append, h4f, h4t]
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := W) (p := fun f ↦ send f = true)
    simpa [Wf, Wt, Bool.not_eq_true, add_comm] using hcomp

/-- Full rectangle-partition specification for `dsSubtreePieces γ u q₀`. -/
theorem dsSubtreePieces_partition {n : ℕ} [NeZero n] (γ : ℝ) :
    ∀ (u : Protocol (Func n) (Func n) Bool) (q₀ : DSPiece n),
      q₀.X.Nonempty → q₀.Y.Nonempty →
      let L := dsSubtreePieces γ u q₀
      (∀ q ∈ L, q.X.Nonempty ∧ q.Y.Nonempty ∧ q.X ⊆ q₀.X ∧ q.Y ⊆ q₀.Y ∧
          q.JA ⊆ q₀.JA ∧ q.JB ⊆ q₀.JB ∧ (q₀.bad = true → q.bad = true) ∧
          ∃ out : Bool, ∀ fA ∈ q.X, ∀ fB ∈ q.Y, u.run fA fB = out) ∧
        L.Pairwise (fun q₁ q₂ ↦ Disjoint (q₁.X ×ˢ q₁.Y) (q₂.X ×ˢ q₂.Y)) ∧
        (∀ fA fB, (fA, fB) ∈ q₀.X ×ˢ q₀.Y ↔ ∃ q ∈ L, (fA, fB) ∈ q.X ×ˢ q.Y) ∧
        (L.map fun q ↦ #q.X * #q.Y).sum = #q₀.X * #q₀.Y := by
  intro u
  induction u with
  | output out =>
    intro q₀ hX hY
    dsimp only
    rw [dsSubtreePieces_output]
    refine ⟨?_, List.pairwise_singleton _ _, fun _ _ ↦ by simp, by simp⟩
    intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    exact ⟨hX, hY, Subset.refl _, Subset.refl _, Subset.refl _, Subset.refl _,
      id, ⟨out, fun _ _ _ _ ↦ rfl⟩⟩
  | alice send u₀ u₁ ih₀ ih₁ =>
    intro q₀ hX hY
    rw [dsSubtreePieces_alice]
    set roundEnds : Bool → Bool := fun b ↦ !isAliceNode (cond b u₁ u₀)
    set S := dsSideStep γ send roundEnds q₀.ptr q₀.JA q₀.JB q₀.X
    have hS := dsSideStep_isSidePartition γ send roundEnds q₀.ptr q₀.JA q₀.JB q₀.X
    let childPiece (s : SideStepPiece n) : DSPiece n :=
      { path := q₀.path ++ [s.branch]
        roundIdx := if roundEnds s.branch then q₀.roundIdx + 1 else q₀.roundIdx
        ptr := s.ptr'
        X := s.part
        Y := q₀.Y
        JA := s.active
        JB := q₀.JB
        bad := q₀.bad || s.raised }
    let subL (s : SideStepPiece n) : List (DSPiece n) :=
      if s.branch then dsSubtreePieces γ u₁ (childPiece s)
      else dsSubtreePieces γ u₀ (childPiece s)
    have hflat : (dsAliceChildren γ send u₀ u₁ q₀).flatMap
        (fun bq ↦ if bq.1 then dsSubtreePieces γ u₁ bq.2 else dsSubtreePieces γ u₀ bq.2) =
        S.flatMap subL := by
      rw [flatMap_dsAliceChildren]; rfl
    rw [hflat]
    have hsub : ∀ s ∈ S,
        (∀ q ∈ subL s, q.X.Nonempty ∧ q.Y.Nonempty ∧ q.X ⊆ s.part ∧ q.Y ⊆ q₀.Y ∧
            q.JA ⊆ s.active ∧ q.JB ⊆ q₀.JB ∧ ((q₀.bad || s.raised) = true → q.bad = true) ∧
            ∃ out : Bool, ∀ fA ∈ q.X, ∀ fB ∈ q.Y,
              (if s.branch then u₁ else u₀).run fA fB = out) ∧
          (subL s).Pairwise (fun q₁ q₂ ↦ Disjoint (q₁.X ×ˢ q₁.Y) (q₂.X ×ˢ q₂.Y)) ∧
          (∀ fA fB, (fA, fB) ∈ s.part ×ˢ q₀.Y ↔ ∃ q ∈ subL s, (fA, fB) ∈ q.X ×ˢ q.Y) ∧
          ((subL s).map fun q ↦ #q.X * #q.Y).sum = #s.part * #q₀.Y := by
      intro s hs
      have hsX : (childPiece s).X.Nonempty := hS.part_nonempty s hs
      cases hb : s.branch
      · simpa [subL, hb, childPiece] using ih₀ (childPiece s) hsX hY
      · simpa [subL, hb, childPiece] using ih₁ (childPiece s) hsX hY
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q hq
      obtain ⟨s, hs, hqs⟩ := List.mem_flatMap.mp hq
      obtain ⟨hqneX, hqneY, hqX, hqY, hqJA, hqJB, hqbad, out, hout⟩ := (hsub s hs).1 q hqs
      refine ⟨hqneX, hqneY, hqX.trans (hS.part_subset s hs), hqY,
        hqJA.trans (hS.active_subset s hs), hqJB,
        fun hb ↦ hqbad (by simp [hb]), out, fun fA hfA fB hfB ↦ ?_⟩
      have hsend : send fA = s.branch := hS.branch_eq s hs fA (hqX hfA)
      simp only [Protocol.run_alice, hsend]
      cases hb : s.branch <;> simpa [hb] using hout fA hfA fB hfB
    · rw [List.pairwise_flatMap]
      refine ⟨fun s hs ↦ (hsub s hs).2.1, ?_⟩
      have hpw_map : (S.map subL).Pairwise
          (fun L₁ L₂ ↦ ∀ a ∈ L₁, ∀ b ∈ L₂, Disjoint (a.X ×ˢ a.Y) (b.X ×ˢ b.Y)) := by
        rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem ?_ hS.pairwise_disjoint
        intro s₁ s₂ hs₁ hs₂ hdisj q₁ hq₁ q₂ hq₂
        have hX₁ : q₁.X ⊆ s₁.part := ((hsub s₁ hs₁).1 q₁ hq₁).2.2.1
        have hX₂ : q₂.X ⊆ s₂.part := ((hsub s₂ hs₂).1 q₂ hq₂).2.2.1
        exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
          Finset.disjoint_left.mp hdisj (hX₁ (Finset.mem_product.mp hp₁).1)
            (hX₂ (Finset.mem_product.mp hp₂).1)
      simpa [List.pairwise_map] using hpw_map
    · intro fA fB
      simp only [Finset.mem_product, List.mem_flatMap]
      constructor
      · rintro ⟨hfA, hfB⟩
        obtain ⟨s, hs, hfs⟩ := (hS.mem_iff fA).mp hfA
        obtain ⟨q, hq, hfq⟩ := ((hsub s hs).2.2.1 fA fB).mp (Finset.mem_product.mpr ⟨hfs, hfB⟩)
        exact ⟨q, ⟨s, hs, hq⟩, Finset.mem_product.mp hfq⟩
      · rintro ⟨q, ⟨s, hs, hq⟩, hfA, hfB⟩
        exact ⟨hS.part_subset s hs (((hsub s hs).1 q hq).2.2.1 hfA),
          ((hsub s hs).1 q hq).2.2.2.1 hfB⟩
    · rw [map_flatMap_sum]
      have hmap : S.map (fun s ↦ ((subL s).map fun q ↦ #q.X * #q.Y).sum) =
          S.map (fun s ↦ #s.part * #q₀.Y) :=
        List.map_congr_left fun s hs ↦ (hsub s hs).2.2.2
      rw [hmap]
      have hmul : ∀ L : List (SideStepPiece n),
          (L.map fun s ↦ #s.part * #q₀.Y).sum = (L.map fun s ↦ #s.part).sum * #q₀.Y := by
        intro L
        induction L with
        | nil => simp
        | cons a tl ih => simp [Nat.add_mul, ih]
      rw [hmul, hS.sum_card_eq]
  | bob send u₀ u₁ ih₀ ih₁ =>
    intro q₀ hX hY
    rw [dsSubtreePieces_bob]
    set roundEnds : Bool → Bool := fun b ↦ !isBobNode (cond b u₁ u₀)
    set S := dsSideStep γ send roundEnds q₀.ptr q₀.JB q₀.JA q₀.Y
    have hS := dsSideStep_isSidePartition γ send roundEnds q₀.ptr q₀.JB q₀.JA q₀.Y
    let childPiece (s : SideStepPiece n) : DSPiece n :=
      { path := q₀.path ++ [s.branch]
        roundIdx := if roundEnds s.branch then q₀.roundIdx + 1 else q₀.roundIdx
        ptr := s.ptr'
        X := q₀.X
        Y := s.part
        JA := q₀.JA
        JB := s.active
        bad := q₀.bad || s.raised }
    let subL (s : SideStepPiece n) : List (DSPiece n) :=
      if s.branch then dsSubtreePieces γ u₁ (childPiece s)
      else dsSubtreePieces γ u₀ (childPiece s)
    have hflat : (dsBobChildren γ send u₀ u₁ q₀).flatMap
        (fun bq ↦ if bq.1 then dsSubtreePieces γ u₁ bq.2 else dsSubtreePieces γ u₀ bq.2) =
        S.flatMap subL := by
      rw [flatMap_dsBobChildren]; rfl
    rw [hflat]
    have hsub : ∀ s ∈ S,
        (∀ q ∈ subL s, q.X.Nonempty ∧ q.Y.Nonempty ∧ q.X ⊆ q₀.X ∧ q.Y ⊆ s.part ∧
            q.JA ⊆ q₀.JA ∧ q.JB ⊆ s.active ∧ ((q₀.bad || s.raised) = true → q.bad = true) ∧
            ∃ out : Bool, ∀ fA ∈ q.X, ∀ fB ∈ q.Y,
              (if s.branch then u₁ else u₀).run fA fB = out) ∧
          (subL s).Pairwise (fun q₁ q₂ ↦ Disjoint (q₁.X ×ˢ q₁.Y) (q₂.X ×ˢ q₂.Y)) ∧
          (∀ fA fB, (fA, fB) ∈ q₀.X ×ˢ s.part ↔ ∃ q ∈ subL s, (fA, fB) ∈ q.X ×ˢ q.Y) ∧
          ((subL s).map fun q ↦ #q.X * #q.Y).sum = #q₀.X * #s.part := by
      intro s hs
      have hsY : (childPiece s).Y.Nonempty := hS.part_nonempty s hs
      cases hb : s.branch
      · simpa [subL, hb, childPiece] using ih₀ (childPiece s) hX hsY
      · simpa [subL, hb, childPiece] using ih₁ (childPiece s) hX hsY
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q hq
      obtain ⟨s, hs, hqs⟩ := List.mem_flatMap.mp hq
      obtain ⟨hqneX, hqneY, hqX, hqY, hqJA, hqJB, hqbad, out, hout⟩ := (hsub s hs).1 q hqs
      refine ⟨hqneX, hqneY, hqX, hqY.trans (hS.part_subset s hs),
        hqJA, hqJB.trans (hS.active_subset s hs),
        fun hb ↦ hqbad (by simp [hb]), out, fun fA hfA fB hfB ↦ ?_⟩
      have hsend : send fB = s.branch := hS.branch_eq s hs fB (hqY hfB)
      simp only [Protocol.run_bob, hsend]
      cases hb : s.branch <;> simpa [hb] using hout fA hfA fB hfB
    · rw [List.pairwise_flatMap]
      refine ⟨fun s hs ↦ (hsub s hs).2.1, ?_⟩
      have hpw_map : (S.map subL).Pairwise
          (fun L₁ L₂ ↦ ∀ a ∈ L₁, ∀ b ∈ L₂, Disjoint (a.X ×ˢ a.Y) (b.X ×ˢ b.Y)) := by
        rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem ?_ hS.pairwise_disjoint
        intro s₁ s₂ hs₁ hs₂ hdisj q₁ hq₁ q₂ hq₂
        have hY₁ : q₁.Y ⊆ s₁.part := ((hsub s₁ hs₁).1 q₁ hq₁).2.2.2.1
        have hY₂ : q₂.Y ⊆ s₂.part := ((hsub s₂ hs₂).1 q₂ hq₂).2.2.2.1
        exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
          Finset.disjoint_left.mp hdisj (hY₁ (Finset.mem_product.mp hp₁).2)
            (hY₂ (Finset.mem_product.mp hp₂).2)
      simpa [List.pairwise_map] using hpw_map
    · intro fA fB
      simp only [Finset.mem_product, List.mem_flatMap]
      constructor
      · rintro ⟨hfA, hfB⟩
        obtain ⟨s, hs, hfs⟩ := (hS.mem_iff fB).mp hfB
        obtain ⟨q, hq, hfq⟩ := ((hsub s hs).2.2.1 fA fB).mp (Finset.mem_product.mpr ⟨hfA, hfs⟩)
        exact ⟨q, ⟨s, hs, hq⟩, Finset.mem_product.mp hfq⟩
      · rintro ⟨q, ⟨s, hs, hq⟩, hfA, hfB⟩
        exact ⟨((hsub s hs).1 q hq).2.2.1 hfA,
          hS.part_subset s hs (((hsub s hs).1 q hq).2.2.2.1 hfB)⟩
    · rw [map_flatMap_sum]
      have hmap : S.map (fun s ↦ ((subL s).map fun q ↦ #q.X * #q.Y).sum) =
          S.map (fun s ↦ #q₀.X * #s.part) :=
        List.map_congr_left fun s hs ↦ (hsub s hs).2.2.2
      rw [hmap]
      have hmul : ∀ L : List (SideStepPiece n),
          (L.map fun s ↦ #q₀.X * #s.part).sum = #q₀.X * (L.map fun s ↦ #s.part).sum := by
        intro L
        induction L with
        | nil => simp
        | cons a tl ih => simp [Nat.mul_add, ih]
      rw [hmul, hS.sum_card_eq]

/-- Total rectangle cardinality sum across `dsPieces γ Π` equals `n ^ (2 * n)`. -/
theorem dsPieces_sum_card {n : ℕ} [NeZero n] (γ : ℝ)
    (prot : Protocol (Func n) (Func n) Bool) :
    ((dsPieces γ prot).map fun q ↦ #q.X * #q.Y).sum = n ^ (2 * n) := by
  have h := (dsSubtreePieces_partition γ prot (dsInitPiece n)
    Finset.univ_nonempty Finset.univ_nonempty).2.2.2
  simpa [dsPieces, dsInitPiece, card_func, two_mul, pow_add] using h

/-! ### 4. Genuine `PMF (DSPiece n)` and Expectation / Event Probability Laws -/

/-- Index distribution over `Fin (dsPieces γ Π).length` choosing piece `i` with probability
`(#X_i * #Y_i) / n ^ (2 * n)`. -/
noncomputable def dsIndexPMF {n : ℕ} [NeZero n] (γ : ℝ)
    (prot : Protocol (Func n) (Func n) Bool) : PMF (Fin (dsPieces γ prot).length) := by
  let L := dsPieces γ prot
  refine PMF.ofFintype
    (fun i : Fin L.length ↦
      ((#(L[i]).X * #(L[i]).Y : ℕ) : ℝ≥0∞) / ((n ^ (2 * n) : ℕ) : ℝ≥0∞)) ?_
  rw [← ENNReal.sum_div]
  have hnat : (∑ i : Fin L.length, (#(L[i]).X * #(L[i]).Y)) = n ^ (2 * n) := by
    rw [sum_fin_getElem_eq_map_sum L (fun q ↦ #q.X * #q.Y), dsPieces_sum_card]
  have hcast : (∑ i : Fin L.length, ((#(L[i]).X * #(L[i]).Y : ℕ) : ℝ≥0∞)) =
      ((n ^ (2 * n) : ℕ) : ℝ≥0∞) := by
    exact_mod_cast hnat
  rw [hcast]
  have hne0 : ((n ^ (2 * n) : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast pow_ne_zero (2 * n) (NeZero.ne n)
  exact ENNReal.div_self hne0 (ENNReal.natCast_ne_top _)

/-- **Distribution `DS(Π)`**: genuine `PMF (DSPiece n)` induced by Algorithm 1
(`Proof.tex:42-91`). -/
noncomputable def dsPMF {n : ℕ} [NeZero n] (γ : ℝ)
    (prot : Protocol (Func n) (Func n) Bool) : PMF (DSPiece n) :=
  (dsIndexPMF γ prot).map fun i ↦ (dsPieces γ prot)[i]

/-- Expected value of a real-valued observable `g : DSPiece n → ℝ` under `DS(Π)`. -/
noncomputable def dsExpect {n : ℕ} [NeZero n] (γ : ℝ)
    (prot : Protocol (Func n) (Func n) Bool) (g : DSPiece n → ℝ) : ℝ :=
  ∑ i : Fin (dsPieces γ prot).length, (dsIndexPMF γ prot i).toReal * g ((dsPieces γ prot)[i])

/-- Expected fixed-coordinate size `E_{(R, J_A, J_B) ← DS(Π)}[|J_Aᶜ| + |J_Bᶜ|]`
(`Proof.tex:150, 245`). -/
noncomputable def avgFixedSize {n : ℕ} [NeZero n] (γ : ℝ)
    (prot : Protocol (Func n) (Func n) Bool) : ℝ :=
  ∑' q : DSPiece n, ((dsPMF γ prot) q).toReal * ((#(q.JAᶜ) + #(q.JBᶜ) : ℕ) : ℝ)

theorem dsIndexPMF_apply_toReal {n : ℕ} [NeZero n] (γ : ℝ)
    (prot : Protocol (Func n) (Func n) Bool) (i : Fin (dsPieces γ prot).length) :
    (dsIndexPMF γ prot i).toReal =
      ((#((dsPieces γ prot)[i]).X * #((dsPieces γ prot)[i]).Y : ℕ) : ℝ) / ((n : ℝ) ^ (2 * n)) := by
  simp only [dsIndexPMF, PMF.ofFintype_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, Nat.cast_pow]

theorem dsExpect_eq_sum {n : ℕ} [NeZero n] (γ : ℝ)
    (prot : Protocol (Func n) (Func n) Bool) (g : DSPiece n → ℝ) :
    dsExpect γ prot g =
      (((dsPieces γ prot).map fun q ↦ ((#q.X * #q.Y : ℕ) : ℝ) * g q).sum) /
        ((n : ℝ) ^ (2 * n)) := by
  dsimp only [dsExpect]
  simp only [dsIndexPMF_apply_toReal, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [sum_fin_getElem_eq_map_sum (dsPieces γ prot) (fun q ↦ ((#q.X * #q.Y : ℕ) : ℝ) * g q)]

theorem avgFixedSize_eq_dsExpect {n : ℕ} [NeZero n] (γ : ℝ)
    (prot : Protocol (Func n) (Func n) Bool) :
    avgFixedSize γ prot = dsExpect γ prot (fun q ↦ ((#(q.JAᶜ) + #(q.JBᶜ) : ℕ) : ℝ)) := by
  dsimp only [avgFixedSize, dsPMF, dsExpect]
  exact Cslib.Probability.PMF.tsum_toReal_map_mul_natCast (dsIndexPMF γ prot)
    (fun i ↦ (dsPieces γ prot)[i]) (fun q ↦ #(q.JAᶜ) + #(q.JBᶜ))

theorem avgFixedSize_eq_sum {n : ℕ} [NeZero n] (γ : ℝ)
    (prot : Protocol (Func n) (Func n) Bool) :
    avgFixedSize γ prot =
      (((dsPieces γ prot).map fun q ↦
          ((#q.X * #q.Y : ℕ) : ℝ) * ((#(q.JAᶜ) + #(q.JBᶜ) : ℕ) : ℝ)).sum) /
        ((n : ℝ) ^ (2 * n)) := by
  rw [avgFixedSize_eq_dsExpect, dsExpect_eq_sum]

/-- Event probability `Pr_{q ← dsPMF γ Π}[q.bad = true]` equals the normalized weight sum over
pieces with `q.bad = true`. -/
theorem dsProb_bad_eq_sum {n : ℕ} [NeZero n] (γ : ℝ)
    (prot : Protocol (Func n) (Func n) Bool) :
    ((dsPMF γ prot).toOuterMeasure {q : DSPiece n | q.bad = true}).toReal =
      (((dsPieces γ prot).map fun q ↦
          if q.bad = true then ((#q.X * #q.Y : ℕ) : ℝ) else 0).sum) /
        ((n : ℝ) ^ (2 * n)) := by
  classical
  dsimp only [dsPMF]
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, tsum_fintype]
  have hfin : ∀ i : Fin (dsPieces γ prot).length,
      Set.indicator ((fun j : Fin (dsPieces γ prot).length ↦ (dsPieces γ prot)[j]) ⁻¹'
        {q : DSPiece n | q.bad = true}) (dsIndexPMF γ prot) i ≠ ⊤ := by
    intro i
    rw [Set.indicator_apply]
    split_ifs <;> simp [PMF.apply_ne_top]
  rw [ENNReal.toReal_sum fun i _ ↦ hfin i]
  have hterm : ∀ i : Fin (dsPieces γ prot).length,
      (Set.indicator ((fun j : Fin (dsPieces γ prot).length ↦ (dsPieces γ prot)[j]) ⁻¹'
          {q : DSPiece n | q.bad = true}) (dsIndexPMF γ prot) i).toReal =
        (if ((dsPieces γ prot)[i]).bad = true then
          ((#((dsPieces γ prot)[i]).X * #((dsPieces γ prot)[i]).Y : ℕ) : ℝ) else 0) /
          ((n : ℝ) ^ (2 * n)) := by
    intro i
    rw [Set.indicator_apply]
    by_cases hi : ((dsPieces γ prot)[i]).bad = true
    · have him : i ∈ (fun j : Fin (dsPieces γ prot).length ↦ (dsPieces γ prot)[j]) ⁻¹'
          {q : DSPiece n | q.bad = true} := hi
      simp only [him, hi, ↓reduceIte]
      exact dsIndexPMF_apply_toReal γ prot i
    · have him : i ∉ (fun j : Fin (dsPieces γ prot).length ↦ (dsPieces γ prot)[j]) ⁻¹'
          {q : DSPiece n | q.bad = true} := hi
      simp only [him, hi, ↓reduceIte]
      simp
  simp only [hterm, ← Finset.sum_div]
  rw [sum_fin_getElem_eq_map_sum (dsPieces γ prot)
    (fun q ↦ if q.bad = true then ((#q.X * #q.Y : ℕ) : ℝ) else 0)]

/-! ### 5. Lemma 3.2 (`lem_invariant`) and Subscript Counterexample (`not_lem_invariant_pt_r`) -/

/-- Speaker-parity alignment: `r ≥ 1`, `.alice` nodes occur at odd `r` (`(r - 1) % 2 = 0`), and
`.bob` nodes occur at even `r` (`(r - 1) % 2 = 1`). -/
@[expose]
def SpeakerMatchesRound {X Y Z : Type*} (u : Protocol X Y Z) (r : ℕ) : Prop :=
  1 ≤ r ∧
    (∀ s p₀ p₁, u = .alice s p₀ p₁ → (r - 1) % 2 = 0) ∧
    (∀ s p₀ p₁, u = .bob s p₀ p₁ → (r - 1) % 2 = 1)

/-- **Loop Invariant of `DS(Π)`** (`lem:invariant`, `Proof.tex:48, 93-101`):
- ($\diamondsuit$) `X × Y ⊆ Π_v`,
- ($\clubsuit$) `X(J_A)` and `Y(J_B)` are `(gammaParam n)`-dense,
- ($\heartsuit$) `X` is fixed outside `J_A` and `Y` is fixed outside `J_B`,
- ($\spadesuit$) `1 ≤ r` and `pointerAt (r - 1) f_A f_B = z_{r - 1}` on all `(f_A, f_B) ∈ X × Y`. -/
structure DSLoopInvariant {n : ℕ} [NeZero n]
    (prot : Protocol (Func n) (Func n) Bool) (q : DSPiece n) : Prop where
  nonempty_X : q.X.Nonempty
  nonempty_Y : q.Y.Nonempty
  diamond_sub_rect : ∀ fA ∈ q.X, ∀ fB ∈ q.Y,
    PaperLib.CommunicationComplexity.reachesNode prot q.path fA fB
  club_dense_A : IsGammaDense n (gammaParam n) q.JA
    (PaperLib.CommunicationComplexity.flatProjPMF q.X nonempty_X q.JA)
  club_dense_B : IsGammaDense n (gammaParam n) q.JB
    (PaperLib.CommunicationComplexity.flatProjPMF q.Y nonempty_Y q.JB)
  heart_fixed_A : ∃ αA : Func n, ∀ fA ∈ q.X, ∀ i ∉ q.JA, fA i = αA i
  heart_fixed_B : ∃ αB : Func n, ∀ fB ∈ q.Y, ∀ i ∉ q.JB, fB i = αB i
  spade_pointer_fixed : 1 ≤ q.roundIdx ∧
    ∀ fA ∈ q.X, ∀ fB ∈ q.Y, pointerAt (q.roundIdx - 1) fA fB = q.ptr

/-- Core Lemma 3.2 concentration step (`Proof.tex:122-128`): if all `f ∈ P` have equal
`pointerParity (f ptr) = b'` and `P` is `γ`-dense on `J'` with `⌊(n + 1) / 2⌋ < n ^ γ`, then
`ptr ∉ J'`. -/
theorem notMem_active_of_parity_const_of_dense {n : ℕ} [NeZero n] {γ : ℝ}
    (hγ : (((n + 1) / 2 : ℕ) : ℝ) < (n : ℝ) ^ γ)
    {J' : Finset (Fin n)} {P : Finset (Func n)} (hP : P.Nonempty)
    (hd : IsGammaDense n γ J' (PaperLib.CommunicationComplexity.flatProjPMF P hP J'))
    {ptr : Fin n} {b' : Bool} (hpar : ∀ f ∈ P, pointerParity (f ptr) = b') :
    ptr ∉ J' := by
  intro hmem
  have hP_pos : (0 : ℝ) < #P := Nat.cast_pos.mpr (Finset.card_pos.mpr hP)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let S : Finset (Fin n) := Finset.univ.filter fun σ : Fin n ↦ pointerParity σ = b'
  have hbi : S.biUnion (fun σ ↦ P.filter fun f ↦ f ptr = σ) = P := by
    ext f
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, S]
    exact ⟨fun ⟨_, _, hf, _⟩ ↦ hf, fun hf ↦ ⟨f ptr, hpar f hf, hf, rfl⟩⟩
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin n))
      (fun σ : Fin n ↦ P.filter fun f ↦ f ptr = σ) := by
    intro σ₁ _ σ₂ _ hne
    refine Finset.disjoint_left.mpr fun f hf₁ hf₂ ↦ hne ?_
    rw [← (Finset.mem_filter.mp hf₁).2, (Finset.mem_filter.mp hf₂).2]
  have hsum_nat : (∑ σ ∈ S, #(P.filter fun f ↦ f ptr = σ)) = #P := by
    rw [← Finset.card_biUnion hdisj, hbi]
  have hsum_real : (∑ σ ∈ S, (#(P.filter fun f ↦ f ptr = σ) : ℝ)) = #P := by
    exact_mod_cast hsum_nat
  have hpt : ∀ σ ∈ S, (#(P.filter fun f ↦ f ptr = σ) : ℝ) ≤ #P * (n : ℝ) ^ (-γ) := by
    intro σ _
    have h1 := (div_le_iff₀ hP_pos).mp
      (PaperLib.CommunicationComplexity.flatProjPMF_singleton_le_rpow hP hd hmem σ)
    linarith
  have hle1 : (#P : ℝ) ≤ (#S : ℝ) * (#P * (n : ℝ) ^ (-γ)) := by
    calc (#P : ℝ) = ∑ σ ∈ S, (#(P.filter fun f ↦ f ptr = σ) : ℝ) := hsum_real.symm
      _ ≤ ∑ _ ∈ S, (#P * (n : ℝ) ^ (-γ)) := Finset.sum_le_sum hpt
      _ = (#S : ℝ) * (#P * (n : ℝ) ^ (-γ)) := by simp
  have hScard : (#S : ℝ) ≤ (((n + 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast PaperLib.CommunicationComplexity.card_filter_pointerParity_le n b'
  have hlt1 : (#S : ℝ) < (n : ℝ) ^ γ := hScard.trans_lt hγ
  have hprod : (n : ℝ) ^ γ * (#P * (n : ℝ) ^ (-γ)) = #P := by
    calc (n : ℝ) ^ γ * (#P * (n : ℝ) ^ (-γ))
        = #P * ((n : ℝ) ^ γ * (n : ℝ) ^ (-γ)) := by ring
      _ = #P * 1 := by rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
      _ = #P := mul_one _
  have hlt2 : (#S : ℝ) * (#P * (n : ℝ) ^ (-γ)) < #P := by
    calc (#S : ℝ) * (#P * (n : ℝ) ^ (-γ))
        < (n : ℝ) ^ γ * (#P * (n : ℝ) ^ (-γ)) :=
          mul_lt_mul_of_pos_right hlt1 (by positivity)
      _ = #P := hprod
  linarith

/-- Single-side invariant preservation for `dsSideStep` at `γ = gammaParam n` (`n ≥ 2`). -/
theorem dsSideStep_invariant_props {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (send : Func n → Bool) (roundEnds : Bool → Bool) (ptr : Fin n)
    (J_self J_other : Finset (Fin n)) (W : Finset (Func n))
    (hfix : ∃ α₀ : Func n, ∀ f ∈ W, ∀ i ∉ J_self, f i = α₀ i) :
    ∀ s ∈ dsSideStep (gammaParam n) send roundEnds ptr J_self J_other W,
      ∃ (hs : s.part.Nonempty),
        IsGammaDense n (gammaParam n) s.active
          (PaperLib.CommunicationComplexity.flatProjPMF s.part hs s.active) ∧
        (∃ α' : Func n, ∀ f ∈ s.part, ∀ i ∉ s.active, f i = α' i) ∧
        (roundEnds s.branch = false → s.ptr' = ptr ∧ s.raised = false) ∧
        (roundEnds s.branch = true →
          ptr ∉ s.active ∧ (∀ f ∈ s.part, f ptr = s.ptr') ∧
            s.raised = decide (s.ptr' ∉ J_other)) := by
  obtain ⟨α₀, hα₀⟩ := hfix
  have hrestore : ∀ (b ended : Bool) (U : Finset (Func n)),
      U ⊆ W →
      (ended = true → ∃ b' : Bool, ∀ f ∈ U, pointerParity (f ptr) = b') →
      ∀ s ∈ dsRestoreGroup (gammaParam n) b ended ptr J_self J_other U,
        ∃ (hs : s.part.Nonempty),
          s.branch = b ∧
          IsGammaDense n (gammaParam n) s.active
            (PaperLib.CommunicationComplexity.flatProjPMF s.part hs s.active) ∧
          (∃ α' : Func n, ∀ f ∈ s.part, ∀ i ∉ s.active, f i = α' i) ∧
          (ended = false → s.ptr' = ptr ∧ s.raised = false) ∧
          (ended = true →
            ptr ∉ s.active ∧ (∀ f ∈ s.part, f ptr = s.ptr') ∧
              s.raised = decide (s.ptr' ∉ J_other)) := by
    intro b ended U hUW hparU s hs_mem
    have hUfix : ∀ x ∈ U, ∀ y ∈ U, ∀ i ∉ J_self, x i = y i := by
      intro x hx y hy i hi
      rw [hα₀ x (hUW hx) i hi, hα₀ y (hUW hy) i hi]
    dsimp only [dsRestoreGroup] at hs_mem
    set G := PaperLib.CommunicationComplexity.greedyDensityPartition (gammaParam n) J_self U
    have hp : PaperLib.CommunicationComplexity.IsDensityRestoringPartition
        n (gammaParam n) J_self U G :=
      PaperLib.CommunicationComplexity.isDensityRestoringPartition_greedyDensityPartition
        (gammaParam n) J_self U hUfix
    obtain ⟨dp, hdp_mem, rfl⟩ := List.mem_map.mp hs_mem
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hdp_mem
    let i : Fin G.length := ⟨idx, hidx⟩
    have hne : G[idx].part.Nonempty := hp.part_nonempty i
    have hsub : G[idx].part ⊆ U := hp.part_subset i
    have hd : IsGammaDense n (gammaParam n) (J_self \ G[idx].coords)
        (PaperLib.CommunicationComplexity.flatProjPMF G[idx].part hne (J_self \ G[idx].coords)) :=
      hp.dense_sdiff i
    let α' : Func n := fun j ↦ if j ∈ G[idx].coords then G[idx].assign j else α₀ j
    have hfix' : ∀ f ∈ G[idx].part, ∀ j ∉ J_self \ G[idx].coords, f j = α' j := by
      intro f hf j hj
      by_cases hjc : j ∈ G[idx].coords
      · have hfx := hp.fixed_on_coords i f hf j hjc
        rw [Fin.getElem_fin] at hfx
        simp only [α', hjc, ↓reduceIte]
        exact hfx
      · have hjJ : j ∉ J_self := fun hJ ↦ hj (Finset.mem_sdiff.mpr ⟨hJ, hjc⟩)
        have hfx := hα₀ f (hUW (hsub hf)) j hjJ
        simp only [α', hjc, ↓reduceIte]
        exact hfx
    refine ⟨hne, rfl, hd, ⟨α', hfix'⟩, ?_, ?_⟩
    · intro hend0
      simp [hend0]
    · intro hend1
      obtain ⟨b', hb'⟩ := hparU hend1
      have hnotMem : ptr ∉ J_self \ G[idx].coords :=
        notMem_active_of_parity_const_of_dense (half_succ_lt_rpow_gammaParam hn) hne hd
          (fun f hf ↦ hb' f (hsub hf))
      have hconst : ∀ f ∈ G[idx].part, f ptr = α' ptr := fun f hf ↦ hfix' f hf ptr hnotMem
      have heval : evalConst G[idx].part (fun f ↦ f ptr) = α' ptr :=
        evalConst_eq_of_forall hne hconst
      refine ⟨hnotMem, fun f hf ↦ ?_, by simp [hend1]⟩
      simp only [hend1, ↓reduceIte, heval]
      exact hconst f hf
  intro s hs
  obtain ⟨b, U, hUW, hpar, hrest⟩ := mem_dsSideStep_restore hs
  obtain ⟨hne, hb, hd, hfx, h0, h1⟩ := hrestore b (roundEnds b) U hUW hpar s hrest
  exact ⟨hne, hd, hfx, hb ▸ h0, hb ▸ h1⟩

theorem reachesNode_append_alice {X Y Z : Type*} {prot : Protocol X Y Z}
    {v : List Bool} {send : X → Bool} {u₀ u₁ : Protocol X Y Z} {b : Bool} {x : X} {y : Y}
    (hsub : PaperLib.CommunicationComplexity.subtreeAt prot v = some (.alice send u₀ u₁))
    (hreach : PaperLib.CommunicationComplexity.reachesNode prot v x y)
    (hb : send x = b) :
    PaperLib.CommunicationComplexity.reachesNode prot (v ++ [b]) x y ∧
      PaperLib.CommunicationComplexity.subtreeAt prot (v ++ [b]) = some (cond b u₁ u₀) := by
  induction v generalizing prot with
  | nil =>
    injection hsub with hsub
    subst hsub
    exact ⟨⟨hb, trivial⟩, rfl⟩
  | cons c cs ih =>
    cases prot with
    | output _ => cases hreach
    | alice s p₀ p₁ =>
      obtain ⟨hc, hr'⟩ := hreach
      cases c <;>
        (obtain ⟨h1, h2⟩ := ih hsub hr';
         exact ⟨⟨hc, h1⟩, h2⟩)
    | bob s p₀ p₁ =>
      obtain ⟨hc, hr'⟩ := hreach
      cases c <;>
        (obtain ⟨h1, h2⟩ := ih hsub hr';
         exact ⟨⟨hc, h1⟩, h2⟩)

theorem reachesNode_append_bob {X Y Z : Type*} {prot : Protocol X Y Z}
    {v : List Bool} {send : Y → Bool} {u₀ u₁ : Protocol X Y Z} {b : Bool} {x : X} {y : Y}
    (hsub : PaperLib.CommunicationComplexity.subtreeAt prot v = some (.bob send u₀ u₁))
    (hreach : PaperLib.CommunicationComplexity.reachesNode prot v x y)
    (hb : send y = b) :
    PaperLib.CommunicationComplexity.reachesNode prot (v ++ [b]) x y ∧
      PaperLib.CommunicationComplexity.subtreeAt prot (v ++ [b]) = some (cond b u₁ u₀) := by
  induction v generalizing prot with
  | nil =>
    injection hsub with hsub
    subst hsub
    exact ⟨⟨hb, trivial⟩, rfl⟩
  | cons c cs ih =>
    cases prot with
    | output _ => cases hreach
    | alice s p₀ p₁ =>
      obtain ⟨hc, hr'⟩ := hreach
      cases c <;>
        (obtain ⟨h1, h2⟩ := ih hsub hr';
         exact ⟨⟨hc, h1⟩, h2⟩)
    | bob s p₀ p₁ =>
      obtain ⟨hc, hr'⟩ := hreach
      cases c <;>
        (obtain ⟨h1, h2⟩ := ih hsub hr';
         exact ⟨⟨hc, h1⟩, h2⟩)

/-- Subtree induction for **Lemma 3.2**: `DSLoopInvariant` is preserved along every path of
`dsSubtreePieces (gammaParam n)`. -/
theorem dsSubtreePieces_invariant {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (prot : Protocol (Func n) (Func n) Bool) :
    ∀ (u : Protocol (Func n) (Func n) Bool) (q₀ : DSPiece n),
      PaperLib.CommunicationComplexity.subtreeAt prot q₀.path = some u →
      SpeakerMatchesRound u q₀.roundIdx →
      DSLoopInvariant prot q₀ →
      ∀ q ∈ dsSubtreePieces (gammaParam n) u q₀, DSLoopInvariant prot q := by
  intro u
  induction u with
  | output out =>
    intro q₀ _ _ hinv q hq
    simp only [dsSubtreePieces_output, List.mem_singleton] at hq
    rwa [hq]
  | alice send u₀ u₁ ih₀ ih₁ =>
    intro q₀ hsub hspk hinv q hq
    rw [dsSubtreePieces_alice] at hq
    obtain ⟨bq, hbq, hq_sub⟩ := List.mem_flatMap.mp hq
    dsimp only [dsAliceChildren] at hbq
    set roundEnds : Bool → Bool := fun b ↦ !isAliceNode (cond b u₁ u₀)
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hbq
    have hS := dsSideStep_isSidePartition (gammaParam n) send roundEnds
      q₀.ptr q₀.JA q₀.JB q₀.X
    obtain ⟨hs_ne, hs_dense, hs_fix, hs_noend, hs_end⟩ :=
      dsSideStep_invariant_props hn send roundEnds q₀.ptr q₀.JA q₀.JB q₀.X hinv.heart_fixed_A s hs
    have hparity0 : (q₀.roundIdx - 1) % 2 = 0 := hspk.2.1 send u₀ u₁ rfl
    let q₁ : DSPiece n :=
      { path := q₀.path ++ [s.branch]
        roundIdx := if roundEnds s.branch then q₀.roundIdx + 1 else q₀.roundIdx
        ptr := s.ptr'
        X := s.part
        Y := q₀.Y
        JA := s.active
        JB := q₀.JB
        bad := q₀.bad || s.raised }
    have hsub₁ : PaperLib.CommunicationComplexity.subtreeAt prot q₁.path =
        some (cond s.branch u₁ u₀) := by
      obtain ⟨fA₀, hfA₀⟩ := hs_ne
      obtain ⟨fB₀, hfB₀⟩ := hinv.nonempty_Y
      exact (reachesNode_append_alice hsub
        (hinv.diamond_sub_rect fA₀ (hS.part_subset s hs hfA₀) fB₀ hfB₀)
        (hS.branch_eq s hs fA₀ hfA₀)).2
    have hinv₁ : DSLoopInvariant prot q₁ := by
      refine ⟨hs_ne, hinv.nonempty_Y, ?_, hs_dense, hinv.club_dense_B, hs_fix, hinv.heart_fixed_B,
        ?_⟩
      · intro fA hfA fB hfB
        exact (reachesNode_append_alice hsub
          (hinv.diamond_sub_rect fA (hS.part_subset s hs hfA) fB hfB)
          (hS.branch_eq s hs fA hfA)).1
      · cases hend : roundEnds s.branch
        · obtain ⟨hptr, _⟩ := hs_noend hend
          refine ⟨by simp [q₁, hend, hinv.spade_pointer_fixed.1], fun fA hfA fB hfB ↦ ?_⟩
          simpa [q₁, hend, hptr] using
            hinv.spade_pointer_fixed.2 fA (hS.part_subset s hs hfA) fB hfB
        · obtain ⟨_, hconst, _⟩ := hs_end hend
          refine ⟨by simp [q₁, hend], fun fA hfA fB hfB ↦ ?_⟩
          have hr_eq : (q₀.roundIdx - 1) + 1 = q₀.roundIdx := by
            have := hinv.spade_pointer_fixed.1; omega
          simp only [q₁, hend, ↓reduceIte, Nat.add_sub_cancel]
          have hp0 : pointerAt (q₀.roundIdx - 1) fA fB = q₀.ptr :=
            hinv.spade_pointer_fixed.2 fA (hS.part_subset s hs hfA) fB hfB
          rw [← hr_eq, pointerAt_succ_of_even hparity0, hp0, hconst fA hfA]
    have hspk₁ : SpeakerMatchesRound (cond s.branch u₁ u₀) q₁.roundIdx := by
      have hr1 := hinv.spade_pointer_fixed.1
      cases hb : s.branch
      · cases hu₀ : u₀ with
        | output _ =>
          refine ⟨by dsimp only [q₁]; split_ifs <;> omega, by simp, by simp⟩
        | alice _ _ _ =>
          have hend0 : roundEnds false = false := by simp [roundEnds, hu₀, isAliceNode]
          refine ⟨by simp [q₁, hb, hend0, hr1], fun _ _ _ _ ↦ ?_, by simp⟩
          simp [q₁, hb, hend0, hparity0]
        | bob _ _ _ =>
          have hend1 : roundEnds false = true := by simp [roundEnds, hu₀, isAliceNode]
          refine ⟨by simp [q₁, hb, hend1], by simp, fun _ _ _ _ ↦ ?_⟩
          simp only [q₁, hb, hend1, ↓reduceIte, Nat.add_sub_cancel]
          omega
      · cases hu₁ : u₁ with
        | output _ =>
          refine ⟨by dsimp only [q₁]; split_ifs <;> omega, by simp, by simp⟩
        | alice _ _ _ =>
          have hend0 : roundEnds true = false := by simp [roundEnds, hu₁, isAliceNode]
          refine ⟨by simp [q₁, hb, hend0, hr1], fun _ _ _ _ ↦ ?_, by simp⟩
          simp [q₁, hb, hend0, hparity0]
        | bob _ _ _ =>
          have hend1 : roundEnds true = true := by simp [roundEnds, hu₁, isAliceNode]
          refine ⟨by simp [q₁, hb, hend1], by simp, fun _ _ _ _ ↦ ?_⟩
          simp only [q₁, hb, hend1, ↓reduceIte, Nat.add_sub_cancel]
          omega
    have hq_mem : q ∈ (if s.branch then dsSubtreePieces (gammaParam n) u₁ q₁
        else dsSubtreePieces (gammaParam n) u₀ q₁) := hq_sub
    cases hb : s.branch
    · rw [hb] at hq_mem hsub₁ hspk₁
      exact ih₀ q₁ hsub₁ hspk₁ hinv₁ q hq_mem
    · rw [hb] at hq_mem hsub₁ hspk₁
      exact ih₁ q₁ hsub₁ hspk₁ hinv₁ q hq_mem
  | bob send u₀ u₁ ih₀ ih₁ =>
    intro q₀ hsub hspk hinv q hq
    rw [dsSubtreePieces_bob] at hq
    obtain ⟨bq, hbq, hq_sub⟩ := List.mem_flatMap.mp hq
    dsimp only [dsBobChildren] at hbq
    set roundEnds : Bool → Bool := fun b ↦ !isBobNode (cond b u₁ u₀)
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hbq
    have hS := dsSideStep_isSidePartition (gammaParam n) send roundEnds
      q₀.ptr q₀.JB q₀.JA q₀.Y
    obtain ⟨hs_ne, hs_dense, hs_fix, hs_noend, hs_end⟩ :=
      dsSideStep_invariant_props hn send roundEnds q₀.ptr q₀.JB q₀.JA q₀.Y hinv.heart_fixed_B s hs
    have hparity1 : (q₀.roundIdx - 1) % 2 = 1 := hspk.2.2 send u₀ u₁ rfl
    let q₁ : DSPiece n :=
      { path := q₀.path ++ [s.branch]
        roundIdx := if roundEnds s.branch then q₀.roundIdx + 1 else q₀.roundIdx
        ptr := s.ptr'
        X := q₀.X
        Y := s.part
        JA := q₀.JA
        JB := s.active
        bad := q₀.bad || s.raised }
    have hsub₁ : PaperLib.CommunicationComplexity.subtreeAt prot q₁.path =
        some (cond s.branch u₁ u₀) := by
      obtain ⟨fA₀, hfA₀⟩ := hinv.nonempty_X
      obtain ⟨fB₀, hfB₀⟩ := hs_ne
      exact (reachesNode_append_bob hsub
        (hinv.diamond_sub_rect fA₀ hfA₀ fB₀ (hS.part_subset s hs hfB₀))
        (hS.branch_eq s hs fB₀ hfB₀)).2
    have hinv₁ : DSLoopInvariant prot q₁ := by
      refine ⟨hinv.nonempty_X, hs_ne, ?_, hinv.club_dense_A, hs_dense, hinv.heart_fixed_A, hs_fix,
        ?_⟩
      · intro fA hfA fB hfB
        exact (reachesNode_append_bob hsub
          (hinv.diamond_sub_rect fA hfA fB (hS.part_subset s hs hfB))
          (hS.branch_eq s hs fB hfB)).1
      · cases hend : roundEnds s.branch
        · obtain ⟨hptr, _⟩ := hs_noend hend
          refine ⟨by simp [q₁, hend, hinv.spade_pointer_fixed.1], fun fA hfA fB hfB ↦ ?_⟩
          simpa [q₁, hend, hptr] using
            hinv.spade_pointer_fixed.2 fA hfA fB (hS.part_subset s hs hfB)
        · obtain ⟨_, hconst, _⟩ := hs_end hend
          refine ⟨by simp [q₁, hend], fun fA hfA fB hfB ↦ ?_⟩
          have hr_eq : (q₀.roundIdx - 1) + 1 = q₀.roundIdx := by
            have := hinv.spade_pointer_fixed.1; omega
          simp only [q₁, hend, ↓reduceIte, Nat.add_sub_cancel]
          have hp0 : pointerAt (q₀.roundIdx - 1) fA fB = q₀.ptr :=
            hinv.spade_pointer_fixed.2 fA hfA fB (hS.part_subset s hs hfB)
          rw [← hr_eq, pointerAt_succ_of_odd hparity1, hp0, hconst fB hfB]
    have hspk₁ : SpeakerMatchesRound (cond s.branch u₁ u₀) q₁.roundIdx := by
      have hr1 := hinv.spade_pointer_fixed.1
      cases hb : s.branch
      · cases hu₀ : u₀ with
        | output _ =>
          refine ⟨by dsimp only [q₁]; split_ifs <;> omega, by simp, by simp⟩
        | bob _ _ _ =>
          have hend0 : roundEnds false = false := by simp [roundEnds, hu₀, isBobNode]
          refine ⟨by simp [q₁, hb, hend0, hr1], by simp, fun _ _ _ _ ↦ ?_⟩
          simp [q₁, hb, hend0, hparity1]
        | alice _ _ _ =>
          have hend1 : roundEnds false = true := by simp [roundEnds, hu₀, isBobNode]
          refine ⟨by simp [q₁, hb, hend1], fun _ _ _ _ ↦ ?_, by simp⟩
          simp only [q₁, hb, hend1, ↓reduceIte, Nat.add_sub_cancel]
          omega
      · cases hu₁ : u₁ with
        | output _ =>
          refine ⟨by dsimp only [q₁]; split_ifs <;> omega, by simp, by simp⟩
        | bob _ _ _ =>
          have hend0 : roundEnds true = false := by simp [roundEnds, hu₁, isBobNode]
          refine ⟨by simp [q₁, hb, hend0, hr1], by simp, fun _ _ _ _ ↦ ?_⟩
          simp [q₁, hb, hend0, hparity1]
        | alice _ _ _ =>
          have hend1 : roundEnds true = true := by simp [roundEnds, hu₁, isBobNode]
          refine ⟨by simp [q₁, hb, hend1], fun _ _ _ _ ↦ ?_, by simp⟩
          simp only [q₁, hb, hend1, ↓reduceIte, Nat.add_sub_cancel]
          omega
    have hq_mem : q ∈ (if s.branch then dsSubtreePieces (gammaParam n) u₁ q₁
        else dsSubtreePieces (gammaParam n) u₀ q₁) := hq_sub
    cases hb : s.branch
    · rw [hb] at hq_mem hsub₁ hspk₁
      exact ih₀ q₁ hsub₁ hspk₁ hinv₁ q hq_mem
    · rw [hb] at hq_mem hsub₁ hspk₁
      exact ih₁ q₁ hsub₁ hspk₁ hinv₁ q hq_mem

/-- Initial state `dsInitPiece n` satisfies `DSLoopInvariant` (`n ≥ 2`). -/
theorem dsInitPiece_invariant {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (prot : Protocol (Func n) (Func n) Bool) :
    DSLoopInvariant prot (dsInitPiece n) := by
  refine ⟨Finset.univ_nonempty, Finset.univ_nonempty,
    fun _ _ _ _ ↦ trivial,
    PaperLib.CommunicationComplexity.isGammaDense_flatProjPMF_univ
      (gammaParam_lt_one hn).le Finset.univ,
    PaperLib.CommunicationComplexity.isGammaDense_flatProjPMF_univ
      (gammaParam_lt_one hn).le Finset.univ,
    ⟨fun _ ↦ 0, fun _ _ _ hi ↦ absurd (Finset.mem_univ _) hi⟩,
    ⟨fun _ ↦ 0, fun _ _ _ hi ↦ absurd (Finset.mem_univ _) hi⟩,
    ⟨le_rfl, fun _ _ _ _ ↦ rfl⟩⟩

/-- **Lemma 3.2 (`lem:invariant`, `Proof.tex:48, 93-136`)**: for `n ≥ 2` and any Alice-first
protocol `Π`, every piece `q` output by `DS(Π)` satisfies all four loop invariants
($\diamondsuit$), ($\clubsuit$), ($\heartsuit$), and ($\spadesuit$). -/
theorem lem_invariant {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {prot : Protocol (Func n) (Func n) Bool} (hA : StartsWithAlice prot) :
    ∀ q ∈ dsPieces (gammaParam n) prot, DSLoopInvariant prot q := by
  have hspk : SpeakerMatchesRound prot (dsInitPiece n).roundIdx := by
    refine ⟨le_rfl, fun _ _ _ _ ↦ rfl, fun s p₀ p₁ h ↦ ?_⟩
    rw [h] at hA
    exact False.elim hA
  exact dsSubtreePieces_invariant hn prot prot (dsInitPiece n) rfl hspk
    (dsInitPiece_invariant hn prot)

/-- Subcube cardinality helper: on `Func m`, the number of functions agreeing with `α` on `I` is
`m ^ (m - #I)`. -/
theorem card_filter_agree_univ (m : ℕ) (I : Finset (Fin m)) (α : Func m) :
    #(Finset.univ.filter fun f : Func m ↦ ∀ j ∈ I, f j = α j) = m ^ (m - #I) := by
  let S := {f : Func m // ∀ j ∈ I, f j = α j}
  have heq : #(Finset.univ.filter fun f : Func m ↦ ∀ j ∈ I, f j = α j) = Fintype.card S := by
    simp [S, Fintype.card_subtype]
  let e : S ≃ ({j : Fin m // j ∉ I} → Fin m) :=
    { toFun := fun f j ↦ f.1 j.1
      invFun := fun g ↦ ⟨fun j ↦ if hj : j ∈ I then α j else g ⟨j, hj⟩,
        fun j hj ↦ by simp [hj]⟩
      left_inv := fun f ↦ by
        ext j
        by_cases hj : j ∈ I
        · simp [hj, f.2 j hj]
        · simp [hj]
      right_inv := fun g ↦ by
        ext ⟨j, hj⟩
        simp [hj] }
  rw [heq, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
  congr 1
  rw [Fintype.card_subtype_compl]
  simp [Fintype.card_coe]

/-- **Counterexample to literal `pt_r = z_r` in Lemma 3.2 (`Proof.tex:100`)**: on `n = 4`,
for the `1`-round Alice-first protocol where Alice's first bit tests `f_A ≠ 0` and her second bit
outputs `pointerParity (f_A 0)`, after Iteration 1 along branch `true` (`r = 1`), `DS` produces a
state `q₁` with `q₁.roundIdx = 1` on which `pointerAt 0 f_A f_B = 0` is constant, whereas
`pointerAt 1 f_A f_B = f_A 0` takes distinct values `1` and `2`. -/
theorem not_lem_invariant_pt_r :
    let send₁ : Func 4 → Bool := fun fA ↦ decide (fA ≠ fun _ ↦ 0)
    let u₀ : Protocol (Func 4) (Func 4) Bool := .output false
    let u₁ : Protocol (Func 4) (Func 4) Bool :=
      .alice (fun fA ↦ pointerParity (fA 0)) (.output false) (.output true)
    let prot : Protocol (Func 4) (Func 4) Bool := .alice send₁ u₀ u₁
    StartsWithAlice prot ∧
      PaperLib.CommunicationComplexity.HasExactRoundsEveryPath 1 true prot ∧
      ∃ bq ∈ dsAliceChildren (gammaParam 4) send₁ u₀ u₁ (dsInitPiece 4),
        bq.2.roundIdx = 1 ∧
        ¬ ∃ z : Fin 4, ∀ fA ∈ bq.2.X, ∀ fB ∈ bq.2.Y,
            pointerAt bq.2.roundIdx fA fB = z := by
  intro send₁ u₀ u₁ prot
  refine ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩, ?_⟩
  let Wt : Finset (Func 4) := Finset.univ.filter fun fA : Func 4 ↦ send₁ fA = true
  have hWt_eq : Wt = Finset.univ.erase (fun _ ↦ 0) := by
    ext fA
    simp [Wt, send₁]
  have hWt_card : #Wt = 255 := by
    rw [hWt_eq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_func]
    norm_num
  have hno_viol : ∀ I ⊆ (Finset.univ : Finset (Fin 4)), ∀ α : Func 4,
      ¬ Cslib.Communication.Lifting.Violates ((4 : ℝ) ^ gammaParam 4) Wt I α := by
    intro I _ α hv
    by_cases hIne : I.Nonempty
    · have hcard : (#Wt : ℝ) ≤
          #(Cslib.Communication.Lifting.agreeOn Wt I α) * ((4 : ℝ) ^ gammaParam 4) ^ #I :=
        hv.le
      have hI_pos : 1 ≤ #I := Finset.card_pos.mpr hIne
      have hI_le : #I ≤ 4 := by simpa using Finset.card_le_univ I
      have hsub : Cslib.Communication.Lifting.agreeOn Wt I α ⊆
          Finset.univ.filter (fun fA : Func 4 ↦ ∀ j ∈ I, fA j = α j) :=
        Finset.filter_subset_filter _ (Finset.subset_univ _)
      have hag_le : (#(Cslib.Communication.Lifting.agreeOn Wt I α) : ℝ) ≤
          ((4 ^ (4 - #I) : ℕ) : ℝ) := by
        rw [← card_filter_agree_univ 4 I α]
        exact_mod_cast Finset.card_le_card hsub
      have hprod_le : ((4 ^ (4 - #I) : ℕ) : ℝ) * ((4 : ℝ) ^ gammaParam 4) ^ #I ≤
          256 / (2 : ℝ) ^ (1 / 10 : ℝ) := by
        have h1 : ((4 ^ (4 - #I) : ℕ) : ℝ) * ((4 : ℝ) ^ gammaParam 4) ^ #I =
            256 / ((4 : ℝ) ^ (1 - gammaParam 4)) ^ #I := by
          have h4 : (4 : ℝ) ^ (4 - #I) * ((4 : ℝ) ^ gammaParam 4) ^ #I *
              ((4 : ℝ) ^ (1 - gammaParam 4)) ^ #I = 256 := by
            rw [mul_assoc, ← mul_pow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
            have hadd : gammaParam 4 + (1 - gammaParam 4) = 1 := by ring
            rw [hadd, Real.rpow_one, ← pow_add, Nat.sub_add_cancel hI_le]
            norm_num
          have hpos : (0 : ℝ) < ((4 : ℝ) ^ (1 - gammaParam 4)) ^ #I := by positivity
          rw [Nat.cast_pow, Nat.cast_ofNat]
          exact eq_div_of_mul_eq hpos.ne' h4
        have hr4 : (4 : ℝ) ^ (1 - gammaParam 4) = (2 : ℝ) ^ (1 / 10 : ℝ) := by
          simpa using rpow_one_sub_gammaParam (by decide : 2 ≤ 4)
        rw [h1, hr4]
        have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / 10 : ℝ) :=
          Real.one_le_rpow (by norm_num) (by norm_num)
        have hpow_ge : (2 : ℝ) ^ (1 / 10 : ℝ) ≤ ((2 : ℝ) ^ (1 / 10 : ℝ)) ^ #I := by
          simpa using pow_le_pow_right₀ hge1 hI_pos
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow_ge
      have h255 : 256 / (2 : ℝ) ^ (1 / 10 : ℝ) < 255 := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (1 / 10 : ℝ) := by positivity
        rw [div_lt_iff₀ hpos]
        have hpow10 : (256 : ℝ) ^ (10 : ℕ) < (255 * (2 : ℝ) ^ (1 / 10 : ℝ)) ^ (10 : ℕ) := by
          have h2_10 : ((2 : ℝ) ^ (1 / 10 : ℝ)) ^ (10 : ℕ) = 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
          rw [mul_pow, h2_10]
          norm_num
        by_contra hnot
        have hge := le_of_not_gt hnot
        have hle10 := pow_le_pow_left₀ (by positivity) hge 10
        linarith
      rw [hWt_card, Nat.cast_ofNat] at hcard
      have hlt : (#(Cslib.Communication.Lifting.agreeOn Wt I α) : ℝ) *
          ((4 : ℝ) ^ gammaParam 4) ^ #I < 255 :=
        (mul_le_mul_of_nonneg_right hag_le (by positivity)).trans_lt (hprod_le.trans_lt h255)
      linarith
    · have hI0 : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hIne
      rw [hI0] at hv
      simp [Cslib.Communication.Lifting.Violates, Cslib.Communication.Lifting.agreeOn] at hv
  have hWt_ne : Wt.Nonempty := Finset.card_pos.mp (by omega)
  have hgreedy : PaperLib.CommunicationComplexity.greedyDensityPartition
      (gammaParam 4) Finset.univ Wt = [⟨∅, fun _ ↦ 0, Wt⟩] :=
    PaperLib.CommunicationComplexity.greedyDensityPartition_eq_singleton_of_not_violates
      (gammaParam 4) Finset.univ hWt_ne hno_viol
  let s₀ : SideStepPiece 4 := ⟨true, Wt, Finset.univ, 0, false⟩
  have hs₀_mem : s₀ ∈ dsSideStep (gammaParam 4) send₁
      (fun b ↦ !isAliceNode (cond b u₁ u₀)) 0 Finset.univ Finset.univ Finset.univ := by
    dsimp only [dsSideStep]
    refine List.mem_append_right _ ?_
    have hend0 : (!isAliceNode (cond true u₁ u₀)) = false := rfl
    dsimp only [dsBranchStep]
    simp only [hend0, Bool.false_eq_true, ↓reduceIte]
    change s₀ ∈ dsRestoreGroup (gammaParam 4) true false 0 Finset.univ Finset.univ Wt
    simp [dsRestoreGroup, hgreedy, s₀]
  let q₁ : DSPiece 4 :=
    { path := [true]
      roundIdx := 1
      ptr := 0
      X := Wt
      Y := Finset.univ
      JA := Finset.univ
      JB := Finset.univ
      bad := false }
  refine ⟨(true, q₁), ?_, rfl, ?_⟩
  · dsimp only [dsAliceChildren, dsInitPiece]
    exact List.mem_map.mpr ⟨s₀, hs₀_mem, rfl⟩
  · rintro ⟨z, hz⟩
    have hf1 : (fun _ : Fin 4 ↦ (1 : Fin 4)) ∈ Wt := by
      rw [hWt_eq]
      refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩
      have := congrFun h 0
      omega
    have hf2 : (fun _ : Fin 4 ↦ (2 : Fin 4)) ∈ Wt := by
      rw [hWt_eq]
      refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩
      have := congrFun h 0
      omega
    have hz1 := hz (fun _ ↦ 1) hf1 (fun _ ↦ 0) (Finset.mem_univ _)
    have hz2 := hz (fun _ ↦ 2) hf2 (fun _ ↦ 0) (Finset.mem_univ _)
    change (1 : Fin 4) = z at hz1
    change (2 : Fin 4) = z at hz2
    rw [← hz1] at hz2
    exact absurd (Fin.ext_iff.mp hz2) (by decide)

end Papers.arxiv_2411_10996
