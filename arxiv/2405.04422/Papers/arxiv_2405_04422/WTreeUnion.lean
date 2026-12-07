module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Graff, "Homotopy braid groups are
   torsion-free", arXiv:2405.04422 (v1), https://arxiv.org/abs/2405.04422 (DOI:
   https://doi.org/10.1093/imrn/rnaf275). Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04422.ImmersedArrowCalculus

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.NoncommRing

/-!
# Strand-Ordered $w$-Tree Unions and Local Homotopy Arrow Calculus

This module formalizes strand-ordered unions of immersed $w$-trees (`WTreeUnion n`) and their
local homotopy arrow-calculus moves (Section 1.2 of Graff's `Homotopybraidtorsion.tex`,
Lemmas 1.6, 1.8, and 1.9):

1. **Diagrammatic carrier (`WTreeUnion n`)**: stores a list of immersed $w$-trees together with the
   top-to-bottom ordering of all head and tail endpoints along each of the `n` strands, with
   well-formedness predicate `WTreeUnion.Valid`.
2. **Wirtinger fixed-point evaluation (`fixedEnv`, `homotopySurgery`)**: evaluates any union
   `U : WTreeUnion n` into `HomotopyWeldedBraidGroup n` ($hWB_n$) via the unique fixed point of
   top-to-bottom strand conjugation (`unionStep`) in `ReducedFreeGroup n` (proved via reduced
   Magnus filtration contraction `HasMinLen`) and `exists_pure_artinRep_eq_conj`.
3. **Compatibility (`empty`, `append`) and single-tree operations**: vertical diagram stacking
   `U₁.append U₂` multiplies homotopy surgeries; arrow isotopy, head reversal (`reverseHeadAt`),
   and single-tail reversal (`flipTailAt`) preserve `Valid` and `homotopySurgery` (with zero
   twist/virtual-crossing loss), providing the foundation for `LocalArrowMoves.lean`.
-/

public section

namespace Papers.arxiv_2405_04422

namespace HomotopyWeldedBraidGroup

open _root_.HomotopyWeldedBraidGroup ReducedFreeGroup ReducedMagnusAlg

/-! ### 1. Strand-Ordered $w$-Tree Unions -/

section WTreeUnionCarrier

/-- An endpoint of an indexed $w$-tree in a union, either its head or its `tailIdx`-th tail. -/
inductive WTreeEndpoint : Type
  | /-- Head endpoint of tree `treeIdx`. -/
    head (treeIdx : ℕ)
  | /-- `tailIdx`-th tail endpoint of tree `treeIdx`. -/
    tail (treeIdx : ℕ) (tailIdx : ℕ)
  deriving DecidableEq

/-- Tree index owning a `WTreeEndpoint`. -/
def WTreeEndpoint.treeIdx : WTreeEndpoint → ℕ
  | .head k => k
  | .tail k _ => k

@[simp] theorem WTreeEndpoint.treeIdx_head (k : ℕ) : (WTreeEndpoint.head k).treeIdx = k := by
  unfold treeIdx; rfl
@[simp] theorem WTreeEndpoint.treeIdx_tail (k i : ℕ) : (WTreeEndpoint.tail k i).treeIdx = k := by
  unfold treeIdx; rfl

/-- Shifts the tree index of a `WTreeEndpoint` by `m`. -/
def WTreeEndpoint.shift (m : ℕ) : WTreeEndpoint → WTreeEndpoint
  | .head k => .head (m + k)
  | .tail k idx => .tail (m + k) idx

@[simp] theorem WTreeEndpoint.shift_head (m k : ℕ) :
    (WTreeEndpoint.head k).shift m = .head (m + k) := by unfold shift; rfl
@[simp] theorem WTreeEndpoint.shift_tail (m k idx : ℕ) :
    (WTreeEndpoint.tail k idx).shift m = .tail (m + k) idx := by unfold shift; rfl

/-- A strand-ordered union of immersed $w$-trees on `n` vertical strands, recording the list of
trees and the top-to-bottom sequence of endpoints attached along each strand `s : Fin n`. -/
@[ext]
structure WTreeUnion (n : ℕ) : Type where
  /-- Ordered list of immersed $w$-trees in the union. -/
  trees : List (ImmersedWTree n)
  /-- Top-to-bottom list of endpoints incident to each strand `s : Fin n`. -/
  strands : Fin n → List WTreeEndpoint

namespace WTreeUnion

/-- Well-formedness of a `WTreeUnion n`: every tree in `U.trees` has its head and each tail
occurring exactly once across `U.strands` on the matching strand, and every entry in `U.strands`
is in bounds. -/
def Valid {n : ℕ} (U : WTreeUnion n) : Prop :=
  (∀ (k : ℕ) (hk : k < U.trees.length) (s : Fin n),
    (U.strands s).count (.head k) = if s = U.trees[k].head then 1 else 0) ∧
  (∀ (k : ℕ) (hk : k < U.trees.length) (idx : ℕ) (hidx : idx < U.trees[k].tails.length)
      (s : Fin n),
    (U.strands s).count (.tail k idx) = if s = U.trees[k].tails[idx] then 1 else 0) ∧
  (∀ (s : Fin n) (e : WTreeEndpoint), e ∈ U.strands s →
    match e with
    | .head k => k < U.trees.length
    | .tail k idx => ∃ hk : k < U.trees.length, idx < U.trees[k].tails.length)

theorem valid_iff {n : ℕ} {U : WTreeUnion n} :
    U.Valid ↔
      (∀ (k : ℕ) (hk : k < U.trees.length) (s : Fin n),
        (U.strands s).count (.head k) = if s = U.trees[k].head then 1 else 0) ∧
      (∀ (k : ℕ) (hk : k < U.trees.length) (idx : ℕ) (hidx : idx < U.trees[k].tails.length)
          (s : Fin n),
        (U.strands s).count (.tail k idx) = if s = U.trees[k].tails[idx] then 1 else 0) ∧
      (∀ (s : Fin n) (e : WTreeEndpoint), e ∈ U.strands s →
        match e with
        | .head k => k < U.trees.length
        | .tail k idx => ∃ hk : k < U.trees.length, idx < U.trees[k].tails.length) := by
  unfold Valid; rfl

/-- Empty `WTreeUnion n`. -/
def empty (n : ℕ) : WTreeUnion n where
  trees := []
  strands := fun _ ↦ []

theorem empty_trees (n : ℕ) : (empty n).trees = [] := by unfold empty; rfl
theorem empty_strands (n : ℕ) (s : Fin n) : (empty n).strands s = [] := by unfold empty; rfl

/-- Single-tree `WTreeUnion n` containing `T`, placing `.head 0` above all tails on `T.head`
(valid for any `T`, and matching `T.weldedSurgery` in `HomotopyWeldedBraidGroup n`). -/
def ofTree {n : ℕ} (T : ImmersedWTree n) : WTreeUnion n where
  trees := [T]
  strands := fun s ↦
    (if s = T.head then [.head 0] else []) ++
      (List.range T.tails.length).filterMap fun idx ↦
        if T.tails[idx]? = some s then some (.tail 0 idx) else none

theorem ofTree_trees {n : ℕ} (T : ImmersedWTree n) : (ofTree T).trees = [T] := by rfl
theorem ofTree_strands {n : ℕ} (T : ImmersedWTree n) (s : Fin n) :
    (ofTree T).strands s = (if s = T.head then [.head 0] else []) ++
      (List.range T.tails.length).filterMap fun idx ↦
        if T.tails[idx]? = some s then some (.tail 0 idx) else none := by rfl

/-- Vertical composition (stacking `U₁` above `U₂`) of two `WTreeUnion n`s. -/
def append {n : ℕ} (U₁ U₂ : WTreeUnion n) : WTreeUnion n where
  trees := U₁.trees ++ U₂.trees
  strands := fun s ↦ U₁.strands s ++ (U₂.strands s).map (WTreeEndpoint.shift U₁.trees.length)

theorem append_trees {n : ℕ} (U₁ U₂ : WTreeUnion n) :
    (U₁.append U₂).trees = U₁.trees ++ U₂.trees := by unfold append; rfl
theorem append_strands {n : ℕ} (U₁ U₂ : WTreeUnion n) (s : Fin n) :
    (U₁.append U₂).strands s =
      U₁.strands s ++ (U₂.strands s).map (WTreeEndpoint.shift U₁.trees.length) := by
  unfold append; rfl

end WTreeUnion

end WTreeUnionCarrier

/-! ### 2. Wirtinger Fixed-Point Contraction and Evaluation -/

section WirtingerFixedPoint

/-- Evaluates a `WTreeBranch n` in `ReducedFreeGroup n` given tail inputs `env offset`,
`env (offset + 1)`, ..., matching the expanding rule. -/
noncomputable def evalBranch {n : ℕ} (env : ℕ → ReducedFreeGroup n) (offset : ℕ) :
    WTreeBranch n → ReducedFreeGroup n
  | .leaf _ _ twists =>
      let g := env offset
      if twists % 2 = 0 then g else g⁻¹
  | .branch l r twists =>
      let a := evalBranch env offset l
      let b := evalBranch env (offset + l.tails.length) r
      let c := a * b⁻¹ * a⁻¹ * b
      if twists % 2 = 0 then c else c⁻¹

theorem evalBranch_leaf {n : ℕ} (env : ℕ → ReducedFreeGroup n) (offset : ℕ)
    (tail : Fin n) (side : AttachSide) (twists : ℕ) :
    evalBranch env offset (.leaf tail side twists) =
      if twists % 2 = 0 then env offset else (env offset)⁻¹ := by
  rw [evalBranch]

theorem evalBranch_branch {n : ℕ} (env : ℕ → ReducedFreeGroup n) (offset : ℕ)
    (l r : WTreeBranch n) (twists : ℕ) :
    evalBranch env offset (.branch l r twists) =
      let a := evalBranch env offset l
      let b := evalBranch env (offset + l.tails.length) r
      let c := a * b⁻¹ * a⁻¹ * b
      if twists % 2 = 0 then c else c⁻¹ := by
  rw [evalBranch]

/-- Evaluates an immersed $w$-tree `T` in `ReducedFreeGroup n` given its tail inputs `env`. -/
noncomputable def evalTree {n : ℕ} (T : ImmersedWTree n) (env : ℕ → ReducedFreeGroup n) :
    ReducedFreeGroup n :=
  let v := evalBranch env 0 T.toWTree.body
  match T.headSide with
  | .left => v
  | .right => v⁻¹

theorem evalTree_def {n : ℕ} (T : ImmersedWTree n) (env : ℕ → ReducedFreeGroup n) :
    evalTree T env =
      let v := evalBranch env 0 T.toWTree.body
      match T.headSide with | .left => v | .right => v⁻¹ := by
  unfold evalTree; rfl

/-- Evaluates tree `m` of `U` under `env : ℕ → ℕ → ReducedFreeGroup n`, defaulting to `1` out of
range. -/
noncomputable def evalTreeAt {n : ℕ} (U : WTreeUnion n) (env : ℕ → ℕ → ReducedFreeGroup n)
    (m : ℕ) : ReducedFreeGroup n :=
  match U.trees[m]? with
  | some T => evalTree T (env m)
  | none => 1

theorem evalTreeAt_def {n : ℕ} (U : WTreeUnion n) (env : ℕ → ℕ → ReducedFreeGroup n) (m : ℕ) :
    evalTreeAt U env m =
      match U.trees[m]? with | some T => evalTree T (env m) | none => 1 := by rfl

/-- Walks a strand endpoint list top-to-bottom from accumulator `acc`, conjugating by `evalTreeAt`
at each `.head m` and returning `some acc` upon reaching `.tail k idx`. -/
noncomputable def strandTailAcc? {n : ℕ} (U : WTreeUnion n) (env : ℕ → ℕ → ReducedFreeGroup n)
    (k idx : ℕ) : ReducedFreeGroup n → List WTreeEndpoint → Option (ReducedFreeGroup n)
  | _, [] => none
  | acc, .head m :: rest =>
      let c := evalTreeAt U env m
      strandTailAcc? U env k idx (c⁻¹ * acc * c) rest
  | acc, .tail m j :: rest =>
      if m = k ∧ j = idx then some acc
      else strandTailAcc? U env k idx acc rest

theorem strandTailAcc?_eq_none_of_isEmpty {n : ℕ} (U : WTreeUnion n)
    (env : ℕ → ℕ → ReducedFreeGroup n) (k idx : ℕ) (acc : ReducedFreeGroup n)
    {l : List WTreeEndpoint} (hl : l.isEmpty = true) :
    strandTailAcc? U env k idx acc l = none := by
  cases l <;> [(have _ := U.trees; rw [strandTailAcc?]); simp at hl]

theorem strandTailAcc?_head {n : ℕ} (U : WTreeUnion n)
    (env : ℕ → ℕ → ReducedFreeGroup n) (k idx : ℕ) (acc : ReducedFreeGroup n)
    (m : ℕ) (rest : List WTreeEndpoint) :
    strandTailAcc? U env k idx acc (.head m :: rest) =
      let c := evalTreeAt U env m
      strandTailAcc? U env k idx (c⁻¹ * acc * c) rest := by rw [strandTailAcc?]

theorem strandTailAcc?_tail {n : ℕ} (U : WTreeUnion n)
    (env : ℕ → ℕ → ReducedFreeGroup n) (k idx : ℕ) (acc : ReducedFreeGroup n)
    (m j : ℕ) (rest : List WTreeEndpoint) :
    strandTailAcc? U env k idx acc (.tail m j :: rest) =
      if m = k ∧ j = idx then some acc else strandTailAcc? U env k idx acc rest := by
  have _ := U.trees; rw [strandTailAcc?]

/-- Bottom-of-strand accumulator obtained by walking a strand endpoint list top-to-bottom. -/
noncomputable def strandBotAcc {n : ℕ} (U : WTreeUnion n) (env : ℕ → ℕ → ReducedFreeGroup n) :
    ReducedFreeGroup n → List WTreeEndpoint → ReducedFreeGroup n
  | acc, [] => acc
  | acc, .head m :: rest =>
      let c := evalTreeAt U env m
      strandBotAcc U env (c⁻¹ * acc * c) rest
  | acc, .tail _ _ :: rest =>
      strandBotAcc U env acc rest

theorem strandBotAcc_nil {n : ℕ} (U : WTreeUnion n)
    (env : ℕ → ℕ → ReducedFreeGroup n) (acc : ReducedFreeGroup n) :
    strandBotAcc U env acc [] = acc := by have _ := U.trees; rw [strandBotAcc]

theorem strandBotAcc_head {n : ℕ} (U : WTreeUnion n)
    (env : ℕ → ℕ → ReducedFreeGroup n) (acc : ReducedFreeGroup n)
    (m : ℕ) (rest : List WTreeEndpoint) :
    strandBotAcc U env acc (.head m :: rest) =
      let c := evalTreeAt U env m
      strandBotAcc U env (c⁻¹ * acc * c) rest := by rw [strandBotAcc]

theorem strandBotAcc_tail {n : ℕ} (U : WTreeUnion n)
    (env : ℕ → ℕ → ReducedFreeGroup n) (acc : ReducedFreeGroup n)
    (m j : ℕ) (rest : List WTreeEndpoint) :
    strandBotAcc U env acc (.tail m j :: rest) = strandBotAcc U env acc rest := by
  have _ := U.trees; rw [strandBotAcc]

/-- Net conjugating word accumulated while walking a strand endpoint list top-to-bottom. -/
noncomputable def strandConj {n : ℕ} (U : WTreeUnion n) (env : ℕ → ℕ → ReducedFreeGroup n) :
    ReducedFreeGroup n → List WTreeEndpoint → ReducedFreeGroup n
  | w, [] => w
  | w, .head m :: rest =>
      let c := evalTreeAt U env m
      strandConj U env (w * c) rest
  | w, .tail _ _ :: rest =>
      strandConj U env w rest

/-- One Wirtinger update step on tail environments for `U : WTreeUnion n`. -/
noncomputable def unionStep {n : ℕ} (U : WTreeUnion n) (env : ℕ → ℕ → ReducedFreeGroup n)
    (k idx : ℕ) : ReducedFreeGroup n :=
  match U.trees[k]? with
  | some T =>
      if idx < T.tails.length then
        let s := T.tailAt idx
        (strandTailAcc? U env k idx (of s) (U.strands s)).getD (of s)
      else 1
  | none => 1

theorem unionStep_def {n : ℕ} (U : WTreeUnion n) (env : ℕ → ℕ → ReducedFreeGroup n)
    (k idx : ℕ) :
    unionStep U env k idx = match U.trees[k]? with
      | some T =>
          if idx < T.tails.length then
            let s := T.tailAt idx
            (strandTailAcc? U env k idx (of s) (U.strands s)).getD (of s)
          else 1
      | none => 1 := by
  unfold unionStep; rfl

private lemma strandBotAcc_eq_conj {n : ℕ} (U : WTreeUnion n) (env : ℕ → ℕ → ReducedFreeGroup n)
    (acc w : ReducedFreeGroup n) (l : List WTreeEndpoint) :
    strandBotAcc U env (w⁻¹ * acc * w) l =
      (strandConj U env w l)⁻¹ * acc * strandConj U env w l := by
  induction l generalizing w with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | head m =>
      simp only [strandBotAcc, strandConj]
      have hconj : (evalTreeAt U env m)⁻¹ * (w⁻¹ * acc * w) * evalTreeAt U env m =
          (w * evalTreeAt U env m)⁻¹ * acc * (w * evalTreeAt U env m) := by group
      rw [hconj]
      exact ih (w * evalTreeAt U env m)
    | tail _ _ => exact ih w

private lemma strandBotAcc_of_eq_conj {n : ℕ} (U : WTreeUnion n)
    (env : ℕ → ℕ → ReducedFreeGroup n) (s : Fin n) :
    strandBotAcc U env (of s) (U.strands s) =
      (strandConj U env 1 (U.strands s))⁻¹ * of s * strandConj U env 1 (U.strands s) := by
  have h := strandBotAcc_eq_conj U env (of s) 1 (U.strands s)
  simpa only [inv_one, one_mul, mul_one] using h

lemma strandBotAcc_append {n : ℕ} (U : WTreeUnion n) (env : ℕ → ℕ → ReducedFreeGroup n)
    (acc : ReducedFreeGroup n) (l₁ l₂ : List WTreeEndpoint) :
    strandBotAcc U env acc (l₁ ++ l₂) = strandBotAcc U env (strandBotAcc U env acc l₁) l₂ := by
  induction l₁ generalizing acc with
  | nil => rfl
  | cons e rest ih =>
    cases e <;> simp only [List.cons_append, strandBotAcc_head U, strandBotAcc_tail U, ih]

lemma strandTailAcc?_append {n : ℕ} (U : WTreeUnion n)
    (env : ℕ → ℕ → ReducedFreeGroup n) (k idx : ℕ) (acc : ReducedFreeGroup n)
    (l₁ l₂ : List WTreeEndpoint) :
    strandTailAcc? U env k idx acc (l₁ ++ l₂) =
      match strandTailAcc? U env k idx acc l₁ with
      | some res => some res
      | none => strandTailAcc? U env k idx (strandBotAcc U env acc l₁) l₂ := by
  induction l₁ generalizing acc with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | head m => simp only [List.cons_append, strandTailAcc?_head U, strandBotAcc_head U, ih]
    | tail m j =>
      simp only [List.cons_append, strandTailAcc?_tail U, strandBotAcc_tail U]
      split_ifs <;> simp [ih]

private lemma hasMinLen_inv_diff {n d : ℕ} {a b : ReducedFreeGroup n}
    (h : HasMinLen d ((magnusHom n a).1 - (magnusHom n b).1)) :
    HasMinLen d ((magnusHom n a⁻¹).1 - (magnusHom n b⁻¹).1) := by
  have h1 : (magnusHom n a⁻¹).1 * (magnusHom n a).1 = 1 := by
    rw [map_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h2 : (magnusHom n b).1 * (magnusHom n b⁻¹).1 = 1 := by
    rw [map_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hid : (magnusHom n a⁻¹).1 - (magnusHom n b⁻¹).1 =
      -((magnusHom n a⁻¹).1 * ((magnusHom n a).1 - (magnusHom n b).1) * (magnusHom n b⁻¹).1) := by
    calc (magnusHom n a⁻¹).1 - (magnusHom n b⁻¹).1
        = (magnusHom n a⁻¹).1 * ((magnusHom n b).1 * (magnusHom n b⁻¹).1) -
            ((magnusHom n a⁻¹).1 * (magnusHom n a).1) * (magnusHom n b⁻¹).1 := by
          rw [h2, h1, mul_one, one_mul]
      _ = _ := by noncomm_ring
  rw [hid]
  have htmp : HasMinLen d
      ((magnusHom n a⁻¹).1 * ((magnusHom n a).1 - (magnusHom n b).1) * (magnusHom n b⁻¹).1) := by
    simpa [Nat.zero_add, Nat.add_zero] using
      hasMinLen_mul (hasMinLen_mul (hasMinLen_zero _) h) (hasMinLen_zero _)
  exact hasMinLen_neg htmp

private lemma hasMinLen_comm_diff {n d : ℕ} {a₁ a₂ b₁ b₂ : ReducedFreeGroup n}
    (ha : HasMinLen d ((magnusHom n a₁).1 - (magnusHom n a₂).1))
    (hb : HasMinLen d ((magnusHom n b₁).1 - (magnusHom n b₂).1)) :
    HasMinLen (d + 1)
      ((magnusHom n (a₁ * b₁⁻¹ * a₁⁻¹ * b₁)).1 - (magnusHom n (a₂ * b₂⁻¹ * a₂⁻¹ * b₂)).1) := by
  have h_left : HasMinLen (d + 1)
      ((magnusHom n (a₁ * b₁⁻¹ * a₁⁻¹ * b₁)).1 - (magnusHom n (a₂ * b₁⁻¹ * a₂⁻¹ * b₁)).1) := by
    set A₁ := (magnusHom n a₁).1
    set A₂ := (magnusHom n a₂).1
    set A₁i := (magnusHom n a₁⁻¹).1
    set A₂i := (magnusHom n a₂⁻¹).1
    set B := (magnusHom n b₁).1
    set Bi := (magnusHom n b₁⁻¹).1
    have hA₁ : A₁i * A₁ = 1 := by
      simp only [A₁i, A₁, map_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hA₂ : A₂i * A₂ = 1 := by
      simp only [A₂i, A₂, map_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hai : HasMinLen d (A₁i - A₂i) := hasMinLen_inv_diff ha
    have hB : HasMinLen 1 (B - 1) := hasMinLen_one_sub_one b₁
    have hBi : HasMinLen 1 (Bi - 1) := hasMinLen_one_sub_one b₁⁻¹
    have hzero : (A₁ - A₂) * A₁i + A₂ * (A₁i - A₂i) = 0 := by
      calc (A₁ - A₂) * A₁i + A₂ * (A₁i - A₂i)
          = (A₁ * A₁i - A₂ * A₁i) + (A₂ * A₁i - A₂ * A₂i) := by noncomm_ring
        _ = (1 - A₂ * A₁i) + (A₂ * A₁i - 1) := by
          have h1 : A₁ * A₁i = 1 := by
            simp only [A₁, A₁i, map_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
          have h2 : A₂ * A₂i = 1 := by
            simp only [A₂, A₂i, map_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
          rw [h1, h2]
        _ = 0 := by noncomm_ring
    have hid :
        (magnusHom n (a₁ * b₁⁻¹ * a₁⁻¹ * b₁)).1 - (magnusHom n (a₂ * b₁⁻¹ * a₂⁻¹ * b₁)).1 =
          (A₁ - A₂) * (Bi - 1) * A₁i * B + (A₁ - A₂) * A₁i * (B - 1) +
            A₂ * (Bi - 1) * (A₁i - A₂i) * B + A₂ * (A₁i - A₂i) * (B - 1) := by
      have hp1 : (A₁ - A₂) * (Bi - 1) * A₁i * B + (A₁ - A₂) * A₁i * (B - 1) +
          (A₁ - A₂) * A₁i = (A₁ - A₂) * Bi * A₁i * B := by
        simp only [mul_sub, sub_mul, mul_one, mul_assoc]; abel
      have hp2 : A₂ * (Bi - 1) * (A₁i - A₂i) * B + A₂ * (A₁i - A₂i) * (B - 1) +
          A₂ * (A₁i - A₂i) = A₂ * Bi * (A₁i - A₂i) * B := by
        simp only [mul_sub, sub_mul, mul_one, mul_assoc]; abel
      have hp3 : (A₁ - A₂) * Bi * A₁i * B + A₂ * Bi * (A₁i - A₂i) * B =
          A₁ * Bi * A₁i * B - A₂ * Bi * A₂i * B := by
        simp only [mul_sub, sub_mul, mul_assoc]; abel
      simp only [map_mul, Units.val_mul]
      calc A₁ * Bi * A₁i * B - A₂ * Bi * A₂i * B
          = ((A₁ - A₂) * Bi * A₁i * B + A₂ * Bi * (A₁i - A₂i) * B) -
              ((A₁ - A₂) * A₁i + A₂ * (A₁i - A₂i)) := by rw [hp3, hzero, sub_zero]
        _ = _ := by rw [← hp1, ← hp2]; abel
    rw [hid]
    refine hasMinLen_add (hasMinLen_add (hasMinLen_add ?_ ?_) ?_) ?_
    · exact hasMinLen_mono (by omega) <|
        hasMinLen_mul (hasMinLen_mul (hasMinLen_mul ha hBi) (hasMinLen_zero _)) (hasMinLen_zero _)
    · exact hasMinLen_mono (by omega) <| hasMinLen_mul (hasMinLen_mul ha (hasMinLen_zero _)) hB
    · exact hasMinLen_mono (by omega) <|
        hasMinLen_mul (hasMinLen_mul (hasMinLen_mul (hasMinLen_zero _) hBi) hai) (hasMinLen_zero _)
    · exact hasMinLen_mono (by omega) <| hasMinLen_mul (hasMinLen_mul (hasMinLen_zero _) hai) hB
  have h_right : HasMinLen (d + 1)
      ((magnusHom n (a₂ * b₁⁻¹ * a₂⁻¹ * b₁)).1 - (magnusHom n (a₂ * b₂⁻¹ * a₂⁻¹ * b₂)).1) := by
    set A := (magnusHom n a₂).1
    set Ai := (magnusHom n a₂⁻¹).1
    set B₁ := (magnusHom n b₁).1
    set B₂ := (magnusHom n b₂).1
    set B₁i := (magnusHom n b₁⁻¹).1
    set B₂i := (magnusHom n b₂⁻¹).1
    have hB₁ : B₁i * B₁ = 1 := by
      simp only [B₁i, B₁, map_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hB₂ : B₂ * B₂i = 1 := by
      simp only [B₂, B₂i, map_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hbi : HasMinLen d (B₁i - B₂i) := hasMinLen_inv_diff hb
    have hA : HasMinLen 1 (A - 1) := hasMinLen_one_sub_one a₂
    have hAi : HasMinLen 1 (Ai - 1) := hasMinLen_one_sub_one a₂⁻¹
    have h1B₁i : HasMinLen 1 (1 - B₁i) := hasMinLen_one_one_sub b₁⁻¹
    have h1B₂i : HasMinLen 1 (1 - B₂i) := hasMinLen_one_one_sub b₂⁻¹
    have hzero : (B₁i - B₂i) + (B₁ - B₂) =
        (1 - B₁i) * (B₁ - B₂) + B₁i * (B₁ - B₂) * (1 - B₂i) := by
      have hsub : B₁i - B₂i = -(B₁i * (B₁ - B₂) * B₂i) := by
        calc B₁i - B₂i = B₁i * (B₂ * B₂i) - (B₁i * B₁) * B₂i := by rw [hB₂, hB₁, mul_one, one_mul]
          _ = -(B₁i * (B₁ - B₂) * B₂i) := by simp only [mul_sub, sub_mul, mul_assoc]; abel
      rw [hsub]
      simp only [mul_sub, sub_mul, one_mul, mul_one, mul_assoc]; abel
    have hid :
        (magnusHom n (a₂ * b₁⁻¹ * a₂⁻¹ * b₁)).1 - (magnusHom n (a₂ * b₂⁻¹ * a₂⁻¹ * b₂)).1 =
          A * (B₁i - B₂i) * (Ai - 1) * B₁ + A * (B₁i - B₂i) * (B₁ - 1) +
            (A - 1) * (B₁i - B₂i) + (A - 1) * B₂i * Ai * (B₁ - B₂) +
            (B₂i - 1) * Ai * (B₁ - B₂) + (Ai - 1) * (B₁ - B₂) +
            ((1 - B₁i) * (B₁ - B₂) + B₁i * (B₁ - B₂) * (1 - B₂i)) := by
      have hp1 : A * (B₁i - B₂i) * (Ai - 1) * B₁ + A * (B₁i - B₂i) * (B₁ - 1) +
          (A - 1) * (B₁i - B₂i) + (B₁i - B₂i) = A * (B₁i - B₂i) * Ai * B₁ := by
        simp only [mul_sub, sub_mul, one_mul, mul_one, mul_assoc]; abel
      have hp2 : (A - 1) * B₂i * Ai * (B₁ - B₂) + (B₂i - 1) * Ai * (B₁ - B₂) +
          (Ai - 1) * (B₁ - B₂) + (B₁ - B₂) = A * B₂i * Ai * (B₁ - B₂) := by
        simp only [mul_sub, sub_mul, one_mul, mul_assoc]; abel
      have hp3 : A * (B₁i - B₂i) * Ai * B₁ + A * B₂i * Ai * (B₁ - B₂) =
          A * B₁i * Ai * B₁ - A * B₂i * Ai * B₂ := by
        simp only [mul_sub, sub_mul, mul_assoc]; abel
      simp only [map_mul, Units.val_mul, ← hzero]
      rw [← hp3, ← hp1, ← hp2]
      abel
    rw [hid]
    refine hasMinLen_add (hasMinLen_add (hasMinLen_add (hasMinLen_add (hasMinLen_add
      (hasMinLen_add ?_ ?_) ?_) ?_) ?_) ?_) (hasMinLen_add ?_ ?_)
    · exact hasMinLen_mono (by omega) <|
        hasMinLen_mul (hasMinLen_mul (hasMinLen_mul (hasMinLen_zero _) hbi) hAi) (hasMinLen_zero _)
    · exact hasMinLen_mono (by omega) <|
        hasMinLen_mul (hasMinLen_mul (hasMinLen_zero _) hbi) (hasMinLen_one_sub_one b₁)
    · exact hasMinLen_mono (by omega) <| hasMinLen_mul hA hbi
    · exact hasMinLen_mono (by omega) <|
        hasMinLen_mul (hasMinLen_mul (hasMinLen_mul hA (hasMinLen_zero _)) (hasMinLen_zero _)) hb
    · exact hasMinLen_mono (by omega) <|
        hasMinLen_mul (hasMinLen_mul (hasMinLen_one_sub_one b₂⁻¹) (hasMinLen_zero _)) hb
    · exact hasMinLen_mono (by omega) <| hasMinLen_mul hAi hb
    · exact hasMinLen_mono (by omega) <| hasMinLen_mul h1B₁i hb
    · exact hasMinLen_mono (by omega) <|
        hasMinLen_mul (hasMinLen_mul (hasMinLen_zero _) hb) h1B₂i
  have hsum :
      (magnusHom n (a₁ * b₁⁻¹ * a₁⁻¹ * b₁)).1 - (magnusHom n (a₂ * b₂⁻¹ * a₂⁻¹ * b₂)).1 =
        ((magnusHom n (a₁ * b₁⁻¹ * a₁⁻¹ * b₁)).1 - (magnusHom n (a₂ * b₁⁻¹ * a₂⁻¹ * b₁)).1) +
        ((magnusHom n (a₂ * b₁⁻¹ * a₂⁻¹ * b₁)).1 - (magnusHom n (a₂ * b₂⁻¹ * a₂⁻¹ * b₂)).1) := by
    abel
  rw [hsum]
  exact hasMinLen_add h_left h_right

private lemma hasMinLen_evalBranch {n d : ℕ} {env₁ env₂ : ℕ → ReducedFreeGroup n}
    (henv : ∀ j, HasMinLen d ((magnusHom n (env₁ j)).1 - (magnusHom n (env₂ j)).1))
    (offset : ℕ) (b : WTreeBranch n) :
    HasMinLen d ((magnusHom n (evalBranch env₁ offset b)).1 -
      (magnusHom n (evalBranch env₂ offset b)).1) := by
  induction b generalizing offset with
  | leaf tail side twists =>
    simp only [evalBranch]
    split_ifs
    · exact henv offset
    · exact hasMinLen_inv_diff (henv offset)
  | branch l r twists ihl ihr =>
    simp only [evalBranch]
    have hcomm := hasMinLen_comm_diff (ihl offset) (ihr (offset + l.tails.length))
    have hmono := hasMinLen_mono (by omega : d ≤ d + 1) hcomm
    split_ifs
    · exact hmono
    · exact hasMinLen_inv_diff hmono

private lemma hasMinLen_evalTree {n d : ℕ} {env₁ env₂ : ℕ → ReducedFreeGroup n}
    (henv : ∀ j, HasMinLen d ((magnusHom n (env₁ j)).1 - (magnusHom n (env₂ j)).1))
    (T : ImmersedWTree n) :
    HasMinLen d ((magnusHom n (evalTree T env₁)).1 - (magnusHom n (evalTree T env₂)).1) := by
  cases h : T.headSide with
  | left =>
    simp only [evalTree, h]
    exact hasMinLen_evalBranch henv 0 T.toWTree.body
  | right =>
    simp only [evalTree, h]
    exact hasMinLen_inv_diff (hasMinLen_evalBranch henv 0 T.toWTree.body)

private lemma hasMinLen_evalTreeAt {n d : ℕ} (U : WTreeUnion n)
    {env₁ env₂ : ℕ → ℕ → ReducedFreeGroup n}
    (henv : ∀ m j, HasMinLen d ((magnusHom n (env₁ m j)).1 - (magnusHom n (env₂ m j)).1))
    (m : ℕ) :
    HasMinLen d ((magnusHom n (evalTreeAt U env₁ m)).1 -
      (magnusHom n (evalTreeAt U env₂ m)).1) := by
  simp only [evalTreeAt]
  cases U.trees[m]? with
  | none => rw [sub_self]; exact hasMinLen_zero_elem
  | some T => exact hasMinLen_evalTree (henv m) T

private lemma hasMinLen_strandTailAcc? {n d : ℕ} (U : WTreeUnion n)
    {env₁ env₂ : ℕ → ℕ → ReducedFreeGroup n}
    (henv : ∀ m j, HasMinLen d ((magnusHom n (env₁ m j)).1 - (magnusHom n (env₂ m j)).1))
    (k idx : ℕ) (s : Fin n) :
    ∀ (l : List WTreeEndpoint) (acc₁ acc₂ : ReducedFreeGroup n),
      HasMinLen (d + 1) ((magnusHom n acc₁).1 - (magnusHom n acc₂).1) →
      HasMinLen 2 ((magnusHom n acc₂).1 - (1 + var s)) →
      HasMinLen (d + 1)
        ((magnusHom n ((strandTailAcc? U env₁ k idx acc₁ l).getD (of s))).1 -
         (magnusHom n ((strandTailAcc? U env₂ k idx acc₂ l).getD (of s))).1)
  | [], acc₁, acc₂, _, _ => by
    simp only [strandTailAcc?, Option.getD_none, sub_self]
    exact hasMinLen_zero_elem
  | .head m :: rest, acc₁, acc₂, hacc, hacc_of => by
    simp only [strandTailAcc?]
    have hc := hasMinLen_evalTreeAt U henv m
    have hnext : HasMinLen (d + 1)
        ((magnusHom n ((evalTreeAt U env₁ m)⁻¹ * acc₁ * evalTreeAt U env₁ m)).1 -
         (magnusHom n ((evalTreeAt U env₂ m)⁻¹ * acc₂ * evalTreeAt U env₂ m)).1) :=
      hasMinLen_conj_pair_diff s hc hacc hacc_of
    have hnext_of : HasMinLen 2
        ((magnusHom n ((evalTreeAt U env₂ m)⁻¹ * acc₂ * evalTreeAt U env₂ m)).1 -
          (1 + var s)) := by
      set c := evalTreeAt U env₂ m
      have hconj_diff : HasMinLen 2
          ((magnusHom n (c⁻¹ * of s * c)).1 - (1 + var s)) := by
        simpa [Nat.add_comm] using hasMinLen_conj_of s (hasMinLen_one_magDelta c)
      have hmid : HasMinLen 2
          ((magnusHom n (c⁻¹ * acc₂ * c)).1 - (magnusHom n (c⁻¹ * of s * c)).1) := by
        simp only [map_mul, Units.val_mul]
        have hid : (magnusHom n c⁻¹).1 * (magnusHom n acc₂).1 * (magnusHom n c).1 -
            (magnusHom n c⁻¹).1 * (magnusHom n (of s)).1 * (magnusHom n c).1 =
            (magnusHom n c⁻¹).1 * ((magnusHom n acc₂).1 - (1 + var s)) * (magnusHom n c).1 := by
          rw [magnusHom_of, val_genUnit]; noncomm_ring
        rw [hid]
        simpa [Nat.zero_add, Nat.add_zero] using
          hasMinLen_mul (hasMinLen_mul (hasMinLen_zero _) hacc_of) (hasMinLen_zero _)
      have hsum : (magnusHom n (c⁻¹ * acc₂ * c)).1 - (1 + var s) =
          ((magnusHom n (c⁻¹ * acc₂ * c)).1 - (magnusHom n (c⁻¹ * of s * c)).1) +
          ((magnusHom n (c⁻¹ * of s * c)).1 - (1 + var s)) := by abel
      rw [hsum]
      exact hasMinLen_add hmid hconj_diff
    exact hasMinLen_strandTailAcc? U henv k idx s rest _ _ hnext hnext_of
  | .tail m j :: rest, acc₁, acc₂, hacc, hacc_of => by
    simp only [strandTailAcc?]
    split_ifs
    · exact hacc
    · exact hasMinLen_strandTailAcc? U henv k idx s rest acc₁ acc₂ hacc hacc_of

private lemma hasMinLen_unionStep {n d : ℕ} (U : WTreeUnion n)
    {env₁ env₂ : ℕ → ℕ → ReducedFreeGroup n}
    (henv : ∀ m j, HasMinLen d ((magnusHom n (env₁ m j)).1 - (magnusHom n (env₂ m j)).1))
    (k idx : ℕ) :
    HasMinLen (d + 1)
      ((magnusHom n (unionStep U env₁ k idx)).1 - (magnusHom n (unionStep U env₂ k idx)).1) := by
  simp only [unionStep]
  cases hT : U.trees[k]? with
  | none => rw [sub_self]; exact hasMinLen_zero_elem
  | some T =>
    dsimp only
    split_ifs with hidx
    · refine hasMinLen_strandTailAcc? U henv k idx (T.tailAt idx) (U.strands (T.tailAt idx))
        (of (T.tailAt idx)) (of (T.tailAt idx)) ?_ ?_
      · rw [sub_self]; exact hasMinLen_zero_elem
      · rw [magnusHom_of, val_genUnit, sub_self]; exact hasMinLen_zero_elem
    · rw [sub_self]; exact hasMinLen_zero_elem

private lemma unionStep_iter_hasMinLen {n : ℕ} (U : WTreeUnion n)
    (env₁ env₂ : ℕ → ℕ → ReducedFreeGroup n) :
    ∀ k m j, HasMinLen (k + 1)
      ((magnusHom n ((unionStep U)^[k] env₁ m j)).1 -
       (magnusHom n ((unionStep U)^[k] env₂ m j)).1)
  | 0, m, j => by
    simp only [Function.iterate_zero, id_eq]
    have h1 := hasMinLen_one_magDelta (env₁ m j)
    have h2 := hasMinLen_one_magDelta (env₂ m j)
    have hsub : (magnusHom n (env₁ m j)).1 - (magnusHom n (env₂ m j)).1 =
        magDelta (env₁ m j) - magDelta (env₂ m j) := by
      simp only [magDelta_def]; abel
    rw [hsub]
    exact hasMinLen_sub h1 h2
  | k + 1, m, j => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hasMinLen_unionStep U (unionStep_iter_hasMinLen U env₁ env₂ k) m j

private lemma unionStep_iter_n_eq {n : ℕ} (U : WTreeUnion n)
    (env₁ env₂ : ℕ → ℕ → ReducedFreeGroup n) :
    (unionStep U)^[n] env₁ = (unionStep U)^[n] env₂ := by
  funext m j
  have hzero :
      (magnusHom n ((unionStep U)^[n] env₁ m j)).1 -
        (magnusHom n ((unionStep U)^[n] env₂ m j)).1 = 0 :=
    eq_zero_of_hasMinLen_succ (unionStep_iter_hasMinLen U env₁ env₂ n m j)
  exact ReducedFreeGroup.magnusHom_injective n (Units.ext (sub_eq_zero.mp hzero))

/-- The unique Wirtinger fixed-point environment of a `WTreeUnion n`. -/
noncomputable def fixedEnv {n : ℕ} (U : WTreeUnion n) : ℕ → ℕ → ReducedFreeGroup n :=
  (unionStep U)^[n] (fun _ _ ↦ 1)

/-- `fixedEnv U` is a fixed point of `unionStep U`. -/
theorem unionStep_fixedEnv {n : ℕ} (U : WTreeUnion n) :
    unionStep U (fixedEnv U) = fixedEnv U := by
  have h := unionStep_iter_n_eq U (unionStep U (fun _ _ ↦ 1)) (fun _ _ ↦ 1)
  simpa only [fixedEnv, ← Function.iterate_succ_apply, Function.iterate_succ_apply'] using h

/-- Uniqueness of the fixed point: any fixed point of `unionStep U` equals `fixedEnv U`. -/
theorem eq_fixedEnv_of_unionStep_eq {n : ℕ} {U : WTreeUnion n}
    {env : ℕ → ℕ → ReducedFreeGroup n} (h : unionStep U env = env) :
    env = fixedEnv U := by
  have hiter : (unionStep U)^[n] env = env := Function.iterate_fixed h n
  rw [← hiter]
  exact unionStep_iter_n_eq U env (fun _ _ ↦ 1)

namespace WTreeUnion

/-- Homotopy welded braid represented by a `WTreeUnion n`, characterized by realizing the
Wirtinger fixed-point strand conjugation on every `ReducedFreeGroup.of s`. -/
noncomputable def homotopySurgery {n : ℕ} (U : WTreeUnion n) : HomotopyWeldedBraidGroup n :=
  Classical.choose
    (exists_pure_artinRep_eq_conj (fun s : Fin n ↦ strandConj U (fixedEnv U) 1 (U.strands s)))

/-- `U.homotopySurgery` lies in `pureSubgroup n`. -/
theorem homotopySurgery_mem_pureSubgroup {n : ℕ} (U : WTreeUnion n) :
    U.homotopySurgery ∈ pureSubgroup n :=
  (Classical.choose_spec
    (exists_pure_artinRep_eq_conj
      (fun s : Fin n ↦ strandConj U (fixedEnv U) 1 (U.strands s)))).1

/-- Artin action of `U.homotopySurgery` on `ReducedFreeGroup.of s`. -/
theorem artinRep_homotopySurgery {n : ℕ} (U : WTreeUnion n) (s : Fin n) :
    artinRep n U.homotopySurgery (of s) =
      strandBotAcc U (fixedEnv U) (of s) (U.strands s) := by
  have hspec := (Classical.choose_spec
    (exists_pure_artinRep_eq_conj
      (fun q : Fin n ↦ strandConj U (fixedEnv U) 1 (U.strands q)))).2 s
  rw [strandBotAcc_of_eq_conj]
  exact hspec

/-- Two `WTreeUnion n`s with equal bottom-of-strand accumulators induce identical elements of
`HomotopyWeldedBraidGroup n`. -/
theorem homotopySurgery_eq_of_strandBotAcc_eq {n : ℕ} {U₁ U₂ : WTreeUnion n}
    (h : ∀ s : Fin n,
      strandBotAcc U₁ (fixedEnv U₁) (of s) (U₁.strands s) =
        strandBotAcc U₂ (fixedEnv U₂) (of s) (U₂.strands s)) :
    U₁.homotopySurgery = U₂.homotopySurgery := by
  apply artinRep_injective n
  refine MulEquiv.toMonoidHom_injective (ReducedFreeGroup.hom_ext fun s ↦ ?_)
  change artinRep n U₁.homotopySurgery (of s) = artinRep n U₂.homotopySurgery (of s)
  rw [artinRep_homotopySurgery, artinRep_homotopySurgery, h s]

/-- Characterization of `U.homotopySurgery` via any `β` having the same `artinRep` action as
`strandBotAcc U (fixedEnv U)`. -/
theorem eq_homotopySurgery_of_artinRep {n : ℕ} {U : WTreeUnion n}
    {β : HomotopyWeldedBraidGroup n}
    (h : ∀ s : Fin n,
      artinRep n β (of s) = strandBotAcc U (fixedEnv U) (of s) (U.strands s)) :
    β = U.homotopySurgery := by
  apply artinRep_injective n
  refine MulEquiv.toMonoidHom_injective (ReducedFreeGroup.hom_ext fun s ↦ ?_)
  change artinRep n β (of s) = artinRep n U.homotopySurgery (of s)
  rw [h s, artinRep_homotopySurgery]

end WTreeUnion

end WirtingerFixedPoint

/-! ### 3. Compatibility and Single-Tree Operations -/

section CompatibilityAndSingleTree

private lemma map_evalBranch {n : ℕ} (φ : ReducedFreeGroup n →* ReducedFreeGroup n)
    (env : ℕ → ReducedFreeGroup n) (offset : ℕ) (b : WTreeBranch n) :
    φ (evalBranch env offset b) = evalBranch (fun j ↦ φ (env j)) offset b := by
  induction b generalizing offset with
  | leaf _ _ twists =>
    simp only [evalBranch]
    split_ifs <;> simp
  | branch l r twists ihl ihr =>
    simp only [evalBranch]
    have ha := ihl offset
    have hb := ihr (offset + l.tails.length)
    split_ifs <;> simp only [map_mul, map_inv, ha, hb]

private lemma map_evalTree {n : ℕ} (φ : ReducedFreeGroup n →* ReducedFreeGroup n)
    (T : ImmersedWTree n) (env : ℕ → ReducedFreeGroup n) :
    φ (evalTree T env) = evalTree T (fun j ↦ φ (env j)) := by
  cases h : T.headSide <;> simp [evalTree, h, map_evalBranch]

lemma evalBranch_congr {n : ℕ} {env₁ env₂ : ℕ → ReducedFreeGroup n}
    (offset : ℕ) (b : WTreeBranch n)
    (h : ∀ j, offset ≤ j → j < offset + b.tails.length → env₁ j = env₂ j) :
    evalBranch env₁ offset b = evalBranch env₂ offset b := by
  induction b generalizing offset with
  | leaf _ _ twists =>
    have h0 := h offset (le_refl _) (by simp)
    simp only [evalBranch, h0]
  | branch l r twists ihl ihr =>
    simp only [evalBranch]
    have hlen : (WTreeBranch.branch l r twists).tails.length =
        l.tails.length + r.tails.length := by
      simp [WTreeBranch.tails_branch]
    have ha : evalBranch env₁ offset l = evalBranch env₂ offset l :=
      ihl offset fun j hj1 hj2 ↦ h j hj1 (by omega)
    have hb : evalBranch env₁ (offset + l.tails.length) r =
        evalBranch env₂ (offset + l.tails.length) r :=
      ihr (offset + l.tails.length) fun j hj1 hj2 ↦ h j (by omega) (by omega)
    rw [ha, hb]

lemma evalTree_congr {n : ℕ} {T : ImmersedWTree n} {env₁ env₂ : ℕ → ReducedFreeGroup n}
    (h : ∀ j < T.tails.length, env₁ j = env₂ j) :
    evalTree T env₁ = evalTree T env₂ := by
  have h' : ∀ j, 0 ≤ j → j < 0 + T.toWTree.body.tails.length → env₁ j = env₂ j := by
    intro j _ hj
    rw [ImmersedWTree.tails_eq_toWTree, WTree.tails_def] at h
    exact h j (by omega)
  cases hs : T.headSide <;> simp only [evalTree, hs, evalBranch_congr 0 T.toWTree.body h']

lemma strandBotAcc_congr {n : ℕ} {U₁ U₂ : WTreeUnion n}
    {env₁ env₂ : ℕ → ℕ → ReducedFreeGroup n}
    (h : ∀ m, evalTreeAt U₁ env₁ m = evalTreeAt U₂ env₂ m) :
    ∀ (l : List WTreeEndpoint) (acc : ReducedFreeGroup n),
      strandBotAcc U₁ env₁ acc l = strandBotAcc U₂ env₂ acc l
  | [], _ => rfl
  | .head m :: rest, acc => by
    simp only [strandBotAcc, h m, strandBotAcc_congr h rest _]
  | .tail _ _ :: rest, acc => strandBotAcc_congr h rest acc

namespace WTreeUnion

/-- Empty union is valid. -/
theorem valid_empty (n : ℕ) : (empty n).Valid := by
  refine ⟨fun k hk _ ↦ (Nat.not_lt_zero k hk).elim,
    fun k hk _ _ _ ↦ (Nat.not_lt_zero k hk).elim, fun s e he ↦ ?_⟩
  simp [empty] at he

/-- The empty union represents `1 : HomotopyWeldedBraidGroup n`. -/
@[simp] theorem empty_homotopySurgery (n : ℕ) : (empty n).homotopySurgery = 1 := by
  refine (eq_homotopySurgery_of_artinRep fun s ↦ ?_).symm
  simp [empty, strandBotAcc]

/-- Vertical stacking `U₁.append U₂` preserves `Valid`. -/
theorem valid_append {n : ℕ} {U₁ U₂ : WTreeUnion n} (h₁ : U₁.Valid) (h₂ : U₂.Valid) :
    (U₁.append U₂).Valid := by
  rcases h₁ with ⟨hh1, ht1, hb1⟩
  rcases h₂ with ⟨hh2, ht2, hb2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro k hk s
    have hk' : k < U₁.trees.length + U₂.trees.length := by
      simpa [append, List.length_append] using hk
    change ((U₁.strands s ++ (U₂.strands s).map (WTreeEndpoint.shift U₁.trees.length)).count
      (.head k)) = if s = (U₁.append U₂).trees[k].head then 1 else 0
    rw [List.count_append]
    by_cases hk1 : k < U₁.trees.length
    · have hc2 : ((U₂.strands s).map
          (WTreeEndpoint.shift U₁.trees.length)).count (.head k) = 0 := by
        rw [List.count_eq_zero]
        intro hmem
        rcases List.mem_map.mp hmem with ⟨e, _, he⟩
        cases e <;> simp [WTreeEndpoint.shift] at he
        omega
      have hget : (U₁.append U₂).trees[k] = U₁.trees[k] := by
        simpa [append] using List.getElem_append_left (bs := U₂.trees) hk1
      have hhead : (U₁.append U₂).trees[k].head = U₁.trees[k].head :=
        congrArg ImmersedWTree.head hget
      rw [hc2, add_zero, hh1 k hk1 s, hhead]
    · have hk2 : k - U₁.trees.length < U₂.trees.length := by omega
      have hc1 : (U₁.strands s).count (.head k) = 0 := by
        rw [List.count_eq_zero]
        intro hmem
        have hb := hb1 s (.head k) hmem
        omega
      have hc2 : ((U₂.strands s).map (WTreeEndpoint.shift U₁.trees.length)).count (.head k) =
          (U₂.strands s).count (.head (k - U₁.trees.length)) := by
        induction U₂.strands s with
        | nil => rfl
        | cons e rest ih =>
          simp only [List.map_cons, List.count_cons, ih]
          cases e with
          | head r =>
            congr 1
            have hsum : U₁.trees.length + (k - U₁.trees.length) = k := by omega
            by_cases hr : U₁.trees.length + r = k
            · have : r = k - U₁.trees.length := by omega
              simp [WTreeEndpoint.shift, this, hsum]
            · have : r ≠ k - U₁.trees.length := by omega
              simp [WTreeEndpoint.shift, hr, this]
          | tail r j => simp [WTreeEndpoint.shift]
      have hget : (U₁.append U₂).trees[k] = U₂.trees[k - U₁.trees.length] := by
        simp [append, (by omega : U₁.trees.length ≤ k)]
      have hhead : (U₁.append U₂).trees[k].head = U₂.trees[k - U₁.trees.length].head :=
        congrArg ImmersedWTree.head hget
      rw [hc1, zero_add, hc2, hh2 (k - U₁.trees.length) hk2 s, hhead]
  · intro k hk idx hidx s
    have hk' : k < U₁.trees.length + U₂.trees.length := by
      simpa [append, List.length_append] using hk
    change ((U₁.strands s ++ (U₂.strands s).map (WTreeEndpoint.shift U₁.trees.length)).count
      (.tail k idx)) = if s = (U₁.append U₂).trees[k].tails[idx] then 1 else 0
    rw [List.count_append]
    by_cases hk1 : k < U₁.trees.length
    · have hget : (U₁.append U₂).trees[k] = U₁.trees[k] := by
        simp [append, hk1]
      have htails : (U₁.append U₂).trees[k].tails = U₁.trees[k].tails :=
        congrArg ImmersedWTree.tails hget
      have hidx1 : idx < U₁.trees[k].tails.length := by simpa [htails] using hidx
      have hc2 :
          ((U₂.strands s).map (WTreeEndpoint.shift U₁.trees.length)).count (.tail k idx) = 0 := by
        rw [List.count_eq_zero]
        intro hmem
        rcases List.mem_map.mp hmem with ⟨e, _, he⟩
        cases e <;> simp [WTreeEndpoint.shift] at he
        omega
      rw [hc2, add_zero, ht1 k hk1 idx hidx1 s]
      simp [htails]
    · have hk2 : k - U₁.trees.length < U₂.trees.length := by omega
      have hget : (U₁.append U₂).trees[k] = U₂.trees[k - U₁.trees.length] := by
        simp [append, (by omega : U₁.trees.length ≤ k)]
      have htails : (U₁.append U₂).trees[k].tails = U₂.trees[k - U₁.trees.length].tails :=
        congrArg ImmersedWTree.tails hget
      have hidx2 : idx < U₂.trees[k - U₁.trees.length].tails.length := by
        simpa [htails] using hidx
      have hc1 : (U₁.strands s).count (.tail k idx) = 0 := by
        rw [List.count_eq_zero]
        intro hmem
        rcases hb1 s (.tail k idx) hmem with ⟨hk_lt, _⟩
        exact (hk1 hk_lt).elim
      have hc2 :
          ((U₂.strands s).map (WTreeEndpoint.shift U₁.trees.length)).count (.tail k idx) =
            (U₂.strands s).count (.tail (k - U₁.trees.length) idx) := by
        induction U₂.strands s with
        | nil => rfl
        | cons e rest ih =>
          simp only [List.map_cons, List.count_cons, ih]
          cases e with
          | head r => simp [WTreeEndpoint.shift]
          | tail r j =>
            congr 1
            have hsum : U₁.trees.length + (k - U₁.trees.length) = k := by omega
            by_cases hr : U₁.trees.length + r = k
            · have : r = k - U₁.trees.length := by omega
              simp [WTreeEndpoint.shift, this, hsum]
            · have : r ≠ k - U₁.trees.length := by omega
              simp [WTreeEndpoint.shift, hr, this]
      rw [hc1, zero_add, hc2, ht2 (k - U₁.trees.length) hk2 idx hidx2 s]
      simp [htails]
  · intro s e he
    simp only [append, List.mem_append, List.mem_map] at he
    have hlen : (U₁.append U₂).trees.length = U₁.trees.length + U₂.trees.length := by
      simp [append]
    rcases he with he1 | ⟨e', he', rfl⟩
    · have hb := hb1 s e he1
      cases e with
      | head k => simp only [hlen]; omega
      | tail k idx =>
        rcases hb with ⟨hk, hidx⟩
        refine ⟨by omega, ?_⟩
        have htails : (U₁.append U₂).trees[k].tails = U₁.trees[k].tails := by
          simp [append, List.getElem_append_left hk]
        simpa [htails] using hidx
    · have hb := hb2 s e' he'
      cases e' with
      | head k => simp only [WTreeEndpoint.shift, hlen]; omega
      | tail k idx =>
        rcases hb with ⟨hk, hidx⟩
        have hk' : U₁.trees.length + k < (U₁.append U₂).trees.length := by omega
        refine ⟨hk', ?_⟩
        have hget : (U₁.append U₂).trees[U₁.trees.length + k] = U₂.trees[k] := by
          simp [append]
        have htails : (U₁.append U₂).trees[U₁.trees.length + k].tails = U₂.trees[k].tails :=
          congrArg ImmersedWTree.tails hget
        simpa [htails] using hidx

/-- Vertical stacking of valid unions multiplies their homotopy surgeries. -/
theorem append_homotopySurgery {n : ℕ} {U₁ U₂ : WTreeUnion n} (h₁ : U₁.Valid) (h₂ : U₂.Valid) :
    (U₁.append U₂).homotopySurgery = U₁.homotopySurgery * U₂.homotopySurgery := by
  let φ := artinRep n U₁.homotopySurgery
  let env : ℕ → ℕ → ReducedFreeGroup n := fun m j ↦
    if m < U₁.trees.length then fixedEnv U₁ m j else φ (fixedEnv U₂ (m - U₁.trees.length) j)
  have heval1 : ∀ r < U₁.trees.length,
      evalTreeAt (U₁.append U₂) env r = evalTreeAt U₁ (fixedEnv U₁) r := by
    intro r hr
    simp only [evalTreeAt, append, List.getElem?_append_left hr, env, hr, ↓reduceIte]
  have heval2 : ∀ r, evalTreeAt (U₁.append U₂) env (U₁.trees.length + r) =
      φ (evalTreeAt U₂ (fixedEnv U₂) r) := by
    intro r
    have hge : ¬ U₁.trees.length + r < U₁.trees.length := by omega
    simp only [evalTreeAt, append, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
    cases U₂.trees[r]? with
    | none => simp
    | some T =>
      dsimp only
      change evalTree T (env (U₁.trees.length + r)) = φ.toMonoidHom (evalTree T (fixedEnv U₂ r))
      rw [map_evalTree]
      congr 1
      funext j
      simp [env, hge]
  have hbot1 : ∀ (l : List WTreeEndpoint) (acc : ReducedFreeGroup n),
      (∀ e ∈ l, e.treeIdx < U₁.trees.length) →
      strandBotAcc (U₁.append U₂) env acc l = strandBotAcc U₁ (fixedEnv U₁) acc l := by
    intro l acc hl
    induction l generalizing acc with
    | nil => rfl
    | cons e rest ih =>
      have hm := hl e List.mem_cons_self
      have hrest := fun x hx ↦ hl x (List.mem_cons_of_mem e hx)
      cases e with
      | head r =>
        simp only [strandBotAcc, heval1 r hm]
        exact ih _ hrest
      | tail _ _ => exact ih acc hrest
  have htail1 : ∀ k idx (hk : k < U₁.trees.length) (l : List WTreeEndpoint)
      (acc : ReducedFreeGroup n),
      (∀ e ∈ l, e.treeIdx < U₁.trees.length) →
      strandTailAcc? (U₁.append U₂) env k idx acc l =
        strandTailAcc? U₁ (fixedEnv U₁) k idx acc l := by
    intro k idx hk l acc hl
    induction l generalizing acc with
    | nil => rfl
    | cons e rest ih =>
      have hm := hl e List.mem_cons_self
      have hrest := fun x hx ↦ hl x (List.mem_cons_of_mem e hx)
      cases e with
      | head r => simp only [strandTailAcc?, heval1 r hm]; exact ih _ hrest
      | tail r j =>
        simp only [strandTailAcc?]
        split_ifs <;> [rfl; exact ih acc hrest]
  have htail1_none : ∀ k idx (hk : U₁.trees.length ≤ k) (l : List WTreeEndpoint)
      (acc : ReducedFreeGroup n),
      (∀ e ∈ l, e.treeIdx < U₁.trees.length) →
      strandTailAcc? (U₁.append U₂) env k idx acc l = none := by
    intro k idx hk l acc hl
    induction l generalizing acc with
    | nil => rfl
    | cons e rest ih =>
      have hm := hl e List.mem_cons_self
      have hrest := fun x hx ↦ hl x (List.mem_cons_of_mem e hx)
      cases e with
      | head r => exact ih _ hrest
      | tail r j =>
        simp only [strandTailAcc?]
        split_ifs with heq
        · simp only [WTreeEndpoint.treeIdx] at hm; omega
        · exact ih acc hrest
  have hbot2 : ∀ (l : List WTreeEndpoint) (acc : ReducedFreeGroup n),
      strandBotAcc (U₁.append U₂) env (φ acc) (l.map (WTreeEndpoint.shift U₁.trees.length)) =
        φ (strandBotAcc U₂ (fixedEnv U₂) acc l) := by
    intro l acc
    induction l generalizing acc with
    | nil => rfl
    | cons e rest ih =>
      cases e with
      | head r =>
        simp only [List.map_cons, WTreeEndpoint.shift, strandBotAcc, heval2 r]
        have heq : (φ (evalTreeAt U₂ (fixedEnv U₂) r))⁻¹ * φ acc *
            φ (evalTreeAt U₂ (fixedEnv U₂) r) =
            φ ((evalTreeAt U₂ (fixedEnv U₂) r)⁻¹ * acc * evalTreeAt U₂ (fixedEnv U₂) r) := by
          simp [map_mul, map_inv]
        rw [heq]
        exact ih _
      | tail r j => exact ih acc
  have htail2 : ∀ k idx (l : List WTreeEndpoint) (acc : ReducedFreeGroup n),
      strandTailAcc? (U₁.append U₂) env (U₁.trees.length + k) idx (φ acc)
          (l.map (WTreeEndpoint.shift U₁.trees.length)) =
        (strandTailAcc? U₂ (fixedEnv U₂) k idx acc l).map φ := by
    intro k idx l acc
    induction l generalizing acc with
    | nil => rfl
    | cons e rest ih =>
      cases e with
      | head r =>
        simp only [List.map_cons, WTreeEndpoint.shift, strandTailAcc?, heval2 r]
        have heq : (φ (evalTreeAt U₂ (fixedEnv U₂) r))⁻¹ * φ acc *
            φ (evalTreeAt U₂ (fixedEnv U₂) r) =
            φ ((evalTreeAt U₂ (fixedEnv U₂) r)⁻¹ * acc * evalTreeAt U₂ (fixedEnv U₂) r) := by
          simp [map_mul, map_inv]
        rw [heq]
        exact ih _
      | tail r j =>
        simp only [List.map_cons, WTreeEndpoint.shift, strandTailAcc?]
        by_cases heq : r = k ∧ j = idx
        · simp [heq]
        · simp [heq, ih]
  have hbound1 : ∀ s e, e ∈ U₁.strands s → e.treeIdx < U₁.trees.length := by
    intro s e he
    have hb := h₁.2.2 s e he
    cases e with
    | head r => exact hb
    | tail r _ => exact hb.1
  have hfixed : unionStep (U₁.append U₂) env = env := by
    funext k idx
    by_cases hk1 : k < U₁.trees.length
    · have htail_eq :
          (unionStep (U₁.append U₂) env k idx) = unionStep U₁ (fixedEnv U₁) k idx := by
        simp only [unionStep, append, List.getElem?_append_left hk1]
        cases hT : U₁.trees[k]? with
        | none => rfl
        | some T =>
          dsimp only
          split_ifs with hidx
          · change (strandTailAcc? (U₁.append U₂) env k idx (of (T.tailAt idx))
                ((U₁.strands (T.tailAt idx)) ++
                  (U₂.strands (T.tailAt idx)).map (WTreeEndpoint.shift U₁.trees.length))).getD
                (of (T.tailAt idx)) =
              (strandTailAcc? U₁ (fixedEnv U₁) k idx (of (T.tailAt idx))
                (U₁.strands (T.tailAt idx))).getD (of (T.tailAt idx))
            rw [strandTailAcc?_append, htail1 k idx hk1 (U₁.strands (T.tailAt idx))
              (of (T.tailAt idx)) (hbound1 _)]
            cases hst : strandTailAcc? U₁ (fixedEnv U₁) k idx (of (T.tailAt idx))
                (U₁.strands (T.tailAt idx)) with
            | some res => rfl
            | none =>
              have hnone : ∀ (l : List WTreeEndpoint) (acc : ReducedFreeGroup n),
                  strandTailAcc? (U₁.append U₂) env k idx acc
                    (l.map (WTreeEndpoint.shift U₁.trees.length)) = none := by
                intro l acc
                induction l generalizing acc with
                | nil => rfl
                | cons e rest ih =>
                  cases e with
                  | head _ => exact ih _
                  | tail r _ =>
                    simp only [List.map_cons, WTreeEndpoint.shift, strandTailAcc?]
                    split_ifs with heq
                    · omega
                    · exact ih acc
              simp [hnone]
          · rfl
      rw [htail_eq, unionStep_fixedEnv]
      simp [env, hk1]
    · have hge : U₁.trees.length ≤ k := by omega
      have hdiff : U₁.trees.length + (k - U₁.trees.length) = k := by omega
      have htail_eq :
          unionStep (U₁.append U₂) env k idx =
            φ (unionStep U₂ (fixedEnv U₂) (k - U₁.trees.length) idx) := by
        simp only [unionStep, append, List.getElem?_append_right hge]
        cases hT : U₂.trees[k - U₁.trees.length]? with
        | none => simp
        | some T =>
          dsimp only
          split_ifs with hidx
          · have hk2 : k - U₁.trees.length < U₂.trees.length :=
              List.getElem?_eq_some_iff.mp hT |>.1
            have hTeq : T = U₂.trees[k - U₁.trees.length] :=
              Option.some.inj ((List.getElem?_eq_getElem hk2).symm.trans hT) |>.symm
            set s := T.tailAt idx
            have hidx' : idx < U₂.trees[k - U₁.trees.length].tails.length := hTeq ▸ hidx
            have hs_eq : s = U₂.trees[k - U₁.trees.length].tails[idx] := by
              simp [s, ImmersedWTree.tailAt_eq, hTeq, List.getElem?_eq_getElem hidx']
            have hcnt : (U₂.strands s).count (.tail (k - U₁.trees.length) idx) = 1 := by
              rw [h₂.2.1 (k - U₁.trees.length) hk2 idx hidx' s, hs_eq]; simp
            have hmem : WTreeEndpoint.tail (k - U₁.trees.length) idx ∈ U₂.strands s :=
              List.count_pos_iff.mp (by omega)
            have hisSome : ∀ (l : List WTreeEndpoint) (acc : ReducedFreeGroup n),
                WTreeEndpoint.tail (k - U₁.trees.length) idx ∈ l →
                ∃ v, strandTailAcc? U₂ (fixedEnv U₂) (k - U₁.trees.length) idx acc l = some v := by
              intro l acc hl
              induction l generalizing acc with
              | nil => cases hl
              | cons e rest ih =>
                cases e with
                | head r =>
                  simp only [strandTailAcc?]
                  exact ih _ (by simpa using hl)
                | tail r j =>
                  simp only [strandTailAcc?]
                  split_ifs with heq
                  · exact ⟨acc, rfl⟩
                  · refine ih acc ?_
                    rcases List.mem_cons.mp hl with hhd | htl
                    · exfalso; apply heq
                      cases hhd; exact ⟨rfl, rfl⟩
                    · exact htl
            obtain ⟨val, hval⟩ := hisSome (U₂.strands s) (of s) hmem
            change (strandTailAcc? (U₁.append U₂) env k idx (of s)
                ((U₁.strands s) ++
                  (U₂.strands s).map (WTreeEndpoint.shift U₁.trees.length))).getD (of s) =
              φ ((strandTailAcc? U₂ (fixedEnv U₂) (k - U₁.trees.length) idx (of s)
                (U₂.strands s)).getD (of s))
            rw [strandTailAcc?_append, htail1_none k idx hge (U₁.strands s) (of s) (hbound1 s)]
            dsimp only
            have hbot_eq : strandBotAcc (U₁.append U₂) env (of s) (U₁.strands s) = φ (of s) := by
              rw [hbot1 (U₁.strands s) (of s) (hbound1 s), ← artinRep_homotopySurgery]
            have hgetD : (strandTailAcc? U₂ (fixedEnv U₂) (k - U₁.trees.length) idx (of s)
                (U₂.strands s)).getD (of s) = val := by simp [hval]
            rw [hbot_eq, hgetD]
            conv_lhs => rw [← hdiff, htail2, hval]
            simp
          · simp
      rw [htail_eq, unionStep_fixedEnv]
      simp [env, hk1]
  have henv_eq : fixedEnv (U₁.append U₂) = env := (eq_fixedEnv_of_unionStep_eq hfixed).symm
  refine (eq_homotopySurgery_of_artinRep fun s ↦ ?_).symm
  rw [henv_eq, map_mul, MulAut.mul_apply, artinRep_homotopySurgery]
  change _ = strandBotAcc (U₁.append U₂) env (of s)
    ((U₁.strands s) ++ (U₂.strands s).map (WTreeEndpoint.shift U₁.trees.length))
  rw [strandBotAcc_append, hbot1 (U₁.strands s) (of s) (hbound1 s),
    ← artinRep_homotopySurgery U₁ s, hbot2]

/-- Replaces tree `k` in `U` with `T'`, leaving `U.strands` unchanged. -/
def replaceTreeAt {n : ℕ} (U : WTreeUnion n) (k : ℕ) (T' : ImmersedWTree n) : WTreeUnion n where
  trees := U.trees.set k T'
  strands := U.strands

theorem replaceTreeAt_trees {n : ℕ} (U : WTreeUnion n) (k : ℕ) (T' : ImmersedWTree n) :
    (U.replaceTreeAt k T').trees = U.trees.set k T' := by rfl
theorem replaceTreeAt_strands {n : ℕ} (U : WTreeUnion n) (k : ℕ) (T' : ImmersedWTree n) :
    (U.replaceTreeAt k T').strands = U.strands := by rfl

theorem valid_replaceTreeAt {n : ℕ} {U : WTreeUnion n} (hU : U.Valid) {k : ℕ}
    (hk : k < U.trees.length) {T' : ImmersedWTree n}
    (hh : T'.head = U.trees[k].head) (ht : T'.tails = U.trees[k].tails) :
    (U.replaceTreeAt k T').Valid := by
  rcases hU with ⟨hhU, htU, hbU⟩
  refine ⟨?_, ?_, ?_⟩
  · intro m hm s
    have hm' : m < U.trees.length := by simpa [replaceTreeAt] using hm
    by_cases hmk : m = k
    · subst hmk
      have hget : (U.replaceTreeAt m T').trees[m] = T' := by simp [replaceTreeAt]
      have hhead : (U.replaceTreeAt m T').trees[m].head = U.trees[m].head := by
        rw [hget, hh]
      change (U.strands s).count (.head m) = _
      rw [hhead]; exact hhU m hm' s
    · have hget : (U.replaceTreeAt k T').trees[m] = U.trees[m] := by
        simp [replaceTreeAt, Ne.symm hmk]
      have hhead : (U.replaceTreeAt k T').trees[m].head = U.trees[m].head :=
        congrArg ImmersedWTree.head hget
      change (U.strands s).count (.head m) = _
      rw [hhead]; exact hhU m hm' s
  · intro m hm idx hidx s
    have hm' : m < U.trees.length := by simpa [replaceTreeAt] using hm
    by_cases hmk : m = k
    · subst hmk
      have hget : (U.replaceTreeAt m T').trees[m] = T' := by simp [replaceTreeAt]
      have htails : (U.replaceTreeAt m T').trees[m].tails = U.trees[m].tails := by
        rw [hget, ht]
      have hidx' : idx < U.trees[m].tails.length := by simpa [htails] using hidx
      change (U.strands s).count (.tail m idx) = _
      simp only [htails]; exact htU m hm' idx hidx' s
    · have hget : (U.replaceTreeAt k T').trees[m] = U.trees[m] := by
        simp [replaceTreeAt, Ne.symm hmk]
      have htails : (U.replaceTreeAt k T').trees[m].tails = U.trees[m].tails :=
        congrArg ImmersedWTree.tails hget
      have hidx' : idx < U.trees[m].tails.length := by simpa [htails] using hidx
      change (U.strands s).count (.tail m idx) = _
      simp only [htails]; exact htU m hm' idx hidx' s
  · intro s e he
    have hb := hbU s e he
    cases e with
    | head m => simpa [replaceTreeAt] using hb
    | tail m idx =>
      rcases hb with ⟨hm, hidx⟩
      have hm_rep : m < (U.replaceTreeAt k T').trees.length := by
        simpa [replaceTreeAt] using hm
      refine ⟨hm_rep, ?_⟩
      by_cases hmk : m = k
      · subst hmk
        have hget : (U.replaceTreeAt m T').trees[m] = T' := by simp [replaceTreeAt]
        have htails : (U.replaceTreeAt m T').trees[m].tails = U.trees[m].tails := by
          rw [hget, ht]
        simpa [htails] using hidx
      · have hget : (U.replaceTreeAt k T').trees[m] = U.trees[m] := by
          simp [replaceTreeAt, Ne.symm hmk]
        have htails : (U.replaceTreeAt k T').trees[m].tails = U.trees[m].tails :=
          congrArg ImmersedWTree.tails hget
        simpa [htails] using hidx

theorem homotopySurgery_replaceTreeAt {n : ℕ} {U : WTreeUnion n} {k : ℕ}
    (hk : k < U.trees.length) {T' : ImmersedWTree n}
    (hh : T'.head = U.trees[k].head) (ht : T'.tails = U.trees[k].tails)
    (heval : ∀ env, evalTree T' env = evalTree U.trees[k] env) :
    (U.replaceTreeAt k T').homotopySurgery = U.homotopySurgery := by
  have hevalAt : ∀ env m, evalTreeAt (U.replaceTreeAt k T') env m = evalTreeAt U env m := by
    intro env m
    simp only [evalTreeAt, replaceTreeAt]
    by_cases hmk : m = k
    · subst hmk; simp [hk, heval]
    · simp [List.getElem?_set_ne (Ne.symm hmk)]
  have hstep : unionStep (U.replaceTreeAt k T') = unionStep U := by
    funext env m idx
    have hbot : ∀ l acc,
        strandTailAcc? (U.replaceTreeAt k T') env m idx acc l =
          strandTailAcc? U env m idx acc l := by
      intro l acc
      induction l generalizing acc with
      | nil => rfl
      | cons e rest ih =>
        cases e with
        | head r => simp only [strandTailAcc?, hevalAt env r]; exact ih _
        | tail r j =>
          simp only [strandTailAcc?]
          split_ifs <;> [rfl; exact ih acc]
    simp only [unionStep, replaceTreeAt]
    by_cases hmk : m = k
    · subst hmk
      have htailAt : T'.tailAt idx = U.trees[m].tailAt idx := by
        simp [ImmersedWTree.tailAt_eq, hh, ht]
      simp only [List.getElem?_set, hk, ↓reduceIte, List.getElem?_eq_getElem hk, ht, htailAt]
      split_ifs
      · change (strandTailAcc? (U.replaceTreeAt m T') env m idx (of (U.trees[m].tailAt idx))
            (U.strands (U.trees[m].tailAt idx))).getD (of (U.trees[m].tailAt idx)) =
          (strandTailAcc? U env m idx (of (U.trees[m].tailAt idx))
            (U.strands (U.trees[m].tailAt idx))).getD (of (U.trees[m].tailAt idx))
        exact congrArg (fun x ↦ Option.getD x (of (U.trees[m].tailAt idx))) (hbot _ _)
      · rfl
    · simp only [List.getElem?_set_ne (Ne.symm hmk)]
      cases hT : U.trees[m]? with
      | none => rfl
      | some T =>
        dsimp only
        split_ifs
        · change (strandTailAcc? (U.replaceTreeAt k T') env m idx (of (T.tailAt idx))
              (U.strands (T.tailAt idx))).getD (of (T.tailAt idx)) =
            (strandTailAcc? U env m idx (of (T.tailAt idx))
              (U.strands (T.tailAt idx))).getD (of (T.tailAt idx))
          exact congrArg (fun x ↦ Option.getD x (of (T.tailAt idx))) (hbot _ _)
        · rfl
  have hfixed : fixedEnv (U.replaceTreeAt k T') = fixedEnv U := by
    simp [fixedEnv, hstep]
  apply homotopySurgery_eq_of_strandBotAcc_eq
  intro s
  rw [hfixed]
  exact strandBotAcc_congr (fun m ↦ hevalAt (fixedEnv U) m) (U.strands s) (of s)

/-- Reverses the head attachment side of tree `k` in `U` (inserting a compensating twist). -/
def reverseHeadAt {n : ℕ} (U : WTreeUnion n) (k : ℕ) : WTreeUnion n :=
  match U.trees[k]? with
  | some T => U.replaceTreeAt k T.reverseHead
  | none => U

/-- Head reversal of tree `k` preserves `Valid`. -/
theorem valid_reverseHeadAt {n : ℕ} {U : WTreeUnion n} (hU : U.Valid) {k : ℕ}
    (hk : k < U.trees.length) : (U.reverseHeadAt k).Valid := by
  simp only [reverseHeadAt, List.getElem?_eq_getElem hk]
  exact valid_replaceTreeAt hU hk (by simp) (ImmersedWTree.tails_reverseHead U.trees[k])

private lemma evalBranch_toWTreeBranch_neg {n : ℕ} (env : ℕ → ReducedFreeGroup n)
    (offset : ℕ) (b : ImmersedWTreeBranch n) :
    evalBranch env offset (b.toWTreeBranch 1 true) =
      (evalBranch env offset (b.toWTreeBranch 1 false))⁻¹ := by
  induction b generalizing offset with
  | leaf tail side twists =>
    simp only [ImmersedWTreeBranch.toWTreeBranch_leaf, evalBranch]
    have hmod : (twists + 1) % 2 = 0 ↔ twists % 2 ≠ 0 := by omega
    by_cases h : twists % 2 = 0
    · have h1 : ¬ (twists + 1) % 2 = 0 := fun hc ↦ hmod.mp hc h
      simp [h, h1]
    · have h1 : (twists + 1) % 2 = 0 := hmod.mpr h
      simp [h, h1]
  | branch l r twists _ _ =>
    simp only [ImmersedWTreeBranch.toWTreeBranch_branch, evalBranch]
    have hmod : (twists + 1) % 2 = 0 ↔ twists % 2 ≠ 0 := by omega
    by_cases h : twists % 2 = 0
    · have h1 : ¬ (twists + 1) % 2 = 0 := fun hc ↦ hmod.mp hc h
      simp [h, h1]
    · have h1 : (twists + 1) % 2 = 0 := hmod.mpr h
      simp [h, h1]
  | twist sub ih =>
    simp only [ImmersedWTreeBranch.toWTreeBranch_twist, Bool.not_true, Bool.not_false]
    rw [ih offset, inv_inv]
  | virtConj σ sub ih =>
    simp only [ImmersedWTreeBranch.toWTreeBranch_virtConj]
    have hto : ∀ neg (offset' : ℕ), evalBranch env offset' (sub.toWTreeBranch (1 * σ) neg) =
        if neg then (evalBranch env offset' (sub.toWTreeBranch σ false))⁻¹
        else evalBranch env offset' (sub.toWTreeBranch σ false) := by
      clear ih
      intro neg offset'
      induction sub generalizing σ neg offset' with
      | leaf tail side twists =>
        simp only [ImmersedWTreeBranch.toWTreeBranch_leaf, evalBranch]
        cases neg
        · simp
        · have hmod : (twists + 1) % 2 = 0 ↔ twists % 2 ≠ 0 := by omega
          by_cases h : twists % 2 = 0
          · have h1 : ¬ (twists + 1) % 2 = 0 := fun hc ↦ hmod.mp hc h
            simp [h, h1]
          · have h1 : (twists + 1) % 2 = 0 := hmod.mpr h
            simp [h, h1]
      | branch l r twists _ _ =>
        simp only [ImmersedWTreeBranch.toWTreeBranch_branch, evalBranch]
        cases neg
        · simp
        · have hmod : (twists + 1) % 2 = 0 ↔ twists % 2 ≠ 0 := by omega
          by_cases h : twists % 2 = 0
          · have h1 : ¬ (twists + 1) % 2 = 0 := fun hc ↦ hmod.mp hc h
            simp [h, h1]
          · have h1 : (twists + 1) % 2 = 0 := hmod.mpr h
            simp [h, h1]
      | twist s ihs =>
        simp only [ImmersedWTreeBranch.toWTreeBranch_twist]
        cases neg
        · simp [one_mul]
        · have ht := ihs σ true offset'
          simp only [one_mul, Bool.not_true, Bool.not_false, ↓reduceIte] at ht ⊢
          rw [ht, inv_inv]
      | virtConj τ s ihs =>
        simp only [ImmersedWTreeBranch.toWTreeBranch_virtConj, mul_assoc]
        exact ihs (σ * τ) neg offset'
    simpa using hto true offset

/-- Head reversal of tree `k` preserves `homotopySurgery`. -/
theorem homotopySurgery_reverseHeadAt {n : ℕ} {U : WTreeUnion n} {k : ℕ}
    (hk : k < U.trees.length) :
    (U.reverseHeadAt k).homotopySurgery = U.homotopySurgery := by
  simp only [reverseHeadAt, List.getElem?_eq_getElem hk]
  refine homotopySurgery_replaceTreeAt hk (by simp) (ImmersedWTree.tails_reverseHead U.trees[k])
    fun env ↦ ?_
  cases h : U.trees[k].headSide with
  | left =>
    simp [evalTree, h, evalBranch_toWTreeBranch_neg]
  | right =>
    simp [evalTree, h, evalBranch_toWTreeBranch_neg]

/-- Flips the attachment side of a single chosen tail `idx` of tree `k` in `U`. -/
def flipTailAt {n : ℕ} (U : WTreeUnion n) (k idx : ℕ) : WTreeUnion n :=
  match U.trees[k]? with
  | some T => U.replaceTreeAt k (T.flipTailAt idx)
  | none => U

/-- Single-tail reversal preserves `Valid`. -/
theorem valid_flipTailAt {n : ℕ} {U : WTreeUnion n} (hU : U.Valid) {k : ℕ}
    (hk : k < U.trees.length) (idx : ℕ) : (U.flipTailAt k idx).Valid := by
  simp only [flipTailAt, List.getElem?_eq_getElem hk]
  exact valid_replaceTreeAt hU hk (by simp) (ImmersedWTree.tails_flipTailAt idx U.trees[k])

private lemma evalBranch_toWTreeBranch_flipTailAt {n : ℕ} (env : ℕ → ReducedFreeGroup n)
    (π : Equiv.Perm (Fin n)) (neg : Bool) (offset idx : ℕ) (b : ImmersedWTreeBranch n) :
    evalBranch env offset ((b.flipTailAt idx).toWTreeBranch π neg) =
      evalBranch env offset (b.toWTreeBranch π neg) := by
  induction b generalizing π neg offset idx with
  | leaf tail side twists =>
    cases idx <;> simp [evalBranch]
  | branch l r twists ihl ihr =>
    simp only [ImmersedWTreeBranch.flipTailAt_branch]
    split_ifs with hlt
    · simp only [ImmersedWTreeBranch.toWTreeBranch_branch, evalBranch, ihl,
        ImmersedWTreeBranch.toWTreeBranch_flipTailAt_tails]
    · simp only [ImmersedWTreeBranch.toWTreeBranch_branch, evalBranch, ihr]
  | twist sub ih =>
    simpa using ih π (!neg) offset idx
  | virtConj σ sub ih =>
    simpa using ih (π * σ) neg offset idx

/-- Single-tail reversal of tree `k` at tail `idx` preserves `homotopySurgery`. -/
theorem homotopySurgery_flipTailAt {n : ℕ} {U : WTreeUnion n} {k : ℕ}
    (hk : k < U.trees.length) (idx : ℕ) :
    (U.flipTailAt k idx).homotopySurgery = U.homotopySurgery := by
  simp only [flipTailAt, List.getElem?_eq_getElem hk]
  refine homotopySurgery_replaceTreeAt hk (by simp)
    (ImmersedWTree.tails_flipTailAt idx U.trees[k]) fun env ↦ ?_
  cases h : U.trees[k].headSide <;>
    simp [evalTree, h, evalBranch_toWTreeBranch_flipTailAt]

private lemma arrowIso_toWTreeBranch_tails {n : ℕ} {b₁ b₂ : ImmersedWTreeBranch n}
    (h : b₁.ArrowIso b₂) :
    ∀ π neg, (b₁.toWTreeBranch π neg).tails = (b₂.toWTreeBranch π neg).tails := by
  induction h with
  | refl _ => intro _ _; rfl
  | symm _ ih => intro π neg; exact (ih π neg).symm
  | trans _ _ ih₁ ih₂ => intro π neg; exact (ih₁ π neg).trans (ih₂ π neg)
  | leaf_twist_cancel _ _ _ => intro _ _; simp
  | branch_twist_cancel _ _ _ => intro _ _; simp
  | twist_cancel _ => intro π neg; simp
  | branch_congr _ _ _ ihl ihr => intro π neg; simp [ihl π false, ihr π false]
  | twist_congr _ ih =>
    intro π neg
    simp only [ImmersedWTreeBranch.toWTreeBranch_twist]
    exact ih π (!neg)
  | virtConj_congr σ _ ih =>
    intro π neg
    simp only [ImmersedWTreeBranch.toWTreeBranch_virtConj]
    exact ih (π * σ) neg
  | virtConj_one _ => intro π neg; simp
  | virtConj_mul _ _ _ => intro π neg; simp [mul_assoc]
  | tail_slide_virt _ _ _ _ => intro π neg; simp
  | twist_slide_virt _ _ => intro π neg; simp
  | branch_slide_virt _ _ _ _ => intro π neg; simp

private lemma evalBranch_eq_of_arrowIso {n : ℕ} (env : ℕ → ReducedFreeGroup n)
    {b₁ b₂ : ImmersedWTreeBranch n} (h : b₁.ArrowIso b₂) :
    ∀ π neg offset,
      evalBranch env offset (b₁.toWTreeBranch π neg) =
        evalBranch env offset (b₂.toWTreeBranch π neg) := by
  induction h with
  | refl _ => intro _ _ _; rfl
  | symm _ ih => intro π neg offset; exact (ih π neg offset).symm
  | trans _ _ ih₁ ih₂ => intro π neg offset; exact (ih₁ π neg offset).trans (ih₂ π neg offset)
  | leaf_twist_cancel tail side twists =>
    intro π neg offset
    simp only [ImmersedWTreeBranch.toWTreeBranch_leaf, evalBranch]
    cases neg
    · have hmod : (twists + 2) % 2 = twists % 2 := by omega
      simp [hmod]
    · have hmod : (twists + 2 + 1) % 2 = (twists + 1) % 2 := by omega
      simp [hmod]
  | branch_twist_cancel l r twists =>
    intro π neg offset
    simp only [ImmersedWTreeBranch.toWTreeBranch_branch, evalBranch]
    cases neg
    · have hmod : (twists + 2) % 2 = twists % 2 := by omega
      simp [hmod]
    · have hmod : (twists + 2 + 1) % 2 = (twists + 1) % 2 := by omega
      simp [hmod]
  | twist_cancel b => intro π neg offset; simp
  | branch_congr twists h₁ h₂ ihl ihr =>
    intro π neg offset
    simp only [ImmersedWTreeBranch.toWTreeBranch_branch, evalBranch, ihl π false offset,
      arrowIso_toWTreeBranch_tails h₁ π false, ihr π false _]
  | twist_congr _ ih =>
    intro π neg offset
    simp only [ImmersedWTreeBranch.toWTreeBranch_twist]
    exact ih π (!neg) offset
  | virtConj_congr σ _ ih =>
    intro π neg offset
    simp only [ImmersedWTreeBranch.toWTreeBranch_virtConj]
    exact ih (π * σ) neg offset
  | virtConj_one b => intro π neg offset; simp
  | virtConj_mul π₁ π₂ b => intro π neg offset; simp [mul_assoc]
  | tail_slide_virt π tail side twists => intro σ neg offset; simp
  | twist_slide_virt π b => intro σ neg offset; simp
  | branch_slide_virt π l r twists => intro σ neg offset; simp

private lemma arrowIso_head_eq {n : ℕ} {T₁ T₂ : ImmersedWTree n} (h : T₁.ArrowIso T₂) :
    T₁.head = T₂.head := by
  cases h; rfl

private lemma arrowIso_tails_eq {n : ℕ} {T₁ T₂ : ImmersedWTree n} (h : T₁.ArrowIso T₂) :
    T₁.tails = T₂.tails := by
  cases h with
  | body head headSide hb =>
    simpa [ImmersedWTree.tails_eq_toWTree, WTree.tails_def] using
      arrowIso_toWTreeBranch_tails hb 1 false

private lemma arrowIso_evalTree_eq {n : ℕ} {T₁ T₂ : ImmersedWTree n} (h : T₁.ArrowIso T₂)
    (env : ℕ → ReducedFreeGroup n) : evalTree T₁ env = evalTree T₂ env := by
  cases h with
  | body head headSide hb =>
    cases headSide <;>
      simp [evalTree, evalBranch_eq_of_arrowIso env hb 1 false 0]

/-- Arrow isotopy on tree `k` in `U` preserves `Valid`. -/
theorem valid_arrowIsoAt {n : ℕ} {U : WTreeUnion n} (hU : U.Valid) {k : ℕ}
    (hk : k < U.trees.length) {T' : ImmersedWTree n} (h : U.trees[k].ArrowIso T') :
    (U.replaceTreeAt k T').Valid :=
  valid_replaceTreeAt hU hk (arrowIso_head_eq h).symm (arrowIso_tails_eq h).symm

/-- Arrow isotopy on tree `k` in `U` preserves `homotopySurgery` in `HomotopyWeldedBraidGroup n`.
-/
theorem homotopySurgery_arrowIsoAt {n : ℕ} {U : WTreeUnion n} {k : ℕ}
    (hk : k < U.trees.length) {T' : ImmersedWTree n} (h : U.trees[k].ArrowIso T') :
    (U.replaceTreeAt k T').homotopySurgery = U.homotopySurgery :=
  homotopySurgery_replaceTreeAt hk (arrowIso_head_eq h).symm (arrowIso_tails_eq h).symm
    fun env ↦ (arrowIso_evalTree_eq h env).symm

end WTreeUnion

end CompatibilityAndSingleTree

end HomotopyWeldedBraidGroup

end Papers.arxiv_2405_04422
