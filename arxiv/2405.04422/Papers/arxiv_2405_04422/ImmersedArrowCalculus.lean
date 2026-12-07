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

public import PaperLib.GroupTheory.HomotopyBraid.ArrowCalculus

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.NoncommRing

/-!
# Immersed $w$-Trees, Welded Surgery in $WB_n$, and Local Homotopy Arrow Calculus

This module develops the immersed $w$-tree and strand-ordered arrow-calculus layer needed to
formalize Section 1.2 of Graff's paper (`Homotopybraidtorsion.tex`, Definitions 1.4–1.7 and
Lemmas 1.6, 1.8, 1.9) with full 1-to-1 mathematical faithfulness:

1. **Welded surgery in `WeldedBraidGroup n` ($WB_n$)**:
   `weldedLeafSurgery` genuinely uses the tail `AttachSide` via the virtual detour
   `ofPerm n (Equiv.swap head tail)` in `WeldedBraidGroup n`; `ImmersedWTreeBranch` and
   `ImmersedWTree` support twists and virtual-crossing conjugations `virtConj π`, and
   `WeldedWTreeDiagram` models a $w$-tree inside a welded braid diagram.
2. **Arrow isotopy (Definition 1.5, Lemma 1.6)**:
   `ImmersedWTreeBranch.ArrowIso` and `WeldedWTreeDiagram.ArrowIso` include involutive twist
   cancellation, virtual Reidemeister moves, and all four local crossing-slide moves (head, tail,
   twist, and trivalent vertex sliding across a virtual crossing), proved invariant up to welded
   isotopy in `WeldedBraidGroup n` and hence up to welded link-homotopy in
   `HomotopyWeldedBraidGroup n`.
3. **Single-endpoint reversals and repeated vanishing (Lemmas 1.8, 1.9)**:
   `ImmersedWTree.reverseHead` and single-tail reversal `ImmersedWTree.flipTailAt idx` hold up to
   welded isotopy in `WeldedBraidGroup n` (and welded link-homotopy), while repeated trees vanish
   under `HomotopyWeldedBraidGroup.mk n`.
4. **Basis-conjugating surjectivity and Magnus fixed-point tools**:
   `exists_pure_artinRep_eq_conj` proves surjectivity of `artinRep n` onto basis-conjugating
   automorphisms of `ReducedFreeGroup n` via reduced Magnus filtration sweeps (`HasMinLen`,
   `magDelta`), providing the algebraic engine for `WTreeUnion.lean` (strand-ordered $w$-tree
   unions and local endpoint exchanges with no global strand-disjointness restrictions).
-/

public section

namespace Papers.arxiv_2405_04422

namespace HomotopyWeldedBraidGroup

open _root_.HomotopyWeldedBraidGroup

/-! ### 1. Welded Surgery on Immersed $w$-Trees in $WB_n$ -/

section WeldedSurgery

/-- Elementary surgery in `_root_.WeldedBraidGroup n` for a single $w$-arrow leaf from `tail`
(attaching on `side`) to `head` with `twists` twists. When `side = .right`, the arrow takes a
virtual detour around `tail` via `Equiv.swap head tail`. -/
noncomputable def weldedLeafSurgery {n : ℕ} (head tail : Fin n) (side : AttachSide) (twists : ℕ) :
    _root_.WeldedBraidGroup n :=
  if h : head = tail then 1
  else
    let base := match side with
      | .left => _root_.WeldedBraidGroup.chi head tail h
      | .right =>
          _root_.WeldedBraidGroup.ofPerm n (Equiv.swap head tail) *
            _root_.WeldedBraidGroup.chi tail head (Ne.symm h) *
            (_root_.WeldedBraidGroup.ofPerm n (Equiv.swap head tail))⁻¹
    if twists % 2 = 0 then base else base⁻¹

/-- Tail reversal on a single leaf: flipping `side` preserves `weldedLeafSurgery` in
`_root_.WeldedBraidGroup n` via the virtual-crossing conjugation relation. -/
theorem weldedLeafSurgery_flip_side {n : ℕ} (head tail : Fin n) (side : AttachSide)
    (twists : ℕ) :
    weldedLeafSurgery head tail side.flip twists = weldedLeafSurgery head tail side twists := by
  by_cases h : head = tail
  · simp [weldedLeafSurgery, h]
  · have hswap :
        _root_.WeldedBraidGroup.ofPerm n (Equiv.swap head tail) *
          _root_.WeldedBraidGroup.chi tail head (Ne.symm h) *
          (_root_.WeldedBraidGroup.ofPerm n (Equiv.swap head tail))⁻¹ =
        _root_.WeldedBraidGroup.chi head tail h := by
      rw [_root_.WeldedBraidGroup.ofPerm_mul_chi_mul_ofPerm_inv]
      simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
    cases side <;> simp [weldedLeafSurgery, h, hswap]

/-- Conjugating `weldedLeafSurgery` by `ofPerm n π` transports both `head` and `tail` by `π` in
`_root_.WeldedBraidGroup n`. -/
theorem ofPerm_conj_weldedLeafSurgery {n : ℕ} (π : Equiv.Perm (Fin n)) (head tail : Fin n)
    (side : AttachSide) (twists : ℕ) :
    _root_.WeldedBraidGroup.ofPerm n π * weldedLeafSurgery head tail side twists *
        (_root_.WeldedBraidGroup.ofPerm n π)⁻¹ =
      weldedLeafSurgery (π head) (π tail) side twists := by
  by_cases h : head = tail
  · subst h; simp [weldedLeafSurgery]
  · have hne : π head ≠ π tail := π.injective.ne h
    have hleft :
        _root_.WeldedBraidGroup.ofPerm n π * _root_.WeldedBraidGroup.chi head tail h *
            (_root_.WeldedBraidGroup.ofPerm n π)⁻¹ =
          _root_.WeldedBraidGroup.chi (π head) (π tail) hne :=
      _root_.WeldedBraidGroup.ofPerm_mul_chi_mul_ofPerm_inv π head tail h
    have hleft_inv :
        _root_.WeldedBraidGroup.ofPerm n π * (_root_.WeldedBraidGroup.chi head tail h)⁻¹ *
            (_root_.WeldedBraidGroup.ofPerm n π)⁻¹ =
          (_root_.WeldedBraidGroup.chi (π head) (π tail) hne)⁻¹ := by
      rw [← hleft]; group
    have hside_right : ∀ (a b : Fin n) (s : AttachSide),
        weldedLeafSurgery a b s twists = weldedLeafSurgery a b .left twists := by
      intro a b s; cases s
      · rfl
      · simpa using weldedLeafSurgery_flip_side a b .left twists
    rw [hside_right _ _ side, hside_right _ _ side]
    simp only [weldedLeafSurgery, h, hne, ↓reduceDIte]
    split_ifs <;> [exact hleft; exact hleft_inv]

/-- Projecting `weldedLeafSurgery` to `HomotopyWeldedBraidGroup n` recovers `(WTreeBranch.leaf
tail side twists).surgery head`. -/
theorem mk_weldedLeafSurgery {n : ℕ} (head tail : Fin n) (side : AttachSide) (twists : ℕ) :
    _root_.HomotopyWeldedBraidGroup.mk n (weldedLeafSurgery head tail side twists) =
      (WTreeBranch.leaf tail side twists).surgery head := by
  have hs : weldedLeafSurgery head tail side twists =
      weldedLeafSurgery head tail .left twists := by
    cases side
    · rfl
    · simpa using weldedLeafSurgery_flip_side head tail .left twists
  rw [hs]
  by_cases h : head = tail
  · simp [weldedLeafSurgery, h]
  · simp only [weldedLeafSurgery, h, ↓reduceDIte, WTreeBranch.surgery_leaf]
    split_ifs <;> simp [chi_def]

/-- Immersed uni-trivalent $w$-tree body with leaves, trivalent vertices, explicit root twists,
and virtual crossings across strand permutations. -/
inductive ImmersedWTreeBranch (n : ℕ) : Type
  | /-- Tail leaf endpoint on strand `tail` with attachment `side` and `twists` twists. -/
    leaf (tail : Fin n) (side : AttachSide) (twists : ℕ)
  | /-- Trivalent vertex merging `left` and `right` with `twists` twists on its outgoing edge. -/
    branch (left right : ImmersedWTreeBranch n) (twists : ℕ)
  | /-- Explicit twist decoration on the outgoing edge of `sub`. -/
    twist (sub : ImmersedWTreeBranch n)
  | /-- Virtual crossing of the outgoing edge across strand permutation `π`. -/
    virtConj (π : Equiv.Perm (Fin n)) (sub : ImmersedWTreeBranch n)
  deriving DecidableEq

/-- An immersed $w$-tree for an $n$-strand welded braid diagram, specified by its `head` strand,
`headSide`, and immersed body `body`. -/
@[ext]
structure ImmersedWTree (n : ℕ) : Type where
  /-- Strand index carrying the unique head endpoint. -/
  head : Fin n
  /-- Local attachment side of the head endpoint. -/
  headSide : AttachSide
  /-- Oriented immersed uni-trivalent body. -/
  body : ImmersedWTreeBranch n
  deriving DecidableEq

namespace ImmersedWTreeBranch

/-- Embeds a `WTreeBranch n` into `ImmersedWTreeBranch n`. -/
def ofWTreeBranch {n : ℕ} : WTreeBranch n → ImmersedWTreeBranch n
  | .leaf tail side twists => .leaf tail side twists
  | .branch l r twists => .branch (ofWTreeBranch l) (ofWTreeBranch r) twists

/-- Flattens an immersed $w$-tree body to a combinatorial `WTreeBranch n` by transporting leaves
along virtual crossings `π` and accumulating edge-twist parity `neg`. -/
def toWTreeBranch {n : ℕ} (π : Equiv.Perm (Fin n)) (neg : Bool) :
    ImmersedWTreeBranch n → WTreeBranch n
  | .leaf tail side twists => .leaf (π tail) side (if neg then twists + 1 else twists)
  | .branch l r twists =>
      .branch (l.toWTreeBranch π false) (r.toWTreeBranch π false)
        (if neg then twists + 1 else twists)
  | .twist sub => sub.toWTreeBranch π (!neg)
  | .virtConj σ sub => sub.toWTreeBranch (π * σ) neg

/-- List of tail strand indices of an immersed $w$-tree body. -/
def tails {n : ℕ} (b : ImmersedWTreeBranch n) : List (Fin n) := (b.toWTreeBranch 1 false).tails

/-- Number of internal trivalent vertices of an immersed $w$-tree body. -/
def numTrivalent {n : ℕ} (b : ImmersedWTreeBranch n) : ℕ :=
  (b.toWTreeBranch 1 false).numTrivalent

/-- The length of `b.tails` equals `b.numTrivalent + 1`. -/
theorem length_tails {n : ℕ} (b : ImmersedWTreeBranch n) :
    b.tails.length = b.numTrivalent + 1 :=
  WTreeBranch.length_tails (b.toWTreeBranch 1 false)

/-- Expanding-rule surgery of an immersed $w$-tree body in `_root_.WeldedBraidGroup n`. -/
noncomputable def weldedSurgery {n : ℕ} (head : Fin n) :
    ImmersedWTreeBranch n → _root_.WeldedBraidGroup n
  | .leaf tail side twists => weldedLeafSurgery head tail side twists
  | .branch l r twists =>
      let a := l.weldedSurgery head
      let b := r.weldedSurgery head
      let c := a * b⁻¹ * a⁻¹ * b
      if twists % 2 = 0 then c else c⁻¹
  | .twist sub => (sub.weldedSurgery head)⁻¹
  | .virtConj π sub =>
      _root_.WeldedBraidGroup.ofPerm n π * sub.weldedSurgery (π⁻¹ head) *
        (_root_.WeldedBraidGroup.ofPerm n π)⁻¹

private lemma tails_length_toWTreeBranch {n : ℕ} (π : Equiv.Perm (Fin n)) (neg : Bool)
    (b : ImmersedWTreeBranch n) :
    (b.toWTreeBranch π neg).tails.length = b.tails.length := by
  induction b generalizing π neg with
  | leaf _ _ _ => simp [toWTreeBranch, tails]
  | branch l r _ ihl ihr =>
    simp only [toWTreeBranch, tails, WTreeBranch.tails_branch, List.length_append]
    rw [ihl π false, ihr π false, ihl 1 false, ihr 1 false]
  | twist sub ih =>
    simp only [toWTreeBranch, tails]
    exact (ih π (!neg)).trans (ih 1 true).symm
  | virtConj σ sub ih =>
    simp only [toWTreeBranch, tails]
    exact (ih (π * σ) neg).trans (ih σ false).symm

/-- Welded surgery of `b.toWTreeBranch π neg` in `_root_.WeldedBraidGroup n`. -/
theorem weldedSurgery_toWTreeBranch {n : ℕ} (π : Equiv.Perm (Fin n)) (neg : Bool)
    (head : Fin n) (b : ImmersedWTreeBranch n) :
    (ofWTreeBranch (b.toWTreeBranch π neg)).weldedSurgery head =
      let base := _root_.WeldedBraidGroup.ofPerm n π * b.weldedSurgery (π⁻¹ head) *
        (_root_.WeldedBraidGroup.ofPerm n π)⁻¹
      if neg then base⁻¹ else base := by
  induction b generalizing π neg head with
  | leaf tail side twists =>
    simp only [toWTreeBranch, ofWTreeBranch, weldedSurgery]
    have hconj := ofPerm_conj_weldedLeafSurgery π (π⁻¹ head) tail side twists
    have hpi : π (π⁻¹ head) = head := by simp
    rw [hpi] at hconj
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hconj.symm
    · simp only [↓reduceIte]
      have hconj_inv :
          weldedLeafSurgery head (π tail) side (twists + 1) =
            (weldedLeafSurgery head (π tail) side twists)⁻¹ := by
        by_cases h : head = π tail
        · simp [weldedLeafSurgery, h]
        · simp only [weldedLeafSurgery, h, ↓reduceDIte]
          by_cases h2 : twists % 2 = 0
          · have h1 : (twists + 1) % 2 ≠ 0 := by omega
            simp [h1, h2]
          · have h1 : (twists + 1) % 2 = 0 := by omega
            simp [h1, h2]
      rw [hconj_inv, ← hconj]
  | branch l r twists ihl ihr =>
    simp only [toWTreeBranch, ofWTreeBranch, weldedSurgery]
    have hl := ihl π false head; have hr := ihr π false head
    simp only [Bool.false_eq_true, ↓reduceIte] at hl hr
    rw [hl, hr]
    set g := _root_.WeldedBraidGroup.ofPerm n π
    set a := l.weldedSurgery (π⁻¹ head); set b' := r.weldedSurgery (π⁻¹ head)
    have hcomm :
        (g * a * g⁻¹) * (g * b' * g⁻¹)⁻¹ * (g * a * g⁻¹)⁻¹ * (g * b' * g⁻¹) =
          g * (a * b'⁻¹ * a⁻¹ * b') * g⁻¹ := by group
    have hcomm_inv :
        ((g * a * g⁻¹) * (g * b' * g⁻¹)⁻¹ * (g * a * g⁻¹)⁻¹ * (g * b' * g⁻¹))⁻¹ =
          g * (a * b'⁻¹ * a⁻¹ * b')⁻¹ * g⁻¹ := by rw [hcomm]; group
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> [exact hcomm; exact hcomm_inv]
    · simp only [↓reduceIte]
      by_cases h2 : twists % 2 = 0
      · have h1 : (twists + 1) % 2 ≠ 0 := by omega
        simp only [h2, h1, ↓reduceIte]; group
      · have h1 : (twists + 1) % 2 = 0 := by omega
        simp only [h2, h1, ↓reduceIte]; group
  | twist sub ih =>
    simp only [toWTreeBranch, weldedSurgery]
    have h := ih π (!neg) head
    cases neg
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true] at h ⊢; rw [h]; group
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢; rw [h]; group
  | virtConj σ sub ih =>
    simp only [toWTreeBranch, weldedSurgery]
    have h := ih (π * σ) neg head
    have hperm : _root_.WeldedBraidGroup.ofPerm n (π * σ) =
        _root_.WeldedBraidGroup.ofPerm n π * _root_.WeldedBraidGroup.ofPerm n σ := map_mul _ π σ
    have hinv_apply : (π * σ)⁻¹ head = σ⁻¹ (π⁻¹ head) := by rw [mul_inv_rev]; rfl
    rw [hperm, hinv_apply] at h
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢; rw [h]; group
    · simp only [↓reduceIte] at h ⊢; rw [h]; group

/-- Conjugating `b.weldedSurgery head` by `ofPerm n π` yields
`(ofWTreeBranch (b.toWTreeBranch π false)).weldedSurgery (π head)`. -/
theorem ofPerm_conj_weldedSurgery {n : ℕ} (π : Equiv.Perm (Fin n)) (head : Fin n)
    (b : ImmersedWTreeBranch n) :
    _root_.WeldedBraidGroup.ofPerm n π * b.weldedSurgery head *
        (_root_.WeldedBraidGroup.ofPerm n π)⁻¹ =
      (ofWTreeBranch (b.toWTreeBranch π false)).weldedSurgery (π head) := by
  have h := weldedSurgery_toWTreeBranch π false (π head) b
  simpa using h.symm

/-- Flips the attachment side of the single tail leaf at position `idx` (0-indexed). -/
def flipTailAt {n : ℕ} : ℕ → ImmersedWTreeBranch n → ImmersedWTreeBranch n
  | 0, .leaf tail side twists => .leaf tail side.flip twists
  | _ + 1, .leaf tail side twists => .leaf tail side twists
  | idx, .branch l r twists =>
      if idx < l.tails.length then .branch (l.flipTailAt idx) r twists
      else .branch l (r.flipTailAt (idx - l.tails.length)) twists
  | idx, .twist sub => .twist (sub.flipTailAt idx)
  | idx, .virtConj π sub => .virtConj π (sub.flipTailAt idx)

/-- `flipTailAt` preserves the tail strand list and `numTrivalent`. -/
theorem toWTreeBranch_flipTailAt_tails {n : ℕ} (π : Equiv.Perm (Fin n)) (neg : Bool)
    (idx : ℕ) (b : ImmersedWTreeBranch n) :
    ((b.flipTailAt idx).toWTreeBranch π neg).tails = (b.toWTreeBranch π neg).tails := by
  induction b generalizing π neg idx with
  | leaf tail side twists => cases idx <;> simp [flipTailAt, toWTreeBranch]
  | branch l r twists ihl ihr =>
    simp only [flipTailAt]
    split_ifs <;> simp [toWTreeBranch, ihl, ihr]
  | twist sub ih =>
    simpa [flipTailAt, toWTreeBranch] using ih π (!neg) idx
  | virtConj σ sub ih =>
    simpa [flipTailAt, toWTreeBranch] using ih (π * σ) neg idx

/-- Flipping a single chosen tail leaf preserves `weldedSurgery` in `_root_.WeldedBraidGroup n`. -/
theorem weldedSurgery_flipTailAt {n : ℕ} (idx : ℕ) (head : Fin n)
    (b : ImmersedWTreeBranch n) :
    (b.flipTailAt idx).weldedSurgery head = b.weldedSurgery head := by
  induction b generalizing idx head with
  | leaf tail side twists =>
    cases idx
    · simp only [flipTailAt, weldedSurgery]
      exact weldedLeafSurgery_flip_side head tail side twists
    · rfl
  | branch l r twists ihl ihr =>
    simp only [flipTailAt]
    split_ifs with hlt
    · simp only [weldedSurgery, ihl idx head]
    · simp only [weldedSurgery, ihr (idx - l.tails.length) head]
  | twist sub ih =>
    simp only [flipTailAt, weldedSurgery, ih idx head]
  | virtConj π sub ih =>
    simp only [flipTailAt, weldedSurgery, ih idx (π⁻¹ head)]

/-- Projecting `(ofWTreeBranch b).weldedSurgery head` to `HomotopyWeldedBraidGroup n` equals
`b.surgery head`. -/
theorem mk_weldedSurgery_ofWTreeBranch {n : ℕ} (head : Fin n) (b : WTreeBranch n) :
    _root_.HomotopyWeldedBraidGroup.mk n ((ofWTreeBranch b).weldedSurgery head) =
      b.surgery head := by
  induction b with
  | leaf tail side twists => exact mk_weldedLeafSurgery head tail side twists
  | branch l r twists ihl ihr =>
    simp only [ofWTreeBranch, weldedSurgery, WTreeBranch.surgery_branch]
    split_ifs <;> simp [ihl, ihr]

/-- Arrow isotopy on immersed $w$-tree bodies (Definition 1.5, `arrowisotopytorsion.pdf`):
generated by involutive twist cancellation, congruence, virtual Reidemeister moves, and the
tail-, twist-, and trivalent-vertex crossing-slide moves. -/
inductive ArrowIso {n : ℕ} : ImmersedWTreeBranch n → ImmersedWTreeBranch n → Prop
  | /-- Reflexivity of arrow isotopy. -/
    refl (b : ImmersedWTreeBranch n) : ArrowIso b b
  | /-- Symmetry of arrow isotopy. -/
    symm {b₁ b₂ : ImmersedWTreeBranch n} : ArrowIso b₁ b₂ → ArrowIso b₂ b₁
  | /-- Transitivity of arrow isotopy. -/
    trans {b₁ b₂ b₃ : ImmersedWTreeBranch n} : ArrowIso b₁ b₂ → ArrowIso b₂ b₃ → ArrowIso b₁ b₃
  | /-- Involutive cancellation of two twists on a leaf edge. -/
    leaf_twist_cancel (tail : Fin n) (side : AttachSide) (twists : ℕ) :
      ArrowIso (.leaf tail side (twists + 2)) (.leaf tail side twists)
  | /-- Involutive cancellation of two twists on an internal trivalent edge. -/
    branch_twist_cancel (l r : ImmersedWTreeBranch n) (twists : ℕ) :
      ArrowIso (.branch l r (twists + 2)) (.branch l r twists)
  | /-- Involutive cancellation of two explicit root twists. -/
    twist_cancel (b : ImmersedWTreeBranch n) : ArrowIso (.twist (.twist b)) b
  | /-- Congruence under trivalent branching. -/
    branch_congr {l₁ l₂ r₁ r₂ : ImmersedWTreeBranch n} (twists : ℕ) :
      ArrowIso l₁ l₂ → ArrowIso r₁ r₂ → ArrowIso (.branch l₁ r₁ twists) (.branch l₂ r₂ twists)
  | /-- Congruence under explicit root twists. -/
    twist_congr {b₁ b₂ : ImmersedWTreeBranch n} :
      ArrowIso b₁ b₂ → ArrowIso (.twist b₁) (.twist b₂)
  | /-- Congruence under virtual crossing conjugation. -/
    virtConj_congr (π : Equiv.Perm (Fin n)) {b₁ b₂ : ImmersedWTreeBranch n} :
      ArrowIso b₁ b₂ → ArrowIso (.virtConj π b₁) (.virtConj π b₂)
  | /-- Virtual Reidemeister move: trivial virtual permutation cancels. -/
    virtConj_one (b : ImmersedWTreeBranch n) : ArrowIso (.virtConj 1 b) b
  | /-- Virtual Reidemeister II/III composition on virtual crossings. -/
    virtConj_mul (π₁ π₂ : Equiv.Perm (Fin n)) (b : ImmersedWTreeBranch n) :
      ArrowIso (.virtConj π₁ (.virtConj π₂ b)) (.virtConj (π₁ * π₂) b)
  | /-- Local crossing-slide move (tail across virtual crossing). -/
    tail_slide_virt (π : Equiv.Perm (Fin n)) (tail : Fin n) (side : AttachSide) (twists : ℕ) :
      ArrowIso (.virtConj π (.leaf tail side twists)) (.leaf (π tail) side twists)
  | /-- Local crossing-slide move (twist dot across virtual crossing). -/
    twist_slide_virt (π : Equiv.Perm (Fin n)) (b : ImmersedWTreeBranch n) :
      ArrowIso (.virtConj π (.twist b)) (.twist (.virtConj π b))
  | /-- Local crossing-slide move (trivalent vertex across virtual crossing). -/
    branch_slide_virt (π : Equiv.Perm (Fin n)) (l r : ImmersedWTreeBranch n) (twists : ℕ) :
      ArrowIso (.branch (.virtConj π l) (.virtConj π r) twists) (.virtConj π (.branch l r twists))

/-- Arrow-isotopic immersed $w$-tree bodies yield identical surgery braids in
`_root_.WeldedBraidGroup n` ($WB_n$). -/
theorem weldedSurgery_eq_of_arrowIso {n : ℕ} {b₁ b₂ : ImmersedWTreeBranch n}
    (h : b₁.ArrowIso b₂) : ∀ head : Fin n, b₁.weldedSurgery head = b₂.weldedSurgery head := by
  induction h with
  | refl _ => intro _; rfl
  | symm _ ih => intro head; exact (ih head).symm
  | trans _ _ ih₁ ih₂ => intro head; exact (ih₁ head).trans (ih₂ head)
  | leaf_twist_cancel tail side twists =>
    intro head; simp [weldedSurgery, weldedLeafSurgery]
  | branch_twist_cancel l r twists =>
    intro head; simp [weldedSurgery]
  | twist_cancel b =>
    intro head; simp [weldedSurgery]
  | branch_congr twists _ _ ihl ihr =>
    intro head; simp only [weldedSurgery, ihl head, ihr head]
  | twist_congr _ ih =>
    intro head; simp only [weldedSurgery, ih head]
  | virtConj_congr π _ ih =>
    intro head; simp only [weldedSurgery, ih (π⁻¹ head)]
  | virtConj_one b =>
    intro head; simp [weldedSurgery]
  | virtConj_mul π₁ π₂ b =>
    intro head
    simp only [weldedSurgery, map_mul, mul_inv_rev]
    have hinv : (π₂⁻¹ * π₁⁻¹) head = π₂⁻¹ (π₁⁻¹ head) := rfl
    rw [hinv]; group
  | tail_slide_virt π tail side twists =>
    intro head
    simp only [weldedSurgery]
    have hconj := ofPerm_conj_weldedLeafSurgery π (π⁻¹ head) tail side twists
    have hpi : π (π⁻¹ head) = head := by simp
    rwa [hpi] at hconj
  | twist_slide_virt π b =>
    intro head
    simp only [weldedSurgery]
    group
  | branch_slide_virt π l r twists =>
    intro head
    simp only [weldedSurgery]
    set g := _root_.WeldedBraidGroup.ofPerm n π
    set a := l.weldedSurgery (π⁻¹ head)
    set b' := r.weldedSurgery (π⁻¹ head)
    have hcomm :
        (g * a * g⁻¹) * (g * b' * g⁻¹)⁻¹ * (g * a * g⁻¹)⁻¹ * (g * b' * g⁻¹) =
          g * (a * b'⁻¹ * a⁻¹ * b') * g⁻¹ := by group
    have hcomm_inv :
        ((g * a * g⁻¹) * (g * b' * g⁻¹)⁻¹ * (g * a * g⁻¹)⁻¹ * (g * b' * g⁻¹))⁻¹ =
          g * (a * b'⁻¹ * a⁻¹ * b')⁻¹ * g⁻¹ := by
      rw [hcomm]; group
    split_ifs <;> [exact hcomm; exact hcomm_inv]

/-- Lifts `WTreeBranch.ArrowIso` to `ImmersedWTreeBranch.ArrowIso`. -/
theorem arrowIso_of_wTreeBranch {n : ℕ} {b₁ b₂ : WTreeBranch n} (h : b₁.ArrowIso b₂) :
    (ofWTreeBranch b₁).ArrowIso (ofWTreeBranch b₂) := by
  induction h with
  | refl b => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | leaf_twist_cancel tail side twists => exact .leaf_twist_cancel tail side twists
  | branch_twist_cancel l r twists => exact .branch_twist_cancel _ _ twists
  | branch_congr twists _ _ ihl ihr => exact .branch_congr twists ihl ihr

/-- `toWTreeBranch 1 false` left-inverts `ofWTreeBranch`. -/
@[simp] theorem toWTreeBranch_ofWTreeBranch {n : ℕ} (b : WTreeBranch n) :
    (ofWTreeBranch b).toWTreeBranch 1 false = b := by
  induction b with
  | leaf tail side twists => rfl
  | branch l r twists ihl ihr =>
    simp [ofWTreeBranch, toWTreeBranch, ihl, ihr]

/-- Tail lists of `b.toWTreeBranch π neg` do not depend on twist parity `neg`. -/
@[simp] theorem tails_toWTreeBranch_neg {n : ℕ} (π : Equiv.Perm (Fin n)) (neg : Bool)
    (b : ImmersedWTreeBranch n) :
    (b.toWTreeBranch π neg).tails = (b.toWTreeBranch π false).tails := by
  induction b generalizing π neg with
  | leaf _ _ _ => simp [toWTreeBranch]
  | branch _ _ _ _ _ => simp [toWTreeBranch]
  | twist sub ih =>
    simpa [toWTreeBranch] using (ih π (!neg)).trans (ih π true).symm
  | virtConj σ sub ih =>
    simpa [toWTreeBranch] using ih (π * σ) neg

@[simp] theorem toWTreeBranch_leaf {n : ℕ} (π : Equiv.Perm (Fin n)) (neg : Bool)
    (tail : Fin n) (side : AttachSide) (twists : ℕ) :
    (leaf tail side twists).toWTreeBranch π neg =
      .leaf (π tail) side (if neg then twists + 1 else twists) := by
  conv_lhs => unfold toWTreeBranch

@[simp] theorem toWTreeBranch_branch {n : ℕ} (π : Equiv.Perm (Fin n)) (neg : Bool)
    (l r : ImmersedWTreeBranch n) (twists : ℕ) :
    (branch l r twists).toWTreeBranch π neg =
      .branch (l.toWTreeBranch π false) (r.toWTreeBranch π false)
        (if neg then twists + 1 else twists) := by
  conv_lhs => unfold toWTreeBranch

@[simp] theorem toWTreeBranch_twist {n : ℕ} (π : Equiv.Perm (Fin n)) (neg : Bool)
    (sub : ImmersedWTreeBranch n) :
    (twist sub).toWTreeBranch π neg = sub.toWTreeBranch π (!neg) := by
  conv_lhs => unfold toWTreeBranch

@[simp] theorem toWTreeBranch_virtConj {n : ℕ} (π σ : Equiv.Perm (Fin n)) (neg : Bool)
    (sub : ImmersedWTreeBranch n) :
    (virtConj σ sub).toWTreeBranch π neg = sub.toWTreeBranch (π * σ) neg := by
  conv_lhs => unfold toWTreeBranch

theorem tails_eq_toWTreeBranch {n : ℕ} (b : ImmersedWTreeBranch n) :
    b.tails = (b.toWTreeBranch 1 false).tails := by unfold tails; rfl

@[simp] theorem flipTailAt_leaf_zero {n : ℕ} (tail : Fin n) (side : AttachSide) (twists : ℕ) :
    (leaf tail side twists).flipTailAt 0 = leaf tail side.flip twists := by
  simp only [flipTailAt]

@[simp] theorem flipTailAt_leaf_succ {n : ℕ} (k : ℕ) (tail : Fin n) (side : AttachSide)
    (twists : ℕ) : (leaf tail side twists).flipTailAt (k + 1) = leaf tail side twists := by
  simp only [flipTailAt]

theorem flipTailAt_branch {n : ℕ} (idx : ℕ) (l r : ImmersedWTreeBranch n) (twists : ℕ) :
    (branch l r twists).flipTailAt idx =
      if idx < l.tails.length then branch (l.flipTailAt idx) r twists
      else branch l (r.flipTailAt (idx - l.tails.length)) twists := by
  rw [flipTailAt]

@[simp] theorem flipTailAt_twist {n : ℕ} (idx : ℕ) (sub : ImmersedWTreeBranch n) :
    (twist sub).flipTailAt idx = twist (sub.flipTailAt idx) := by
  rw [flipTailAt]

@[simp] theorem flipTailAt_virtConj {n : ℕ} (idx : ℕ) (π : Equiv.Perm (Fin n))
    (sub : ImmersedWTreeBranch n) :
    (virtConj π sub).flipTailAt idx = virtConj π (sub.flipTailAt idx) := by
  rw [flipTailAt]

end ImmersedWTreeBranch

namespace ImmersedWTree

/-- Embeds a `WTree n` into `ImmersedWTree n`. -/
def ofWTree {n : ℕ} (T : WTree n) : ImmersedWTree n :=
  ⟨T.head, T.headSide, ImmersedWTreeBranch.ofWTreeBranch T.body⟩

/-- Flattens an immersed $w$-tree to a combinatorial `WTree n`. -/
def toWTree {n : ℕ} (T : ImmersedWTree n) : WTree n :=
  ⟨T.head, T.headSide, T.body.toWTreeBranch 1 false⟩

/-- Tail strand list of an immersed $w$-tree. -/
def tails {n : ℕ} (T : ImmersedWTree n) : List (Fin n) := T.toWTree.tails

/-- Degree of an immersed $w$-tree (number of trivalent vertices plus one). -/
def degree {n : ℕ} (T : ImmersedWTree n) : ℕ := T.toWTree.degree

/-- The `idx`-th tail strand of `T` (defaulting to `T.head` when out of range). -/
def tailAt {n : ℕ} (T : ImmersedWTree n) (idx : ℕ) : Fin n :=
  (T.tails[idx]?).getD T.head

/-- An immersed $w$-tree is repeated if at least two of its endpoints lie on the same strand. -/
def IsRepeated {n : ℕ} (T : ImmersedWTree n) : Prop := T.toWTree.IsRepeated

/-- Surgery on the trivial braid along an immersed $w$-tree `T` in `_root_.WeldedBraidGroup n`. -/
noncomputable def weldedSurgery {n : ℕ} (T : ImmersedWTree n) : _root_.WeldedBraidGroup n :=
  match T.headSide with
  | .left => T.body.weldedSurgery T.head
  | .right => (T.body.weldedSurgery T.head)⁻¹

/-- Surgery along an immersed $w$-tree `T` applied to `β : _root_.WeldedBraidGroup n`. -/
noncomputable def weldedSurgeryOn {n : ℕ} (β : _root_.WeldedBraidGroup n) (T : ImmersedWTree n) :
    _root_.WeldedBraidGroup n :=
  β * T.weldedSurgery

/-- Surgery along a list of immersed $w$-trees on the trivial braid in `_root_.WeldedBraidGroup n`.
-/
noncomputable def weldedSurgeryProd {n : ℕ} (F : List (ImmersedWTree n)) :
    _root_.WeldedBraidGroup n :=
  (F.map ImmersedWTree.weldedSurgery).prod

/-- Surgery along a list of immersed $w$-trees applied to `β : _root_.WeldedBraidGroup n`. -/
noncomputable def weldedSurgeryProdOn {n : ℕ} (β : _root_.WeldedBraidGroup n)
    (F : List (ImmersedWTree n)) : _root_.WeldedBraidGroup n :=
  β * weldedSurgeryProd F

/-- `T.toWTree` has the same `weldedSurgery` as `T` in `_root_.WeldedBraidGroup n`. -/
theorem weldedSurgery_toWTree {n : ℕ} (T : ImmersedWTree n) :
    (ofWTree T.toWTree).weldedSurgery = T.weldedSurgery := by
  rcases T with ⟨head, side, body⟩
  have h := ImmersedWTreeBranch.weldedSurgery_toWTreeBranch (1 : Equiv.Perm (Fin n)) false head body
  simp only [Bool.false_eq_true, ↓reduceIte, map_one, inv_one, one_mul, mul_one,
    Equiv.Perm.one_apply] at h
  cases side <;> simp [ofWTree, toWTree, weldedSurgery, h]

/-- Projecting `T.weldedSurgery` to `HomotopyWeldedBraidGroup n` yields `T.toWTree.surgery`. -/
theorem mk_weldedSurgery {n : ℕ} (T : ImmersedWTree n) :
    _root_.HomotopyWeldedBraidGroup.mk n T.weldedSurgery = T.toWTree.surgery := by
  rw [← weldedSurgery_toWTree]
  rcases T with ⟨head, side, body⟩
  cases side <;>
    simp [ofWTree, toWTree, weldedSurgery, WTree.surgery_def,
      ImmersedWTreeBranch.mk_weldedSurgery_ofWTreeBranch]

/-- Vanishing of repeated immersed $w$-trees in `HomotopyWeldedBraidGroup n`. -/
theorem mk_weldedSurgery_eq_one_of_isRepeated {n : ℕ} {T : ImmersedWTree n}
    (h : T.IsRepeated) :
    _root_.HomotopyWeldedBraidGroup.mk n T.weldedSurgery = 1 := by
  rw [mk_weldedSurgery]
  exact WTree.surgery_eq_one_of_isRepeated h

/-- Transporting an immersed $w$-tree by a strand permutation `π`. -/
def mapPerm {n : ℕ} (π : Equiv.Perm (Fin n)) (T : ImmersedWTree n) : ImmersedWTree n :=
  ⟨π T.head, T.headSide, .virtConj π T.body⟩

/-- Conjugating `T.weldedSurgery` by `ofPerm n π` yields `(T.mapPerm π).weldedSurgery` in
`_root_.WeldedBraidGroup n`. -/
theorem ofPerm_conj_weldedSurgery {n : ℕ} (π : Equiv.Perm (Fin n)) (T : ImmersedWTree n) :
    _root_.WeldedBraidGroup.ofPerm n π * T.weldedSurgery *
        (_root_.WeldedBraidGroup.ofPerm n π)⁻¹ =
      (T.mapPerm π).weldedSurgery := by
  rcases T with ⟨head, side, body⟩
  have hpi : π⁻¹ (π head) = head := by simp
  cases side
  · simp [mapPerm, weldedSurgery, ImmersedWTreeBranch.weldedSurgery]
  · simp only [mapPerm, weldedSurgery, ImmersedWTreeBranch.weldedSurgery, hpi]
    group

/-- Head reversal on an immersed $w$-tree: flips `headSide` and inserts one root twist. -/
def reverseHead {n : ℕ} (T : ImmersedWTree n) : ImmersedWTree n :=
  ⟨T.head, T.headSide.flip, .twist T.body⟩

/-- Head reversal preserves `weldedSurgery` in `_root_.WeldedBraidGroup n`. -/
theorem weldedSurgery_reverseHead {n : ℕ} (T : ImmersedWTree n) :
    T.reverseHead.weldedSurgery = T.weldedSurgery := by
  rcases T with ⟨head, side, body⟩
  cases side <;> simp [reverseHead, weldedSurgery, ImmersedWTreeBranch.weldedSurgery]

/-- Tail reversal on a single chosen tail index `idx` of an immersed $w$-tree. -/
def flipTailAt {n : ℕ} (idx : ℕ) (T : ImmersedWTree n) : ImmersedWTree n :=
  ⟨T.head, T.headSide, T.body.flipTailAt idx⟩

/-- Single-tail reversal preserves `weldedSurgery` in `_root_.WeldedBraidGroup n`. -/
theorem weldedSurgery_flipTailAt {n : ℕ} (idx : ℕ) (T : ImmersedWTree n) :
    (T.flipTailAt idx).weldedSurgery = T.weldedSurgery := by
  rcases T with ⟨head, side, body⟩
  cases side <;> simp [flipTailAt, weldedSurgery, ImmersedWTreeBranch.weldedSurgery_flipTailAt]

private def weldedHeadAvoid {n : ℕ} (i k : Fin n) : Subgroup (_root_.WeldedBraidGroup n) :=
  Subgroup.closure { x | ∃ (j : Fin n) (hij : i ≠ j), j ≠ k ∧
    x = _root_.WeldedBraidGroup.chi i j hij }

private lemma commute_weldedHeadAvoid {n : ℕ} {i k : Fin n} (hik : i ≠ k)
    {u v : _root_.WeldedBraidGroup n} (hu : u ∈ weldedHeadAvoid i k)
    (hv : v ∈ weldedHeadAvoid k i) : Commute u v := by
  induction hu using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨j, hij, hjk, rfl⟩
    induction hv using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with ⟨l, hkl, hli, rfl⟩
      by_cases hjl : j = l
      · subst hjl
        exact _root_.WeldedBraidGroup.commute_chi_same_tail hij hkl hik
      · exact _root_.WeldedBraidGroup.commute_chi_of_disjoint hij hkl hik hli.symm hjk hjl
    | one => exact Commute.one_right _
    | mul _ _ _ _ ih1 ih2 => exact ih1.mul_right ih2
    | inv _ _ ih => exact ih.inv_right
  | one => exact Commute.one_left _
  | mul _ _ _ _ ih1 ih2 => exact ih1.mul_left ih2
  | inv _ _ ih => exact ih.inv_left

private lemma weldedSurgery_ofWTreeBranch_mem_weldedHeadAvoid {n : ℕ} {head k : Fin n}
    {b : WTreeBranch n} (hk : k ∉ b.tails) :
    (ImmersedWTreeBranch.ofWTreeBranch b).weldedSurgery head ∈ weldedHeadAvoid head k := by
  induction b with
  | leaf tail side twists =>
    simp only [WTreeBranch.tails_leaf, List.mem_singleton] at hk
    simp only [ImmersedWTreeBranch.ofWTreeBranch, ImmersedWTreeBranch.weldedSurgery]
    by_cases h : head = tail
    · simp [weldedLeafSurgery, h]
    · have hs : weldedLeafSurgery head tail side twists =
          weldedLeafSurgery head tail .left twists := by
        cases side
        · rfl
        · simpa using weldedLeafSurgery_flip_side head tail .left twists
      rw [hs]
      simp only [weldedLeafSurgery, h, ↓reduceDIte]
      have hmem : _root_.WeldedBraidGroup.chi head tail h ∈ weldedHeadAvoid head k :=
        Subgroup.subset_closure ⟨tail, h, Ne.symm hk, rfl⟩
      split_ifs
      · exact hmem
      · exact (weldedHeadAvoid head k).inv_mem hmem
  | branch l r twists ihl ihr =>
    simp only [WTreeBranch.tails_branch, List.mem_append, not_or] at hk
    have hl := ihl hk.1
    have hr := ihr hk.2
    simp only [ImmersedWTreeBranch.ofWTreeBranch, ImmersedWTreeBranch.weldedSurgery]
    set a := (ImmersedWTreeBranch.ofWTreeBranch l).weldedSurgery head
    set b' := (ImmersedWTreeBranch.ofWTreeBranch r).weldedSurgery head
    have hc : a * b'⁻¹ * a⁻¹ * b' ∈ weldedHeadAvoid head k :=
      (weldedHeadAvoid head k).mul_mem ((weldedHeadAvoid head k).mul_mem
        ((weldedHeadAvoid head k).mul_mem hl ((weldedHeadAvoid head k).inv_mem hr))
        ((weldedHeadAvoid head k).inv_mem hl)) hr
    split_ifs
    · exact hc
    · exact (weldedHeadAvoid head k).inv_mem hc

private lemma weldedSurgery_mem_weldedHeadAvoid {n : ℕ} {T : ImmersedWTree n} {k : Fin n}
    (hk : k ∉ T.tails) : T.weldedSurgery ∈ weldedHeadAvoid T.head k := by
  rw [← weldedSurgery_toWTree]
  have hk' : k ∉ T.toWTree.body.tails := by simpa [tails, WTree.tails_def] using hk
  have hmem := weldedSurgery_ofWTreeBranch_mem_weldedHeadAvoid (head := T.head) hk'
  rcases T with ⟨head, side, body⟩
  cases side
  · exact hmem
  · exact (weldedHeadAvoid head k).inv_mem hmem

/-- Tails exchange in `_root_.WeldedBraidGroup n` ($WB_n$) for $w$-trees with disjoint head/tail
strands. -/
theorem welded_tails_exchange {n : ℕ} {T S : ImmersedWTree n} (hhead : T.head ≠ S.head)
    (hTS : T.head ∉ S.tails) (hST : S.head ∉ T.tails) :
    T.weldedSurgery * S.weldedSurgery = S.weldedSurgery * T.weldedSurgery :=
  (commute_weldedHeadAvoid hhead (weldedSurgery_mem_weldedHeadAvoid hST)
    (weldedSurgery_mem_weldedHeadAvoid hTS)).eq

/-- Explicit merged tree $\tilde{T}$ for Heads exchange of `T` and `S` sharing `T.head = S.head`. -/
def mergedTree {n : ℕ} (T S : ImmersedWTree n) : ImmersedWTree n :=
  let normT := match T.headSide with | .left => T.body | .right => .twist T.body
  let normS := match S.headSide with | .left => S.body | .right => .twist S.body
  ⟨T.head, .left, .branch (.twist normT) normS 0⟩

/-- Welded surgery of `mergedTree T S` when `T.head = S.head`. -/
theorem weldedSurgery_mergedTree {n : ℕ} {T S : ImmersedWTree n} (h : T.head = S.head) :
    (mergedTree T S).weldedSurgery =
      T.weldedSurgery⁻¹ * S.weldedSurgery⁻¹ * T.weldedSurgery * S.weldedSurgery := by
  rcases T with ⟨hT, sT, bT⟩; rcases S with ⟨hS, sS, bS⟩
  dsimp only at h; subst h
  cases sT <;> cases sS <;>
    simp [mergedTree, weldedSurgery, ImmersedWTreeBranch.weldedSurgery]

/-- Heads exchange in `_root_.WeldedBraidGroup n` ($WB_n$) with explicit `mergedTree T S`. -/
theorem welded_heads_exchange {n : ℕ} {T S : ImmersedWTree n} (h : T.head = S.head) :
    T.weldedSurgery * S.weldedSurgery =
      S.weldedSurgery * T.weldedSurgery * (mergedTree T S).weldedSurgery := by
  rw [weldedSurgery_mergedTree h]; group

/-- Arrow isotopy on immersed $w$-trees. -/
inductive ArrowIso {n : ℕ} : ImmersedWTree n → ImmersedWTree n → Prop
  | /-- Lift branch arrow isotopy preserving `head` and `headSide`. -/
    body (head : Fin n) (headSide : AttachSide) {b₁ b₂ : ImmersedWTreeBranch n} :
      b₁.ArrowIso b₂ → ArrowIso ⟨head, headSide, b₁⟩ ⟨head, headSide, b₂⟩

/-- Arrow isotopy on immersed $w$-trees preserves `weldedSurgery` in `_root_.WeldedBraidGroup n`. -/
theorem weldedSurgery_eq_of_arrowIso {n : ℕ} {T₁ T₂ : ImmersedWTree n} (h : T₁.ArrowIso T₂) :
    T₁.weldedSurgery = T₂.weldedSurgery := by
  cases h with
  | body head headSide hb =>
    cases headSide <;>
      simp [weldedSurgery, ImmersedWTreeBranch.weldedSurgery_eq_of_arrowIso hb]

/-- `toWTree` left-inverts `ofWTree`. -/
@[simp] theorem toWTree_ofWTree {n : ℕ} (T : WTree n) :
    (ofWTree T).toWTree = T := by
  rcases T with ⟨head, side, body⟩
  simp [ofWTree, toWTree, ImmersedWTreeBranch.toWTreeBranch_ofWTreeBranch]

/-- `tails` is preserved by `flipTailAt`. -/
@[simp] theorem tails_flipTailAt {n : ℕ} (idx : ℕ) (T : ImmersedWTree n) :
    (T.flipTailAt idx).tails = T.tails := by
  simp only [tails, toWTree, flipTailAt, WTree.tails_def]
  exact ImmersedWTreeBranch.toWTreeBranch_flipTailAt_tails 1 false idx T.body

/-- `degree` is preserved by `flipTailAt`. -/
@[simp] theorem degree_flipTailAt {n : ℕ} (idx : ℕ) (T : ImmersedWTree n) :
    (T.flipTailAt idx).degree = T.degree := by
  have hlen := congrArg List.length (tails_flipTailAt idx T)
  simpa [tails, degree, WTree.length_tails_eq_degree] using hlen

/-- `tails` is preserved by `reverseHead`. -/
@[simp] theorem tails_reverseHead {n : ℕ} (T : ImmersedWTree n) :
    T.reverseHead.tails = T.tails := by
  rcases T with ⟨h, s, b⟩
  simp [tails, toWTree, reverseHead, WTree.tails_def,
    ImmersedWTreeBranch.tails_toWTreeBranch_neg]

/-- `degree` is preserved by `reverseHead`. -/
@[simp] theorem degree_reverseHead {n : ℕ} (T : ImmersedWTree n) :
    T.reverseHead.degree = T.degree := by
  have hlen := congrArg List.length (tails_reverseHead T)
  simpa [tails, degree, WTree.length_tails_eq_degree] using hlen

/-- Head strand of `mergedTree T S`. -/
@[simp] theorem head_mergedTree {n : ℕ} (T S : ImmersedWTree n) :
    (mergedTree T S).head = T.head := by simp [mergedTree]

/-- Tail list of `mergedTree T S`. -/
@[simp] theorem tails_mergedTree {n : ℕ} (T S : ImmersedWTree n) :
    (mergedTree T S).tails = T.tails ++ S.tails := by
  rcases T with ⟨hT, sT, bT⟩; rcases S with ⟨hS, sS, bS⟩
  cases sT <;> cases sS <;>
    simp [tails, toWTree, mergedTree, WTree.tails_def, ImmersedWTreeBranch.tails_toWTreeBranch_neg]

/-- Degree of `mergedTree T S`. -/
@[simp] theorem degree_mergedTree {n : ℕ} (T S : ImmersedWTree n) :
    (mergedTree T S).degree = T.degree + S.degree := by
  have hlen := congrArg List.length (tails_mergedTree T S)
  simpa [tails, degree, WTree.length_tails_eq_degree] using hlen

@[simp] theorem head_toWTree {n : ℕ} (T : ImmersedWTree n) :
    T.toWTree.head = T.head := by rfl
@[simp] theorem headSide_toWTree {n : ℕ} (T : ImmersedWTree n) :
    T.toWTree.headSide = T.headSide := by rfl
@[simp] theorem body_toWTree {n : ℕ} (T : ImmersedWTree n) :
    T.toWTree.body = T.body.toWTreeBranch 1 false := by rfl
theorem tails_eq_toWTree {n : ℕ} (T : ImmersedWTree n) :
    T.tails = T.toWTree.tails := by rfl
theorem degree_eq_toWTree {n : ℕ} (T : ImmersedWTree n) :
    T.degree = T.toWTree.degree := by rfl
theorem tailAt_eq {n : ℕ} (T : ImmersedWTree n) (idx : ℕ) :
    T.tailAt idx = (T.tails[idx]?).getD T.head := by rfl
theorem isRepeated_iff {n : ℕ} (T : ImmersedWTree n) :
    T.IsRepeated ↔ T.toWTree.IsRepeated := by cases T; unfold IsRepeated; rfl
@[simp] theorem head_reverseHead {n : ℕ} (T : ImmersedWTree n) :
    T.reverseHead.head = T.head := by rfl
@[simp] theorem headSide_reverseHead {n : ℕ} (T : ImmersedWTree n) :
    T.reverseHead.headSide = T.headSide.flip := by rfl
@[simp] theorem body_reverseHead {n : ℕ} (T : ImmersedWTree n) :
    T.reverseHead.body = .twist T.body := by rfl
@[simp] theorem head_flipTailAt {n : ℕ} (idx : ℕ) (T : ImmersedWTree n) :
    (T.flipTailAt idx).head = T.head := by rfl
@[simp] theorem headSide_flipTailAt {n : ℕ} (idx : ℕ) (T : ImmersedWTree n) :
    (T.flipTailAt idx).headSide = T.headSide := by rfl
@[simp] theorem body_flipTailAt {n : ℕ} (idx : ℕ) (T : ImmersedWTree n) :
    (T.flipTailAt idx).body = T.body.flipTailAt idx := by rfl
@[simp] theorem head_ofWTree {n : ℕ} (T : WTree n) :
    (ofWTree T).head = T.head := by unfold ofWTree; rfl
@[simp] theorem headSide_ofWTree {n : ℕ} (T : WTree n) :
    (ofWTree T).headSide = T.headSide := by unfold ofWTree; rfl
@[simp] theorem body_ofWTree {n : ℕ} (T : WTree n) :
    (ofWTree T).body = ImmersedWTreeBranch.ofWTreeBranch T.body := by unfold ofWTree; rfl

end ImmersedWTree

/-- A welded braid diagram equipped with an immersed $w$-tree `tree` between braid prefixes
`above` and `below`. -/
structure WeldedWTreeDiagram (n : ℕ) : Type where
  /-- Welded braid prefix above the $w$-tree. -/
  above : _root_.WeldedBraidGroup n
  /-- Immersed $w$-tree attached to the diagram. -/
  tree : ImmersedWTree n
  /-- Welded braid suffix below the $w$-tree. -/
  below : _root_.WeldedBraidGroup n

namespace WeldedWTreeDiagram

/-- Welded surgery result in `_root_.WeldedBraidGroup n` ($WB_n$). -/
noncomputable def weldedSurgery {n : ℕ} (D : WeldedWTreeDiagram n) : _root_.WeldedBraidGroup n :=
  D.above * D.tree.weldedSurgery * D.below

/-- Welded link-homotopy class of the surgery result in `HomotopyWeldedBraidGroup n` ($hWB_n$). -/
noncomputable def homotopySurgery {n : ℕ} (D : WeldedWTreeDiagram n) :
    HomotopyWeldedBraidGroup n :=
  _root_.HomotopyWeldedBraidGroup.mk n D.weldedSurgery

/-- Arrow isotopy on welded diagrams with immersed $w$-trees (Definition 1.5), including
diagram-level virtual Reidemeister moves and sliding a head (or whole tree) across a virtual
crossing `ofPerm n π`. -/
inductive ArrowIso {n : ℕ} : WeldedWTreeDiagram n → WeldedWTreeDiagram n → Prop
  | /-- Reflexivity. -/
    refl (D : WeldedWTreeDiagram n) : ArrowIso D D
  | /-- Symmetry. -/
    symm {D₁ D₂ : WeldedWTreeDiagram n} : ArrowIso D₁ D₂ → ArrowIso D₂ D₁
  | /-- Transitivity. -/
    trans {D₁ D₂ D₃ : WeldedWTreeDiagram n} : ArrowIso D₁ D₂ → ArrowIso D₂ D₃ → ArrowIso D₁ D₃
  | /-- Lift immersed $w$-tree arrow isotopy (twists, VR moves, tail/twist/vertex slides). -/
    tree_iso (β₁ β₂ : _root_.WeldedBraidGroup n) {T₁ T₂ : ImmersedWTree n} :
      T₁.ArrowIso T₂ → ArrowIso ⟨β₁, T₁, β₂⟩ ⟨β₁, T₂, β₂⟩
  | /-- Move 1 of Definition 1.5 (`arrowisotopytorsion.pdf`): slide the head of `T` across a
    virtual crossing `ofPerm n π`. -/
    head_slide_virt (β₁ β₂ : _root_.WeldedBraidGroup n) (π : Equiv.Perm (Fin n))
        (T : ImmersedWTree n) :
      ArrowIso ⟨β₁, ⟨T.head, T.headSide, .virtConj π T.body⟩, β₂⟩
        ⟨β₁ * _root_.WeldedBraidGroup.ofPerm n π, ⟨π⁻¹ T.head, T.headSide, T.body⟩,
          (_root_.WeldedBraidGroup.ofPerm n π)⁻¹ * β₂⟩
  | /-- Slide an immersed $w$-tree across an adjacent virtual crossing `ofPerm n π` in the
    underlying diagram. -/
    slide_across_virt (β₁ β₂ : _root_.WeldedBraidGroup n) (π : Equiv.Perm (Fin n))
        (T : ImmersedWTree n) :
      ArrowIso ⟨β₁, T, _root_.WeldedBraidGroup.ofPerm n π * β₂⟩
        ⟨β₁ * _root_.WeldedBraidGroup.ofPerm n π, T.mapPerm π⁻¹, β₂⟩

/-- Arrow-isotopic welded diagrams have welded isotopic surgery results in
`_root_.WeldedBraidGroup n` ($WB_n$). -/
theorem weldedSurgery_eq_of_arrowIso {n : ℕ} {D₁ D₂ : WeldedWTreeDiagram n}
    (h : D₁.ArrowIso D₂) : D₁.weldedSurgery = D₂.weldedSurgery := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | tree_iso β₁ β₂ hT =>
    simp only [weldedSurgery, ImmersedWTree.weldedSurgery_eq_of_arrowIso hT]
  | head_slide_virt β₁ β₂ π T =>
    rcases T with ⟨head, side, body⟩
    cases side <;>
      simp only [weldedSurgery, ImmersedWTree.weldedSurgery,
        ImmersedWTreeBranch.weldedSurgery] <;>
      group
  | slide_across_virt β₁ β₂ π T =>
    simp only [weldedSurgery]
    have hconj := ImmersedWTree.ofPerm_conj_weldedSurgery π⁻¹ T
    have hinv : _root_.WeldedBraidGroup.ofPerm n π⁻¹ =
        (_root_.WeldedBraidGroup.ofPerm n π)⁻¹ := map_inv _ π
    rw [hinv, inv_inv] at hconj
    calc β₁ * T.weldedSurgery * (_root_.WeldedBraidGroup.ofPerm n π * β₂)
        = β₁ * _root_.WeldedBraidGroup.ofPerm n π *
            ((_root_.WeldedBraidGroup.ofPerm n π)⁻¹ * T.weldedSurgery *
              _root_.WeldedBraidGroup.ofPerm n π) * β₂ := by group
      _ = β₁ * _root_.WeldedBraidGroup.ofPerm n π *
            (T.mapPerm π⁻¹).weldedSurgery * β₂ := by rw [hconj]

/-- Arrow-isotopic welded diagrams have welded link-homotopic surgery results in
`HomotopyWeldedBraidGroup n` ($hWB_n$). -/
theorem homotopySurgery_eq_of_arrowIso {n : ℕ} {D₁ D₂ : WeldedWTreeDiagram n}
    (h : D₁.ArrowIso D₂) : D₁.homotopySurgery = D₂.homotopySurgery :=
  congrArg (_root_.HomotopyWeldedBraidGroup.mk n) (weldedSurgery_eq_of_arrowIso h)

/-- Surgery along a repeated immersed $w$-tree does not change the welded link-homotopy class of
the welded braid diagram `D`. -/
theorem homotopySurgery_eq_of_isRepeated {n : ℕ} (D : WeldedWTreeDiagram n)
    (h : D.tree.IsRepeated) :
    D.homotopySurgery = _root_.HomotopyWeldedBraidGroup.mk n (D.above * D.below) := by
  rcases D with ⟨above, tree, below⟩
  simp [homotopySurgery, weldedSurgery, ImmersedWTree.mk_weldedSurgery_eq_one_of_isRepeated h]

end WeldedWTreeDiagram

end WeldedSurgery

/-! ### 2. Basis-Conjugating Automorphisms and Surjectivity of `artinRep` -/

section ConjugatorSurjectivity

open ReducedFreeGroup ReducedMagnusAlg

/-- Minimum duplicate-free word length predicate in `ReducedMagnusAlg n`. -/
def HasMinLen {n : ℕ} (d : ℕ) (a : ReducedMagnusAlg n) : Prop :=
  ∀ w : NodupeWord n, a.coeff w ≠ 0 → d ≤ w.1.length

lemma hasMinLen_zero {n : ℕ} (a : ReducedMagnusAlg n) : HasMinLen 0 a := fun _ _ ↦ by omega

lemma hasMinLen_mono {n d₁ d₂ : ℕ} {a : ReducedMagnusAlg n} (h : d₁ ≤ d₂)
    (ha : HasMinLen d₂ a) : HasMinLen d₁ a := fun w hw ↦ le_trans h (ha w hw)

lemma hasMinLen_add {n d : ℕ} {a b : ReducedMagnusAlg n}
    (ha : HasMinLen d a) (hb : HasMinLen d b) : HasMinLen d (a + b) := fun w hw ↦ by
  rw [coeff_add] at hw
  by_cases ha0 : a.coeff w = 0
  · exact hb w (by omega)
  · exact ha w ha0

lemma hasMinLen_neg {n d : ℕ} {a : ReducedMagnusAlg n}
    (ha : HasMinLen d a) : HasMinLen d (-a) := fun w hw ↦ by
  rw [coeff_neg] at hw; exact ha w (neg_ne_zero.mp hw)

lemma hasMinLen_sub {n d : ℕ} {a b : ReducedMagnusAlg n}
    (ha : HasMinLen d a) (hb : HasMinLen d b) : HasMinLen d (a - b) := by
  rw [sub_eq_add_neg]; exact hasMinLen_add ha (hasMinLen_neg hb)

lemma hasMinLen_mul {n d₁ d₂ : ℕ} {a b : ReducedMagnusAlg n}
    (ha : HasMinLen d₁ a) (hb : HasMinLen d₂ b) : HasMinLen (d₁ + d₂) (a * b) := fun w hw ↦ by
  rw [coeff_mul] at hw
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  have h1 := ha _ (left_ne_zero_of_mul hi)
  have h2 := hb _ (right_ne_zero_of_mul hi)
  simp only [List.length_take, List.length_drop] at h1 h2
  have := i.isLt; omega

lemma hasMinLen_one_of_constTerm_eq_zero {n : ℕ} {a : ReducedMagnusAlg n}
    (h : constTerm n a = 0) : HasMinLen 1 a := fun w hw ↦ by
  by_contra hlt
  have h0 : w.1 = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hweq : w = ⟨[], List.nodup_nil⟩ := Subtype.ext h0
  rw [hweq] at hw; exact hw h

lemma hasMinLen_var {n : ℕ} (i : Fin n) : HasMinLen 1 (var i) := by
  apply hasMinLen_one_of_constTerm_eq_zero; simp [constTerm, var, Subtype.ext_iff]

lemma eq_zero_of_hasMinLen_succ {n : ℕ} {a : ReducedMagnusAlg n}
    (h : HasMinLen (n + 1) a) : a = 0 := by
  ext w; by_contra hne
  have hlen := h w hne
  have hcard : w.1.length ≤ n := by
    simpa [Fintype.card_fin] using w.2.length_le_card
  omega

lemma hasMinLen_zero_elem {n d : ℕ} : HasMinLen d (0 : ReducedMagnusAlg n) :=
  fun _ hw ↦ (hw rfl).elim

/-- Reduced Magnus augmentation `magnusHom n g - 1`. -/
noncomputable def magDelta {n : ℕ} (g : ReducedFreeGroup n) : ReducedMagnusAlg n :=
  (magnusHom n g).1 - 1

lemma magDelta_def {n : ℕ} (g : ReducedFreeGroup n) :
    magDelta g = (magnusHom n g).1 - 1 := by
  unfold magDelta; rfl

lemma hasMinLen_one_magDelta {n : ℕ} (g : ReducedFreeGroup n) :
    HasMinLen 1 (magDelta g) := by
  apply hasMinLen_one_of_constTerm_eq_zero
  have hc := constTerm_magnusHom g
  simp only [magDelta, constTerm_apply, coeff_sub, coeff_one, ↓reduceIte] at hc ⊢
  omega

lemma hasMinLen_one_sub_one {n : ℕ} (g : ReducedFreeGroup n) :
    HasMinLen 1 ((magnusHom n g).1 - 1) :=
  hasMinLen_one_magDelta g

lemma hasMinLen_one_one_sub {n : ℕ} (g : ReducedFreeGroup n) :
    HasMinLen 1 (1 - (magnusHom n g).1) := by
  simpa using hasMinLen_neg (hasMinLen_one_sub_one g)

lemma hasMinLen_conj_of {n d : ℕ} (i : Fin n) {u : ReducedFreeGroup n}
    (hu : HasMinLen d (magDelta u)) :
    HasMinLen (d + 1) ((magnusHom n (u⁻¹ * of i * u)).1 - (1 + var i)) := by
  have hinv_u : (magnusHom n u⁻¹).1 * (magnusHom n u).1 = 1 := by
    rw [map_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hform : (magnusHom n (u⁻¹ * of i * u)).1 - (1 + var i) =
      (magnusHom n u⁻¹).1 * (var i * magDelta u - magDelta u * var i) := by
    simp only [map_mul, Units.val_mul, magnusHom_of, val_genUnit, magDelta]
    calc (magnusHom n u⁻¹).1 * (1 + var i) * (magnusHom n u).1 - (1 + var i)
        = (magnusHom n u⁻¹).1 * (1 + var i) * (magnusHom n u).1 -
            ((magnusHom n u⁻¹).1 * (magnusHom n u).1) * (1 + var i) := by
          rw [hinv_u, one_mul]
      _ = (magnusHom n u⁻¹).1 *
            (var i * ((magnusHom n u).1 - 1) - ((magnusHom n u).1 - 1) * var i) := by
          noncomm_ring
  rw [hform]
  have h1 : HasMinLen (d + 1) (var i * magDelta u) :=
    hasMinLen_mono (by omega : d + 1 ≤ 1 + d) (hasMinLen_mul (hasMinLen_var i) hu)
  have h2 : HasMinLen (d + 1) (magDelta u * var i) :=
    hasMinLen_mul hu (hasMinLen_var i)
  simpa [Nat.zero_add] using hasMinLen_mul (hasMinLen_zero (magnusHom n u⁻¹).1)
    (hasMinLen_sub h1 h2)

lemma hasMinLen_hom_diff {n d : ℕ} (φ : ReducedFreeGroup n →* ReducedFreeGroup n)
    (hφ : ∀ i : Fin n, HasMinLen d ((magnusHom n (φ (of i))).1 - (magnusHom n (of i)).1))
    (g : ReducedFreeGroup n) :
    HasMinLen d ((magnusHom n (φ g)).1 - (magnusHom n g).1) := by
  induction g using ReducedFreeGroup.induction_on with | h w =>
  induction w using FreeGroup.induction_on with
  | one =>
    change HasMinLen d ((magnusHom n (φ 1)).1 - (magnusHom n 1).1)
    simp [HasMinLen]
  | of i => exact hφ i
  | inv_of i =>
    have hinv_eq : mk n (FreeGroup.of i)⁻¹ = (of i)⁻¹ := by
      rw [map_inv, ReducedFreeGroup.of_def]
    rw [hinv_eq]
    have hmul1 : (magnusHom n (φ (of i)⁻¹)).1 * (magnusHom n (φ (of i))).1 = 1 := by
      rw [map_inv, map_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hmul2 : (magnusHom n (of i)).1 * (magnusHom n (of i)⁻¹).1 = 1 := by
      rw [map_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hid : (magnusHom n (φ (of i)⁻¹)).1 - (magnusHom n (of i)⁻¹).1 =
        -((magnusHom n (φ (of i)⁻¹)).1 *
          ((magnusHom n (φ (of i))).1 - (magnusHom n (of i)).1) *
          (magnusHom n (of i)⁻¹).1) := by
      calc (magnusHom n (φ (of i)⁻¹)).1 - (magnusHom n (of i)⁻¹).1
          = (magnusHom n (φ (of i)⁻¹)).1 *
              ((magnusHom n (of i)).1 * (magnusHom n (of i)⁻¹).1) -
              ((magnusHom n (φ (of i)⁻¹)).1 * (magnusHom n (φ (of i))).1) *
                (magnusHom n (of i)⁻¹).1 := by
            rw [hmul2, hmul1, mul_one, one_mul]
        _ = _ := by noncomm_ring
    rw [hid]
    have htmp : HasMinLen d ((magnusHom n (φ (of i)⁻¹)).1 *
        ((magnusHom n (φ (of i))).1 - (magnusHom n (of i)).1) * (magnusHom n (of i)⁻¹).1) := by
      simpa [Nat.zero_add, Nat.add_zero] using
        hasMinLen_mul (hasMinLen_mul (hasMinLen_zero _) (hφ i)) (hasMinLen_zero _)
    exact hasMinLen_neg htmp
  | mul a b iha ihb =>
    have hmul : mk n (a * b) = mk n a * mk n b := map_mul _ a b
    rw [hmul, map_mul, map_mul, map_mul, Units.val_mul, Units.val_mul]
    have hid : (magnusHom n (φ (mk n a))).1 * (magnusHom n (φ (mk n b))).1 -
        (magnusHom n (mk n a)).1 * (magnusHom n (mk n b)).1 =
        ((magnusHom n (φ (mk n a))).1 - (magnusHom n (mk n a)).1) *
            (magnusHom n (φ (mk n b))).1 +
          (magnusHom n (mk n a)).1 *
            ((magnusHom n (φ (mk n b))).1 - (magnusHom n (mk n b)).1) := by noncomm_ring
    rw [hid]
    exact hasMinLen_add
      (by simpa [Nat.add_zero] using hasMinLen_mul iha (hasMinLen_zero _))
      (by simpa [Nat.zero_add] using hasMinLen_mul (hasMinLen_zero _) ihb)

lemma hasMinLen_conj_pair_diff {n d : ℕ} (i : Fin n) {u₁ u₂ v₁ v₂ : ReducedFreeGroup n}
    (hu : HasMinLen d ((magnusHom n u₁).1 - (magnusHom n u₂).1))
    (hv : HasMinLen (d + 1) ((magnusHom n v₁).1 - (magnusHom n v₂).1))
    (hv_of : HasMinLen 2 ((magnusHom n v₂).1 - (1 + var i))) :
    HasMinLen (d + 1)
      ((magnusHom n (u₁⁻¹ * v₁ * u₁)).1 - (magnusHom n (u₂⁻¹ * v₂ * u₂)).1) := by
  set U₁ := (magnusHom n u₁).1
  set U₂ := (magnusHom n u₂).1
  set U₁i := (magnusHom n u₁⁻¹).1
  set U₂i := (magnusHom n u₂⁻¹).1
  set V₁ := (magnusHom n v₁).1
  set V₂ := (magnusHom n v₂).1
  have hU₁ : U₁i * U₁ = 1 := by
    simp only [U₁i, U₁, map_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hU₂ : U₂ * U₂i = 1 := by
    simp only [U₂i, U₂, map_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hU₂' : U₂i * U₂ = 1 := by
    simp only [U₂i, U₂, map_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hinv_diff : U₁i - U₂i = -(U₁i * (U₁ - U₂) * U₂i) := by
    calc U₁i - U₂i = U₁i * (U₂ * U₂i) - (U₁i * U₁) * U₂i := by rw [hU₂, hU₁, mul_one, one_mul]
      _ = _ := by noncomm_ring
  have hUinv : HasMinLen d (U₁i - U₂i) := by
    rw [hinv_diff]
    have htmp : HasMinLen d (U₁i * (U₁ - U₂) * U₂i) := by
      simpa [Nat.zero_add, Nat.add_zero] using
        hasMinLen_mul (hasMinLen_mul (hasMinLen_zero _) hu) (hasMinLen_zero _)
    exact hasMinLen_neg htmp
  have hV₂ : HasMinLen 1 (V₂ - 1) := by
    have hsplit : V₂ - 1 = (V₂ - (1 + var i)) + var i := by abel
    rw [hsplit]
    exact hasMinLen_add (hasMinLen_mono (by omega) hv_of) (hasMinLen_var i)
  have hterm1 : HasMinLen (d + 1) (U₁i * (V₁ - V₂) * U₁) := by
    simpa [Nat.zero_add, Nat.add_zero] using
      hasMinLen_mul (hasMinLen_mul (hasMinLen_zero _) hv) (hasMinLen_zero _)
  have hcancel : (U₁i - U₂i) * U₁ + U₂i * (U₁ - U₂) = 0 := by
    calc (U₁i - U₂i) * U₁ + U₂i * (U₁ - U₂)
        = (U₁i * U₁ - U₂i * U₁) + (U₂i * U₁ - U₂i * U₂) := by noncomm_ring
      _ = (1 - U₂i * U₁) + (U₂i * U₁ - 1) := by rw [hU₁, hU₂']
      _ = 0 := by noncomm_ring
  have hsplit : (magnusHom n (u₁⁻¹ * v₁ * u₁)).1 - (magnusHom n (u₂⁻¹ * v₂ * u₂)).1 =
      U₁i * (V₁ - V₂) * U₁ + ((U₁i - U₂i) * (V₂ - 1) * U₁ + U₂i * (V₂ - 1) * (U₁ - U₂)) := by
    simp only [map_mul, Units.val_mul]
    have hzero : ((U₁i - U₂i) * U₁ + U₂i * (U₁ - U₂)) = 0 := hcancel
    calc U₁i * V₁ * U₁ - U₂i * V₂ * U₂
        = U₁i * (V₁ - V₂) * U₁ + ((U₁i - U₂i) * V₂ * U₁ + U₂i * V₂ * (U₁ - U₂)) := by noncomm_ring
      _ = U₁i * (V₁ - V₂) * U₁ + ((U₁i - U₂i) * (V₂ - 1) * U₁ + U₂i * (V₂ - 1) * (U₁ - U₂)) +
            ((U₁i - U₂i) * U₁ + U₂i * (U₁ - U₂)) := by noncomm_ring
      _ = U₁i * (V₁ - V₂) * U₁ + ((U₁i - U₂i) * (V₂ - 1) * U₁ + U₂i * (V₂ - 1) * (U₁ - U₂)) := by
          rw [hzero, add_zero]
  rw [hsplit]
  refine hasMinLen_add hterm1 (hasMinLen_add ?_ ?_)
  · simpa [Nat.add_zero] using hasMinLen_mul (hasMinLen_mul hUinv hV₂) (hasMinLen_zero _)
  · simpa [Nat.zero_add, Nat.add_comm] using
      hasMinLen_mul (hasMinLen_mul (hasMinLen_zero _) hV₂) hu

private def killGen {n : ℕ} (i : Fin n) : ReducedFreeGroup n →* ReducedFreeGroup n :=
  ReducedFreeGroup.lift
    (fun j : Fin n ↦ if j = i then 1 else of j)
    fun j w ↦ by
      split_ifs
      · exact Commute.one_right _
      · exact commute_conj_of j _

private lemma conj_killGen_eq {n : ℕ} (i : Fin n) (w g : ReducedFreeGroup n) :
    (killGen i w)⁻¹ * (g⁻¹ * of i * g) * (killGen i w) = w⁻¹ * (g⁻¹ * of i * g) * w := by
  induction w using ReducedFreeGroup.induction_on with | h x =>
  induction x using FreeGroup.induction_on generalizing g with
  | one => change (killGen i 1)⁻¹ * (g⁻¹ * of i * g) * killGen i 1 = _; simp
  | of j =>
    rw [← of_def]
    by_cases hji : j = i
    · subst hji; simp only [killGen, lift_of, ↓reduceIte, inv_one, one_mul, mul_one]
      have hcomm := (commute_conj_of j g⁻¹).eq; simp only [inv_inv] at hcomm
      calc g⁻¹ * of j * g = (of j)⁻¹ * (of j * (g⁻¹ * of j * g)) := by group
        _ = (of j)⁻¹ * (g⁻¹ * of j * g * of j) := by rw [← hcomm]
        _ = (of j)⁻¹ * (g⁻¹ * of j * g) * of j := by group
    · simp [killGen, lift_of, hji]
  | inv_of j =>
    have hinv_eq : mk n (FreeGroup.of j)⁻¹ = (of j)⁻¹ := by rw [map_inv, ReducedFreeGroup.of_def]
    rw [hinv_eq]
    by_cases hji : j = i
    · subst hji
      simp only [killGen, map_inv, lift_of, ↓reduceIte, inv_one, one_mul, mul_one, inv_inv]
      have hcomm := (commute_conj_of j g⁻¹).inv_right.eq; simp only [inv_inv] at hcomm
      calc g⁻¹ * of j * g = of j * ((of j)⁻¹ * (g⁻¹ * of j * g)) := by group
        _ = of j * (g⁻¹ * of j * g * (of j)⁻¹) := by rw [← hcomm]
        _ = of j * (g⁻¹ * of j * g) * (of j)⁻¹ := by group
    · simp [killGen, lift_of, hji]
  | mul a b iha ihb =>
    have hmul : mk n (a * b) = mk n a * mk n b := map_mul _ a b
    rw [hmul, map_mul, mul_inv_rev, mul_inv_rev]
    have h1 := iha g; have h2 := ihb (g * mk n a)
    have hr1 : (g * mk n a)⁻¹ * of i * (g * mk n a) =
        (mk n a)⁻¹ * (g⁻¹ * of i * g) * mk n a := by group
    have hr2 : (killGen i (mk n b))⁻¹ * ((mk n a)⁻¹ * (g⁻¹ * of i * g) * mk n a) *
          killGen i (mk n b) =
        (mk n b)⁻¹ * ((mk n a)⁻¹ * (g⁻¹ * of i * g) * mk n a) * mk n b := by
      rw [← hr1]; exact h2
    calc (killGen i (mk n b))⁻¹ * (killGen i (mk n a))⁻¹ * (g⁻¹ * of i * g) *
          (killGen i (mk n a) * killGen i (mk n b))
        = (killGen i (mk n b))⁻¹ * ((killGen i (mk n a))⁻¹ * (g⁻¹ * of i * g) *
            killGen i (mk n a)) * killGen i (mk n b) := by group
      _ = (mk n b)⁻¹ * ((mk n a)⁻¹ * (g⁻¹ * of i * g) * mk n a) * mk n b := by rw [h1]; exact hr2
      _ = (mk n b)⁻¹ * (mk n a)⁻¹ * (g⁻¹ * of i * g) * (mk n a * mk n b) := by group

private def headConjHom {n : ℕ} (i : Fin n) :
    ReducedFreeGroup n →* HomotopyWeldedBraidGroup n :=
  ReducedFreeGroup.lift (fun j : Fin n ↦ if h : i = j then 1 else chi i j h) fun j w ↦ by
    split_ifs with h
    · exact Commute.one_right _
    · have hw : FreeGroup.lift (fun k : Fin n ↦ if h' : i = k then 1 else chi i k h') w ∈
          pureSubgroup n := by
        induction w using FreeGroup.induction_on with
        | one => exact (pureSubgroup n).one_mem
        | of k => rw [FreeGroup.lift_apply_of]; split_ifs
                  · exact (pureSubgroup n).one_mem
                  · exact chi_mem_pureSubgroup i k _
        | inv_of k => rw [map_inv, FreeGroup.lift_apply_of]; split_ifs
                      · exact (pureSubgroup n).one_mem
                      · exact (pureSubgroup n).inv_mem (chi_mem_pureSubgroup i k _)
        | mul a b ha hb => rw [map_mul]; exact (pureSubgroup n).mul_mem ha hb
      exact (commute_chi_conj_chi i j h hw).symm

private lemma headConjHom_mem_headSubgroup {n : ℕ} (i : Fin n) (w : ReducedFreeGroup n) :
    headConjHom i w ∈ headSubgroup n i := by
  induction w using ReducedFreeGroup.induction_on with | h x =>
  rw [headConjHom, ReducedFreeGroup.lift_mk]
  induction x using FreeGroup.induction_on with
  | one => exact (headSubgroup n i).one_mem
  | of k => rw [FreeGroup.lift_apply_of]; split_ifs
            · exact (headSubgroup n i).one_mem
            · exact chi_mem_headSubgroup i k _
  | inv_of k => rw [map_inv, FreeGroup.lift_apply_of]; split_ifs
                · exact (headSubgroup n i).one_mem
                · exact (headSubgroup n i).inv_mem (chi_mem_headSubgroup i k _)
  | mul a b ha hb => rw [map_mul]; exact (headSubgroup n i).mul_mem ha hb

private lemma headConjHom_mem_pureSubgroup {n : ℕ} (i : Fin n) (w : ReducedFreeGroup n) :
    headConjHom i w ∈ pureSubgroup n :=
  headSubgroup_le_pureSubgroup n i (headConjHom_mem_headSubgroup i w)

private lemma artinRep_headConjHom_ne {n : ℕ} {i k : Fin n} (hki : k ≠ i)
    (w : ReducedFreeGroup n) : artinRep n (headConjHom i w) (of k) = of k :=
  artinRep_of_mem_headSubgroup_ne hki (headConjHom_mem_headSubgroup i w)

private lemma artinRep_headConjHom_killGen {n : ℕ} (i : Fin n) (w v : ReducedFreeGroup n) :
    artinRep n (headConjHom i w) (killGen i v) = killGen i v := by
  induction v using ReducedFreeGroup.induction_on with | h x =>
  induction x using FreeGroup.induction_on with
  | one => change artinRep n (headConjHom i w) (killGen i 1) = killGen i 1; simp
  | of j =>
    rw [← of_def]; simp only [killGen, lift_of]
    split_ifs with hji
    · simp
    · exact artinRep_headConjHom_ne hji w
  | inv_of j =>
    have hinv_eq : mk n (FreeGroup.of j)⁻¹ = (of j)⁻¹ := by rw [map_inv, ReducedFreeGroup.of_def]
    rw [hinv_eq, map_inv, map_inv]; simp only [killGen, lift_of]
    split_ifs with hji
    · simp
    · rw [artinRep_headConjHom_ne hji w]
  | mul a b iha ihb =>
    have hmul : mk n (a * b) = mk n a * mk n b := map_mul _ a b
    rw [hmul, map_mul, map_mul, iha, ihb]

private lemma artinRep_headConjHom_self {n : ℕ} (i : Fin n) (w : ReducedFreeGroup n) :
    artinRep n (headConjHom i w) (of i) = w⁻¹ * of i * w := by
  have h1 : artinRep n (headConjHom i w) (of i) = (killGen i w)⁻¹ * of i * (killGen i w) := by
    induction w using ReducedFreeGroup.induction_on with | h x =>
    induction x using FreeGroup.induction_on with
    | one => change artinRep n (headConjHom i 1) (of i) = (killGen i 1)⁻¹ * of i * killGen i 1; simp
    | of j =>
      rw [← of_def]; simp only [killGen, lift_of, headConjHom]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, Ne.symm hji, artinRep_chi]
    | inv_of j =>
      have hinv_eq : mk n (FreeGroup.of j)⁻¹ = (of j)⁻¹ := by rw [map_inv, ReducedFreeGroup.of_def]
      rw [hinv_eq]; simp only [killGen, map_inv, lift_of, headConjHom]
      by_cases hji : j = i
      · subst hji; simp
      · have hij : i ≠ j := Ne.symm hji
        simp only [hji, ↓reduceIte, hij, ↓reduceDIte, inv_inv]
        apply (artinRep n (chi i j hij)).injective
        rw [← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply, map_mul, map_mul, map_inv,
          artinRep_chi, artinRep_chi, ite_eq_right_iff.mpr (fun hc ↦ (hji hc).elim),
          ite_eq_left_iff.mpr (fun hc ↦ (hc rfl).elim)]
        group
    | mul a b iha ihb =>
      have hmul : mk n (a * b) = mk n a * mk n b := map_mul _ a b
      rw [hmul, map_mul, map_mul, MulAut.mul_apply, ihb, map_mul, map_mul, map_inv,
        artinRep_headConjHom_killGen, iha]
      simp only [map_mul, mul_inv_rev]; group
  rw [h1]; simpa using conj_killGen_eq i w 1

private lemma artinRep_headConjHom_inv_self {n : ℕ} (i : Fin n) (w : ReducedFreeGroup n) :
    (artinRep n (headConjHom i w))⁻¹ (of i) = w * of i * w⁻¹ := by
  apply (artinRep n (headConjHom i w)).injective
  rw [← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply]
  have hconj : w * of i * w⁻¹ = (killGen i w) * of i * (killGen i w)⁻¹ := by
    have h := (conj_killGen_eq i w⁻¹ 1).symm
    simpa [map_inv] using h
  rw [hconj, map_mul, map_mul, map_inv, artinRep_headConjHom_killGen, artinRep_headConjHom_self]
  have hkill := conj_killGen_eq i w 1
  simp only [inv_one, one_mul, mul_one] at hkill
  rw [← hkill]
  group

private noncomputable def sweepStep {n : ℕ} (j : Fin n)
    (state : HomotopyWeldedBraidGroup n × (Fin n → ReducedFreeGroup n)) :
    HomotopyWeldedBraidGroup n × (Fin n → ReducedFreeGroup n) :=
  let b := state.1
  let u := state.2
  let bj := headConjHom j (u j)
  let u' : Fin n → ReducedFreeGroup n := fun i ↦
    if i = j then (u j)⁻¹ * (artinRep n bj)⁻¹ (u j)
    else (artinRep n bj)⁻¹ (u i)
  (b * bj, u')

private lemma sweepStep_prop {n d : ℕ} (_hd : 1 ≤ d) (j : Fin n)
    (b : HomotopyWeldedBraidGroup n) (u : Fin n → ReducedFreeGroup n)
    (hb : b ∈ pureSubgroup n)
    (hu_all : ∀ i : Fin n, HasMinLen d (magDelta (u i)))
    (hu_lt : ∀ i : Fin n, i.1 < j.1 → HasMinLen (d + 1) (magDelta (u i))) :
    let res := sweepStep j (b, u)
    res.1 ∈ pureSubgroup n ∧
      (∀ i : Fin n, HasMinLen d (magDelta (res.2 i))) ∧
      (∀ i : Fin n, i.1 ≤ j.1 → HasMinLen (d + 1) (magDelta (res.2 i))) ∧
      (∀ i : Fin n,
        artinRep n (headConjHom j (u j)) ((res.2 i)⁻¹ * of i * res.2 i) =
          (u i)⁻¹ * of i * u i) := by
  intro _
  set bj := headConjHom j (u j)
  have hbj_pure : bj ∈ pureSubgroup n := headConjHom_mem_pureSubgroup j (u j)
  have hbj_diff : ∀ g : ReducedFreeGroup n,
      HasMinLen (d + 1) ((magnusHom n ((artinRep n bj)⁻¹ g)).1 - (magnusHom n g).1) := by
    intro g
    refine hasMinLen_hom_diff (artinRep n bj)⁻¹.toMonoidHom (fun k ↦ ?_) g
    change HasMinLen (d + 1) ((magnusHom n ((artinRep n bj)⁻¹ (of k))).1 - (magnusHom n (of k)).1)
    by_cases hkj : k = j
    · subst hkj
      rw [artinRep_headConjHom_inv_self, magnusHom_of, val_genUnit]
      have hinv_u : HasMinLen d (magDelta (u k)⁻¹) := by
        have hmul : (magnusHom n (u k)⁻¹).1 * (magnusHom n (u k)).1 = 1 := by
          rw [map_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
        have hid : magDelta (u k)⁻¹ = -((magnusHom n (u k)⁻¹).1 * magDelta (u k)) := by
          calc magDelta (u k)⁻¹
              = (magnusHom n (u k)⁻¹).1 - (magnusHom n (u k)⁻¹).1 * (magnusHom n (u k)).1 := by
                rw [hmul]; rfl
            _ = -((magnusHom n (u k)⁻¹).1 * magDelta (u k)) := by
                simp only [magDelta]; noncomm_ring
        rw [hid]
        have htmp : HasMinLen d ((magnusHom n (u k)⁻¹).1 * magDelta (u k)) := by
          simpa [Nat.zero_add] using hasMinLen_mul (hasMinLen_zero _) (hu_all k)
        exact hasMinLen_neg htmp
      simpa only [inv_inv] using hasMinLen_conj_of k hinv_u
    · have hfix : (artinRep n bj)⁻¹ (of k) = of k := by
        apply (artinRep n bj).injective
        rw [← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply, artinRep_headConjHom_ne hkj]
      rw [hfix, sub_self]; intro w hw; exact False.elim (hw rfl)
  have hdiag_min : ∀ h1 : HasMinLen (d + 1)
      ((magnusHom n ((artinRep n bj)⁻¹ (u j))).1 - (magnusHom n (u j)).1),
      HasMinLen (d + 1) (magDelta ((u j)⁻¹ * (artinRep n bj)⁻¹ (u j))) := by
    intro h1
    have hmag : magDelta ((u j)⁻¹ * (artinRep n bj)⁻¹ (u j)) = (magnusHom n (u j)⁻¹).1 *
        ((magnusHom n ((artinRep n bj)⁻¹ (u j))).1 - (magnusHom n (u j)).1) := by
      have hmul : (magnusHom n (u j)⁻¹).1 * (magnusHom n (u j)).1 = 1 := by
        rw [map_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      simp only [magDelta, map_mul, Units.val_mul, mul_sub, hmul]
    rw [hmag]
    simpa [Nat.zero_add] using hasMinLen_mul (hasMinLen_zero _) h1
  refine ⟨(pureSubgroup n).mul_mem hb hbj_pure, ?_, ?_, ?_⟩
  · intro i
    change HasMinLen d (magDelta (if i = j then (u j)⁻¹ * (artinRep n bj)⁻¹ (u j)
      else (artinRep n bj)⁻¹ (u i)))
    split_ifs with hij
    · exact hasMinLen_mono (by omega : d ≤ d + 1) (hdiag_min (hbj_diff (u j)))
    · have hid : magDelta ((artinRep n bj)⁻¹ (u i)) = magDelta (u i) +
          ((magnusHom n ((artinRep n bj)⁻¹ (u i))).1 - (magnusHom n (u i)).1) := by
        simp only [magDelta]; abel
      rw [hid]
      exact hasMinLen_add (hu_all i) (hasMinLen_mono (by omega) (hbj_diff (u i)))
  · intro i hij
    change HasMinLen (d + 1) (magDelta (if i = j then (u j)⁻¹ * (artinRep n bj)⁻¹ (u j)
      else (artinRep n bj)⁻¹ (u i)))
    split_ifs with hij'
    · exact hdiag_min (hbj_diff (u j))
    · have hlt : i.1 < j.1 := lt_of_le_of_ne hij (fun heq ↦ hij' (Fin.ext heq))
      have hid : magDelta ((artinRep n bj)⁻¹ (u i)) =
          magDelta (u i) +
            ((magnusHom n ((artinRep n bj)⁻¹ (u i))).1 - (magnusHom n (u i)).1) := by
        simp only [magDelta]; abel
      rw [hid]
      exact hasMinLen_add (hu_lt i hlt) (hbj_diff (u i))
  · intro i
    change artinRep n bj ((if i = j then (u j)⁻¹ * (artinRep n bj)⁻¹ (u j)
      else (artinRep n bj)⁻¹ (u i))⁻¹ * of i *
      (if i = j then (u j)⁻¹ * (artinRep n bj)⁻¹ (u j) else (artinRep n bj)⁻¹ (u i))) =
      (u i)⁻¹ * of i * u i
    split_ifs with hij
    · subst hij
      have heq : ((u i)⁻¹ * (artinRep n bj)⁻¹ (u i))⁻¹ * of i *
            ((u i)⁻¹ * (artinRep n bj)⁻¹ (u i)) =
          (artinRep n bj)⁻¹ ((u i)⁻¹ * of i * u i) := by
        rw [map_mul, map_mul, map_inv, artinRep_headConjHom_inv_self]
        group
      rw [heq, ← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply]
    · have heq : ((artinRep n bj)⁻¹ (u i))⁻¹ * of i * (artinRep n bj)⁻¹ (u i) =
          (artinRep n bj)⁻¹ ((u i)⁻¹ * of i * u i) := by
        have hfix : (artinRep n bj)⁻¹ (of i) = of i := by
          apply (artinRep n bj).injective
          rw [← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply, artinRep_headConjHom_ne hij]
        simp only [map_mul, map_inv, hfix]
      rw [heq, ← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply]

private noncomputable def sweepRound {n : ℕ} (u : Fin n → ReducedFreeGroup n) :
    HomotopyWeldedBraidGroup n × (Fin n → ReducedFreeGroup n) :=
  (List.finRange n).foldl (fun st j ↦ sweepStep j st) (1, u)

private lemma sweepRound_spec {n d : ℕ} (hd : 1 ≤ d) (u : Fin n → ReducedFreeGroup n)
    (hu : ∀ i : Fin n, HasMinLen d (magDelta (u i))) :
    let res := sweepRound u
    res.1 ∈ pureSubgroup n ∧
      (∀ i : Fin n, HasMinLen (d + 1) (magDelta (res.2 i))) ∧
      (∀ i : Fin n,
        artinRep n res.1 ((res.2 i)⁻¹ * of i * res.2 i) = (u i)⁻¹ * of i * u i) := by
  have htake : ∀ (k : ℕ) (hk : k ≤ n),
      let res := ((List.finRange n).take k).foldl (fun st j ↦ sweepStep j st) (1, u)
      res.1 ∈ pureSubgroup n ∧
        (∀ i : Fin n, HasMinLen d (magDelta (res.2 i))) ∧
        (∀ i : Fin n, i.1 < k → HasMinLen (d + 1) (magDelta (res.2 i))) ∧
        (∀ i : Fin n,
          artinRep n res.1 ((res.2 i)⁻¹ * of i * res.2 i) = (u i)⁻¹ * of i * u i) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨(pureSubgroup n).one_mem, hu, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim,
        fun i ↦ by simp⟩
    | succ k ih =>
      intro hk
      have hk_lt : k < n := hk
      have ihk := ih (Nat.le_of_lt hk_lt)
      set prev := ((List.finRange n).take k).foldl (fun st j ↦ sweepStep j st) (1, u)
      have hget : (List.finRange n)[k]? = some ⟨k, hk_lt⟩ := by
        rw [List.getElem?_eq_getElem (by simp only [List.length_finRange]; exact hk_lt),
          List.getElem_finRange]; rfl
      have htake_succ : (List.finRange n).take (k + 1) =
          (List.finRange n).take k ++ [⟨k, hk_lt⟩] := by
        rw [List.take_add_one, hget, Option.toList_some]
      have hres_eq : ((List.finRange n).take (k + 1)).foldl (fun st j ↦ sweepStep j st) (1, u) =
          sweepStep ⟨k, hk_lt⟩ prev := by
        rw [htake_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only; rw [hres_eq]
      have hstep := sweepStep_prop hd ⟨k, hk_lt⟩ prev.1 prev.2 ihk.1 ihk.2.1 ihk.2.2.1
      refine ⟨hstep.1, hstep.2.1, fun i hi ↦ hstep.2.2.1 i (Nat.lt_succ_iff.mp hi), fun i ↦ ?_⟩
      change artinRep n (prev.1 * headConjHom ⟨k, hk_lt⟩ (prev.2 ⟨k, hk_lt⟩))
        (((sweepStep ⟨k, hk_lt⟩ prev).2 i)⁻¹ * of i * (sweepStep ⟨k, hk_lt⟩ prev).2 i) = _
      rw [MonoidHom.map_mul (artinRep n), MulAut.mul_apply]
      erw [hstep.2.2.2 i]; exact ihk.2.2.2 i
  have hfull := htake n (le_refl n)
  have htake_n : (List.finRange n).take n = List.finRange n := by rw [List.take_of_length_le]; simp
  dsimp only [sweepRound]; rw [← htake_n]
  exact ⟨hfull.1, fun i ↦ hfull.2.2.1 i i.2, hfull.2.2.2⟩

private noncomputable def sweepIter {n : ℕ} :
    ℕ → (Fin n → ReducedFreeGroup n) →
      HomotopyWeldedBraidGroup n × (Fin n → ReducedFreeGroup n)
  | 0, u => (1, u)
  | k + 1, u => let st := sweepIter k u; let st' := sweepRound st.2; (st.1 * st'.1, st'.2)

private lemma sweepIter_spec {n : ℕ} (k : ℕ) (u : Fin n → ReducedFreeGroup n) :
    let res := sweepIter k u
    res.1 ∈ pureSubgroup n ∧
      (∀ i : Fin n, HasMinLen (k + 1) (magDelta (res.2 i))) ∧
      (∀ i : Fin n,
        artinRep n res.1 ((res.2 i)⁻¹ * of i * res.2 i) = (u i)⁻¹ * of i * u i) := by
  induction k with
  | zero =>
    refine ⟨(pureSubgroup n).one_mem, fun i ↦ hasMinLen_one_magDelta (u i), fun i ↦ ?_⟩
    change artinRep n 1 ((u i)⁻¹ * of i * u i) = (u i)⁻¹ * of i * u i; simp
  | succ k ih =>
    set st := sweepIter k u
    have hround := sweepRound_spec (d := k + 1) (by omega) st.2 ih.2.1
    refine ⟨(pureSubgroup n).mul_mem ih.1 hround.1, hround.2.1, fun i ↦ ?_⟩
    change artinRep n (st.1 * (sweepRound st.2).1)
      (((sweepRound st.2).2 i)⁻¹ * of i * (sweepRound st.2).2 i) = _
    rw [MonoidHom.map_mul (artinRep n), MulAut.mul_apply, hround.2.2 i, ih.2.2 i]

/-- Surjectivity of `artinRep n` onto basis-conjugating automorphisms of `ReducedFreeGroup n`:
every family of conjugators `u : Fin n → ReducedFreeGroup n` is realized by some
`b ∈ pureSubgroup n`. -/
theorem exists_pure_artinRep_eq_conj {n : ℕ} (u : Fin n → ReducedFreeGroup n) :
    ∃ b ∈ pureSubgroup n, ∀ i : Fin n,
      artinRep n b (ReducedFreeGroup.of i) = (u i)⁻¹ * ReducedFreeGroup.of i * u i := by
  have hspec := sweepIter_spec n u
  refine ⟨(sweepIter n u).1, hspec.1, fun i ↦ ?_⟩
  have hzero : magDelta ((sweepIter n u).2 i) = 0 := eq_zero_of_hasMinLen_succ (hspec.2.1 i)
  have hmag : (magnusHom n ((sweepIter n u).2 i)).1 = (magnusHom n 1).1 := by
    rw [map_one, Units.val_one]; exact sub_eq_zero.mp hzero
  have hone : (sweepIter n u).2 i = 1 := ReducedFreeGroup.magnusHom_injective n (Units.ext hmag)
  have hact := hspec.2.2 i; rw [hone, inv_one, one_mul, mul_one] at hact; exact hact

end ConjugatorSurjectivity

end HomotopyWeldedBraidGroup

end Papers.arxiv_2405_04422
