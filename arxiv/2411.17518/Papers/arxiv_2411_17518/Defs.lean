module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard J. Nowakowski, Ethan J. Saunders,
   "Mis\`ere Cricket Pitch", arXiv:2411.17518, https://arxiv.org/abs/2411.17518. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Game.Misere
public import PaperLib.SetTheory.Game.Short
public import Mathlib.Data.PNat.Defs

import Mathlib.Data.List.FinRange

/-!
# Cricket Pitch Positions, Pre-Game Embedding, and Misère Outcomes

This module defines the combinatorial game Cricket Pitch under misère play (arXiv:2411.17518),
together with its canonical embedding into short combinatorial pre-games `SetTheory.PGame.{0}`
and recursive computable misère outcome functions, proved under standard Lean axioms:

1. **Board carrier (`CricketPitch`) and move mechanics**: pairs `(left, right)` of
   positive-integer bump lists indexed from the roller outward (`a_1, ..., a_m` and
   `b_1, ..., b_n` for `a_m ... a_1 ⊙ b_1 ... b_n`), role reversal `swap`, dead-bump truncation
   `cleanList`, Left and Right moves `rollLeft` and `rollRight`, and total bump measure `bumpSum`.
2. **Pre-game embedding and shortness (`toPGame`)**: well-founded embedding into
   `SetTheory.PGame.{0}`, hereditary finiteness `isShort_toPGame`, negation relabelling
   `neg_toPGame_relabelling`, and relabellings for `0`, `1 ⊙`, and `⊙ 1`.
3. **Misère win predicates, outcomes, and reduced boards**: computable win predicates
   `winsLeftFirst` and `winsRightFirst`, equivalence with `SetTheory.PGame.MisereWinsLeftFirst`
   and `SetTheory.PGame.MisereWinsRightFirst`, outcome classifier `outcome`, one-bump boards
   `leftBump` / `rightBump`, reducedness `SeqIsReduced` / `IsReduced`, and concrete checks.
-/

public section

namespace Papers.arxiv_2411_17518

open SetTheory

/-! ### 1. Board carrier, bump cleaning, moves, and total bump measure -/

/-- A Cricket Pitch board position `a_m ... a_1 ⊙ b_1 ... b_n`. Both `left` (`a_1, ..., a_m`)
and `right` (`b_1, ..., b_n`) store positive bump heights indexed from the roller outward. -/
@[ext]
structure CricketPitch : Type where
  /-- Bumps to the left of the roller, ordered from the roller outward (`a_1, ..., a_m`). -/
  left : List ℕ+
  /-- Bumps to the right of the roller, ordered from the roller outward (`b_1, ..., b_n`). -/
  right : List ℕ+
  deriving DecidableEq, Repr, Inhabited

/-- Truncate a list of natural-number heights at the first `0`, keeping the reachable prefix of
positive bumps. -/
def cleanList : List ℕ → List ℕ+
  | [] => []
  | 0 :: _ => []
  | (n + 1) :: t => Nat.succPNat n :: cleanList t

/-- Definitional unfolding of `cleanList`. -/
theorem cleanList_def (l : List ℕ) :
    cleanList l =
      match l with
      | [] => []
      | 0 :: _ => []
      | (n + 1) :: t => Nat.succPNat n :: cleanList t := by
  cases l with
  | nil => rfl
  | cons x t => cases x <;> rfl

/-- Cleaning the empty list returns `[]`. -/
@[simp] theorem cleanList_nil : cleanList [] = [] := by rfl

/-- Cleaning a list starting with `0` truncates the whole tail to `[]`. -/
@[simp] theorem cleanList_zero_cons (t : List ℕ) : cleanList (0 :: t) = [] := by rfl

/-- Cleaning a list starting with `n + 1` keeps `Nat.succPNat n` and cleans the tail. -/
@[simp] theorem cleanList_succ_cons (n : ℕ) (t : List ℕ) :
    cleanList ((n + 1) :: t) = Nat.succPNat n :: cleanList t := by rfl

/-- Cleaning a list whose head `x` is strictly positive preserves `x` as a `ℕ+`. -/
theorem cleanList_pos_cons {x : ℕ} (hx : 0 < x) (t : List ℕ) :
    cleanList (x :: t) = Nat.toPNat x hx :: cleanList t := by
  cases x with
  | zero => exact (Nat.lt_irrefl 0 hx).elim
  | succ n => rfl

/-- `cleanList l = []` holds iff `l` is empty or begins with `0`. -/
theorem cleanList_eq_nil_iff {l : List ℕ} :
    cleanList l = [] ↔ l = [] ∨ ∃ t : List ℕ, l = 0 :: t := by
  cases l with
  | nil => simp
  | cons x t => cases x <;> simp

/-- Cleaning commutes with appending after a prefix of strictly positive numbers. -/
theorem cleanList_append_of_pos {l₁ l₂ : List ℕ} (h : ∀ x ∈ l₁, 0 < x) :
    cleanList (l₁ ++ l₂) = cleanList l₁ ++ cleanList l₂ := by
  induction l₁ with
  | nil => simp
  | cons x t ih =>
    have hx : 0 < x := h x List.mem_cons_self
    have ht : ∀ y ∈ t, 0 < y := fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    rw [List.cons_append, cleanList_pos_cons hx, cleanList_pos_cons hx, ih ht, List.cons_append]

/-- Recovering the underlying values of a list of strictly positive numbers after `cleanList`. -/
theorem cleanList_of_forall_pos {l : List ℕ} (h : ∀ x ∈ l, 0 < x) :
    (cleanList l).map (·.val) = l := by
  induction l with
  | nil => simp
  | cons x t ih =>
    have hx : 0 < x := h x List.mem_cons_self
    have ht : ∀ y ∈ t, 0 < y := fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    rw [cleanList_pos_cons hx, List.map_cons, ih ht]
    rfl

/-- Cleaning the coercion of a `List ℕ+` recovers the original list. -/
@[simp]
theorem cleanList_map_val (m : List ℕ+) : cleanList (m.map (·.val)) = m := by
  induction m with
  | nil => simp
  | cons x t ih =>
    rw [List.map_cons, cleanList_pos_cons x.pos, ih]
    rfl

/-- The sum of bump heights after `cleanList` does not exceed the sum of the input list. -/
theorem sum_cleanList_le (l : List ℕ) : ((cleanList l).map (·.val)).sum ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x t ih =>
    cases x with
    | zero => simp
    | succ n =>
      rw [cleanList_succ_cons, List.map_cons, List.sum_cons, List.sum_cons]
      exact Nat.add_le_add_left ih (n + 1)

/-- The length of `cleanList l` does not exceed `l.length`. -/
theorem length_cleanList_le (l : List ℕ) : (cleanList l).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons x t ih =>
    cases x with
    | zero => simp
    | succ n =>
      simp only [cleanList_succ_cons, List.length_cons]
      exact Nat.succ_le_succ ih

/-- Membership in `cleanList l` characterizes entries preceded solely by positive numbers. -/
theorem mem_cleanList_iff {x : ℕ+} {l : List ℕ} :
    x ∈ cleanList l ↔ ∃ l₁ l₂ : List ℕ, l = l₁ ++ x.val :: l₂ ∧ ∀ y ∈ l₁, 0 < y := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases a with
    | zero =>
      simp only [cleanList_zero_cons, List.not_mem_nil, false_iff]
      rintro ⟨l₁, l₂, heq, hpos⟩
      cases l₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq
        exact Nat.ne_of_gt x.pos heq.1.symm
      | cons y l₁' =>
        simp only [List.cons_append, List.cons.injEq] at heq
        have hy := hpos y List.mem_cons_self
        omega
    | succ n =>
      rw [cleanList_succ_cons, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨l₁, l₂, rfl, hpos⟩)
        · exact ⟨[], t, rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩
        · exact ⟨(n + 1) :: l₁, l₂, rfl, fun y hy ↦
            (List.mem_cons.mp hy).elim (fun e ↦ e ▸ Nat.succ_pos n) (hpos y)⟩
      · rintro ⟨l₁, l₂, heq, hpos⟩
        cases l₁ with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          exact Or.inl (Subtype.ext heq.1.symm)
        | cons y l₁' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          exact Or.inr ⟨l₁', l₂, heq.2, fun z hz ↦ hpos z (List.mem_cons_of_mem y hz)⟩

/-- Every element of `cleanList l` appears as a value in `l`. -/
theorem mem_of_mem_cleanList {x : ℕ+} {l : List ℕ} (hx : x ∈ cleanList l) : x.val ∈ l := by
  obtain ⟨l₁, l₂, rfl, _⟩ := mem_cleanList_iff.mp hx
  simp

private theorem sum_map_pred_add_length (l : List ℕ+) :
    (l.map fun x ↦ x.val - 1).sum + l.length = (l.map (·.val)).sum := by
  induction l with
  | nil => simp
  | cons x t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hx : x.val - 1 + 1 = x.val := Nat.sub_add_cancel x.pos
    omega

/-- One-bump position `n ⊙` on the left side. -/
def leftBump (n : ℕ+) : CricketPitch := ⟨[n], []⟩

/-- One-bump position `⊙ n` on the right side. -/
def rightBump (n : ℕ+) : CricketPitch := ⟨[], [n]⟩

/-- Definitional unfolding of `leftBump`. -/
theorem leftBump_def (n : ℕ+) : leftBump n = ⟨[n], []⟩ := by rfl

/-- Definitional unfolding of `rightBump`. -/
theorem rightBump_def (n : ℕ+) : rightBump n = ⟨[], [n]⟩ := by rfl

@[simp] theorem leftBump_left (n : ℕ+) : (leftBump n).left = [n] := by rfl
@[simp] theorem leftBump_right (n : ℕ+) : (leftBump n).right = [] := by rfl
@[simp] theorem rightBump_left (n : ℕ+) : (rightBump n).left = [] := by rfl
@[simp] theorem rightBump_right (n : ℕ+) : (rightBump n).right = [n] := by rfl

namespace CricketPitch

/-- The empty Cricket Pitch board `⊙` with no bumps on either side. -/
instance instZero : Zero CricketPitch := ⟨⟨[], []⟩⟩

/-- Definitional unfolding of `(0 : CricketPitch)`. -/
theorem zero_def : (0 : CricketPitch) = ⟨[], []⟩ := by rfl

@[simp] theorem zero_left : (0 : CricketPitch).left = [] := by rfl
@[simp] theorem zero_right : (0 : CricketPitch).right = [] := by rfl

/-- Role-swapping involution turning the Cricket Pitch board around (`swap ⟨l, r⟩ = ⟨r, l⟩`). -/
def swap (G : CricketPitch) : CricketPitch := ⟨G.right, G.left⟩

/-- Definitional unfolding of `CricketPitch.swap`. -/
theorem swap_def (G : CricketPitch) : G.swap = ⟨G.right, G.left⟩ := by rfl

@[simp] theorem swap_left (G : CricketPitch) : G.swap.left = G.right := by rfl
@[simp] theorem swap_right (G : CricketPitch) : G.swap.right = G.left := by rfl
@[simp] theorem swap_swap (G : CricketPitch) : G.swap.swap = G := by cases G; rfl
@[simp] theorem swap_zero : (0 : CricketPitch).swap = 0 := by rfl
@[simp] theorem swap_mk (l r : List ℕ+) : (⟨l, r⟩ : CricketPitch).swap = ⟨r, l⟩ := by rfl

/-- Left move rolling the roller over `k` bumps on the left side, reducing each rolled bump by
`1` and truncating at the first resulting `0`. -/
def rollLeft (G : CricketPitch) (k : ℕ) : CricketPitch :=
  ⟨G.left.drop k,
    cleanList (((G.left.take k).reverse.map fun x ↦ x.val - 1) ++ G.right.map (·.val))⟩

/-- Definitional unfolding of `CricketPitch.rollLeft`. -/
theorem rollLeft_def (G : CricketPitch) (k : ℕ) :
    G.rollLeft k =
      ⟨G.left.drop k,
        cleanList (((G.left.take k).reverse.map fun x ↦ x.val - 1) ++ G.right.map (·.val))⟩ := by
  rfl

@[simp] theorem rollLeft_left (G : CricketPitch) (k : ℕ) :
    (G.rollLeft k).left = G.left.drop k := by rfl

@[simp] theorem rollLeft_right (G : CricketPitch) (k : ℕ) :
    (G.rollLeft k).right =
      cleanList (((G.left.take k).reverse.map fun x ↦ x.val - 1) ++ G.right.map (·.val)) := by
  rfl

@[simp] theorem rollLeft_zero (G : CricketPitch) : G.rollLeft 0 = G := by ext <;> simp

/-- Right move rolling the roller over `k` bumps on the right side, defined via `swap`. -/
def rollRight (G : CricketPitch) (k : ℕ) : CricketPitch := (G.swap.rollLeft k).swap

/-- Definitional unfolding of `CricketPitch.rollRight`. -/
theorem rollRight_def (G : CricketPitch) (k : ℕ) :
    G.rollRight k = (G.swap.rollLeft k).swap := by rfl

@[simp] theorem rollRight_left (G : CricketPitch) (k : ℕ) :
    (G.rollRight k).left =
      cleanList (((G.right.take k).reverse.map fun x ↦ x.val - 1) ++ G.left.map (·.val)) := by
  rfl

@[simp] theorem rollRight_right (G : CricketPitch) (k : ℕ) :
    (G.rollRight k).right = G.right.drop k := by rfl

@[simp] theorem rollRight_zero (G : CricketPitch) : G.rollRight 0 = G := by ext <;> simp

@[simp] theorem swap_rollLeft (G : CricketPitch) (k : ℕ) :
    (G.rollLeft k).swap = G.swap.rollRight k := by
  rw [rollRight_def, swap_swap]

@[simp] theorem swap_rollRight (G : CricketPitch) (k : ℕ) :
    (G.rollRight k).swap = G.swap.rollLeft k := by
  rw [rollRight_def, swap_swap]

/-- Sum of all bump heights on both sides of a Cricket Pitch board. -/
def bumpSum (G : CricketPitch) : ℕ :=
  (G.left.map (·.val)).sum + (G.right.map (·.val)).sum

/-- Definitional unfolding of `CricketPitch.bumpSum`. -/
theorem bumpSum_def (G : CricketPitch) :
    G.bumpSum = (G.left.map (·.val)).sum + (G.right.map (·.val)).sum := by rfl

@[simp] theorem bumpSum_swap (G : CricketPitch) : G.swap.bumpSum = G.bumpSum := by
  simpa [bumpSum_def] using Nat.add_comm (G.right.map (·.val)).sum (G.left.map (·.val)).sum

@[simp] theorem bumpSum_zero : (0 : CricketPitch).bumpSum = 0 := by rfl

@[simp] theorem bumpSum_mk (l r : List ℕ+) :
    (⟨l, r⟩ : CricketPitch).bumpSum = (l.map (·.val)).sum + (r.map (·.val)).sum := by rfl

/-- Every legal Left roll (`1 ≤ k ≤ G.left.length`) strictly decreases `bumpSum`. -/
theorem bumpSum_rollLeft_lt {G : CricketPitch} {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ G.left.length) : (G.rollLeft k).bumpSum < G.bumpSum := by
  rw [bumpSum_def, rollLeft_left, rollLeft_right, bumpSum_def]
  have hclean :
      ((cleanList (((G.left.take k).reverse.map fun x ↦ x.val - 1) ++
        G.right.map (·.val))).map (·.val)).sum ≤
      ((G.left.take k).reverse.map fun x ↦ x.val - 1).sum + (G.right.map (·.val)).sum :=
    (sum_cleanList_le _).trans_eq (List.sum_append ..)
  have hrev :
      ((G.left.take k).reverse.map fun x ↦ x.val - 1).sum =
        ((G.left.take k).map fun x ↦ x.val - 1).sum := by
    rw [List.map_reverse, List.sum_reverse]
  have hsub := sum_map_pred_add_length (G.left.take k)
  have hlen : 1 ≤ (G.left.take k).length := by
    rw [List.length_take]
    exact le_min hk1 (hk1.trans hk2)
  have hsplit :
      ((G.left.take k).map (·.val)).sum + ((G.left.drop k).map (·.val)).sum =
        (G.left.map (·.val)).sum := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  omega

/-- Every legal Right roll (`1 ≤ k ≤ G.right.length`) strictly decreases `bumpSum`. -/
theorem bumpSum_rollRight_lt {G : CricketPitch} {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ G.right.length) : (G.rollRight k).bumpSum < G.bumpSum := by
  rw [rollRight_def, bumpSum_swap, ← bumpSum_swap G]
  exact bumpSum_rollLeft_lt hk1 hk2

/-! ### 2. Canonical `SetTheory.PGame.{0}` embedding, shortness, and relabellings -/

/-- Canonical embedding of a Cricket Pitch position into combinatorial pre-games
`SetTheory.PGame.{0}` by well-founded recursion on `bumpSum`. -/
noncomputable def toPGame (G : CricketPitch) : SetTheory.PGame.{0} :=
  PGame.mk (Fin G.left.length) (Fin G.right.length)
    (fun i ↦ (G.rollLeft (i.1 + 1)).toPGame)
    (fun j ↦ (G.rollRight (j.1 + 1)).toPGame)
termination_by G.bumpSum
decreasing_by
  · exact bumpSum_rollLeft_lt (Nat.succ_pos i.1) i.isLt
  · exact bumpSum_rollRight_lt (Nat.succ_pos j.1) j.isLt

/-- Unfolding equation expressing `G.toPGame` as `PGame.mk`. -/
theorem toPGame_eq_mk (G : CricketPitch) :
    G.toPGame = PGame.mk (Fin G.left.length) (Fin G.right.length)
      (fun i ↦ (G.rollLeft (i.1 + 1)).toPGame)
      (fun j ↦ (G.rollRight (j.1 + 1)).toPGame) := by
  conv_lhs => rw [toPGame]

/-- Left move index type of `G.toPGame` is `Fin G.left.length`. -/
theorem leftMoves_toPGame (G : CricketPitch) : G.toPGame.LeftMoves = Fin G.left.length := by
  rw [toPGame_eq_mk, PGame.leftMoves_mk]

/-- Right move index type of `G.toPGame` is `Fin G.right.length`. -/
theorem rightMoves_toPGame (G : CricketPitch) : G.toPGame.RightMoves = Fin G.right.length := by
  rw [toPGame_eq_mk, PGame.rightMoves_mk]

/-- Left options of `G.toPGame` correspond to rolling left over `i.1 + 1` bumps. -/
theorem moveLeft_toPGame (G : CricketPitch) (i : G.toPGame.LeftMoves) :
    G.toPGame.moveLeft i = (G.rollLeft ((Equiv.cast (leftMoves_toPGame G) i).1 + 1)).toPGame :=
  PGame.moveLeft_of_eq_mk (toPGame_eq_mk G) (leftMoves_toPGame G) i

/-- Right options of `G.toPGame` correspond to rolling right over `j.1 + 1` bumps. -/
theorem moveRight_toPGame (G : CricketPitch) (j : G.toPGame.RightMoves) :
    G.toPGame.moveRight j =
      (G.rollRight ((Equiv.cast (rightMoves_toPGame G) j).1 + 1)).toPGame :=
  PGame.moveRight_of_eq_mk (toPGame_eq_mk G) (rightMoves_toPGame G) j

/-- Every Cricket Pitch position embeds as a hereditarily finite (short) pre-game. -/
theorem isShort_toPGame (G : CricketPitch) : G.toPGame.IsShort := by
  induction hn : G.bumpSum using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    rw [toPGame_eq_mk, PGame.isShort_mk_iff]
    refine ⟨inferInstance, inferInstance, fun i ↦ ?_, fun j ↦ ?_⟩
    · exact ih _ (hn ▸ bumpSum_rollLeft_lt (Nat.succ_pos i.1) i.isLt) _ rfl
    · exact ih _ (hn ▸ bumpSum_rollRight_lt (Nat.succ_pos j.1) j.isLt) _ rfl

private def relabellingOfEq {x y : PGame.{0}} (h : x = y) : PGame.Relabelling x y :=
  h ▸ PGame.Relabelling.refl x

private def mkRelabelling {xl xr yl yr : Type} (eL : xl ≃ yl) (eR : xr ≃ yr)
    {xL : xl → PGame.{0}} {xR : xr → PGame.{0}} {yL : yl → PGame.{0}} {yR : yr → PGame.{0}}
    (hL : ∀ i, PGame.Relabelling (xL i) (yL (eL i)))
    (hR : ∀ j, PGame.Relabelling (xR (eR.symm j)) (yR j)) :
    PGame.Relabelling (PGame.mk xl xr xL xR) (PGame.mk yl yr yL yR) :=
  PGame.Relabelling.mk eL eR hL hR

/-- Negating the pre-game of `G` is structurally relabelled to the pre-game of `G.swap`. -/
noncomputable def neg_toPGame_relabelling (G : CricketPitch) :
    PGame.Relabelling (-G.toPGame) G.swap.toPGame :=
  let eL : Fin G.right.length ≃ Fin G.swap.left.length :=
    ⟨Fin.cast (congrArg List.length (swap_left G).symm),
      Fin.cast (congrArg List.length (swap_left G)), fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eR : Fin G.left.length ≃ Fin G.swap.right.length :=
    ⟨Fin.cast (congrArg List.length (swap_right G).symm),
      Fin.cast (congrArg List.length (swap_right G)), fun _ ↦ rfl, fun _ ↦ rfl⟩
  let r1 := (relabellingOfEq (toPGame_eq_mk G)).negCongr
  let r2 : PGame.Relabelling
      (PGame.mk (Fin G.right.length) (Fin G.left.length)
        (fun j ↦ -(G.rollRight (j.1 + 1)).toPGame) (fun i ↦ -(G.rollLeft (i.1 + 1)).toPGame))
      (PGame.mk (Fin G.swap.left.length) (Fin G.swap.right.length)
        (fun j ↦ (G.swap.rollLeft (j.1 + 1)).toPGame)
        (fun i ↦ (G.swap.rollRight (i.1 + 1)).toPGame)) :=
    mkRelabelling eL eR
      (fun j ↦ by
        change PGame.Relabelling (-(G.rollRight (j.1 + 1)).toPGame)
          (G.swap.rollLeft (j.1 + 1)).toPGame
        rw [← swap_rollRight]
        exact neg_toPGame_relabelling (G.rollRight (j.1 + 1)))
      (fun i ↦ by
        change PGame.Relabelling (-(G.rollLeft (i.1 + 1)).toPGame)
          (G.swap.rollRight (i.1 + 1)).toPGame
        rw [← swap_rollLeft]
        exact neg_toPGame_relabelling (G.rollLeft (i.1 + 1)))
  let r3 := relabellingOfEq (toPGame_eq_mk G.swap).symm
  (r1.trans (relabellingOfEq (PGame.neg_mk _ _ _ _))).trans (r2.trans r3)
termination_by G.bumpSum
decreasing_by
  · exact bumpSum_rollRight_lt (Nat.succ_pos j.1) j.isLt
  · exact bumpSum_rollLeft_lt (Nat.succ_pos i.1) (Nat.succ_le_of_lt (by simpa using i.isLt))

/-- Structural relabelling between `(0 : CricketPitch).toPGame` and `0 : PGame`. -/
noncomputable def toPGame_zero_relabelling :
    PGame.Relabelling (0 : CricketPitch).toPGame (0 : PGame.{0}) :=
  let r1 := relabellingOfEq (toPGame_eq_mk 0)
  let r2 := mkRelabelling (Equiv.equivOfIsEmpty (Fin 0) PEmpty)
    (Equiv.equivOfIsEmpty (Fin 0) PEmpty) (fun i ↦ Fin.elim0 i) (fun j ↦ PEmpty.elim j)
  r1.trans (r2.trans (relabellingOfEq PGame.zero_def.symm))

/-- Structural relabelling between `(⟨[1], []⟩ : CricketPitch).toPGame` and `1 : PGame`. -/
noncomputable def toPGame_leftBump_one_relabelling :
    PGame.Relabelling (⟨[1], []⟩ : CricketPitch).toPGame (1 : PGame.{0}) :=
  let g : CricketPitch := ⟨[1], []⟩
  let eL : Fin 1 ≃ PUnit :=
    ⟨fun _ ↦ PUnit.unit, fun _ ↦ 0, fun i ↦ (Fin.eq_zero i).symm, fun _ ↦ rfl⟩
  let r1 := relabellingOfEq (toPGame_eq_mk g)
  let r2 : PGame.Relabelling
      (PGame.mk (Fin 1) (Fin 0)
        (fun i ↦ (g.rollLeft (i.1 + 1)).toPGame) (fun j ↦ (g.rollRight (j.1 + 1)).toPGame))
      (PGame.mk PUnit PEmpty (fun _ ↦ 0) PEmpty.elim) :=
    mkRelabelling eL (Equiv.equivOfIsEmpty (Fin 0) PEmpty)
      (fun i ↦ by
        have hi : i = 0 := Fin.eq_zero i
        have hroll : g.rollLeft (i.1 + 1) = 0 := by subst hi; decide
        rw [hroll]
        exact toPGame_zero_relabelling)
      (fun j ↦ PEmpty.elim j)
  r1.trans (r2.trans (relabellingOfEq PGame.one_def.symm))

/-- Structural relabelling between `(⟨[], [1]⟩ : CricketPitch).toPGame` and `-1 : PGame`. -/
noncomputable def toPGame_rightBump_one_relabelling :
    PGame.Relabelling (⟨[], [1]⟩ : CricketPitch).toPGame (-1 : PGame.{0}) :=
  (neg_toPGame_relabelling ⟨[1], []⟩).symm.trans toPGame_leftBump_one_relabelling.negCongr

/-! ### 3. Computable misère win predicates, outcome classes, and reduced positions -/

/-- Computable misère Left-first winning predicate on `CricketPitch`, defined by well-founded
recursion on `bumpSum`. -/
def winsLeftFirst (G : CricketPitch) : Bool :=
  G.left.isEmpty ||
    (List.finRange G.left.length).any fun i ↦ !(G.rollLeft (i.1 + 1)).swap.winsLeftFirst
termination_by G.bumpSum
decreasing_by
  rw [bumpSum_swap]
  exact bumpSum_rollLeft_lt (Nat.succ_pos i.1) i.isLt

/-- Computable misère Right-first winning predicate on `CricketPitch`, obtained via `swap`. -/
def winsRightFirst (G : CricketPitch) : Bool := G.swap.winsLeftFirst

/-- Recursive unfolding equality for `winsLeftFirst`. -/
theorem winsLeftFirst_def (G : CricketPitch) :
    G.winsLeftFirst =
      (G.left.isEmpty ||
        (List.finRange G.left.length).any fun i ↦ !(G.rollLeft (i.1 + 1)).winsRightFirst) := by
  conv_lhs => rw [winsLeftFirst]
  rfl

/-- Definitional unfolding of `winsRightFirst`. -/
theorem winsRightFirst_def (G : CricketPitch) : G.winsRightFirst = G.swap.winsLeftFirst := by
  rfl

@[simp] theorem winsRightFirst_swap (G : CricketPitch) :
    G.swap.winsRightFirst = G.winsLeftFirst := by
  rw [winsRightFirst_def, swap_swap]

@[simp] theorem winsLeftFirst_swap (G : CricketPitch) :
    G.swap.winsLeftFirst = G.winsRightFirst := by rfl

/-- Characterization of `G.winsLeftFirst = true`. -/
theorem winsLeftFirst_eq_true_iff (G : CricketPitch) :
    G.winsLeftFirst = true ↔
      G.left = [] ∨ ∃ i : Fin G.left.length, (G.rollLeft (i.1 + 1)).winsRightFirst = false := by
  rw [winsLeftFirst_def, Bool.or_eq_true, List.isEmpty_iff, List.any_eq_true]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨i, _, hi⟩
    exact ⟨i, by simpa using hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, List.mem_finRange i, by simp [hi]⟩

/-- Characterization of `G.winsLeftFirst = false`. -/
theorem winsLeftFirst_eq_false_iff (G : CricketPitch) :
    G.winsLeftFirst = false ↔
      G.left ≠ [] ∧ ∀ i : Fin G.left.length, (G.rollLeft (i.1 + 1)).winsRightFirst = true := by
  have h := not_congr (winsLeftFirst_eq_true_iff G)
  simp only [Bool.not_eq_true, not_or, not_exists, Bool.not_eq_false] at h
  exact h

/-- Characterization of `G.winsRightFirst = true`. -/
theorem winsRightFirst_eq_true_iff (G : CricketPitch) :
    G.winsRightFirst = true ↔
      G.right = [] ∨
        ∃ j : Fin G.right.length, (G.rollRight (j.1 + 1)).winsLeftFirst = false := by
  rw [winsRightFirst_def, winsLeftFirst_eq_true_iff, swap_left]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨j, hj⟩
    rw [← swap_rollRight, winsRightFirst_swap] at hj
    exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    rw [← swap_rollRight, winsRightFirst_swap]
    exact hj

/-- Characterization of `G.winsRightFirst = false`. -/
theorem winsRightFirst_eq_false_iff (G : CricketPitch) :
    G.winsRightFirst = false ↔
      G.right ≠ [] ∧ ∀ j : Fin G.right.length, (G.rollRight (j.1 + 1)).winsLeftFirst = true := by
  have h := not_congr (winsRightFirst_eq_true_iff G)
  simp only [Bool.not_eq_true, not_or, not_exists, Bool.not_eq_false] at h
  exact h

/-- `winsLeftFirst` coincides with `SetTheory.PGame.MisereWinsLeftFirst` on `G.toPGame`. -/
theorem winsLeftFirst_iff_pgame (G : CricketPitch) :
    G.winsLeftFirst = true ↔ G.toPGame.MisereWinsLeftFirst := by
  induction hn : G.bumpSum using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    rw [winsLeftFirst_eq_true_iff, toPGame_eq_mk, PGame.misereWinsLeftFirst_mk_iff]
    refine or_congr ?_ (exists_congr fun i ↦ ?_)
    · rw [List.eq_nil_iff_length_eq_zero]
      exact ⟨fun h ↦ h ▸ Fin.isEmpty, fun h ↦ by
        by_contra hne
        exact IsEmpty.false (⟨0, Nat.pos_of_ne_zero hne⟩ : Fin G.left.length)⟩
    · have hlt : (G.rollLeft (i.1 + 1)).swap.bumpSum < n := by
        rw [← hn, bumpSum_swap]
        exact bumpSum_rollLeft_lt (Nat.succ_pos i.1) i.isLt
      have ih1 := ih _ hlt (G.rollLeft (i.1 + 1)).swap rfl
      rw [winsLeftFirst_swap] at ih1
      have hneg := (neg_toPGame_relabelling (G.rollLeft (i.1 + 1))).symm.misereWinsLeftFirst_iff
      rw [PGame.misereWinsLeftFirst_neg_iff] at hneg
      rw [← Bool.not_eq_true, ih1, hneg]

/-- `winsRightFirst` coincides with `SetTheory.PGame.MisereWinsRightFirst` on `G.toPGame`. -/
theorem winsRightFirst_iff_pgame (G : CricketPitch) :
    G.winsRightFirst = true ↔ G.toPGame.MisereWinsRightFirst := by
  rw [winsRightFirst_def, winsLeftFirst_iff_pgame,
    (neg_toPGame_relabelling G).symm.misereWinsLeftFirst_iff,
    PGame.misereWinsLeftFirst_neg_iff]

/-- Misère outcome class (`L`, `R`, `N`, or `P`) of a Cricket Pitch board. -/
def outcome (G : CricketPitch) : PGame.MisereOutcome :=
  if G.winsLeftFirst then
    if G.winsRightFirst then .N else .L
  else
    if G.winsRightFirst then .R else .P

/-- Definitional unfolding of `CricketPitch.outcome`. -/
theorem outcome_def (G : CricketPitch) :
    G.outcome =
      if G.winsLeftFirst then
        if G.winsRightFirst then .N else .L
      else
        if G.winsRightFirst then .R else .P := by rfl

@[simp] theorem outcome_eq_L_iff {G : CricketPitch} :
    G.outcome = .L ↔ G.winsLeftFirst = true ∧ G.winsRightFirst = false := by
  rw [outcome_def]; cases G.winsLeftFirst <;> cases G.winsRightFirst <;> simp

@[simp] theorem outcome_eq_R_iff {G : CricketPitch} :
    G.outcome = .R ↔ G.winsLeftFirst = false ∧ G.winsRightFirst = true := by
  rw [outcome_def]; cases G.winsLeftFirst <;> cases G.winsRightFirst <;> simp

@[simp] theorem outcome_eq_N_iff {G : CricketPitch} :
    G.outcome = .N ↔ G.winsLeftFirst = true ∧ G.winsRightFirst = true := by
  rw [outcome_def]; cases G.winsLeftFirst <;> cases G.winsRightFirst <;> simp

@[simp] theorem outcome_eq_P_iff {G : CricketPitch} :
    G.outcome = .P ↔ G.winsLeftFirst = false ∧ G.winsRightFirst = false := by
  rw [outcome_def]; cases G.winsLeftFirst <;> cases G.winsRightFirst <;> simp

/-- `G.outcome` matches the misère outcome of the embedded pre-game `G.toPGame`. -/
theorem outcome_eq_pgame (G : CricketPitch) : G.outcome = G.toPGame.misereOutcome := by
  have hL := winsLeftFirst_iff_pgame G
  have hR := winsRightFirst_iff_pgame G
  cases h1 : G.winsLeftFirst <;> cases h2 : G.winsRightFirst <;>
    simp only [outcome_def, h1, h2, Bool.false_eq_true, ↓reduceIte] <;> symm
  · exact PGame.misereOutcome_eq_P_iff.mpr ⟨by simp [← hL, h1], by simp [← hR, h2]⟩
  · exact PGame.misereOutcome_eq_R_iff.mpr ⟨by simp [← hL, h1], by simp [← hR, h2]⟩
  · exact PGame.misereOutcome_eq_L_iff.mpr ⟨by simp [← hL, h1], by simp [← hR, h2]⟩
  · exact PGame.misereOutcome_eq_N_iff.mpr ⟨by simp [← hL, h1], by simp [← hR, h2]⟩

/-- Swapping the board reverses its misère outcome. -/
@[simp] theorem outcome_swap (G : CricketPitch) : G.swap.outcome = G.outcome.swap := by
  cases hL : G.winsLeftFirst <;> cases hR : G.winsRightFirst <;> simp [outcome_def, hL, hR]

/-- Predicate holding when `G` is a single-bump Cricket Pitch position (`n ⊙` or `⊙ n`). -/
def IsOneBump (G : CricketPitch) : Prop :=
  ∃ n : ℕ+, G = leftBump n ∨ G = rightBump n

/-- Definitional unfolding of `CricketPitch.IsOneBump`. -/
theorem isOneBump_def (G : CricketPitch) :
    G.IsOneBump = (∃ n : ℕ+, G = leftBump n ∨ G = rightBump n) := by rfl

/-- Characterization of `IsOneBump`. -/
theorem isOneBump_iff {G : CricketPitch} :
    G.IsOneBump ↔ ∃ n : ℕ+, G = leftBump n ∨ G = rightBump n := Iff.rfl

@[simp] theorem isOneBump_leftBump (n : ℕ+) : (leftBump n).IsOneBump := ⟨n, Or.inl rfl⟩
@[simp] theorem isOneBump_rightBump (n : ℕ+) : (rightBump n).IsOneBump := ⟨n, Or.inr rfl⟩

/-- `IsOneBump` is invariant under `swap`. -/
@[simp] theorem isOneBump_swap {G : CricketPitch} : G.swap.IsOneBump ↔ G.IsOneBump := by
  constructor <;> rintro ⟨n, h | h⟩
  · exact ⟨n, Or.inr (by rw [← swap_swap G, h]; rfl)⟩
  · exact ⟨n, Or.inl (by rw [← swap_swap G, h]; rfl)⟩
  · exact ⟨n, Or.inr (by rw [h]; rfl)⟩
  · exact ⟨n, Or.inl (by rw [h]; rfl)⟩

end CricketPitch

@[simp] theorem swap_leftBump (n : ℕ+) : (leftBump n).swap = rightBump n := by rfl
@[simp] theorem swap_rightBump (n : ℕ+) : (rightBump n).swap = leftBump n := by rfl

/-- A bump sequence `γ` is reduced if it is empty or its outermost bump `γ.getLast _` is even. -/
def SeqIsReduced (γ : List ℕ+) : Prop :=
  ∀ h : γ ≠ [], Even (γ.getLast h).val

/-- Definitional unfolding of `SeqIsReduced`. -/
theorem seqIsReduced_def (γ : List ℕ+) :
    SeqIsReduced γ = ∀ h : γ ≠ [], Even (γ.getLast h).val := by rfl

/-- Characterization of `SeqIsReduced`. -/
theorem seqIsReduced_iff {γ : List ℕ+} :
    SeqIsReduced γ ↔ ∀ h : γ ≠ [], Even (γ.getLast h).val := Iff.rfl

@[simp] theorem seqIsReduced_nil : SeqIsReduced [] := fun h ↦ (h rfl).elim
@[simp] theorem seqIsReduced_singleton (x : ℕ+) : SeqIsReduced [x] ↔ Even x.val := by
  simp [seqIsReduced_iff]

@[simp] theorem seqIsReduced_cons_cons (x y : ℕ+) (t : List ℕ+) :
    SeqIsReduced (x :: y :: t) ↔ SeqIsReduced (y :: t) := by
  simp [seqIsReduced_iff]

/-- Dropping any prefix of bumps preserves `SeqIsReduced`. -/
theorem SeqIsReduced.tail_drop {γ : List ℕ+} (h : SeqIsReduced γ) (k : ℕ) :
    SeqIsReduced (γ.drop k) := by
  intro hd
  have hlt : k < γ.length := by
    by_contra hge
    exact hd (List.drop_eq_nil_of_le (Nat.le_of_not_lt hge))
  have hγ : γ ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le k) hlt)
  rw [List.getLast_drop]
  exact h hγ

namespace CricketPitch

/-- A Cricket Pitch board `G` is reduced when both sides are reduced sequences. -/
def IsReduced (G : CricketPitch) : Prop :=
  SeqIsReduced G.left ∧ SeqIsReduced G.right

/-- Definitional unfolding of `CricketPitch.IsReduced` in terms of `SeqIsReduced`. -/
theorem isReduced_def (G : CricketPitch) :
    G.IsReduced = (SeqIsReduced G.left ∧ SeqIsReduced G.right) := by rfl

/-- Characterization of `CricketPitch.IsReduced`. -/
theorem isReduced_iff {G : CricketPitch} :
    G.IsReduced ↔ SeqIsReduced G.left ∧ SeqIsReduced G.right := Iff.rfl

@[simp] theorem isReduced_zero : (0 : CricketPitch).IsReduced :=
  ⟨seqIsReduced_nil, seqIsReduced_nil⟩

/-- Swapping preserves `IsReduced`. -/
theorem IsReduced.swap {G : CricketPitch} (h : G.IsReduced) : G.swap.IsReduced :=
  ⟨h.2, h.1⟩

@[simp] theorem isReduced_swap_iff {G : CricketPitch} : G.swap.IsReduced ↔ G.IsReduced :=
  ⟨fun h ↦ by simpa using h.swap, IsReduced.swap⟩

/-- The empty board has misère outcome `N`. -/
@[simp] theorem outcome_zero : (0 : CricketPitch).outcome = .N := by
  rw [outcome_eq_pgame, toPGame_zero_relabelling.misereOutcome_eq, PGame.misereOutcome_zero]

/-- The one-bump board `1 ⊙` has misère outcome `R`. -/
@[simp] theorem outcome_leftBump_one : (leftBump 1).outcome = .R := by
  rw [outcome_eq_pgame, leftBump_def, toPGame_leftBump_one_relabelling.misereOutcome_eq,
    PGame.misereOutcome_one]

/-- The one-bump board `⊙ 1` has misère outcome `L`. -/
@[simp] theorem outcome_rightBump_one : (rightBump 1).outcome = .L := by
  rw [outcome_eq_pgame, rightBump_def, toPGame_rightBump_one_relabelling.misereOutcome_eq,
    PGame.misereOutcome_neg_one]

end CricketPitch

/-- Concrete move trace from the introduction:
`2 3 2 ⊙ 4 2 --L(2)--> 2 ⊙ 2 1 4 2 --R(2)--> 2 1 0 ⊙ 4 2 = ⊙ 4 2`, where Left wins immediately.
-/
theorem intro_move_trace_example :
    let g0 : CricketPitch := ⟨[2, 3, 2], [4, 2]⟩
    let g1 : CricketPitch := ⟨[2], [2, 1, 4, 2]⟩
    let g2 : CricketPitch := ⟨[], [4, 2]⟩
    g0.rollLeft 2 = g1 ∧ g1.rollRight 2 = g2 ∧ g2.winsLeftFirst = true := by
  refine ⟨by decide, by decide, ?_⟩
  exact (CricketPitch.winsLeftFirst_eq_true_iff _).mpr (Or.inl rfl)

end Papers.arxiv_2411_17518
