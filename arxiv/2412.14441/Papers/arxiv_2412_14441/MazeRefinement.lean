module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin F. Stout, "Fine-Grained Computation
   in 3-Space: Matrix Multiplication and Graph Problems", arXiv:2412.14441,
   https://arxiv.org/abs/2412.14441. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14441.MazeBottomUp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5 Support: Top-Down 3-Matmul Binary Midpoint Refinement

This module proves the top-down path-marking phase of Theorem 5 (`thm:3dmaze`): at each dyadic
level, three general matrix multiplications per binary scale (`midOptAdd`/`midOptMul` for midpoint
discovery, and `bcastAdd`/`bcastMul` twice for left/right broadcasting) decompose active portal
pairs down to 1-hop union edges without dynamic routing, and recursing to level `0` marks the
exact vertex set of a globally shortest path of `M`.

## Main definitions

* `Papers.arxiv_2412_14441.midOptAdd`, `Papers.arxiv_2412_14441.midOptMul`,
  `Papers.arxiv_2412_14441.bcastAdd`, `Papers.arxiv_2412_14441.bcastMul`: associative
  black-box operations for the three `algAMatMulForN` calls per halving round.
* `Papers.arxiv_2412_14441.halveStep`, `Papers.arxiv_2412_14441.halveLoop`,
  `Papers.arxiv_2412_14441.topDownMark`: algebraic top-down path-marking recurrence.

## Main results

* `Papers.arxiv_2412_14441.halveLoop_spec`: exact `↔` characterization of the 3-matmul halving
  loop.
* `Papers.arxiv_2412_14441.topDownMark_marksShortestPath`: for every solvable
  `M : Maze3D (2 ^ q)`, `topDownMark` produces a `MarksShortestPath` marking of `M`.
-/

public section

namespace Papers.arxiv_2412_14441

/-! ### Top-Down 3-Matmul Binary Midpoint Halving Operations -/

/-- Lexicographic minimum on `Option (ℕ × ℕ)` (treating `none` as `+∞`) used as `opAdd` for
Matmul 1 (midpoint discovery). -/
@[expose] def midOptAdd : Option (ℕ × ℕ) → Option (ℕ × ℕ) → Option (ℕ × ℕ)
  | none, y => y
  | x, none => x
  | some a, some b =>
    if a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2) then some a else some b

/-- Associativity of `midOptAdd`. -/
theorem midOptAdd_assoc (x y z : Option (ℕ × ℕ)) :
    midOptAdd (midOptAdd x y) z = midOptAdd x (midOptAdd y z) := by
  cases x with
  | none => rfl
  | some a =>
    cases y with
    | none => rfl
    | some b =>
      cases z with
      | none =>
        dsimp only [midOptAdd]
        split_ifs <;> rfl
      | some c =>
        rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩; rcases c with ⟨c₁, c₂⟩
        by_cases h1 : a₁ < b₁ ∨ a₁ = b₁ ∧ a₂ ≤ b₂ <;>
        by_cases h2 : b₁ < c₁ ∨ b₁ = c₁ ∧ b₂ ≤ c₂ <;>
        by_cases h3 : a₁ < c₁ ∨ a₁ = c₁ ∧ a₂ ≤ c₂ <;>
        simp only [midOptAdd, h1, h2, h3, ite_true, ite_false] <;>
        (exfalso; omega)

/-- Midpoint-combining multiplication `opMul` for Matmul 1: adds voxel distances and keeps the
left operand's midpoint index. -/
@[expose] def midOptMul : Option (ℕ × ℕ) → Option (ℕ × ℕ) → Option (ℕ × ℕ)
  | some a, some b => some (a.1 + b.1, a.2)
  | _, _ => none

/-- Left matrix `A_s` for Matmul 1 at halving scale `s`: active at `(x, m)` iff `hp(x, m) = 2^s`. -/
@[expose] def midMatA {r : ℕ} (DU : Matrix (UnionPortal r) (UnionPortal r) MazeWeight) (s : ℕ) :
    Matrix (UnionPortal r) (UnionPortal r) (Option (ℕ × ℕ)) :=
  fun x m =>
    match readMazeWeight (DU x m) with
    | some (d, hp) => if hp = 2 ^ s then some (d, m.val) else none
    | none => none

theorem midMatA_apply {r : ℕ} (DU : Matrix (UnionPortal r) (UnionPortal r) MazeWeight) (s : ℕ)
    (x m : UnionPortal r) :
    midMatA DU s x m = match readMazeWeight (DU x m) with
      | some (d, hp) => if hp = 2 ^ s then some (d, m.val) else none
      | none => none := rfl

/-- Right matrix `B_s` for Matmul 1 at scale `s`: active at `(m, y)` iff `hp(m, y) ≤ 2^s`. -/
@[expose] def midMatB {r : ℕ} (DU : Matrix (UnionPortal r) (UnionPortal r) MazeWeight) (s : ℕ) :
    Matrix (UnionPortal r) (UnionPortal r) (Option (ℕ × ℕ)) :=
  fun m y =>
    match readMazeWeight (DU m y) with
    | some (d, hp) => if hp ≤ 2 ^ s then some (d, m.val) else none
    | none => none

theorem midMatB_apply {r : ℕ} (DU : Matrix (UnionPortal r) (UnionPortal r) MazeWeight) (s : ℕ)
    (m y : UnionPortal r) :
    midMatB DU s m y = match readMazeWeight (DU m y) with
      | some (d, hp) => if hp ≤ 2 ^ s then some (d, m.val) else none
      | none => none := rfl

/-- Midpoint matrix at scale `s` computed by Matmul 1 (`generalMatMulOpt midOptAdd midOptMul`). -/
@[expose] def midMatrix {r : ℕ} (DU : Matrix (UnionPortal r) (UnionPortal r) MazeWeight) (s : ℕ) :
    Matrix (UnionPortal r) (UnionPortal r) (Option (ℕ × ℕ)) :=
  fun x y =>
    match generalMatMulOpt midOptAdd midOptMul (midMatA DU s) (midMatB DU s) x y with
    | some v => v
    | none => none

/-- Boolean-OR broadcast addition `opAdd` for Matmul 2 and Matmul 3 (carrier `Bool × Option ℕ`). -/
@[expose] def bcastAdd (a b : Bool × Option ℕ) : Bool × Option ℕ :=
  (a.1 || b.1, none)

@[simp] theorem bcastAdd_fst (a b : Bool × Option ℕ) : (bcastAdd a b).1 = (a.1 || b.1) := rfl

/-- Associativity of `bcastAdd`. -/
theorem bcastAdd_assoc (a b c : Bool × Option ℕ) :
    bcastAdd (bcastAdd a b) c = bcastAdd a (bcastAdd b c) := by
  simp only [bcastAdd, Bool.or_assoc]

/-- Index-matching broadcast multiplication `opMul` for Matmul 2 and Matmul 3: outputs
`(true, none)` iff both operands carry `some` equal portal indices. -/
@[expose] def bcastMul (a b : Bool × Option ℕ) : Bool × Option ℕ :=
  match a.2, b.2 with
  | some i, some j => (decide (i = j), none)
  | _, _ => (false, none)

theorem bcastMul_fst_eq_true (a b : Bool × Option ℕ) :
    (bcastMul a b).1 = true ↔ ∃ i, a.2 = some i ∧ b.2 = some i := by
  rcases a with ⟨_, a2⟩; rcases b with ⟨_, b2⟩
  cases a2 <;> cases b2 <;> simp [bcastMul, eq_comm]

/-- Whether portal pair `(x, y)` splits at halving scale `s` (`2^s < hp(x, y)`). -/
@[expose] def shouldSplit {r : ℕ} (DU : Matrix (UnionPortal r) (UnionPortal r) MazeWeight) (s : ℕ)
    (x y : UnionPortal r) : Bool :=
  match readMazeWeight (DU x y) with
  | some (_, hp) => decide (2 ^ s < hp)
  | none => false

theorem shouldSplit_apply {r : ℕ} (DU : Matrix (UnionPortal r) (UnionPortal r) MazeWeight) (s : ℕ)
    (x y : UnionPortal r) :
    shouldSplit DU s x y = match readMazeWeight (DU x y) with
      | some (_, hp) => decide (2 ^ s < hp)
      | none => false := rfl

/-- Left-broadcast matrix `A₂` for Matmul 2: carries `some m` when `(x, y)` is active, splits at
scale `s`, and has midpoint `m` from `midMatrix DU s x y`. -/
@[expose] def bcastLeftA {r : ℕ} (DU : Matrix (UnionPortal r) (UnionPortal r) MazeWeight) (s : ℕ)
    (S : Matrix (UnionPortal r) (UnionPortal r) Bool) :
    Matrix (UnionPortal r) (UnionPortal r) (Bool × Option ℕ) :=
  fun x y =>
    if S x y && shouldSplit DU s x y then
      match midMatrix DU s x y with
      | some (_, m) => (false, some m)
      | none => (false, none)
    else (false, none)

theorem bcastLeftA_apply {r : ℕ} (DU : Matrix (UnionPortal r) (UnionPortal r) MazeWeight) (s : ℕ)
    (S : Matrix (UnionPortal r) (UnionPortal r) Bool) (x y : UnionPortal r) :
    bcastLeftA DU s S x y =
      if S x y && shouldSplit DU s x y then
        match midMatrix DU s x y with
        | some (_, m) => (false, some m)
        | none => (false, none)
      else (false, none) := by
  unfold bcastLeftA
  split_ifs
  · cases midMatrix DU s x y <;> rfl
  · rfl

/-- Static column-index matrix `B₂` for Matmul 2 (`Q(y, m) = (false, some m.val)`). -/
@[expose] def bcastColId (r : ℕ) :
    Matrix (UnionPortal r) (UnionPortal r) (Bool × Option ℕ) :=
  fun _ m => (false, some m.val)

theorem bcastColId_apply (r : ℕ) (x m : UnionPortal r) :
    bcastColId r x m = (false, some m.val) := rfl

/-- Static row-index matrix `A₃` for Matmul 3 (`P'(m, x) = (false, some m.val)`). -/
@[expose] def bcastRowId (r : ℕ) :
    Matrix (UnionPortal r) (UnionPortal r) (Bool × Option ℕ) :=
  fun m _ => (false, some m.val)

theorem bcastRowId_apply (r : ℕ) (m x : UnionPortal r) :
    bcastRowId r m x = (false, some m.val) := rfl

/-- Single halving step at scale `s` using the three general matrix products (`midMatrix`,
`bcastLeftA * bcastColId`, and `bcastRowId * bcastLeftA`). -/
@[expose] def halveStep {r : ℕ} (DU : Matrix (UnionPortal r) (UnionPortal r) MazeWeight) (s : ℕ)
    (S : Matrix (UnionPortal r) (UnionPortal r) Bool) :
    Matrix (UnionPortal r) (UnionPortal r) Bool :=
  fun x y =>
    let keep := S x y && !shouldSplit DU s x y
    let fromL :=
      match generalMatMulOpt bcastAdd bcastMul (bcastLeftA DU s S) (bcastColId r) x y with
      | some v => v.1
      | none => false
    let fromR :=
      match generalMatMulOpt bcastAdd bcastMul (bcastRowId r) (bcastLeftA DU s S) x y with
      | some v => v.1
      | none => false
    keep || fromL || fromR

theorem halveStep_apply {r : ℕ} (DU : Matrix (UnionPortal r) (UnionPortal r) MazeWeight) (s : ℕ)
    (S : Matrix (UnionPortal r) (UnionPortal r) Bool) (x y : UnionPortal r) :
    halveStep DU s S x y =
      ((S x y && !shouldSplit DU s x y) ||
        (match generalMatMulOpt bcastAdd bcastMul (bcastLeftA DU s S) (bcastColId r) x y with
         | some v => v.1 | none => false) ||
        (match generalMatMulOpt bcastAdd bcastMul (bcastRowId r) (bcastLeftA DU s S) x y with
         | some v => v.1 | none => false)) := by
  unfold halveStep
  cases generalMatMulOpt bcastAdd bcastMul (bcastLeftA DU s S) (bcastColId r) x y <;>
    cases generalMatMulOpt bcastAdd bcastMul (bcastRowId r) (bcastLeftA DU s S) x y <;> rfl

/-- `k`-round top-down halving loop running scales `k - 1, k - 2, ..., 0`. -/
@[expose] def halveLoop {r : ℕ} (DU : Matrix (UnionPortal r) (UnionPortal r) MazeWeight) :
    ℕ → Matrix (UnionPortal r) (UnionPortal r) Bool → Matrix (UnionPortal r) (UnionPortal r) Bool
  | 0, S => S
  | s + 1, S => halveLoop DU s (halveStep DU s S)

@[simp] theorem halveLoop_zero {r : ℕ} (DU : Matrix (UnionPortal r) (UnionPortal r) MazeWeight)
    (S : Matrix (UnionPortal r) (UnionPortal r) Bool) : halveLoop DU 0 S = S := rfl

@[simp] theorem halveLoop_succ {r : ℕ} (DU : Matrix (UnionPortal r) (UnionPortal r) MazeWeight)
    (s : ℕ) (S : Matrix (UnionPortal r) (UnionPortal r) Bool) :
    halveLoop DU (s + 1) S = halveLoop DU s (halveStep DU s S) := rfl

/-! ### Exact Semantics of Matmuls 1, 2, 3 and `halveLoop` -/

private theorem foldOpt_midOptAdd_spec {n : ℕ} (hn : 0 < n) (f : Fin n → Option (ℕ × ℕ)) :
    (∀ a, foldOpt midOptAdd (fun k => some (f k)) = some (some a) →
      (∃ k, f k = some a) ∧
      ∀ k b, f k = some b → a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)) ∧
    (foldOpt midOptAdd (fun k => some (f k)) = some none → ∀ k, f k = none) ∧
    (∃ v, foldOpt midOptAdd (fun k => some (f k)) = some v) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have h1 : foldOpt midOptAdd (fun k : Fin 1 => some (f k)) = some (f 0) :=
        foldOpt_one midOptAdd _
      rw [h1]
      refine ⟨fun a ha => ?_, fun hnone k => ?_, ⟨f 0, rfl⟩⟩
      · injection ha with ha'
        refine ⟨⟨0, ha'⟩, fun k b hb => ?_⟩
        rw [Fin.eq_zero k, ha'] at hb
        injection hb with hb'; subst hb'
        exact Or.inr ⟨rfl, le_rfl⟩
      · injection hnone with h0
        rw [Fin.eq_zero k]; exact h0
    | succ m =>
      rw [foldOpt_succ]
      obtain ⟨hprev_some, hprev_none, v, hv⟩ :=
        ih (Nat.succ_pos m) (fun k : Fin (m + 1) => f k.castSucc)
      rw [hv, optAdd_some_some]
      refine ⟨?_, ?_, ⟨midOptAdd v (f (Fin.last (m + 1))), rfl⟩⟩
      · intro a ha
        injection ha with ha'
        cases v with
        | none =>
          have hfl : f (Fin.last (m + 1)) = some a := by simpa [midOptAdd] using ha'
          have hall_none := hprev_none hv
          refine ⟨⟨Fin.last (m + 1), hfl⟩, fun k b => ?_⟩
          refine Fin.lastCases ?_ (fun k' => ?_) k
          · intro hb; rw [hfl] at hb; injection hb with hb'; subst hb'; exact Or.inr ⟨rfl, le_rfl⟩
          · intro hb; rw [hall_none k'] at hb; simp at hb
        | some v₀ =>
          obtain ⟨⟨k₀, hk₀⟩, hmin₀⟩ := hprev_some v₀ hv
          cases hlast : f (Fin.last (m + 1)) with
          | none =>
            have hva : v₀ = a := by
              rw [hlast] at ha'; dsimp only [midOptAdd] at ha'; exact Option.some.inj ha'
            subst hva
            refine ⟨⟨k₀.castSucc, hk₀⟩, fun k b => ?_⟩
            refine Fin.lastCases ?_ (fun k' => hmin₀ k' b) k
            · intro hb; rw [hlast] at hb; simp at hb
          | some v₁ =>
            rw [hlast] at ha'; dsimp only [midOptAdd] at ha'
            split_ifs at ha' with hcmp
            · have hva : v₀ = a := Option.some.inj ha'; subst hva
              refine ⟨⟨k₀.castSucc, hk₀⟩, fun k b => ?_⟩
              refine Fin.lastCases ?_ (fun k' => hmin₀ k' b) k
              · intro hb; rw [hlast] at hb; injection hb with hb'; subst hb'; exact hcmp
            · have hva : v₁ = a := Option.some.inj ha'; subst hva
              refine ⟨⟨Fin.last (m + 1), hlast⟩, fun k b => ?_⟩
              refine Fin.lastCases ?_ (fun k' => ?_) k
              · intro hb; rw [hlast] at hb; injection hb with hb'; subst hb'
                exact Or.inr ⟨rfl, le_rfl⟩
              · intro hb
                have hle := hmin₀ k' b hb
                rcases hle with hlt | ⟨heq, hle2⟩ <;> omega
      · intro hnone k
        injection hnone with hnone'
        cases v with
        | none =>
          have hfl : f (Fin.last (m + 1)) = none := by simpa [midOptAdd] using hnone'
          refine Fin.lastCases hfl (fun k' => hprev_none hv k') k
        | some v₀ =>
          cases hlast : f (Fin.last (m + 1)) with
          | none => rw [hlast] at hnone'; simp [midOptAdd] at hnone'
          | some v₁ =>
            rw [hlast] at hnone'; dsimp only [midOptAdd] at hnone'
            split_ifs at hnone'

private theorem foldOpt_bcastAdd_iff {n : ℕ} (hn : 0 < n) (f : Fin n → Bool × Option ℕ) :
    ∃ v, foldOpt bcastAdd (fun k => some (f k)) = some v ∧
      (v.1 = true ↔ ∃ k, (f k).1 = true) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨f 0, foldOpt_one bcastAdd _, ?_⟩
      constructor
      · intro h; exact ⟨0, h⟩
      · rintro ⟨k, hk⟩; rwa [Fin.eq_zero k] at hk
    | succ m =>
      rw [foldOpt_succ]
      obtain ⟨v, hv, hiff⟩ := ih (Nat.succ_pos m) (fun k : Fin (m + 1) => f k.castSucc)
      rw [hv, optAdd_some_some]
      refine ⟨bcastAdd v (f (Fin.last (m + 1))), rfl, ?_⟩
      simp only [bcastAdd, Bool.or_eq_true, hiff]
      constructor
      · rintro (⟨k', hk'⟩ | hlast)
        · exact ⟨k'.castSucc, hk'⟩
        · exact ⟨Fin.last (m + 1), hlast⟩
      · rintro ⟨k, hk⟩
        exact Fin.lastCases (fun h => Or.inr h) (fun k' h => Or.inl ⟨k', h⟩) k hk

/-- Exactness of `bcastLeftA * bcastColId` (Matmul 2) and `bcastRowId * bcastLeftA` (Matmul 3). -/
theorem halveStep_iff {r : ℕ} (DU : Matrix (UnionPortal r) (UnionPortal r) MazeWeight) (s : ℕ)
    (S : Matrix (UnionPortal r) (UnionPortal r) Bool) (x y : UnionPortal r) :
    halveStep DU s S x y = true ↔
      (S x y = true ∧ shouldSplit DU s x y = false) ∨
      (∃ z : UnionPortal r, S x z = true ∧ shouldSplit DU s x z = true ∧
        ∃ d, midMatrix DU s x z = some (d, y.val)) ∨
      (∃ z : UnionPortal r, S z y = true ∧ shouldSplit DU s z y = true ∧
        ∃ d, midMatrix DU s z y = some (d, x.val)) := by
  have hpos : 0 < unionCount r := unionCount_pos r
  obtain ⟨vL, hvL, hiffL⟩ := foldOpt_bcastAdd_iff hpos
    (fun k => bcastMul (bcastLeftA DU s S x k) (bcastColId r k y))
  obtain ⟨vR, hvR, hiffR⟩ := foldOpt_bcastAdd_iff hpos
    (fun k => bcastMul (bcastRowId r x k) (bcastLeftA DU s S k y))
  dsimp only [halveStep]
  rw [generalMatMulOpt_apply, generalMatMulOpt_apply, hvL, hvR]
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', hiffL, hiffR]
  have hL : (∃ z : UnionPortal r, (bcastMul (bcastLeftA DU s S x z) (bcastColId r z y)).1 = true) ↔
      (∃ z : UnionPortal r, S x z = true ∧ shouldSplit DU s x z = true ∧
        ∃ d, midMatrix DU s x z = some (d, y.val)) := by
    constructor <;> rintro ⟨z, hz⟩
    · dsimp only [bcastLeftA, bcastColId, bcastMul] at hz
      split_ifs at hz with hact
      · cases hm : midMatrix DU s x z with
        | none => simp [hm] at hz
        | some dm =>
          rw [hm] at hz
          simp only [decide_eq_true_eq] at hz
          simp only [Bool.and_eq_true] at hact
          exact ⟨z, hact.1, hact.2, dm.1, by rw [hm]; exact congrArg some (Prod.ext rfl hz)⟩
    · obtain ⟨hS, hsp, d, hm⟩ := hz
      refine ⟨z, ?_⟩
      dsimp only [bcastLeftA, bcastColId, bcastMul]
      simp [hS, hsp, hm]
  have hR : (∃ z : UnionPortal r, (bcastMul (bcastRowId r x z) (bcastLeftA DU s S z y)).1 = true) ↔
      (∃ z : UnionPortal r, S z y = true ∧ shouldSplit DU s z y = true ∧
        ∃ d, midMatrix DU s z y = some (d, x.val)) := by
    constructor <;> rintro ⟨z, hz⟩
    · dsimp only [bcastRowId, bcastLeftA, bcastMul] at hz
      split_ifs at hz with hact
      · cases hm : midMatrix DU s z y with
        | none => simp [hm] at hz
        | some dm =>
          rw [hm] at hz
          simp only [decide_eq_true_eq] at hz
          simp only [Bool.and_eq_true] at hact
          exact ⟨z, hact.1, hact.2, dm.1, by rw [hm]; exact congrArg some (Prod.ext rfl hz.symm)⟩
    · obtain ⟨hS, hsp, d, hm⟩ := hz
      refine ⟨z, ?_⟩
      dsimp only [bcastRowId, bcastLeftA, bcastMul]
      simp [hS, hsp, hm]
  rw [hL, hR, or_assoc]

/-- Midpoint optimality theorem: for `DU = dyadicUnionDist M r ox oy oz hfit`, every pair `(x, y)`
with `readMazeWeight (DU x y) = some (d, hp)` and `2 ^ s < hp ≤ 2 ^ (s + 1)` yields a valid
midpoint `m : UnionPortal r` in `midMatrix DU s x y = some (d, m.val)` splitting `(x, y)` into
two exact shortest sub-paths of hop counts `2 ^ s` and `hp₂ ≤ 2 ^ s` whose voxel distances sum
to `d`. -/
theorem midMatrix_exact {q : ℕ} (M : Maze3D (2 ^ q)) (r ox oy oz : ℕ)
    (hfit : ox + 2 ^ (r + 1) ≤ 2 ^ q ∧ oy + 2 ^ (r + 1) ≤ 2 ^ q ∧ oz + 2 ^ (r + 1) ≤ 2 ^ q)
    {s : ℕ} {x y : UnionPortal r} {d hp : ℕ}
    (hDU : readMazeWeight (dyadicUnionDist M r ox oy oz hfit x y) = some (d, hp))
    (hlo : 2 ^ s < hp) (hhi : hp ≤ 2 ^ (s + 1)) :
    ∃ (m : UnionPortal r) (d₁ d₂ hp₂ : ℕ),
      midMatrix (dyadicUnionDist M r ox oy oz hfit) s x y = some (d, m.val) ∧
      readMazeWeight (dyadicUnionDist M r ox oy oz hfit x m) = some (d₁, 2 ^ s) ∧
      readMazeWeight (dyadicUnionDist M r ox oy oz hfit m y) = some (d₂, hp₂) ∧
      hp₂ ≤ 2 ^ s ∧ d₁ + d₂ = d := by
  let W := dyadicUnionStep M r ox oy oz hfit
  let DU := dyadicUnionDist M r ox oy oz hfit
  have hpos : 0 < unionCount r := unionCount_pos r
  have ⟨hSD, _⟩ := dyadicUnionDist_spec M r ox oy oz hfit
  have hnoNeg : Cslib.Algorithms.ShortestPaths.NoNegCycle W := noNegCycle_mazeWeight W
  have hDU_eq : DU x y = mkMazeWeight d hp := (readMazeWeight_eq_some_iff _ d hp).mp hDU
  have hchild : ∀ oct, IsExactSubcubeDist M r (childOrigin r ox oy oz oct).1
      (childOrigin r ox oy oz oct).2.1 (childOrigin r ox oy oz oct).2.2
      (childFit hfit oct) (dyadicPortalDist M r (childOrigin r ox oy oz oct).1
        (childOrigin r ox oy oz oct).2.1 (childOrigin r ox oy oz oct).2.2 (childFit hfit oct)) :=
    fun oct => isExactSubcubeDist_dyadicPortalDist M r _ _ _ (childFit hfit oct)
  -- Step 1: obtain an optimal walk `wl` in `W` from `x` to `y` with weight `mkMazeWeight d hp`.
  have hpow_eq : DU = (1 + W) ^ (2 ^ algASquareRounds (unionCount r)) := by
    dsimp only [DU]
    rw [dyadicUnionDist_eq, Cslib.Algorithms.ShortestPaths.one_add_eq_withOneDiag hnoNeg]
  have ⟨wl, hwl_last, hwl_wt⟩ :
      ∃ wl : List (UnionPortal r), wl.getLastD x = y ∧
        Cslib.Algorithms.ShortestPaths.walkWeight W x wl = mkMazeWeight d hp := by
    rcases Cslib.Algorithms.ShortestPaths.exists_walk_of_one_add_pow W
        (2 ^ algASquareRounds (unionCount r)) x y with h0 | ⟨wl, _, hlast, hwt⟩
    · rw [← hpow_eq, hDU_eq] at h0
      have := congrArg readMazeWeight h0; simp at this
    · exact ⟨wl, hlast, hwt.trans (by rw [← hpow_eq, hDU_eq])⟩
  -- Step 2: discrete intermediate value theorem along `wl` finds a split with prefix hops = `2^s`.
  have hsplit_walk : ∀ (xs : List (UnionPortal r)) (u : UnionPortal r) (d₀ hp₀ t : ℕ),
      Cslib.Algorithms.ShortestPaths.walkWeight W u xs = mkMazeWeight d₀ hp₀ →
      t ≤ hp₀ →
      ∃ (p₁ p₂ : List (UnionPortal r)) (d₁ d₂ : ℕ),
        xs = p₁ ++ p₂ ∧
        Cslib.Algorithms.ShortestPaths.walkWeight W u p₁ = mkMazeWeight d₁ t ∧
        Cslib.Algorithms.ShortestPaths.walkWeight W (p₁.getLastD u) p₂ =
          mkMazeWeight d₂ (hp₀ - t) ∧
        d₁ + d₂ = d₀ := by
    intro xs
    induction xs with
    | nil =>
      intro u d₀ hp₀ t hwt ht
      rw [Cslib.Algorithms.ShortestPaths.walkWeight_nil, one_eq_mkMazeWeight] at hwt
      have hr := congrArg readMazeWeight hwt
      simp only [readMazeWeight_mk, Option.some.injEq, Prod.mk.injEq] at hr
      have ht0 : t = 0 := by omega
      subst ht0
      exact ⟨[], [], 0, 0, rfl, rfl, by simp [hr.2.symm], by omega⟩
    | cons v tl ih =>
      intro u d₀ hp₀ t hwt ht
      by_cases ht0 : t = 0
      · subst ht0
        exact ⟨[], v :: tl, 0, d₀, rfl, rfl, by simpa using hwt, by omega⟩
      · rw [Cslib.Algorithms.ShortestPaths.walkWeight_cons] at hwt
        obtain ⟨da, hpa, db, hpb, hea, heb, hds, hhps⟩ := mul_eq_mkMazeWeight hwt
        have hstep := unionStepMatrix_sound M r ox oy oz hfit _ hchild u v da hpa
          ((readMazeWeight_eq_some_iff _ da hpa).mpr (by
            dsimp only [W] at hea; rwa [dyadicUnionStep_eq] at hea))
        have hhpa_le : hpa ≤ 1 := by
          rcases hstep with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩ <;> omega
        have ht' : t - hpa ≤ hpb := by omega
        obtain ⟨p₁, p₂, d₁, d₂, rfl, hp₁_wt, hp₂_wt, hd₁₂⟩ := ih v db hpb (t - hpa) heb ht'
        refine ⟨v :: p₁, p₂, da + d₁, d₂, rfl, ?_, ?_, by omega⟩
        · rw [Cslib.Algorithms.ShortestPaths.walkWeight_cons, hea, hp₁_wt, mkMazeWeight_mul]
          congr 1; omega
        · rw [List.getLastD_cons, hp₂_wt]
          congr 1; omega
  obtain ⟨p₁, p₂, dw₁, dw₂, hwl_eq, hp₁_wt, hp₂_wt, hdw_sum⟩ :=
    hsplit_walk wl x d hp (2 ^ s) hwl_wt (le_of_lt hlo)
  set m₀ : UnionPortal r := p₁.getLastD x
  have hp₂_last : p₂.getLastD m₀ = y := by
    rw [← hwl_last, hwl_eq, List.getLastD_append]
  -- Step 3: triangle inequality forces `DU x m₀ = mkMazeWeight dw₁ (2^s)` and
  -- `DU m₀ y = mkMazeWeight dw₂ (hp - 2^s)`.
  have hle₁ : DU x m₀ ≤ mkMazeWeight dw₁ (2 ^ s) := hp₁_wt ▸ (hSD x m₀).1 ⟨p₁, rfl, rfl⟩
  have hle₂ : DU m₀ y ≤ mkMazeWeight dw₂ (hp - 2 ^ s) := hp₂_wt ▸ (hSD m₀ y).1 ⟨p₂, hp₂_last, rfl⟩
  obtain ⟨da, hpa, hDU₁, hcmp₁⟩ := le_mkMazeWeight hle₁
  obtain ⟨db, hpb, hDU₂, hcmp₂⟩ := le_mkMazeWeight hle₂
  have htri : ∀ z : UnionPortal r, DU x y ≤ DU x z * DU z y := fun z => by
    have h1 : ∀ a b : UnionPortal r, DU a b = 0 ∨
        ∃ l : List (UnionPortal r), l.getLastD a = b ∧
          Cslib.Algorithms.ShortestPaths.walkWeight W a l = DU a b := fun a b => by
      rcases Cslib.Algorithms.ShortestPaths.exists_walk_of_one_add_pow W
          (2 ^ algASquareRounds (unionCount r)) a b with h0 | ⟨l, _, hlast, hwt⟩
      · exact Or.inl (by rw [hpow_eq]; exact h0)
      · exact Or.inr ⟨l, hlast, by rw [hpow_eq]; exact hwt⟩
    rcases h1 x z with hz0 | ⟨l₁, hl₁, hw₁⟩
    · rw [hz0, zero_mul]; exact le_top
    · rcases h1 z y with hz0 | ⟨l₂, hl₂, hw₂⟩
      · rw [hz0, mul_zero]; exact le_top
      · rw [← hw₁, ← hw₂, ← hl₁, ← walkWeight_append]
        exact (hSD x y).1 ⟨l₁ ++ l₂, by rw [List.getLastD_append, hl₁, hl₂], rfl⟩
  have htri0 := htri m₀
  rw [hDU_eq, hDU₁, hDU₂, mkMazeWeight_mul, mkMazeWeight_le_iff] at htri0
  have hda : da = dw₁ := by
    rcases hcmp₁ with _ | ⟨_, _⟩ <;> rcases hcmp₂ with _ | ⟨_, _⟩ <;> omega
  have hdb : db = dw₂ := by
    rcases hcmp₁ with _ | ⟨_, _⟩ <;> rcases hcmp₂ with _ | ⟨_, _⟩ <;> omega
  have hhpa : hpa = 2 ^ s := by
    rcases hcmp₁ with _ | ⟨_, _⟩ <;> rcases hcmp₂ with _ | ⟨_, _⟩ <;> omega
  have hhpb : hpb = hp - 2 ^ s := by
    rcases hcmp₁ with _ | ⟨_, _⟩ <;> rcases hcmp₂ with _ | ⟨_, _⟩ <;> omega
  subst hda; subst hdb; subst hhpa; subst hhpb
  have hpb_le : hp - 2 ^ s ≤ 2 ^ s := by rw [pow_succ'] at hhi; omega
  -- Step 4: `m₀` is a feasible candidate in `midMatA`/`midMatB` achieving total distance `d`.
  have hfeas : midOptMul (midMatA DU s x m₀) (midMatB DU s m₀ y) = some (d, m₀.val) := by
    dsimp only [midMatA, midMatB, midOptMul]
    rw [(readMazeWeight_eq_some_iff _ da (2 ^ s)).mpr hDU₁,
      (readMazeWeight_eq_some_iff _ db (hp - 2 ^ s)).mpr hDU₂]
    simp [hpb_le, hdw_sum]
  -- Step 5: analyze `midMatrix DU s x y` via `foldOpt_midOptAdd_spec`.
  obtain ⟨hsome, hnone, v, hv⟩ :=
    foldOpt_midOptAdd_spec hpos (fun k => midOptMul (midMatA DU s x k) (midMatB DU s k y))
  cases v with
  | none =>
    have h0 := hnone hv m₀
    rw [hfeas] at h0; simp at h0
  | some dm =>
    obtain ⟨⟨m, hm_eq⟩, hmin⟩ := hsome dm hv
    have hle_m₀ := hmin m₀ (d, m₀.val) hfeas
    -- Unpack `hm_eq : midOptMul (midMatA DU s x m) (midMatB DU s m y) = some dm`.
    dsimp only [midMatA, midMatB, midOptMul] at hm_eq
    cases h1 : readMazeWeight (DU x m) with
    | none => simp [h1] at hm_eq
    | some p₁ =>
      cases h2 : readMazeWeight (DU m y) with
      | none => simp [h1, h2] at hm_eq
      | some p₂ =>
        rw [h1, h2] at hm_eq
        dsimp only at hm_eq
        split_ifs at hm_eq with hc₁ hc₂
        · injection hm_eq with hpair
          have htri_m := htri m
          rw [hDU_eq, (readMazeWeight_eq_some_iff _ p₁.1 p₁.2).mp h1,
            (readMazeWeight_eq_some_iff _ p₂.1 p₂.2).mp h2,
            mkMazeWeight_mul, mkMazeWeight_le_iff] at htri_m
          have hdm1 : dm.1 = p₁.1 + p₂.1 := (congrArg Prod.fst hpair).symm
          have hdm2 : dm.2 = m.val := (congrArg Prod.snd hpair).symm
          have hsum_eq : p₁.1 + p₂.1 = d := by
            rcases htri_m with _ | ⟨_, _⟩ <;> rcases hle_m₀ with _ | ⟨_, _⟩ <;> omega
          have hdm_eq : dm = (d, m.val) := Prod.ext (by omega) hdm2
          refine ⟨m, p₁.1, p₂.1, p₂.2, ?_, hc₁ ▸ h1, h2, hc₂, hsum_eq⟩
          dsimp only [midMatrix]; rw [generalMatMulOpt_apply]
          rw [hv, hdm_eq]

/-- Pure recursive binary expansion of a single pair `(x, y)` in `UnionPortal r` down `s` scales. -/
@[expose] def expandPair {r : ℕ} (DU : Matrix (UnionPortal r) (UnionPortal r) MazeWeight) :
    ℕ → UnionPortal r → UnionPortal r → List (UnionPortal r × UnionPortal r)
  | 0, x, y => [(x, y)]
  | s + 1, x, y =>
    if shouldSplit DU s x y then
      match midMatrix DU s x y with
      | some (_, mVal) =>
        if hm : mVal < unionCount r then
          let m : UnionPortal r := ⟨mVal, hm⟩
          expandPair DU s x m ++ expandPair DU s m y
        else []
      | none => []
    else expandPair DU s x y

private theorem expandPair_zero {r : ℕ} (DU : Matrix (UnionPortal r) (UnionPortal r) MazeWeight)
    (x y : UnionPortal r) : expandPair DU 0 x y = [(x, y)] := rfl

/-- Exact `↔` specification of `halveLoop`: `(a, b)` is active after `s` halving rounds iff
`(a, b) ∈ expandPair DU s x y` for some initially active pair `(x, y)` in `S`. -/
theorem halveLoop_spec {r : ℕ} (DU : Matrix (UnionPortal r) (UnionPortal r) MazeWeight) :
    ∀ (s : ℕ) (S : Matrix (UnionPortal r) (UnionPortal r) Bool) (a b : UnionPortal r),
      halveLoop DU s S a b = true ↔
        ∃ x y : UnionPortal r, S x y = true ∧ (a, b) ∈ expandPair DU s x y := by
  intro s
  induction s with
  | zero =>
    intro S a b
    dsimp only [halveLoop, expandPair]
    constructor
    · intro h; exact ⟨a, b, h, List.mem_singleton.mpr rfl⟩
    · rintro ⟨x, y, hS, hmem⟩
      rw [List.mem_singleton] at hmem
      have hx : a = x := congrArg Prod.fst hmem
      have hy : b = y := congrArg Prod.snd hmem
      subst hx; subst hy; exact hS
  | succ s ih =>
    intro S a b
    dsimp only [halveLoop]
    rw [ih (halveStep DU s S) a b]
    constructor
    · rintro ⟨u, v, huv, hmem⟩
      rw [halveStep_iff] at huv
      rcases huv with ⟨hS, hno⟩ | ⟨z, hS, hsp, d, hm⟩ | ⟨z, hS, hsp, d, hm⟩
      · refine ⟨u, v, hS, ?_⟩
        dsimp only [expandPair]
        simp [hno, hmem]
      · refine ⟨u, z, hS, ?_⟩
        dsimp only [expandPair]
        simp only [hsp, ite_true, hm, v.isLt, dite_true, Fin.eta, List.mem_append]
        exact Or.inl hmem
      · refine ⟨z, v, hS, ?_⟩
        dsimp only [expandPair]
        simp only [hsp, ite_true, hm, u.isLt, dite_true, Fin.eta, List.mem_append]
        exact Or.inr hmem
    · rintro ⟨x, y, hS, hmem⟩
      dsimp only [expandPair] at hmem
      by_cases hsp : shouldSplit DU s x y = true
      · simp only [hsp, ite_true] at hmem
        cases hm : midMatrix DU s x y with
        | none => simp [hm] at hmem
        | some dm =>
          rw [hm] at hmem
          by_cases hlt : dm.2 < unionCount r
          · simp only [hlt, dite_true, List.mem_append] at hmem
            let m : UnionPortal r := ⟨dm.2, hlt⟩
            rcases hmem with hmemL | hmemR
            · refine ⟨x, m, ?_, hmemL⟩
              rw [halveStep_iff]
              exact Or.inr (Or.inl ⟨y, hS, hsp, dm.1, hm⟩)
            · refine ⟨m, y, ?_, hmemR⟩
              rw [halveStep_iff]
              exact Or.inr (Or.inr ⟨x, hS, hsp, dm.1, hm⟩)
          · simp [hlt] at hmem
      · have hno : shouldSplit DU s x y = false := Bool.eq_false_iff.mpr hsp
        simp only [hno, Bool.false_eq_true, ite_false] at hmem
        refine ⟨x, y, ?_, hmem⟩
        rw [halveStep_iff]
        exact Or.inl ⟨hS, hno⟩

/-! ### Top-Down Recursive Path Marking and Exact Shortest-Path Soundness -/

/-- Project halved active union pairs `H` (`hp ≤ 1`) to the active-pair matrix of child octant
`oct`: an intra-octant pair `(u₁, u₂)` activates `(p₁, p₂)` in `oct`; an inter-octant pair
activates `(p, p)` at whichever endpoint lies in `oct`. -/
@[expose] def childActiveFromUnion (r : ℕ) (H : Matrix (UnionPortal r) (UnionPortal r) Bool)
    (oct : Coord3D 2) : Matrix (Portal r) (Portal r) Bool :=
  fun p₁ p₂ =>
    let u₁ := mkUnionPortal r oct p₁
    let u₂ := mkUnionPortal r oct p₂
    H u₁ u₂ ||
      (decide (p₁ = p₂) &&
        (List.finRange (unionCount r)).any fun w =>
          (unionOct w != oct) && (H u₁ w || H w u₁))

theorem childActiveFromUnion_apply (r : ℕ) (H : Matrix (UnionPortal r) (UnionPortal r) Bool)
    (oct : Coord3D 2) (p₁ p₂ : Portal r) :
    childActiveFromUnion r H oct p₁ p₂ =
      (H (mkUnionPortal r oct p₁) (mkUnionPortal r oct p₂) ||
        (decide (p₁ = p₂) &&
          (List.finRange (unionCount r)).any fun w =>
            (unionOct w != oct) &&
              (H (mkUnionPortal r oct p₁) w || H w (mkUnionPortal r oct p₁)))) := rfl

/-- Lift active parent pairs `A : Matrix (Portal (r + 1)) (Portal (r + 1)) Bool` into
`UnionPortal r` using `parentCandPortals` and active mask `act`. -/
@[expose] def liftParentActive (r : ℕ) (act : UnionPortal r → Bool)
    (A : Matrix (Portal (r + 1)) (Portal (r + 1)) Bool) :
    Matrix (UnionPortal r) (UnionPortal r) Bool :=
  fun u₁ u₂ =>
    act u₁ && act u₂ &&
      (List.finRange (portalCount (r + 1))).any fun p₁ =>
        (List.finRange (portalCount (r + 1))).any fun p₂ =>
          A p₁ p₂ && (u₁ ∈ parentCandPortals r p₁) && (u₂ ∈ parentCandPortals r p₂)

theorem liftParentActive_apply (r : ℕ) (act : UnionPortal r → Bool)
    (A : Matrix (Portal (r + 1)) (Portal (r + 1)) Bool) (u₁ u₂ : UnionPortal r) :
    liftParentActive r act A u₁ u₂ =
      (act u₁ && act u₂ &&
        (List.finRange (portalCount (r + 1))).any fun p₁ =>
          (List.finRange (portalCount (r + 1))).any fun p₂ =>
            A p₁ p₂ && (u₁ ∈ parentCandPortals r p₁) && (u₂ ∈ parentCandPortals r p₂)) := rfl

/-- Pure recursive top-down voxel-marking function matching Phase 2 of Theorem 5: at `r = 0`, marks
the single voxel `(ox, oy, oz)` iff some pair in `A` is active; at `r + 1`, lifts `A` to
`UnionPortal r`, runs `halveLoop` for `algASquareRounds (unionCount r)` rounds, projects to the 8
children via `childActiveFromUnion`, and recurses. -/
noncomputable def topDownMark {q : ℕ} (M : Maze3D (2 ^ q)) :
    (r ox oy oz : ℕ) →
    (ox + 2 ^ r ≤ 2 ^ q ∧ oy + 2 ^ r ≤ 2 ^ q ∧ oz + 2 ^ r ≤ 2 ^ q) →
    Matrix (Portal r) (Portal r) Bool → Coord3D (2 ^ q) → Bool
  | 0, ox, oy, oz, _, A, v =>
    decide (v.1.val = ox ∧ v.2.1.val = oy ∧ v.2.2.val = oz) &&
      (List.finRange (portalCount 0)).any fun p₁ =>
        (List.finRange (portalCount 0)).any fun p₂ => A p₁ p₂
  | r + 1, ox, oy, oz, hfit, A, v =>
    let act : UnionPortal r → Bool := fun u => (unionVoxel M r ox oy oz hfit u).isSome
    let DU := dyadicUnionDist M r ox oy oz hfit
    let S0 := liftParentActive r act A
    let H := halveLoop DU (algASquareRounds (unionCount r)) S0
    (List.finRange 8).any fun idx =>
      let oct := unflatOct idx
      let o := childOrigin r ox oy oz oct
      topDownMark M r o.1 o.2.1 o.2.2 (childFit hfit oct) (childActiveFromUnion r H oct) v

/-- Equation lemma for `topDownMark` at `r = 0`. -/
theorem topDownMark_zero {q : ℕ} (M : Maze3D (2 ^ q)) (ox oy oz : ℕ)
    (hfit : ox + 2 ^ 0 ≤ 2 ^ q ∧ oy + 2 ^ 0 ≤ 2 ^ q ∧ oz + 2 ^ 0 ≤ 2 ^ q)
    (A : Matrix (Portal 0) (Portal 0) Bool) (v : Coord3D (2 ^ q)) :
    topDownMark M 0 ox oy oz hfit A v =
      (decide (v.1.val = ox ∧ v.2.1.val = oy ∧ v.2.2.val = oz) &&
        (List.finRange (portalCount 0)).any fun p₁ =>
          (List.finRange (portalCount 0)).any fun p₂ => A p₁ p₂) := by rfl

/-- Equation lemma for `topDownMark` at `r + 1`. -/
theorem topDownMark_succ {q : ℕ} (M : Maze3D (2 ^ q)) (r ox oy oz : ℕ)
    (hfit : ox + 2 ^ (r + 1) ≤ 2 ^ q ∧ oy + 2 ^ (r + 1) ≤ 2 ^ q ∧ oz + 2 ^ (r + 1) ≤ 2 ^ q)
    (A : Matrix (Portal (r + 1)) (Portal (r + 1)) Bool) (v : Coord3D (2 ^ q)) :
    topDownMark M (r + 1) ox oy oz hfit A v =
      let act : UnionPortal r → Bool := fun u => (unionVoxel M r ox oy oz hfit u).isSome
      let DU := dyadicUnionDist M r ox oy oz hfit
      let S0 := liftParentActive r act A
      let H := halveLoop DU (algASquareRounds (unionCount r)) S0
      (List.finRange 8).any fun idx =>
        let oct := unflatOct idx
        let o := childOrigin r ox oy oz oct
        topDownMark M r o.1 o.2.1 o.2.2 (childFit hfit oct) (childActiveFromUnion r H oct) v := by
  rfl

/-- Every voxel marked by `topDownMark` lies inside the subcube `(r, ox, oy, oz)`. -/
theorem topDownMark_inSubcube {q : ℕ} (M : Maze3D (2 ^ q)) :
    ∀ (r ox oy oz : ℕ)
      (hfit : ox + 2 ^ r ≤ 2 ^ q ∧ oy + 2 ^ r ≤ 2 ^ q ∧ oz + 2 ^ r ≤ 2 ^ q)
      (A : Matrix (Portal r) (Portal r) Bool) (v : Coord3D (2 ^ q)),
      topDownMark M r ox oy oz hfit A v = true → inSubcube r ox oy oz v
  | 0, ox, oy, oz, _, _, v, hv => by
    dsimp only [topDownMark] at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    dsimp only [inSubcube]
    omega
  | r + 1, ox, oy, oz, hfit, A, v, hv => by
    dsimp only [topDownMark] at hv
    simp only [List.any_eq_true, List.mem_finRange, true_and] at hv
    obtain ⟨idx, hidx⟩ := hv
    have hin := topDownMark_inSubcube M r _ _ _ (childFit hfit (unflatOct idx)) _ v hidx
    rw [inSubcube_iff] at hin ⊢
    simp only [childOrigin_fst, childOrigin_snd_fst, childOrigin_snd_snd] at hin ⊢
    rcases hin with ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩
    have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
    have ha : (unflatOct idx).1.val * 2 ^ r ≤ 2 ^ r := by
      simpa using Nat.mul_le_mul_right (2 ^ r) (Nat.lt_succ_iff.mp (unflatOct idx).1.isLt)
    have hb : (unflatOct idx).2.1.val * 2 ^ r ≤ 2 ^ r := by
      simpa using Nat.mul_le_mul_right (2 ^ r) (Nat.lt_succ_iff.mp (unflatOct idx).2.1.isLt)
    have hc : (unflatOct idx).2.2.val * 2 ^ r ≤ 2 ^ r := by
      simpa using Nat.mul_le_mul_right (2 ^ r) (Nat.lt_succ_iff.mp (unflatOct idx).2.2.isLt)
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Linearity (union property) of `topDownMark` with respect to active-pair sets `A`:
`topDownMark M r ... A v = true ↔ ∃ p₁ p₂, A p₁ p₂ = true ∧`
`topDownMark M r ... (single p₁ p₂) v = true`. -/
theorem topDownMark_linear {q : ℕ} (M : Maze3D (2 ^ q)) :
    ∀ (r ox oy oz : ℕ)
      (hfit : ox + 2 ^ r ≤ 2 ^ q ∧ oy + 2 ^ r ≤ 2 ^ q ∧ oz + 2 ^ r ≤ 2 ^ q)
      (A : Matrix (Portal r) (Portal r) Bool) (v : Coord3D (2 ^ q)),
      topDownMark M r ox oy oz hfit A v = true ↔
        ∃ p₁ p₂ : Portal r, A p₁ p₂ = true ∧
          topDownMark M r ox oy oz hfit (fun a b => decide (a = p₁ ∧ b = p₂)) v = true := by
  intro r
  induction r with
  | zero =>
    intro ox oy oz hfit A v
    dsimp only [topDownMark]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_finRange, true_and]
    constructor
    · rintro ⟨hv, p₁, p₂, hA⟩
      exact ⟨p₁, p₂, hA, hv, p₁, p₂, rfl, rfl⟩
    · rintro ⟨p₁, p₂, hA, hv, _⟩
      exact ⟨hv, p₁, p₂, hA⟩
  | succ r ih =>
    intro ox oy oz hfit A v
    let act : UnionPortal r → Bool := fun u => (unionVoxel M r ox oy oz hfit u).isSome
    let DU := dyadicUnionDist M r ox oy oz hfit
    let L := algASquareRounds (unionCount r)
    have hlift_iff : ∀ (B : Matrix (Portal (r + 1)) (Portal (r + 1)) Bool) (u₁ u₂ : UnionPortal r),
        liftParentActive r act B u₁ u₂ = true ↔
          act u₁ = true ∧ act u₂ = true ∧
          ∃ p₁ p₂, B p₁ p₂ = true ∧ u₁ ∈ parentCandPortals r p₁ ∧ u₂ ∈ parentCandPortals r p₂ := by
      intro B u₁ u₂
      dsimp only [liftParentActive]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_finRange, true_and]
      tauto
    have hchild_iff : ∀ (H : Matrix (UnionPortal r) (UnionPortal r) Bool)
        (oct : Coord3D 2) (q₁ q₂ : Portal r),
        childActiveFromUnion r H oct q₁ q₂ = true ↔
          H (mkUnionPortal r oct q₁) (mkUnionPortal r oct q₂) = true ∨
          (q₁ = q₂ ∧ ∃ w : UnionPortal r, unionOct w ≠ oct ∧
            (H (mkUnionPortal r oct q₁) w = true ∨ H w (mkUnionPortal r oct q₁) = true)) := by
      intro H oct q₁ q₂
      dsimp only [childActiveFromUnion]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
        List.mem_finRange, true_and, bne_iff_ne]
    dsimp only [topDownMark]
    simp only [List.any_eq_true, List.mem_finRange, true_and]
    constructor
    · rintro ⟨idx, hidx⟩
      rw [ih _ _ _ (childFit hfit (unflatOct idx))] at hidx
      obtain ⟨q₁, q₂, hcq, hmark⟩ := hidx
      rw [hchild_iff] at hcq
      -- Extract an active `(u₁, u₂)` in `S0 = liftParentActive r act A` causing `hcq`.
      have hexS : ∃ u₁ u₂ : UnionPortal r,
          liftParentActive r act A u₁ u₂ = true ∧
          childActiveFromUnion r
            (halveLoop DU L (Matrix.of fun a b => decide (a = u₁ ∧ b = u₂)))
            (unflatOct idx) q₁ q₂ = true := by
        rcases hcq with hH | ⟨rfl, w, hw_ne, hHw | hHw⟩
        · obtain ⟨u₁, u₂, hS, hmem⟩ := (halveLoop_spec DU L _ _ _).mp hH
          refine ⟨u₁, u₂, hS, ?_⟩
          rw [hchild_iff]
          left
          exact (halveLoop_spec DU L _ _ _).mpr ⟨u₁, u₂, by simp, hmem⟩
        · obtain ⟨u₁, u₂, hS, hmem⟩ := (halveLoop_spec DU L _ _ _).mp hHw
          refine ⟨u₁, u₂, hS, ?_⟩
          rw [hchild_iff]
          right
          exact ⟨rfl, w, hw_ne, Or.inl ((halveLoop_spec DU L _ _ _).mpr ⟨u₁, u₂, by simp, hmem⟩)⟩
        · obtain ⟨u₁, u₂, hS, hmem⟩ := (halveLoop_spec DU L _ _ _).mp hHw
          refine ⟨u₁, u₂, hS, ?_⟩
          rw [hchild_iff]
          right
          exact ⟨rfl, w, hw_ne, Or.inr ((halveLoop_spec DU L _ _ _).mpr ⟨u₁, u₂, by simp, hmem⟩)⟩
      obtain ⟨u₁, u₂, hS, hcq_u⟩ := hexS
      rw [hlift_iff] at hS
      obtain ⟨hact₁, hact₂, p₁, p₂, hAp, hu₁_mem, hu₂_mem⟩ := hS
      refine ⟨p₁, p₂, hAp, idx, ?_⟩
      rw [ih _ _ _ (childFit hfit (unflatOct idx))]
      refine ⟨q₁, q₂, ?_, hmark⟩
      -- Monotonicity from `single (u₁, u₂)` to `liftParentActive r act (single (p₁, p₂))`.
      have hsub : liftParentActive r act
          (Matrix.of fun a b => decide (a = p₁ ∧ b = p₂)) u₁ u₂ = true := by
        rw [hlift_iff]
        exact ⟨hact₁, hact₂, p₁, p₂, by simp, hu₁_mem, hu₂_mem⟩
      rw [hchild_iff] at hcq_u ⊢
      rcases hcq_u with hH | ⟨rfl, w, hw_ne, hHw | hHw⟩
      · left
        obtain ⟨x, y, hxy, hmem⟩ := (halveLoop_spec DU L _ _ _).mp hH
        simp only [Matrix.of_apply, decide_eq_true_eq] at hxy
        exact (halveLoop_spec DU L _ _ _).mpr ⟨u₁, u₂, hsub, hxy.1 ▸ hxy.2 ▸ hmem⟩
      · right; refine ⟨rfl, w, hw_ne, Or.inl ?_⟩
        obtain ⟨x, y, hxy, hmem⟩ := (halveLoop_spec DU L _ _ _).mp hHw
        simp only [Matrix.of_apply, decide_eq_true_eq] at hxy
        exact (halveLoop_spec DU L _ _ _).mpr ⟨u₁, u₂, hsub, hxy.1 ▸ hxy.2 ▸ hmem⟩
      · right; refine ⟨rfl, w, hw_ne, Or.inr ?_⟩
        obtain ⟨x, y, hxy, hmem⟩ := (halveLoop_spec DU L _ _ _).mp hHw
        simp only [Matrix.of_apply, decide_eq_true_eq] at hxy
        exact (halveLoop_spec DU L _ _ _).mpr ⟨u₁, u₂, hsub, hxy.1 ▸ hxy.2 ▸ hmem⟩
    · rintro ⟨p₁, p₂, hAp, idx, hidx⟩
      refine ⟨idx, ?_⟩
      rw [ih _ _ _ (childFit hfit (unflatOct idx))] at hidx ⊢
      obtain ⟨q₁, q₂, hcq, hmark⟩ := hidx
      refine ⟨q₁, q₂, ?_, hmark⟩
      have hmono_lift : ∀ u₁ u₂,
          liftParentActive r act (Matrix.of fun a b => decide (a = p₁ ∧ b = p₂)) u₁ u₂ = true →
          liftParentActive r act A u₁ u₂ = true := by
        intro u₁ u₂ h
        rw [hlift_iff] at h ⊢
        obtain ⟨ha₁, ha₂, a, b, hab, hm₁, hm₂⟩ := h
        simp only [Matrix.of_apply, decide_eq_true_eq] at hab
        exact ⟨ha₁, ha₂, p₁, p₂, hAp, hab.1 ▸ hm₁, hab.2 ▸ hm₂⟩
      rw [hchild_iff] at hcq ⊢
      rcases hcq with hH | ⟨rfl, w, hw_ne, hHw | hHw⟩
      · left
        obtain ⟨u₁, u₂, hS, hmem⟩ := (halveLoop_spec DU L _ _ _).mp hH
        exact (halveLoop_spec DU L _ _ _).mpr ⟨u₁, u₂, hmono_lift u₁ u₂ hS, hmem⟩
      · right; refine ⟨rfl, w, hw_ne, Or.inl ?_⟩
        obtain ⟨u₁, u₂, hS, hmem⟩ := (halveLoop_spec DU L _ _ _).mp hHw
        exact (halveLoop_spec DU L _ _ _).mpr ⟨u₁, u₂, hmono_lift u₁ u₂ hS, hmem⟩
      · right; refine ⟨rfl, w, hw_ne, Or.inr ?_⟩
        obtain ⟨u₁, u₂, hS, hmem⟩ := (halveLoop_spec DU L _ _ _).mp hHw
        exact (halveLoop_spec DU L _ _ _).mpr ⟨u₁, u₂, hmono_lift u₁ u₂ hS, hmem⟩

/-- Main inductive exactness theorem for `topDownMark`: for any active pair `(p₁, p₂)` with finite
`dyadicPortalDist` `d`, running `topDownMark` on the singleton active pair `(p₁, p₂)` marks the
exact vertex set `v₁ :: l` of a `SubcubeWalk` from `v₁` to `v₂` of exact length `d`. -/
theorem topDownMark_single_exact {q : ℕ} (M : Maze3D (2 ^ q)) :
    ∀ (r ox oy oz : ℕ)
      (hfit : ox + 2 ^ r ≤ 2 ^ q ∧ oy + 2 ^ r ≤ 2 ^ q ∧ oz + 2 ^ r ≤ 2 ^ q)
      (p₁ p₂ : Portal r) (d hp : ℕ),
      readMazeWeight (dyadicPortalDist M r ox oy oz hfit p₁ p₂) = some (d, hp) →
      ∃ (v₁ v₂ : Coord3D (2 ^ q)) (l : List (Coord3D (2 ^ q))),
        portalVoxel M r ox oy oz hfit p₁ = some v₁ ∧
        portalVoxel M r ox oy oz hfit p₂ = some v₂ ∧
        SubcubeWalk M r ox oy oz v₁ l ∧ l.getLastD v₁ = v₂ ∧ l.length = d ∧
        ∀ v : Coord3D (2 ^ q),
          topDownMark M r ox oy oz hfit (fun a b => decide (a = p₁ ∧ b = p₂)) v = true ↔
            v ∈ v₁ :: l := by
  intro r
  induction r with
  | zero =>
    intro ox oy oz hfit p₁ p₂ d hp hread
    obtain ⟨v₁, v₂, l, hv₁, hv₂, hwalk, hlast, hlen⟩ :=
      (isExactSubcubeDist_dyadicPortalDist M 0 ox oy oz hfit p₁ p₂).1 d hp hread
    have hsing : ∀ x : Coord3D (2 ^ q), inSubcube 0 ox oy oz x ↔
        (x.1.val = ox ∧ x.2.1.val = oy ∧ x.2.2.val = oz) := fun x => by
      rw [inSubcube_iff]; omega
    have hv₁_eq := (hsing v₁).mp (hwalk.2 v₁ (List.mem_cons_self ..))
    have hd0 : d = 0 := by
      rw [dyadicPortalDist_zero, basePortalDist_apply] at hread
      split_ifs at hread with hboth
      · rw [readMazeWeight_mk] at hread
        injection hread with hpair
        exact (congrArg Prod.fst hpair).symm
      · simp at hread
    have hl0 : l = [] := List.eq_nil_of_length_eq_zero (hlen.trans hd0)
    subst hl0
    refine ⟨v₁, v₂, [], hv₁, hv₂, hwalk, hlast, hlen, fun v => ?_⟩
    dsimp only [topDownMark]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_finRange, true_and,
      List.mem_singleton]
    constructor
    · rintro ⟨⟨hx, hy, hz⟩, _⟩
      exact Prod.ext (Fin.ext (hx.trans hv₁_eq.1.symm))
        (Prod.ext (Fin.ext (hy.trans hv₁_eq.2.1.symm)) (Fin.ext (hz.trans hv₁_eq.2.2.symm)))
    · intro hv; subst hv
      exact ⟨hv₁_eq, ⟨p₁, p₂, rfl, rfl⟩⟩
  | succ r ih =>
    intro ox oy oz hfit p₁ p₂ d hp hread
    let act : UnionPortal r → Bool := fun u => (unionVoxel M r ox oy oz hfit u).isSome
    let W := dyadicUnionStep M r ox oy oz hfit
    let DU := dyadicUnionDist M r ox oy oz hfit
    let L := algASquareRounds (unionCount r)
    have ⟨hSD, hhp_lt⟩ := dyadicUnionDist_spec M r ox oy oz hfit
    have hsub_lift : ∀ (oct : Coord3D 2) (x : Coord3D (2 ^ q)),
        inSubcube r (childOrigin r ox oy oz oct).1 (childOrigin r ox oy oz oct).2.1
          (childOrigin r ox oy oz oct).2.2 x → inSubcube (r + 1) ox oy oz x := by
      intro oct x hx
      rw [inSubcube_iff] at hx ⊢
      simp only [childOrigin_fst, childOrigin_snd_fst, childOrigin_snd_snd] at hx ⊢
      rcases hx with ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩
      have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
      have ha : oct.1.val * 2 ^ r ≤ 2 ^ r := by
        simpa using Nat.mul_le_mul_right (2 ^ r) (Nat.lt_succ_iff.mp oct.1.isLt)
      have hb : oct.2.1.val * 2 ^ r ≤ 2 ^ r := by
        simpa using Nat.mul_le_mul_right (2 ^ r) (Nat.lt_succ_iff.mp oct.2.1.isLt)
      have hc : oct.2.2.val * 2 ^ r ≤ 2 ^ r := by
        simpa using Nat.mul_le_mul_right (2 ^ r) (Nat.lt_succ_iff.mp oct.2.2.isLt)
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    -- Obtain active voxels `v₁, v₂` and their unique active union portals `u₁, u₂`.
    obtain ⟨v₁, v₂, _, hv₁, hv₂, _, _, _⟩ :=
      (isExactSubcubeDist_dyadicPortalDist M (r + 1) ox oy oz hfit p₁ p₂).1 d hp hread
    obtain ⟨u₁, ⟨hu₁_mem, hu₁_vox⟩, hu₁_uniq⟩ :=
      (parentCandPortals_spec M r ox oy oz hfit p₁).2 v₁ hv₁
    obtain ⟨u₂, ⟨hu₂_mem, hu₂_vox⟩, hu₂_uniq⟩ :=
      (parentCandPortals_spec M r ox oy oz hfit p₂).2 v₂ hv₂
    -- `liftParentActive` on singleton `(p₁, p₂)` equals singleton `(u₁, u₂)`!
    have hS0_eq : ∀ a b : UnionPortal r,
        liftParentActive r act (fun c e => decide (c = p₁ ∧ e = p₂)) a b = true ↔
          a = u₁ ∧ b = u₂ := by
      intro a b
      dsimp only [liftParentActive]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_finRange, true_and]
      constructor
      · rintro ⟨⟨ha, hb⟩, c, e, ⟨⟨hc, he⟩, hma⟩, hmb⟩
        rw [hc] at hma; rw [he] at hmb
        obtain ⟨wa, hwa⟩ := Option.isSome_iff_exists.mp ha
        obtain ⟨wb, hwb⟩ := Option.isSome_iff_exists.mp hb
        have hva := (parentCandPortals_spec M r ox oy oz hfit p₁).1 a hma wa hwa
        have hvb := (parentCandPortals_spec M r ox oy oz hfit p₂).1 b hmb wb hwb
        have hwa' : wa = v₁ := Option.some.inj (hva.symm.trans hv₁)
        have hwb' : wb = v₂ := Option.some.inj (hvb.symm.trans hv₂)
        exact ⟨hu₁_uniq a ⟨hma, hwa' ▸ hwa⟩, hu₂_uniq b ⟨hmb, hwb' ▸ hwb⟩⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨by simp [act, hu₁_vox], by simp [act, hu₂_vox]⟩,
          p₁, p₂, ⟨⟨rfl, rfl⟩, hu₁_mem⟩, hu₂_mem⟩
    -- Extract `readMazeWeight (DU u₁ u₂) = some (d, hpU)` with `hpU < unionCount r ≤ 2 ^ L`.
    have hproj := projectUnionDistActive_eq M r ox oy oz hfit DU p₁ p₂
    have hDU_read : ∃ hpU, readMazeWeight (DU u₁ u₂) = some (d, hpU) ∧ hpU ≤ 2 ^ L := by
      rw [dyadicPortalDist_succ] at hread
      rw [hproj.1 v₁ v₂ u₁ u₂ hv₁ hv₂ hu₁_mem hu₁_vox hu₂_mem hu₂_vox] at hread
      rcases Option.eq_none_or_eq_some (readMazeWeight (DU u₁ u₂)) with hdu | ⟨⟨d', hp'⟩, hdu⟩
      · simp [hdu] at hread
      · rw [hdu, readMazeWeight_mk] at hread
        injection hread with hpair
        have hd_eq : d' = d := congrArg Prod.fst hpair
        have hlt := hhp_lt u₁ u₂ d' hp' hdu
        exact ⟨hp', hd_eq ▸ hdu, le_trans (le_of_lt hlt) (le_two_pow_algASquareRounds _)⟩
    obtain ⟨hpU, hDU_u₁u₂, hhpU_le⟩ := hDU_read
    -- Helper: mark predicate for an edge `(a, b)` in the 8 child subcubes.
    let edgeMarks (a b : UnionPortal r) (v : Coord3D (2 ^ q)) : Prop :=
      ∃ idx : Fin 8,
        let oct := unflatOct idx
        let o := childOrigin r ox oy oz oct
        topDownMark M r o.1 o.2.1 o.2.2 (childFit hfit oct)
          (childActiveFromUnion r (fun c e => decide (c = a ∧ e = b)) oct) v = true
    -- Show `topDownMark` at `r + 1` marks `v` iff an expanded edge marks `v`.
    have hmark_iff : ∀ v : Coord3D (2 ^ q),
        topDownMark M (r + 1) ox oy oz hfit (fun a b => decide (a = p₁ ∧ b = p₂)) v = true ↔
          ∃ ab ∈ expandPair DU L u₁ u₂, edgeMarks ab.1 ab.2 v := by
      intro v
      dsimp only [topDownMark, edgeMarks]
      simp only [List.any_eq_true, List.mem_finRange, true_and]
      have hH_iff : ∀ a b : UnionPortal r,
          halveLoop DU L (liftParentActive r act (fun c e => decide (c = p₁ ∧ e = p₂))) a b = true ↔
            (a, b) ∈ expandPair DU L u₁ u₂ := by
        intro a b
        rw [halveLoop_spec]
        constructor
        · rintro ⟨x, y, hS, hmem⟩
          obtain ⟨rfl, rfl⟩ := (hS0_eq x y).mp hS
          exact hmem
        · intro hmem
          exact ⟨u₁, u₂, (hS0_eq u₁ u₂).mpr ⟨rfl, rfl⟩, hmem⟩
      constructor
      · rintro ⟨idx, hidx⟩
        rw [topDownMark_linear] at hidx
        obtain ⟨q₁, q₂, hcq, hmq⟩ := hidx
        dsimp only [childActiveFromUnion] at hcq
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
          List.mem_finRange, true_and, bne_iff_ne] at hcq
        rcases hcq with hH | ⟨rfl, w, hw_ne, hHw | hHw⟩
        · refine ⟨(mkUnionPortal r (unflatOct idx) q₁, mkUnionPortal r (unflatOct idx) q₂),
            (hH_iff _ _).mp hH, idx, ?_⟩
          rw [topDownMark_linear]
          exact ⟨q₁, q₂, by simp [childActiveFromUnion], hmq⟩
        · refine ⟨(mkUnionPortal r (unflatOct idx) q₁, w), (hH_iff _ _).mp hHw, idx, ?_⟩
          rw [topDownMark_linear]
          refine ⟨q₁, q₁, ?_, hmq⟩
          dsimp only [childActiveFromUnion]
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
            List.mem_finRange, true_and, bne_iff_ne]
          exact Or.inr ⟨w, hw_ne, by simp⟩
        · refine ⟨(w, mkUnionPortal r (unflatOct idx) q₁), (hH_iff _ _).mp hHw, idx, ?_⟩
          rw [topDownMark_linear]
          refine ⟨q₁, q₁, ?_, hmq⟩
          dsimp only [childActiveFromUnion]
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
            List.mem_finRange, true_and, bne_iff_ne]
          exact Or.inr ⟨w, hw_ne, by simp⟩
      · rintro ⟨⟨a, b⟩, hab, idx, hidx⟩
        refine ⟨idx, ?_⟩
        rw [topDownMark_linear] at hidx ⊢
        obtain ⟨q₁, q₂, hcq, hmq⟩ := hidx
        refine ⟨q₁, q₂, ?_, hmq⟩
        dsimp only [childActiveFromUnion] at hcq ⊢
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
          List.mem_finRange, true_and, bne_iff_ne] at hcq ⊢
        rcases hcq with ⟨h1, h2⟩ | ⟨rfl, w, hw_ne, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · left; rw [h1, h2]; exact (hH_iff a b).mpr hab
        · right; refine ⟨rfl, w, hw_ne, Or.inl ?_⟩
          rw [h1, h2]; exact (hH_iff a b).mpr hab
        · right; refine ⟨rfl, w, hw_ne, Or.inr ?_⟩
          rw [h1, h2]; exact (hH_iff a b).mpr hab
    -- Key induction on halving scale `s`: any active pair `(x, y)` with `readMazeWeight (DU x y)
    -- = some (dx, hpx)` and `hpx ≤ 2 ^ s` realizes a `SubcubeWalk` in `(r + 1)` of exact length
    -- `dx` whose vertex set equals `⋃ ab ∈ expandPair DU s x y, {v | edgeMarks ab.1 ab.2 v}`!
    have hexpand_walk : ∀ (s : ℕ) (x y : UnionPortal r) (vx vy : Coord3D (2 ^ q)) (dx hpx : ℕ),
        unionVoxel M r ox oy oz hfit x = some vx →
        unionVoxel M r ox oy oz hfit y = some vy →
        readMazeWeight (DU x y) = some (dx, hpx) →
        hpx ≤ 2 ^ s →
        ∃ l : List (Coord3D (2 ^ q)),
          SubcubeWalk M (r + 1) ox oy oz vx l ∧ l.getLastD vx = vy ∧ l.length = dx ∧
          ∀ v, (∃ ab ∈ expandPair DU s x y, edgeMarks ab.1 ab.2 v) ↔ v ∈ vx :: l := by
      intro s
      induction s with
      | zero =>
        intro x y vx vy dx hpx hvx hvy hdu hhpx
        -- Here `hpx ≤ 1`, so `DU x y = W x y`!
        have hex_edge : (x = y ∧ dx = 0 ∧ hpx = 0) ∨
            (W x y = mkMazeWeight dx 1 ∧ hpx = 1) := by
          have hDU_eq := (readMazeWeight_eq_some_iff _ dx hpx).mp hdu
          have hpow_eq : DU = (1 + W) ^ (2 ^ L) := by
            dsimp only [DU]
            rw [dyadicUnionDist_eq,
              Cslib.Algorithms.ShortestPaths.one_add_eq_withOneDiag (noNegCycle_mazeWeight W)]
          rcases Cslib.Algorithms.ShortestPaths.exists_walk_of_one_add_pow W (2 ^ L) x y with
              h0 | ⟨wl, _, hlast, hwt⟩
          · rw [← hpow_eq, hDU_eq] at h0
            have := congrArg readMazeWeight h0; simp at this
          · rw [← hpow_eq, hDU_eq] at hwt
            -- Any walk of hop count `0` stays at `x`; hop count `1` has a single non-diag step!
            have hwalk_le1 : ∀ (zs : List (UnionPortal r)) (u : UnionPortal r) (d₀ h₀ : ℕ),
                Cslib.Algorithms.ShortestPaths.walkWeight W u zs = mkMazeWeight d₀ h₀ →
                h₀ ≤ 1 →
                (zs.getLastD u = u ∧ d₀ = 0 ∧ h₀ = 0) ∨
                (W u (zs.getLastD u) = mkMazeWeight d₀ 1 ∧ h₀ = 1) := by
              intro zs
              induction zs with
              | nil =>
                intro u d₀ h₀ hw _
                rw [Cslib.Algorithms.ShortestPaths.walkWeight_nil, one_eq_mkMazeWeight] at hw
                have hr := congrArg readMazeWeight hw
                simp only [readMazeWeight_mk, Option.some.injEq, Prod.mk.injEq] at hr
                exact Or.inl ⟨rfl, hr.1.symm, hr.2.symm⟩
              | cons z tl ihz =>
                intro u d₀ h₀ hw hh₀
                rw [Cslib.Algorithms.ShortestPaths.walkWeight_cons] at hw
                obtain ⟨da, ha, db, hb, hea, heb, hds, hhs⟩ := mul_eq_mkMazeWeight hw
                have hst := unionStepMatrix_sound M r ox oy oz hfit _
                  (fun oct => isExactSubcubeDist_dyadicPortalDist M r _ _ _ (childFit hfit oct))
                  u z da ha ((readMazeWeight_eq_some_iff _ da ha).mpr
                    (by dsimp only [W] at hea; rwa [dyadicUnionStep_eq] at hea))
                rw [List.getLastD_cons]
                rcases hst with ⟨rfl, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩
                · rw [Nat.zero_add] at hds hhs; subst hds; subst hhs
                  exact ihz u db hb heb hh₀
                · have hb0 : hb = 0 := by omega
                  subst hb0
                  rcases ihz z db 0 heb (Nat.zero_le 1) with ⟨hlast', rfl, _⟩ | ⟨_, h10⟩
                  · rw [hlast']; rw [Nat.add_zero] at hds; subst hds
                    exact Or.inr ⟨hea, by omega⟩
                  · omega
            rcases hwalk_le1 wl x dx hpx hwt (by simpa using hhpx) with
                ⟨hlx, hd0, hh0⟩ | ⟨hWxy, hh1⟩
            · exact Or.inl ⟨hlx.symm.trans hlast, hd0, hh0⟩
            · rw [hlast] at hWxy; exact Or.inr ⟨hWxy, hh1⟩
        -- Helper: for any active union portal `u` with voxel `vu`, marking `(u, u)` in its octant
        -- marks `{vu}`!
        have hdiag_mark : ∀ (u : UnionPortal r) (vu : Coord3D (2 ^ q)),
            unionVoxel M r ox oy oz hfit u = some vu →
            ∀ v, topDownMark M r (childOrigin r ox oy oz (unionOct u)).1
              (childOrigin r ox oy oz (unionOct u)).2.1 (childOrigin r ox oy oz (unionOct u)).2.2
              (childFit hfit (unionOct u))
              (fun c e => decide (c = unionChild u ∧ e = unionChild u)) v = true ↔ v = vu := by
          intro u vu hvu v
          obtain ⟨hin_u, hwh_u⟩ :=
            portalVoxel_spec M r _ _ _ (childFit hfit (unionOct u)) (unionChild u) hvu
          obtain ⟨d0, hp0, hread0, hd0_le⟩ :=
            (isExactSubcubeDist_dyadicPortalDist M r _ _ _ (childFit hfit (unionOct u))
              (unionChild u) (unionChild u)).2 vu vu [] hvu hvu
              ⟨hwh_u, fun z hz => by simp only [List.mem_singleton] at hz; subst hz; exact hin_u⟩
              rfl
          have hd0 : d0 = 0 := by simp at hd0_le; omega
          subst hd0
          obtain ⟨w₁, w₂, l0, hw₁, _, _, _, hlen0, hmark0⟩ :=
            ih _ _ _ (childFit hfit (unionOct u)) (unionChild u) (unionChild u) 0 hp0 hread0
          have hweq : w₁ = vu := Option.some.inj (hw₁.symm.trans hvu)
          have hl0 : l0 = [] := List.eq_nil_of_length_eq_zero hlen0
          subst hweq; subst hl0
          simpa using hmark0 v
        -- Case split: `x = y`, intra-octant edge, or inter-octant edge!
        rcases hex_edge with ⟨rfl, rfl, rfl⟩ | ⟨hWxy, rfl⟩
        · have hveq : vx = vy := Option.some.inj (hvx.symm.trans hvy)
          subst hveq
          obtain ⟨hin_x, hwh_x⟩ :=
            portalVoxel_spec M r _ _ _ (childFit hfit (unionOct x)) (unionChild x) hvx
          refine ⟨[], ⟨hwh_x, fun z hz => by
            simp only [List.mem_singleton] at hz; subst hz; exact hsub_lift _ _ hin_x⟩,
            rfl, rfl, fun v => ?_⟩
          rw [expandPair_zero]
          simp only [List.mem_singleton, exists_eq_left]
          dsimp only [edgeMarks]
          constructor
          · rintro ⟨idx, hidx⟩
            rw [topDownMark_linear] at hidx
            obtain ⟨q₁, q₂, hcq, hmq⟩ := hidx
            dsimp only [childActiveFromUnion] at hcq
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
              List.mem_finRange, true_and, bne_iff_ne] at hcq
            rcases hcq with ⟨h1, h2⟩ | ⟨rfl, w, hw_ne, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · have hoct : unflatOct idx = unionOct x := by
                have := congrArg unionOct h1; simpa using this
              have hq1 : q₁ = unionChild x := by
                have := congrArg unionChild h1; simpa using this
              have hq2 : q₂ = unionChild x := by
                have := congrArg unionChild h2; simpa using this
              subst hq1; subst hq2
              have hmq' : topDownMark M r (childOrigin r ox oy oz (unionOct x)).1
                  (childOrigin r ox oy oz (unionOct x)).2.1
                  (childOrigin r ox oy oz (unionOct x)).2.2
                  (childFit hfit (unionOct x))
                  (fun c e => decide (c = unionChild x ∧ e = unionChild x)) v = true := by
                rw [← hoct]; exact hmq
              exact (hdiag_mark x vx hvx v).mp hmq'
            · exfalso; exact hw_ne (by rw [h2, ← h1]; simp)
            · exfalso; exact hw_ne (by rw [h1, ← h2]; simp)
          · intro hv; rw [hv]
            refine ⟨flatOct (unionOct x), ?_⟩
            rw [topDownMark_linear]
            refine ⟨unionChild x, unionChild x, ?_, ?_⟩
            · dsimp only [childActiveFromUnion]
              simp [unflatOct_flatOct]
            · have hm := (hdiag_mark x vx hvx vx).mpr rfl
              simpa only [unflatOct_flatOct] using hm
        · -- `W x y = mkMazeWeight dx 1`: either `unionOct x = unionOct y` or inter-octant!
          dsimp only [W] at hWxy
          rw [dyadicUnionStep_eq] at hWxy
          rw [unionStepMatrix_apply] at hWxy
          by_cases hxy : x = y
          · simp only [hxy, ite_true] at hWxy
            have := congrArg readMazeWeight hWxy; simp at this
          · simp only [hxy, ite_false] at hWxy
            by_cases hsame : unionOct x = unionOct y
            · have hsame_t : (unionOct x = unionOct y) = True := eq_true hsame
              simp only [hsame_t, ite_true] at hWxy
              cases hdr : readMazeWeight (dyadicPortalDist M r
                  (childOrigin r ox oy oz (unionOct x)).1
                  (childOrigin r ox oy oz (unionOct x)).2.1
                  (childOrigin r ox oy oz (unionOct x)).2.2
                  (childFit hfit (unionOct x)) (unionChild x) (unionChild y)) with
              | none =>
                rw [hdr] at hWxy
                have := congrArg readMazeWeight hWxy; simp at this
              | some dhp =>
                rw [hdr] at hWxy
                have hr := congrArg readMazeWeight hWxy
                simp only [readMazeWeight_mk, Option.some.injEq, Prod.mk.injEq] at hr
                have hdx : dhp.1 = dx := hr.1
                obtain ⟨w₁, w₂, l, hw₁, hw₂, hwalk, hlast, hlen, hmark⟩ :=
                  ih _ _ _ (childFit hfit (unionOct x)) (unionChild x) (unionChild y)
                    dhp.1 dhp.2 hdr
                have hveq₁ : vx = w₁ := Option.some.inj (hvx.symm.trans hw₁)
                have hvy' : portalVoxel M r (childOrigin r ox oy oz (unionOct x)).1
                    (childOrigin r ox oy oz (unionOct x)).2.1
                    (childOrigin r ox oy oz (unionOct x)).2.2
                    (childFit hfit (unionOct x)) (unionChild y) = some vy := by
                  rw [unionVoxel_eq] at hvy; rwa [← hsame] at hvy
                have hveq₂ : vy = w₂ := Option.some.inj (hvy'.symm.trans hw₂)
                subst hveq₁; subst hveq₂
                refine ⟨l, ⟨hwalk.1, fun z hz => hsub_lift _ _ (hwalk.2 z hz)⟩,
                  hlast, hlen.trans hdx, fun v => ?_⟩
                rw [expandPair_zero]
                simp only [List.mem_singleton, exists_eq_left]
                dsimp only [edgeMarks]
                constructor
                · rintro ⟨idx, hidx⟩
                  rw [topDownMark_linear] at hidx
                  obtain ⟨q₁, q₂, hcq, hmq⟩ := hidx
                  dsimp only [childActiveFromUnion] at hcq
                  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
                    List.mem_finRange, true_and, bne_iff_ne] at hcq
                  rcases hcq with ⟨h1, h2⟩ | ⟨rfl, w, hw_ne, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
                  · have hoct : unflatOct idx = unionOct x := by
                      have := congrArg unionOct h1; simpa using this
                    have hq1 : q₁ = unionChild x := by
                      have := congrArg unionChild h1; simpa using this
                    have hq2 : q₂ = unionChild y := by
                      have := congrArg unionChild h2; simpa using this
                    subst hq1; subst hq2
                    have hmq' : topDownMark M r (childOrigin r ox oy oz (unionOct x)).1
                        (childOrigin r ox oy oz (unionOct x)).2.1
                        (childOrigin r ox oy oz (unionOct x)).2.2 (childFit hfit (unionOct x))
                        (fun c e => decide (c = unionChild x ∧ e = unionChild y)) v = true := by
                      rw [← hoct]; exact hmq
                    exact (hmark v).mp hmq'
                  · exfalso
                    have hoct : unflatOct idx = unionOct x := by
                      have := congrArg unionOct h1; simpa using this
                    exact hw_ne (by rw [h2, ← hsame, ← hoct])
                  · exfalso
                    have hoct : unflatOct idx = unionOct y := by
                      have := congrArg unionOct h2; simpa using this
                    exact hw_ne (by rw [h1, hsame, ← hoct])
                · intro hmem
                  refine ⟨flatOct (unionOct x), ?_⟩
                  rw [topDownMark_linear]
                  refine ⟨unionChild x, unionChild y, ?_, ?_⟩
                  · dsimp only [childActiveFromUnion]
                    rw [unflatOct_flatOct, mkUnionPortal_eta, hsame, mkUnionPortal_eta]
                    simp
                  · simpa only [unflatOct_flatOct] using (hmark v).mpr hmem
            · -- Inter-octant boundary edge `x → y` (`unionOct x ≠ unionOct y`, `dx = 1`)!
              simp only [hsame, ite_false] at hWxy
              split_ifs at hWxy with hadj
              · have hr := congrArg readMazeWeight hWxy
                simp only [readMazeWeight_mk, Option.some.injEq, Prod.mk.injEq] at hr
                have hdx : dx = 1 := hr.1.symm
                subst hdx
                simp only [Bool.and_eq_true] at hadj
                have hstat := hadj.1.1
                have ⟨hlt₁, hlt₂⟩ := staticUnionAdj_child_lt hstat
                have hdist : dist3D vx vy = 1 :=
                  (staticUnionAdj_spec M r ox oy oz hfit hvx hvy hlt₁ hlt₂ hsame).mp hstat
                obtain ⟨hin_x, hwh_x⟩ :=
                  portalVoxel_spec M r _ _ _ (childFit hfit (unionOct x)) (unionChild x) hvx
                obtain ⟨hin_y, hwh_y⟩ :=
                  portalVoxel_spec M r _ _ _ (childFit hfit (unionOct y)) (unionChild y) hvy
                refine ⟨[vy], ⟨⟨hwh_x, hdist, hwh_y⟩, fun z hz => ?_⟩, rfl, rfl, fun v => ?_⟩
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
                  rcases hz with rfl | rfl
                  · exact hsub_lift _ _ hin_x
                  · exact hsub_lift _ _ hin_y
                · rw [expandPair_zero]
                  simp only [exists_eq_left, List.mem_cons,
                    List.not_mem_nil, or_false]
                  dsimp only [edgeMarks]
                  constructor
                  · rintro ⟨idx, hidx⟩
                    rw [topDownMark_linear] at hidx
                    obtain ⟨q₁, q₂, hcq, hmq⟩ := hidx
                    dsimp only [childActiveFromUnion] at hcq
                    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
                      List.any_eq_true, List.mem_finRange, true_and, bne_iff_ne] at hcq
                    rcases hcq with ⟨h1, h2⟩ | ⟨rfl, w, hw_ne, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
                    · exfalso
                      have ho1 : unflatOct idx = unionOct x := by
                        have := congrArg unionOct h1; simpa using this
                      have ho2 : unflatOct idx = unionOct y := by
                        have := congrArg unionOct h2; simpa using this
                      exact hsame (ho1.symm.trans ho2)
                    · have hoct : unflatOct idx = unionOct x := by
                        have := congrArg unionOct h1; simpa using this
                      have hq1 : q₁ = unionChild x := by
                        have := congrArg unionChild h1; simpa using this
                      subst hq1
                      have hmq' : topDownMark M r (childOrigin r ox oy oz (unionOct x)).1
                          (childOrigin r ox oy oz (unionOct x)).2.1
                          (childOrigin r ox oy oz (unionOct x)).2.2 (childFit hfit (unionOct x))
                          (fun c e => decide (c = unionChild x ∧ e = unionChild x)) v = true := by
                        rw [← hoct]; exact hmq
                      exact Or.inl ((hdiag_mark x vx hvx v).mp hmq')
                    · have hoct : unflatOct idx = unionOct y := by
                        have := congrArg unionOct h2; simpa using this
                      have hq1 : q₁ = unionChild y := by
                        have := congrArg unionChild h2; simpa using this
                      subst hq1
                      have hmq' : topDownMark M r (childOrigin r ox oy oz (unionOct y)).1
                          (childOrigin r ox oy oz (unionOct y)).2.1
                          (childOrigin r ox oy oz (unionOct y)).2.2 (childFit hfit (unionOct y))
                          (fun c e => decide (c = unionChild y ∧ e = unionChild y)) v = true := by
                        rw [← hoct]; exact hmq
                      exact Or.inr ((hdiag_mark y vy hvy v).mp hmq')
                  · rintro (hv | hv)
                    · rw [hv]
                      refine ⟨flatOct (unionOct x), ?_⟩
                      rw [topDownMark_linear]
                      refine ⟨unionChild x, unionChild x, ?_, ?_⟩
                      · dsimp only [childActiveFromUnion]
                        simp only [unflatOct_flatOct, mkUnionPortal_eta, Bool.or_eq_true,
                          Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
                          List.mem_finRange, true_and, bne_iff_ne]
                        exact Or.inr ⟨y, Ne.symm hsame, by simp⟩
                      · simpa only [unflatOct_flatOct] using (hdiag_mark x vx hvx vx).mpr rfl
                    · rw [hv]
                      refine ⟨flatOct (unionOct y), ?_⟩
                      rw [topDownMark_linear]
                      refine ⟨unionChild y, unionChild y, ?_, ?_⟩
                      · dsimp only [childActiveFromUnion]
                        simp only [unflatOct_flatOct, mkUnionPortal_eta, Bool.or_eq_true,
                          Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
                          List.mem_finRange, true_and, bne_iff_ne]
                        exact Or.inr ⟨x, hsame, by simp⟩
                      · simpa only [unflatOct_flatOct] using (hdiag_mark y vy hvy vy).mpr rfl
              · have := congrArg readMazeWeight hWxy; simp at this
      | succ s ihs =>
        intro x y vx vy dx hpx hvx hvy hdu hhpx
        by_cases hgt : 2 ^ s < hpx
        · have hsp : shouldSplit DU s x y = true := by
            dsimp only [shouldSplit]; rw [hdu]; simp [hgt]
          obtain ⟨m, d₁, d₂, hp₂, hmid, hDU₁, hDU₂, hhp₂_le, hsum⟩ :=
            midMatrix_exact M r ox oy oz hfit hdu hgt hhpx
          change midMatrix DU s x y = some (dx, m.val) at hmid
          change readMazeWeight (DU x m) = some (d₁, 2 ^ s) at hDU₁
          change readMazeWeight (DU m y) = some (d₂, hp₂) at hDU₂
          -- Show `m` is active (`unionVoxel ... m = some vm`) since `hp(x, m) = 2 ^ s ≥ 1`!
          have hm_act : ∃ vm, unionVoxel M r ox oy oz hfit m = some vm := by
            have hpow_eq : DU = (1 + W) ^ (2 ^ L) := by
              dsimp only [DU]
              rw [dyadicUnionDist_eq,
                Cslib.Algorithms.ShortestPaths.one_add_eq_withOneDiag (noNegCycle_mazeWeight W)]
            have hDU₁_eq : DU x m = mkMazeWeight d₁ (2 ^ s) :=
              (readMazeWeight_eq_some_iff _ d₁ (2 ^ s)).mp hDU₁
            rcases Cslib.Algorithms.ShortestPaths.exists_walk_of_one_add_pow W (2 ^ L) x m with
                h0 | ⟨wl, _, hlast, hwt⟩
            · rw [← hpow_eq, hDU₁_eq] at h0
              have := congrArg readMazeWeight h0; simp at this
            · rw [← hpow_eq, hDU₁_eq] at hwt
              have hwt' : Cslib.Algorithms.ShortestPaths.walkWeight
                  (unionStepMatrix M r ox oy oz hfit fun oct =>
                    let o := childOrigin r ox oy oz oct
                    dyadicPortalDist M r o.1 o.2.1 o.2.2 (childFit hfit oct)) x wl =
                  mkMazeWeight d₁ (2 ^ s) := by
                dsimp only [W] at hwt
                rwa [dyadicUnionStep_eq] at hwt
              obtain ⟨_, hsnd⟩ := unionWalk_sound M r ox oy oz hfit _
                (fun oct => isExactSubcubeDist_dyadicPortalDist M r _ _ _ (childFit hfit oct))
                wl x d₁ (2 ^ s) hwt'
              rcases hsnd with ⟨_, _, h0⟩ | ⟨_, vm, _, _, hvm, _, _, _, _⟩
              · have : 0 < 2 ^ s := Nat.pow_pos (by decide); omega
              · rw [hlast] at hvm; exact ⟨vm, hvm⟩
          obtain ⟨vm, hvm⟩ := hm_act
          obtain ⟨l₁, hw₁, hl₁_last, hl₁_len, hm₁⟩ := ihs x m vx vm d₁ (2 ^ s) hvx hvm hDU₁ le_rfl
          obtain ⟨l₂, hw₂, hl₂_last, hl₂_len, hm₂⟩ := ihs m y vm vy d₂ hp₂ hvm hvy hDU₂ hhp₂_le
          refine ⟨l₁ ++ l₂, ?_, ?_, by simp [hl₁_len, hl₂_len, hsum], fun v => ?_⟩
          · refine ⟨hw₁.1.append (hl₁_last.symm ▸ hw₂.1), fun z hz => ?_⟩
            simp only [List.mem_cons, List.mem_append] at hz
            rcases hz with hz0 | hz₁ | hz₂
            · rw [hz0]; exact hw₁.2 vx (List.mem_cons_self ..)
            · exact hw₁.2 z (List.mem_cons_of_mem _ hz₁)
            · exact hw₂.2 z (List.mem_cons_of_mem _ hz₂)
          · rw [List.getLastD_append, hl₁_last, hl₂_last]
          · dsimp only [expandPair]
            simp only [hsp, ite_true, hmid, m.isLt, dite_true, Fin.eta, List.mem_append]
            constructor
            · rintro ⟨ab, hab₁ | hab₂, hmark_ab⟩
              · have hmem := (hm₁ v).mp ⟨ab, hab₁, hmark_ab⟩
                simp only [List.mem_cons, List.mem_append] at hmem ⊢
                rcases hmem with rfl | h1
                · exact Or.inl rfl
                · exact Or.inr (Or.inl h1)
              · have hmem := (hm₂ v).mp ⟨ab, hab₂, hmark_ab⟩
                simp only [List.mem_cons, List.mem_append] at hmem ⊢
                rcases hmem with rfl | h2
                · cases l₁ with
                  | nil =>
                    simp only [List.getLastD_nil] at hl₁_last
                    exact Or.inl hl₁_last.symm
                  | cons a as =>
                    refine Or.inr (Or.inl ?_)
                    rw [← hl₁_last]
                    have hne : (a :: as) ≠ [] := by simp
                    have hgd : ∀ (u₀ a₀ : Coord3D (2 ^ q)) (as₀ : List (Coord3D (2 ^ q))),
                        (a₀ :: as₀).getLastD u₀ = (a₀ :: as₀).getLast (by simp) := by
                      intro u₀ a₀ as₀
                      induction as₀ generalizing a₀ u₀ with
                      | nil => rfl
                      | cons b bs ihb =>
                        rw [List.getLastD_cons, ihb a₀ b]
                        symm; exact List.getLast_cons (List.cons_ne_nil b bs)
                    rw [hgd vx a as]; exact List.getLast_mem hne
                · exact Or.inr (Or.inr h2)
            · intro hmem
              simp only [List.mem_cons, List.mem_append] at hmem
              rcases hmem with hv0 | h1 | h2
              · rw [hv0]
                obtain ⟨ab, hab, hmark_ab⟩ := (hm₁ vx).mpr (List.mem_cons_self ..)
                exact ⟨ab, Or.inl hab, hmark_ab⟩
              · obtain ⟨ab, hab, hmark_ab⟩ := (hm₁ v).mpr (List.mem_cons_of_mem _ h1)
                exact ⟨ab, Or.inl hab, hmark_ab⟩
              · obtain ⟨ab, hab, hmark_ab⟩ := (hm₂ v).mpr (List.mem_cons_of_mem _ h2)
                exact ⟨ab, Or.inr hab, hmark_ab⟩
        · have hsp : shouldSplit DU s x y = false := by
            dsimp only [shouldSplit]; rw [hdu]; simp [hgt]
          obtain ⟨l, hw, hlast, hlen, hm⟩ := ihs x y vx vy dx hpx hvx hvy hdu (by omega)
          refine ⟨l, hw, hlast, hlen, fun v => ?_⟩
          dsimp only [expandPair]
          simp only [hsp, Bool.false_eq_true, ite_false]
          exact hm v
    -- Apply `hexpand_walk` at scale `L` to `(u₁, u₂)`!
    obtain ⟨l, hwalk, hlast, hlen, hmarks⟩ :=
      hexpand_walk L u₁ u₂ v₁ v₂ d hpU hu₁_vox hu₂_vox hDU_u₁u₂ hhpU_le
    refine ⟨v₁, v₂, l, hv₁, hv₂, hwalk, hlast, hlen, fun v => ?_⟩
    rw [hmark_iff v, hmarks v]

/-- Root active-pair matrix activating solely `(startPortal q, finishPortal q)`. -/
@[expose] def rootActive (q : ℕ) : Matrix (Portal q) (Portal q) Bool :=
  fun a b => decide (a = startPortal q ∧ b = finishPortal q)

theorem rootActive_apply (q : ℕ) (a b : Portal q) :
    rootActive q a b = decide (a = startPortal q ∧ b = finishPortal q) := rfl

/-- **Top-Down Shortest-Path Marking Theorem**: For every solvable 3-D maze `M : Maze3D (2 ^ q)`,
`topDownMark M q 0 0 0 ... (rootActive q)` marks the exact vertex set of a globally shortest path
from `M.start` to `M.finish`. -/
theorem topDownMark_marksShortestPath {q : ℕ} (M : Maze3D (2 ^ q)) (hsolv : M.Solvable) :
    M.MarksShortestPath
      (topDownMark M q 0 0 0 ⟨by simp, by simp, by simp⟩ (rootActive q)) := by
  have hfit : 0 + 2 ^ q ≤ 2 ^ q ∧ 0 + 2 ^ q ≤ 2 ^ q ∧ 0 + 2 ^ q ≤ 2 ^ q := by simp
  have hall_in : ∀ x : Coord3D (2 ^ q), inSubcube q 0 0 0 x := fun x => by
    rw [inSubcube_iff]
    exact ⟨Nat.zero_le _, by simp, Nat.zero_le _, by simp,
      Nat.zero_le _, by simp⟩
  have hstart_vox : portalVoxel M q 0 0 0 hfit (startPortal q) = some M.start := by
    simp only [portalVoxel_start, hall_in M.start, ite_true]
  have hfin_vox : portalVoxel M q 0 0 0 hfit (finishPortal q) = some M.finish := by
    simp only [portalVoxel_finish, hall_in M.finish, ite_true]
  obtain ⟨l₀, hval₀, hlast₀⟩ := hsolv
  obtain ⟨d, hp, hread, _⟩ :=
    (isExactSubcubeDist_dyadicPortalDist M q 0 0 0 hfit (startPortal q) (finishPortal q)).2
      M.start M.finish l₀ hstart_vox hfin_vox ⟨hval₀, fun x _ => hall_in x⟩ hlast₀
  obtain ⟨v₁, v₂, l, hv₁, hv₂, hwalk, hlast, hlen, hmark⟩ :=
    topDownMark_single_exact M q 0 0 0 hfit (startPortal q) (finishPortal q) d hp hread
  have hv₁_eq : v₁ = M.start := Option.some.inj (hv₁.symm.trans hstart_vox)
  have hv₂_eq : v₂ = M.finish := Option.some.inj (hv₂.symm.trans hfin_vox)
  subst hv₁_eq; subst hv₂_eq
  refine ⟨l, ⟨hwalk.1, hlast, fun l' hl' hlast' => ?_⟩, hmark⟩
  obtain ⟨d', hp', hread', hd'_le⟩ :=
    (isExactSubcubeDist_dyadicPortalDist M q 0 0 0 hfit (startPortal q) (finishPortal q)).2
      M.start M.finish l' hstart_vox hfin_vox ⟨hl', fun x _ => hall_in x⟩ hlast'
  rw [hread] at hread'
  injection hread' with hpair
  have hd_eq : d = d' := congrArg Prod.fst hpair
  omega

end Papers.arxiv_2412_14441
