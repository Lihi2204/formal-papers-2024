module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sahar Diskin and Michael Krivelevich, "Components, large and small, are as they should be II:
supercritical percolation on regular graphs of constant degree", arXiv:2408.04599,
https://arxiv.org/abs/2408.04599 (IMRN, 2025, https://doi.org/10.1093/imrn/rnaf167). Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2408_04599/README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# High-Girth Cubic Graphs via Sanov's Free Subgroup in `SL₂(ℤ / 3^(g + 1)ℤ)`

This module constructs explicit finite `3`-regular graphs of arbitrarily large girth
(`Papers.arxiv_2408_04599.highGirthCubicGraph g`) by vertex-splitting the right
Cayley-like action of Sanov's free subgroup `⟨[[1, 2], [0, 1]], [[1, 0], [2, 1]]⟩ ≤ SL₂(ℤ)`
reduced modulo `3 ^ (g + 1)`, together with exact degree, girth, and vertex-count bounds used in
the asymptotic counterexample to the unquantified local ball-growth statement in Diskin and
Krivelevich (`arXiv:2408.04599`).

## Main declarations

* `Papers.arxiv_2408_04599.sanovA`, `sanovAInv`, `sanovB`, `sanovBInv`: integer
  matrices generating Sanov's free subgroup of `SL₂(ℤ)`.
* `Papers.arxiv_2408_04599.SanovGen`, `sanovGenInv`, `IsReducedSanovWord`,
  `evalSanovWord`, `evalSanovWord_ne_one_of_reduced`, `evalSanovWord_entry_abs_le`: Sanov word
  evaluation, Ping-Pong freeness, and exponential entry bounds.
* `Papers.arxiv_2408_04599.SL2Mod`, `matMod`, `sl2MulGen`,
  `Papers.arxiv_2408_04599.highGirthCubicGraph`: finite vertex-split cubic graphs
  on `SL2Mod (3 ^ (g + 1)) × Bool`.
* `Papers.arxiv_2408_04599.highGirthCubicGraph_isRegularOfDegree`:
  exact `3`-regularity.
* `Papers.arxiv_2408_04599.highGirthCubicGraph_girth_gt`:
  girth strictly greater than `g`.
* `Papers.arxiv_2408_04599.card_highGirthCubicGraph_ge`,
  `card_highGirthCubicGraph_le`: explicit polynomial vertex-count bounds in `3 ^ (g + 1)`.

## Source correspondence

* Supports the asymptotic counterexample analysis for `\label{l: assumption to vtx expanson}` in
  `main.tex` (`arXiv:2408.04599`).

## Formalization Notes

* `\label{l: assumption to vtx expanson}` states that for any `d ≥ 3` and any `d`-regular `n`-vertex
  graph satisfying local sparsity `e(U) ≤ (1 + c) |U|` for `|U| ≤ log^C n` with `C > 1` and
  `0 < c < 1 / 4`, every vertex `v` satisfies `|B(v, 2 log log n)| ≥ 10 λ log n / (λ - 1)^2`. For
  `d = 3` and `c = 2499 / 10000`, grafting a slow-growth periodic tree into
  `highGirthCubicGraph g` yields a counterexample family.
-/

@[expose] public section

namespace Papers.arxiv_2408_04599

open SimpleGraph

/-! ### Part 1: High-Girth Cubic Graphs via Sanov's Subgroup of `SL₂(ℤ / mℤ)` -/

section SanovHighGirth

/-- First Sanov generator `A = [[1, 2], [0, 1]] ∈ SL₂(ℤ)`. -/
def sanovA : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => 2
    | 1, 0 => 0
    | 1, 1 => 1

/-- Inverse of the first Sanov generator `A⁻¹ = [[1, -2], [0, 1]] ∈ SL₂(ℤ)`. -/
def sanovAInv : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => -2
    | 1, 0 => 0
    | 1, 1 => 1

/-- Second Sanov generator `B = [[1, 0], [2, 1]] ∈ SL₂(ℤ)`. -/
def sanovB : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 2
    | 1, 1 => 1

/-- Inverse of the second Sanov generator `B⁻¹ = [[1, 0], [-2, 1]] ∈ SL₂(ℤ)`. -/
def sanovBInv : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => -2
    | 1, 1 => 1

/-- Definitional expansion of `sanovA`. -/
lemma sanovA_def : sanovA = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 0 | 1, 1 => 1 := rfl

/-- Definitional expansion of `sanovAInv`. -/
lemma sanovAInv_def : sanovAInv = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => -2 | 1, 0 => 0 | 1, 1 => 1 := rfl

/-- Definitional expansion of `sanovB`. -/
lemma sanovB_def : sanovB = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 2 | 1, 1 => 1 := rfl

/-- Definitional expansion of `sanovBInv`. -/
lemma sanovBInv_def : sanovBInv = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => -2 | 1, 1 => 1 := rfl

/-- Generators of Sanov's free subgroup: `(false, false) ↦ A`, `(false, true) ↦ A⁻¹`,
`(true, false) ↦ B`, `(true, true) ↦ B⁻¹`. -/
abbrev SanovGen : Type := Bool × Bool

/-- Formal inverse of a Sanov generator. -/
def sanovGenInv (s : SanovGen) : SanovGen := (s.1, !s.2)

/-- Definitional expansion of `sanovGenInv`. -/
lemma sanovGenInv_def (s : SanovGen) : sanovGenInv s = (s.1, !s.2) := rfl

@[simp, grind =]
lemma sanovGenInv_involutive (s : SanovGen) : sanovGenInv (sanovGenInv s) = s := by
  cases s; simp [sanovGenInv]

/-- Matrix interpretation of a single Sanov generator in `M₂(ℤ)`. -/
def evalSanovGen : SanovGen → Matrix (Fin 2) (Fin 2) ℤ
  | (false, false) => sanovA
  | (false, true) => sanovAInv
  | (true, false) => sanovB
  | (true, true) => sanovBInv

/-- Definitional expansion of `evalSanovGen`. -/
lemma evalSanovGen_def (s : SanovGen) :
    evalSanovGen s = match s with
      | (false, false) => sanovA
      | (false, true) => sanovAInv
      | (true, false) => sanovB
      | (true, true) => sanovBInv := by
  cases s with
  | mk b₁ b₂ => cases b₁ <;> cases b₂ <;> rfl

/-- Predicate that a word over `SanovGen` contains no adjacent inverse generators. -/
def IsReducedSanovWord : List SanovGen → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => b ≠ sanovGenInv a ∧ IsReducedSanovWord (b :: rest)

/-- Definitional expansion of `IsReducedSanovWord` on two-element cons. -/
@[simp, grind =]
lemma isReducedSanovWord_cons_cons (a b : SanovGen) (rest : List SanovGen) :
    IsReducedSanovWord (a :: b :: rest) ↔ b ≠ sanovGenInv a ∧ IsReducedSanovWord (b :: rest) :=
  Iff.rfl

@[simp, grind =]
lemma isReducedSanovWord_nil : IsReducedSanovWord [] ↔ True := Iff.rfl

@[simp, grind =]
lemma isReducedSanovWord_singleton (a : SanovGen) : IsReducedSanovWord [a] ↔ True := Iff.rfl

/-- Evaluation of a word over `SanovGen` as a product of matrices in `M₂(ℤ)`. -/
def evalSanovWord : List SanovGen → Matrix (Fin 2) (Fin 2) ℤ
  | [] => 1
  | s :: rest => evalSanovGen s * evalSanovWord rest

@[simp, grind =]
lemma evalSanovWord_nil : evalSanovWord [] = 1 := rfl

@[simp, grind =]
lemma evalSanovWord_cons (s : SanovGen) (rest : List SanovGen) :
    evalSanovWord (s :: rest) = evalSanovGen s * evalSanovWord rest := rfl

lemma evalSanovWord_append (w₁ w₂ : List SanovGen) :
    evalSanovWord (w₁ ++ w₂) = evalSanovWord w₁ * evalSanovWord w₂ := by
  induction w₁ with
  | nil => simp
  | cons s rest ih => simp [ih, Matrix.mul_assoc]

private lemma evalSanovGen_mul_inv (s : SanovGen) :
    evalSanovGen s * evalSanovGen (sanovGenInv s) = 1 := by
  rcases s with ⟨b₁, b₂⟩
  cases b₁ <;> cases b₂ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [evalSanovGen, sanovGenInv, sanovA, sanovAInv, sanovB, sanovBInv, Matrix.mul_apply,
      Fin.sum_univ_two]

private lemma det_evalSanovGen (s : SanovGen) : (evalSanovGen s).det = 1 := by
  rcases s with ⟨b₁, b₂⟩
  cases b₁ <;> cases b₂ <;>
    simp [evalSanovGen, sanovA, sanovAInv, sanovB, sanovBInv, Matrix.det_fin_two]

private def applySanovGen (s : SanovGen) (v : ℤ × ℤ) : ℤ × ℤ :=
  match s with
  | (false, false) => (v.1 + 2 * v.2, v.2)
  | (false, true) => (v.1 - 2 * v.2, v.2)
  | (true, false) => (v.1, 2 * v.1 + v.2)
  | (true, true) => (v.1, -2 * v.1 + v.2)

private def applySanovWord : List SanovGen → ℤ × ℤ → ℤ × ℤ
  | [], v => v
  | s :: rest, v => applySanovGen s (applySanovWord rest v)

private lemma applySanovGen_eq_mulVec (s : SanovGen) (v : ℤ × ℤ) :
    applySanovGen s v =
      (evalSanovGen s 0 0 * v.1 + evalSanovGen s 0 1 * v.2,
       evalSanovGen s 1 0 * v.1 + evalSanovGen s 1 1 * v.2) := by
  rcases s with ⟨b₁, b₂⟩
  cases b₁ <;> cases b₂ <;>
    simp [applySanovGen, evalSanovGen, sanovA, sanovAInv, sanovB, sanovBInv]; ring

private lemma applySanovWord_eq_mulVec (w : List SanovGen) (v : ℤ × ℤ) :
    applySanovWord w v =
      (evalSanovWord w 0 0 * v.1 + evalSanovWord w 0 1 * v.2,
       evalSanovWord w 1 0 * v.1 + evalSanovWord w 1 1 * v.2) := by
  induction w with
  | nil => simp [applySanovWord]
  | cons s rest ih =>
    rw [applySanovWord, ih, applySanovGen_eq_mulVec, evalSanovWord_cons]
    ext
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring

private def PingPongInv (s : SanovGen) (v : ℤ × ℤ) : Prop :=
  match s with
  | (false, false) => |v.2| < |v.1| ∧ 0 < v.1 * v.2
  | (false, true) => |v.2| < |v.1| ∧ v.1 * v.2 < 0
  | (true, false) => |v.1| < |v.2| ∧ 0 < v.1 * v.2
  | (true, true) => |v.1| < |v.2| ∧ v.1 * v.2 < 0

private lemma pingPongInv_step {s t : SanovGen} {v : ℤ × ℤ}
    (hne : t ≠ sanovGenInv s) (hv : PingPongInv t v) :
    PingPongInv s (applySanovGen s v) := by
  rcases v with ⟨x, y⟩
  have hsq_lt : ∀ a b : ℤ, |a| < |b| ↔ a ^ 2 < b ^ 2 := fun _ _ ↦ sq_lt_sq.symm
  rcases s with ⟨bs, ns⟩
  rcases t with ⟨bt, nt⟩
  cases bs <;> cases ns <;> cases bt <;> cases nt <;>
    simp only [sanovGenInv, ne_eq, Prod.mk.injEq, Bool.not_false, Bool.not_true, true_and,
      not_true_eq_false] at hne
  all_goals
    simp only [PingPongInv, applySanovGen, hsq_lt] at hv ⊢
    obtain ⟨habs, hprod⟩ := hv
    exact ⟨by nlinarith [sq_nonneg (x + y), sq_nonneg (x - y), sq_nonneg x, sq_nonneg y],
      by nlinarith [sq_nonneg (x + y), sq_nonneg (x - y), sq_nonneg x, sq_nonneg y]⟩

private lemma pingPongInv_of_reduced :
    ∀ (s : SanovGen) (rest : List SanovGen), IsReducedSanovWord (s :: rest) →
      ∃ v₀ : ℤ × ℤ, v₀.1 * v₀.2 = 0 ∧ PingPongInv s (applySanovWord (s :: rest) v₀)
  | s, [], _ => by
    rcases s with ⟨b, n⟩
    cases b <;> cases n
    · exact ⟨(0, 1), by norm_num, by simp [applySanovWord, applySanovGen, PingPongInv]⟩
    · exact ⟨(0, 1), by norm_num, by simp [applySanovWord, applySanovGen, PingPongInv]⟩
    · exact ⟨(1, 0), by norm_num, by simp [applySanovWord, applySanovGen, PingPongInv]⟩
    · exact ⟨(1, 0), by norm_num, by simp [applySanovWord, applySanovGen, PingPongInv]⟩
  | s, t :: rest, hred => by
    obtain ⟨hne, hrest⟩ := hred
    obtain ⟨v₀, hv₀, hinv⟩ := pingPongInv_of_reduced t rest hrest
    exact ⟨v₀, hv₀, pingPongInv_step hne hinv⟩

/-- **Ping-Pong lemma for Sanov's subgroup**: every nonempty reduced word in `{A, A⁻¹, B, B⁻¹}`
evaluates to a matrix distinct from the identity in `M₂(ℤ)`. -/
theorem evalSanovWord_ne_one_of_reduced {w : List SanovGen}
    (hw : w ≠ []) (hred : IsReducedSanovWord w) :
    evalSanovWord w ≠ 1 := by
  cases w with
  | nil => exact absurd rfl hw
  | cons s rest =>
    obtain ⟨v₀, hv₀, hinv⟩ := pingPongInv_of_reduced s rest hred
    intro heq
    have hact := applySanovWord_eq_mulVec (s :: rest) v₀
    rw [heq] at hact
    have hfix : applySanovWord (s :: rest) v₀ = v₀ := by
      simpa using hact
    rw [hfix] at hinv
    rcases s with ⟨b, n⟩
    cases b <;> cases n <;> simp only [PingPongInv] at hinv <;> linarith

private lemma evalSanovGen_row_l1_le (s : SanovGen) (i : Fin 2) :
    |evalSanovGen s i 0| + |evalSanovGen s i 1| ≤ 3 := by
  rcases s with ⟨b, n⟩
  cases b <;> cases n <;> fin_cases i <;>
    simp [evalSanovGen, sanovA, sanovAInv, sanovB, sanovBInv]

/-- Every matrix entry of a Sanov word `w` has absolute value at most `3 ^ w.length`. -/
theorem evalSanovWord_entry_abs_le (w : List SanovGen) (i j : Fin 2) :
    |evalSanovWord w i j| ≤ 3 ^ w.length := by
  induction w generalizing i j with
  | nil =>
    fin_cases i <;> fin_cases j <;> simp
  | cons s rest ih =>
    rw [evalSanovWord_cons, Matrix.mul_apply, Fin.sum_univ_two, List.length_cons, pow_succ']
    have h0 := ih 0 j
    have h1 := ih 1 j
    have hrow := evalSanovGen_row_l1_le s i
    have htri : |evalSanovGen s i 0 * evalSanovWord rest 0 j +
        evalSanovGen s i 1 * evalSanovWord rest 1 j| ≤
        |evalSanovGen s i 0| * |evalSanovWord rest 0 j| +
        |evalSanovGen s i 1| * |evalSanovWord rest 1 j| := by
      calc |evalSanovGen s i 0 * evalSanovWord rest 0 j +
              evalSanovGen s i 1 * evalSanovWord rest 1 j|
          ≤ |evalSanovGen s i 0 * evalSanovWord rest 0 j| +
              |evalSanovGen s i 1 * evalSanovWord rest 1 j| := abs_add_le _ _
        _ = |evalSanovGen s i 0| * |evalSanovWord rest 0 j| +
              |evalSanovGen s i 1| * |evalSanovWord rest 1 j| := by rw [abs_mul, abs_mul]
    have hmul : |evalSanovGen s i 0| * |evalSanovWord rest 0 j| +
        |evalSanovGen s i 1| * |evalSanovWord rest 1 j| ≤
        (|evalSanovGen s i 0| + |evalSanovGen s i 1|) * 3 ^ rest.length := by
      have ha : |evalSanovGen s i 0| * |evalSanovWord rest 0 j| ≤
          |evalSanovGen s i 0| * 3 ^ rest.length :=
        mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
      have hb : |evalSanovGen s i 1| * |evalSanovWord rest 1 j| ≤
          |evalSanovGen s i 1| * 3 ^ rest.length :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      linarith
    have hpow : (0 : ℤ) ≤ 3 ^ rest.length := by positivity
    nlinarith

/-- The finite special linear group `SL₂(ℤ / mℤ)` as a subtype of `2 × 2` matrices over `ZMod m`. -/
abbrev SL2Mod (m : ℕ) : Type :=
  {M : Matrix (Fin 2) (Fin 2) (ZMod m) // M.det = 1}

/-- Reduction of an integer `2 × 2` matrix modulo `m`. -/
def matMod (m : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) (ZMod m) :=
  M.map (Int.cast : ℤ → ZMod m)

/-- Definitional expansion of `matMod`. -/
lemma matMod_def (m : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    matMod m M = M.map (Int.cast : ℤ → ZMod m) := rfl

private lemma matMod_one (m : ℕ) : matMod m 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matMod]

private lemma matMod_mul (m : ℕ) (M N : Matrix (Fin 2) (Fin 2) ℤ) :
    matMod m (M * N) = matMod m M * matMod m N := by
  ext i j
  simp [matMod, Matrix.mul_apply, Fin.sum_univ_two]

private lemma det_matMod (m : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (matMod m M).det = (M.det : ZMod m) := by
  simp [matMod, Matrix.det_fin_two]

private lemma evalSanovGen_mod_mul_inv (m : ℕ) (s : SanovGen) :
    matMod m (evalSanovGen s) * matMod m (evalSanovGen (sanovGenInv s)) = 1 := by
  rw [← matMod_mul, evalSanovGen_mul_inv, matMod_one]

/-- Right multiplication of an element of `SL₂(ℤ / mℤ)` by a reduced Sanov generator. -/
def sl2MulGen (m : ℕ) (M : SL2Mod m) (s : SanovGen) : SL2Mod m :=
  ⟨M.1 * matMod m (evalSanovGen s), by
    rw [Matrix.det_mul, M.2, det_matMod, det_evalSanovGen]
    simp⟩

/-- Definitional expansion of `(sl2MulGen m M s).1`. -/
@[simp, grind =]
lemma sl2MulGen_val (m : ℕ) (M : SL2Mod m) (s : SanovGen) :
    (sl2MulGen m M s).1 = M.1 * matMod m (evalSanovGen s) := rfl

private lemma sl2MulGen_inv (m : ℕ) (M : SL2Mod m) (s : SanovGen) :
    sl2MulGen m (sl2MulGen m M s) (sanovGenInv s) = M := by
  apply Subtype.ext
  change M.1 * matMod m (evalSanovGen s) * matMod m (evalSanovGen (sanovGenInv s)) = M.1
  rw [Matrix.mul_assoc, evalSanovGen_mod_mul_inv, Matrix.mul_one]

private lemma sl2_mul_left_cancel {m : ℕ} (M : SL2Mod m) {A B : Matrix (Fin 2) (Fin 2) (ZMod m)}
    (h : M.1 * A = M.1 * B) : A = B := by
  have hinv : M.1.adjugate * M.1 = 1 := by
    rw [Matrix.adjugate_mul, M.2, one_smul]
  calc A = 1 * A := (Matrix.one_mul A).symm
    _ = M.1.adjugate * (M.1 * A) := by rw [← Matrix.mul_assoc, hinv]
    _ = M.1.adjugate * (M.1 * B) := by rw [h]
    _ = 1 * B := by rw [← Matrix.mul_assoc, hinv]
    _ = B := Matrix.one_mul B

private lemma two_ne_zero_zmod_pow_three (g : ℕ) : (2 : ZMod (3 ^ (g + 1))) ≠ 0 := by
  intro h
  have hdvd : 3 ^ (g + 1) ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (3 ^ (g + 1))).mp (by simpa using h)
  have hle : 3 ^ (g + 1) ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hge : 3 ≤ 3 ^ (g + 1) := by
    calc 3 = 3 ^ 1 := (pow_one 3).symm
      _ ≤ 3 ^ (g + 1) := Nat.pow_le_pow_right (by decide) (Nat.succ_pos g)
  omega

private lemma four_ne_zero_zmod_pow_three (g : ℕ) : (4 : ZMod (3 ^ (g + 1))) ≠ 0 := by
  intro h
  have hdvd : 3 ^ (g + 1) ∣ 4 := (ZMod.natCast_eq_zero_iff 4 (3 ^ (g + 1))).mp (by simpa using h)
  have h3dvd : 3 ∣ 4 := dvd_trans (dvd_pow_self 3 (Nat.succ_ne_zero g)) hdvd
  omega

private lemma evalSanovGen_mod_ne_one (g : ℕ) (s : SanovGen) :
    matMod (3 ^ (g + 1)) (evalSanovGen s) ≠ 1 := by
  intro h
  have h2 := two_ne_zero_zmod_pow_three g
  rcases s with ⟨b, n⟩
  cases b <;> cases n
  · have h01 : (2 : ZMod (3 ^ (g + 1))) = 0 := by
      simpa [matMod, evalSanovGen, sanovA] using congr_arg (fun M ↦ M 0 1) h
    exact h2 h01
  · have h01 : (2 : ZMod (3 ^ (g + 1))) = 0 := by
      simpa [matMod, evalSanovGen, sanovAInv] using congr_arg (fun M ↦ M 0 1) h
    exact h2 h01
  · have h10 : (2 : ZMod (3 ^ (g + 1))) = 0 := by
      simpa [matMod, evalSanovGen, sanovB] using congr_arg (fun M ↦ M 1 0) h
    exact h2 h10
  · have h10 : (2 : ZMod (3 ^ (g + 1))) = 0 := by
      simpa [matMod, evalSanovGen, sanovBInv] using congr_arg (fun M ↦ M 1 0) h
    exact h2 h10

private lemma evalSanovGen_mod_ne_inv (g : ℕ) (b : Bool) :
    matMod (3 ^ (g + 1)) (evalSanovGen (b, false)) ≠
      matMod (3 ^ (g + 1)) (evalSanovGen (b, true)) := by
  intro h
  have h4 := four_ne_zero_zmod_pow_three g
  cases b
  · have h01 : (2 : ZMod (3 ^ (g + 1))) = -2 := by
      simpa [matMod, evalSanovGen, sanovA, sanovAInv] using congr_arg (fun M ↦ M 0 1) h
    apply h4
    have hsum : (2 : ZMod (3 ^ (g + 1))) + 2 = 0 := by linear_combination h01
    norm_num at hsum
    exact hsum
  · have h10 : (2 : ZMod (3 ^ (g + 1))) = -2 := by
      simpa [matMod, evalSanovGen, sanovB, sanovBInv] using congr_arg (fun M ↦ M 1 0) h
    apply h4
    have hsum : (2 : ZMod (3 ^ (g + 1))) + 2 = 0 := by linear_combination h10
    norm_num at hsum
    exact hsum

/-- Vertex-split cubic Cayley-type graph on `SL₂(ℤ / 3^(g + 1)ℤ) × Bool` generated by Sanov's
matrices `A, A⁻¹` on `false`-vertices and `B, B⁻¹` on `true`-vertices, linked by switch edges
between `(M, false)` and `(M, true)`. -/
def highGirthCubicGraph (g : ℕ) : SimpleGraph (SL2Mod (3 ^ (g + 1)) × Bool) where
  Adj u v :=
    (u.1 = v.1 ∧ u.2 = !v.2) ∨
    (u.2 = v.2 ∧ (v.1 = sl2MulGen (3 ^ (g + 1)) u.1 (u.2, false) ∨
                  v.1 = sl2MulGen (3 ^ (g + 1)) u.1 (u.2, true)))
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨hM, hb⟩ | ⟨hb, hstep | hstep⟩
    · exact Or.inl ⟨hM.symm, by cases hu : u.2 <;> cases hv : v.2 <;> simp_all⟩
    · refine Or.inr ⟨hb.symm, Or.inr ?_⟩
      rw [← hb, hstep]
      exact (sl2MulGen_inv (3 ^ (g + 1)) u.1 (u.2, false)).symm
    · refine Or.inr ⟨hb.symm, Or.inl ?_⟩
      rw [← hb, hstep]
      exact (sl2MulGen_inv (3 ^ (g + 1)) u.1 (u.2, true)).symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, hb⟩ | ⟨_, hstep | hstep⟩
    · cases hu : u.2 <;> simp [hu] at hb
    · have h1 : u.1.1 * matMod (3 ^ (g + 1)) (evalSanovGen (u.2, false)) = u.1.1 * 1 := by
        simpa [sl2MulGen_val] using congr_arg Subtype.val hstep.symm
      exact evalSanovGen_mod_ne_one g (u.2, false) (sl2_mul_left_cancel u.1 h1)
    · have h1 : u.1.1 * matMod (3 ^ (g + 1)) (evalSanovGen (u.2, true)) = u.1.1 * 1 := by
        simpa [sl2MulGen_val] using congr_arg Subtype.val hstep.symm
      exact evalSanovGen_mod_ne_one g (u.2, true) (sl2_mul_left_cancel u.1 h1)⟩

/-- Definitional expansion of adjacency in `highGirthCubicGraph`. -/
lemma highGirthCubicGraph_adj_iff (g : ℕ) (u v : SL2Mod (3 ^ (g + 1)) × Bool) :
    (highGirthCubicGraph g).Adj u v ↔
      (u.1 = v.1 ∧ u.2 = !v.2) ∨
      (u.2 = v.2 ∧ (v.1 = sl2MulGen (3 ^ (g + 1)) u.1 (u.2, false) ∨
                    v.1 = sl2MulGen (3 ^ (g + 1)) u.1 (u.2, true))) :=
  Iff.rfl

instance instDecidableRelHighGirthCubicGraphAdj (g : ℕ) :
    DecidableRel (highGirthCubicGraph g).Adj := by
  intro u v
  rw [highGirthCubicGraph_adj_iff]
  infer_instance

/-- Every vertex of `highGirthCubicGraph g` has degree exactly `3`. -/
theorem highGirthCubicGraph_isRegularOfDegree (g : ℕ) :
    (highGirthCubicGraph g).IsRegularOfDegree 3 := by
  classical
  intro u
  let v₁ : SL2Mod (3 ^ (g + 1)) × Bool := (u.1, !u.2)
  let v₂ : SL2Mod (3 ^ (g + 1)) × Bool := (sl2MulGen (3 ^ (g + 1)) u.1 (u.2, false), u.2)
  let v₃ : SL2Mod (3 ^ (g + 1)) × Bool := (sl2MulGen (3 ^ (g + 1)) u.1 (u.2, true), u.2)
  have hset : (highGirthCubicGraph g).neighborFinset u = {v₁, v₂, v₃} := by
    ext v
    simp only [mem_neighborFinset, highGirthCubicGraph_adj_iff, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (⟨hM, hb⟩ | ⟨hb, hstep | hstep⟩)
      · left
        refine Prod.ext hM.symm ?_
        change v.2 = !u.2
        cases hu : u.2 <;> cases hv : v.2 <;> simp_all
      · right; left; exact Prod.ext hstep hb.symm
      · right; right; exact Prod.ext hstep hb.symm
    · rintro (rfl | rfl | rfl)
      · exact Or.inl ⟨rfl, by simp [v₁]⟩
      · exact Or.inr ⟨rfl, Or.inl rfl⟩
      · exact Or.inr ⟨rfl, Or.inr rfl⟩
  have h12 : v₁ ≠ v₂ := by
    intro h
    have hb := congr_arg Prod.snd h
    cases hu : u.2 <;> simp [v₁, v₂, hu] at hb
  have h13 : v₁ ≠ v₃ := by
    intro h
    have hb := congr_arg Prod.snd h
    cases hu : u.2 <;> simp [v₁, v₃, hu] at hb
  have h23 : v₂ ≠ v₃ := by
    intro h
    have hM := congr_arg (fun x ↦ x.1.1) h
    exact evalSanovGen_mod_ne_inv g u.2 (sl2_mul_left_cancel u.1 hM)
  rw [← card_neighborFinset_eq_degree, hset, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simpa using h23
  · simp [h12, h13]

private noncomputable def stepGen {g : ℕ} (a b : SL2Mod (3 ^ (g + 1)) × Bool) : SanovGen :=
  if b.1 = sl2MulGen (3 ^ (g + 1)) a.1 (a.2, false) then (a.2, false) else (a.2, true)

private lemma stepGen_fst {g : ℕ} (a b : SL2Mod (3 ^ (g + 1)) × Bool) :
    (stepGen a b).1 = a.2 := by
  simp only [stepGen]
  split_ifs <;> rfl

private lemma stepGen_eq {g : ℕ} {a b : SL2Mod (3 ^ (g + 1)) × Bool}
    (hadj : (highGirthCubicGraph g).Adj a b) (hb : a.2 = b.2) :
    b = (sl2MulGen (3 ^ (g + 1)) a.1 (stepGen a b), a.2) := by
  rw [highGirthCubicGraph_adj_iff] at hadj
  rcases hadj with ⟨_, hb'⟩ | ⟨_, hstep | hstep⟩
  · exfalso
    rw [hb] at hb'
    cases hb'' : b.2 <;> simp [hb''] at hb'
  · exact Prod.ext (by simp [stepGen, hstep]) hb.symm
  · by_cases hEq : b.1 = sl2MulGen (3 ^ (g + 1)) a.1 (a.2, false)
    · exact Prod.ext (by simp [stepGen, hEq]) hb.symm
    · have hs : stepGen a b = (a.2, true) := by simp [stepGen, hEq]
      exact Prod.ext (hs ▸ hstep) hb.symm

private noncomputable def walkSanovWord {g : ℕ} :
    ∀ {u v : SL2Mod (3 ^ (g + 1)) × Bool},
      (highGirthCubicGraph g).Walk u v → List SanovGen
  | _, _, .nil => []
  | u, _, .cons (v := w) _ rest =>
    if u.2 = w.2 then stepGen u w :: walkSanovWord rest else walkSanovWord rest

private lemma walkSanovWord_length_le {g : ℕ} {u v : SL2Mod (3 ^ (g + 1)) × Bool}
    (p : (highGirthCubicGraph g).Walk u v) :
    (walkSanovWord p).length ≤ p.length := by
  induction p with
  | nil => simp [walkSanovWord]
  | @cons a b c _ rest ih =>
    simp only [walkSanovWord, Walk.length_cons]
    split_ifs
    · simp only [List.length_cons]; omega
    · omega

private lemma walkSanovWord_eval {g : ℕ} {u v : SL2Mod (3 ^ (g + 1)) × Bool}
    (p : (highGirthCubicGraph g).Walk u v) :
    v.1.1 = u.1.1 * matMod (3 ^ (g + 1)) (evalSanovWord (walkSanovWord p)) := by
  induction p with
  | nil => simp [walkSanovWord, matMod_one]
  | @cons a b c hadj rest ih =>
    rw [walkSanovWord]
    split_ifs with hb
    · simp only [evalSanovWord_cons, matMod_mul, ← Matrix.mul_assoc]
      rw [ih]
      have hstep := congr_arg (fun x ↦ x.1.1) (stepGen_eq hadj hb)
      simpa only [sl2MulGen_val] using congr_arg (· * _) hstep
    · rw [ih]
      rw [highGirthCubicGraph_adj_iff] at hadj
      rcases hadj with ⟨hM, _⟩ | ⟨hb', _⟩
      · rw [hM]
      · exact absurd hb' hb

private lemma walkSanovWord_head_fst {g : ℕ} {u v : SL2Mod (3 ^ (g + 1)) × Bool}
    (p : (highGirthCubicGraph g).Walk u v) (htrail : p.IsTrail) :
    ∀ s rest, walkSanovWord p = s :: rest →
      (u.2 = s.1 ∧ ∃ w, p.edges.head? = some s(u, w) ∧
        w = (sl2MulGen (3 ^ (g + 1)) u.1 s, u.2)) ∨
      (u.2 = !s.1 ∧ p.edges.head? = some s(u, (u.1, !u.2))) := by
  induction p with
  | nil =>
    intro s rest h
    simp [walkSanovWord] at h
  | @cons a b c hadj rest ih =>
    intro s l h
    rw [walkSanovWord] at h
    split_ifs at h with hb
    · injection h with hs _
      subst hs
      exact Or.inl ⟨(stepGen_fst a b).symm, b, rfl, stepGen_eq hadj hb⟩
    · rw [highGirthCubicGraph_adj_iff] at hadj
      rcases hadj with ⟨hM, hb'⟩ | ⟨hb', _⟩
      · right
        have hba : b = (a.1, !a.2) := Prod.ext hM.symm
          (by cases ha : a.2 <;> cases hb'' : b.2 <;> simp_all)
        have htrail' : rest.IsTrail := htrail.of_cons
        rcases ih htrail' s l h with ⟨hb1, _, _⟩ | ⟨hb1, hhd⟩
        · refine ⟨?_, by simp [hba]⟩
          rw [← hb1, hba]
          simp
        · exfalso
          have hmem : s(b, (b.1, !b.2)) ∈ rest.edges := by
            cases he : rest.edges with
            | nil => rw [he] at hhd; exact absurd hhd (by simp)
            | cons e es =>
              rw [he, List.head?_cons, Option.some.injEq] at hhd
              rw [hhd]
              exact List.mem_cons_self
          have hsame : s(a, b) = s(b, (b.1, !b.2)) := by
            rw [hba, Sym2.eq_swap]
            simp
          rw [Walk.isTrail_def, Walk.edges_cons, List.nodup_cons] at htrail
          exact htrail.1 (hsame ▸ hmem)
      · exact absurd hb' hb

private lemma walkSanovWord_reduced {g : ℕ} {u v : SL2Mod (3 ^ (g + 1)) × Bool}
    (p : (highGirthCubicGraph g).Walk u v) (htrail : p.IsTrail) :
    IsReducedSanovWord (walkSanovWord p) := by
  induction p with
  | nil => simp [walkSanovWord]
  | @cons a b c hadj rest ih =>
    have htrail' : rest.IsTrail := htrail.of_cons
    have hred_rest := ih htrail'
    rw [walkSanovWord]
    split_ifs with hb
    · cases hrest : walkSanovWord rest with
      | nil => simp
      | cons s₂ l =>
        rw [isReducedSanovWord_cons_cons]
        refine ⟨?_, hrest ▸ hred_rest⟩
        have hb1 : b = (sl2MulGen (3 ^ (g + 1)) a.1 (stepGen a b), a.2) := stepGen_eq hadj hb
        have hs1_fst : (stepGen a b).1 = a.2 := stepGen_fst a b
        rcases walkSanovWord_head_fst rest htrail' s₂ l hrest with ⟨hb2, w, hhd, hw⟩ | ⟨hb2, _⟩
        · intro heq
          have hmem : s(b, w) ∈ rest.edges := by
            cases he : rest.edges with
            | nil => rw [he] at hhd; exact absurd hhd (by simp)
            | cons e es =>
              rw [he, List.head?_cons, Option.some.injEq] at hhd
              rw [hhd]
              exact List.mem_cons_self
          have hwa : w = a := by
            rw [hw, hb1, heq]
            exact Prod.ext (sl2MulGen_inv (3 ^ (g + 1)) a.1 (stepGen a b)) rfl
          rw [hwa, Sym2.eq_swap] at hmem
          rw [Walk.isTrail_def, Walk.edges_cons, List.nodup_cons] at htrail
          exact htrail.1 hmem
        · intro heq
          have h1 : s₂.1 = (stepGen a b).1 := by rw [heq, sanovGenInv_def]
          have h2 : a.2 = !s₂.1 := by rw [hb, hb2]
          rw [h1, hs1_fst] at h2
          cases ha : a.2 <;> simp [ha] at h2
    · exact hred_rest

private lemma walkSanovWord_ne_nil_of_cycle {g : ℕ} {u : SL2Mod (3 ^ (g + 1)) × Bool}
    (p : (highGirthCubicGraph g).Walk u u) (hcyc : p.IsCycle) :
    walkSanovWord p ≠ [] := by
  have hlen : 3 ≤ p.length := hcyc.three_le_length
  have htrail : p.IsTrail := hcyc.isTrail
  cases p with
  | nil => simp at hlen
  | @cons _ b _ hadj₁ rest₁ =>
    cases rest₁ with
    | nil => simp at hlen
    | @cons _ d _ hadj₂ rest₂ =>
      rw [walkSanovWord]
      split_ifs with hb₁
      · exact List.cons_ne_nil _ _
      · rw [walkSanovWord]
        split_ifs with hb₂
        · exact List.cons_ne_nil _ _
        · exfalso
          rw [highGirthCubicGraph_adj_iff] at hadj₁ hadj₂
          rcases hadj₁ with ⟨hM₁, hb₁'⟩ | ⟨hb₁', _⟩
          · rcases hadj₂ with ⟨hM₂, hb₂'⟩ | ⟨hb₂', _⟩
            · have hdu : d = u := Prod.ext (hM₁.trans hM₂).symm
                (by cases hu : u.2 <;> cases hb : b.2 <;> cases hd : d.2 <;> simp_all)
              rw [Walk.isTrail_def, Walk.edges_cons, Walk.edges_cons, List.nodup_cons] at htrail
              apply htrail.1
              have heq : s(u, b) = s(b, d) := by rw [hdu, Sym2.eq_swap]
              rw [heq]
              exact List.mem_cons_self
            · exact absurd hb₂' hb₂
          · exact absurd hb₁' hb₁

/-- Every cycle in `highGirthCubicGraph g` has length strictly greater than `g`. -/
theorem highGirthCubicGraph_girth_gt (g : ℕ) {u : SL2Mod (3 ^ (g + 1)) × Bool}
    (p : (highGirthCubicGraph g).Walk u u) (hcyc : p.IsCycle) :
    g < p.length := by
  by_contra hle
  push Not at hle
  set w := walkSanovWord p
  have hw_ne : w ≠ [] := walkSanovWord_ne_nil_of_cycle p hcyc
  have hw_red : IsReducedSanovWord w := walkSanovWord_reduced p hcyc.isTrail
  have hw_len : w.length ≤ g := (walkSanovWord_length_le p).trans hle
  have hmod1 : matMod (3 ^ (g + 1)) (evalSanovWord w) = 1 := by
    have hev := walkSanovWord_eval p
    have hmul : u.1.1 * matMod (3 ^ (g + 1)) (evalSanovWord w) = u.1.1 * 1 := by
      simpa using hev.symm
    exact sl2_mul_left_cancel u.1 hmul
  have heq1 : evalSanovWord w = 1 := by
    ext i j
    have hdiff_mod : ((evalSanovWord w i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) :
        ZMod (3 ^ (g + 1))) = 0 := by
      have hij := congr_arg (fun M ↦ M i j) hmod1
      simp only [matMod, Matrix.map_apply] at hij
      have hone : ((1 : Matrix (Fin 2) (Fin 2) (ZMod (3 ^ (g + 1)))) i j) =
          (((1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ZMod (3 ^ (g + 1))) := by
        fin_cases i <;> fin_cases j <;> simp
      rw [hone] at hij
      rw [Int.cast_sub, hij, sub_self]
    have hdvd : ((3 ^ (g + 1) : ℕ) : ℤ) ∣
        evalSanovWord w i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hdiff_mod
    have habs_w : |evalSanovWord w i j| ≤ 3 ^ g := by
      calc |evalSanovWord w i j| ≤ 3 ^ w.length := evalSanovWord_entry_abs_le w i j
        _ ≤ 3 ^ g := pow_le_pow_right₀ (by decide) hw_len
    have habs_one : |(1 : Matrix (Fin 2) (Fin 2) ℤ) i j| ≤ 1 := by
      fin_cases i <;> fin_cases j <;> simp
    have hlt : |evalSanovWord w i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j| <
        ((3 ^ (g + 1) : ℕ) : ℤ) := by
      have htri : |evalSanovWord w i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j| ≤
          |evalSanovWord w i j| + |(1 : Matrix (Fin 2) (Fin 2) ℤ) i j| := abs_sub _ _
      have h3g : (1 : ℤ) ≤ 3 ^ g := one_le_pow₀ (by decide)
      push_cast
      rw [pow_succ]
      linarith
    have hzero : evalSanovWord w i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j = 0 := by
      rcases hdvd with ⟨k, hk⟩
      have hkn : |k| < 1 := by
        rw [hk, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at hlt
        have hpos : (0 : ℤ) < ((3 ^ (g + 1) : ℕ) : ℤ) := by positivity
        nlinarith
      have hk0 : k = 0 := by
        rcases le_or_gt 0 k with hk' | hk'
        · rw [abs_of_nonneg hk'] at hkn; omega
        · rw [abs_of_neg hk'] at hkn; omega
      simp [hk, hk0]
    omega
  exact evalSanovWord_ne_one_of_reduced hw_ne hw_red heq1

/-- Lower bound on the vertex count of `highGirthCubicGraph g`:
`(3 ^ (g + 1)) ^ 3 ≤ Fintype.card (SL2Mod (3 ^ (g + 1)) × Bool)`. -/
theorem card_highGirthCubicGraph_ge (g : ℕ) :
    (3 ^ (g + 1)) ^ 3 ≤ Fintype.card (SL2Mod (3 ^ (g + 1)) × Bool) := by
  have hm : NeZero (3 ^ (g + 1)) := ⟨by positivity⟩
  let f : (Fin (3 ^ g) × Bool) × ZMod (3 ^ (g + 1)) × ZMod (3 ^ (g + 1)) →
      SL2Mod (3 ^ (g + 1)) := fun ⟨⟨q, s⟩, b, c⟩ ↦
    let n : ℕ := 3 * q.1 + if s then 2 else 1
    have hcop3 : Nat.Coprime n 3 := by
      cases s <;> simp only [n, Bool.false_eq_true, ↓reduceIte]
      · rw [Nat.coprime_comm]
        have : Nat.gcd 3 (3 * q.1 + 1) = Nat.gcd 3 1 := by
          simp [Nat.mul_comm]
        simp [Nat.Coprime, this]
      · rw [Nat.coprime_comm]
        have : Nat.gcd 3 (3 * q.1 + 2) = Nat.gcd 3 2 := by
          simp [Nat.mul_comm]
        simp [Nat.Coprime, this]
    have hcop : Nat.Coprime n (3 ^ (g + 1)) := hcop3.pow_right (g + 1)
    let u : (ZMod (3 ^ (g + 1)))ˣ := ZMod.unitOfCoprime n hcop
    let M : Matrix (Fin 2) (Fin 2) (ZMod (3 ^ (g + 1))) :=
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => (u : ZMod (3 ^ (g + 1)))
        | 0, 1 => b
        | 1, 0 => c
        | 1, 1 => ((u⁻¹ : (ZMod (3 ^ (g + 1)))ˣ) : ZMod (3 ^ (g + 1))) * (1 + b * c)
    ⟨M, by
      simp only [M, Matrix.det_fin_two, Matrix.of_apply]
      rw [← mul_assoc, Units.mul_inv, one_mul, add_sub_cancel_right]⟩
  have hfinj : Function.Injective f := by
    rintro ⟨⟨q₁, s₁⟩, b₁, c₁⟩ ⟨⟨q₂, s₂⟩, b₂, c₂⟩ h
    have h00 := congr_arg (fun x : SL2Mod (3 ^ (g + 1)) ↦ x.1 0 0) h
    have h01 := congr_arg (fun x : SL2Mod (3 ^ (g + 1)) ↦ x.1 0 1) h
    have h10 := congr_arg (fun x : SL2Mod (3 ^ (g + 1)) ↦ x.1 1 0) h
    simp only [f, Matrix.of_apply, ZMod.coe_unitOfCoprime] at h00 h01 h10
    have hlt₁ : 3 * q₁.1 + (if s₁ then 2 else 1) < 3 ^ (g + 1) := by
      have hq := q₁.2
      rw [pow_succ']
      cases s₁ <;> simp <;> omega
    have hlt₂ : 3 * q₂.1 + (if s₂ then 2 else 1) < 3 ^ (g + 1) := by
      have hq := q₂.2
      rw [pow_succ']
      cases s₂ <;> simp <;> omega
    have hval := congr_arg ZMod.val h00
    rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
    have hqs : q₁ = q₂ ∧ s₁ = s₂ := by
      cases s₁ <;> cases s₂ <;> simp at hval
      · exact ⟨Fin.ext (by omega), rfl⟩
      · omega
      · omega
      · exact ⟨Fin.ext (by omega), rfl⟩
    exact Prod.ext (Prod.ext hqs.1 hqs.2) (Prod.ext h01 h10)
  have hcard_sl2 : 2 * 3 ^ g * (3 ^ (g + 1)) ^ 2 ≤ Fintype.card (SL2Mod (3 ^ (g + 1))) := by
    have hle := Fintype.card_le_of_injective f hfinj
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ZMod.card] at hle
    calc 2 * 3 ^ g * (3 ^ (g + 1)) ^ 2
        = 3 ^ g * 2 * (3 ^ (g + 1) * 3 ^ (g + 1)) := by ring
      _ ≤ Fintype.card (SL2Mod (3 ^ (g + 1))) := hle
  rw [Fintype.card_prod, Fintype.card_bool]
  have hpow : (3 ^ (g + 1)) ^ 3 = 3 * (3 ^ g * (3 ^ (g + 1)) ^ 2) := by
    have : 3 ^ (g + 1) = 3 * 3 ^ g := by rw [pow_succ']
    calc (3 ^ (g + 1)) ^ 3 = 3 ^ (g + 1) * (3 ^ (g + 1)) ^ 2 := by ring
      _ = 3 * (3 ^ g * (3 ^ (g + 1)) ^ 2) := by rw [this]; ring
  calc (3 ^ (g + 1)) ^ 3
      = 3 * (3 ^ g * (3 ^ (g + 1)) ^ 2) := hpow
    _ ≤ 4 * (3 ^ g * (3 ^ (g + 1)) ^ 2) := Nat.mul_le_mul_right _ (by decide)
    _ = 2 * 3 ^ g * (3 ^ (g + 1)) ^ 2 * 2 := by ring
    _ ≤ Fintype.card (SL2Mod (3 ^ (g + 1))) * 2 := Nat.mul_le_mul_right 2 hcard_sl2

/-- Upper bound on the vertex count of `highGirthCubicGraph g`:
`Fintype.card (SL2Mod (3 ^ (g + 1)) × Bool) ≤ 2 * (3 ^ (g + 1)) ^ 4`. -/
theorem card_highGirthCubicGraph_le (g : ℕ) :
    Fintype.card (SL2Mod (3 ^ (g + 1)) × Bool) ≤ 2 * (3 ^ (g + 1)) ^ 4 := by
  have hm : NeZero (3 ^ (g + 1)) := ⟨by positivity⟩
  rw [Fintype.card_prod, Fintype.card_bool, mul_comm]
  apply Nat.mul_le_mul_left 2
  calc Fintype.card (SL2Mod (3 ^ (g + 1)))
      ≤ Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod (3 ^ (g + 1)))) :=
        Fintype.card_subtype_le _
    _ = (3 ^ (g + 1)) ^ 4 := by
        change Fintype.card (Fin 2 → Fin 2 → ZMod (3 ^ (g + 1))) = (3 ^ (g + 1)) ^ 4
        simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
        ring

end SanovHighGirth

end Papers.arxiv_2408_04599
