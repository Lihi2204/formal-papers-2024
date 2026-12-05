module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Alexandr Andoni, Hengjie Zhang,
   "Faster Algorithms for Average-Case Orthogonal Vectors and Closest Pair Problems",
   arXiv:2410.22477, https://arxiv.org/abs/2410.22477. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22477.FastPolyEvalPrep
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fast Batch Polynomial Evaluation on the Word RAM (Lemma 2.2)

This module formalizes Lemma 2.2 (`lem:fast_rect`, Williams 2014) of Alman–Andoni–Zhang
(arXiv:2410.22477): given a `2D`-variate integer polynomial `P(x_1,...,x_D, y_1,...,y_D)` with
`M ≤ N^{0.1}` monomials and coefficients bounded in magnitude by `A`, together with sets
`A_pts, B_pts : Fin N → Fin D → Bool`, a single uniform, width-blind, deterministic standard-basis
Word-RAM program evaluates `P` on all `N^2` pairs `(A_pts i, B_pts j)` in
`O((D + 1) * N * (M + 1) + (Nat.log 2 N + 1) ^ 2 * N ^ 2 + Nat.log 2 (A + 2))` instructions at
word width `O(log (N + D + A))` (hence `\tilde{O}(N^2 + D * N^{1.2})` for `M ≤ N^{0.1}` and
`polylog(N, D)`-bit coefficients).

## Main definitions

* `prepPolyMatProg`, `prepPolyMatWork`, `PrepPolyMatSafe`: Phase 1 preparation client constructing
  the padded Schönhage matrix multiplication instance from `polyEvalInput`.

## Main results

* `prepPolyMatProg_realizes`: exact Word-RAM realization of `prepPolyMatProg`.
* `fast_poly_eval`: **Lemma 2.2** (`lem:fast_rect`), complete uniform Word-RAM theorem.
* `fast_poly_eval_nonvacuous`: unconditional intended-domain non-vacuity witness.
-/

public section

namespace Papers.arxiv_2410_22477

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage
open scoped BigOperators

/-! ### Phase 1 Preparation Client `prepPolyMatProg` -/

/-- Allocate the Schönhage input buffer of length `5 + 2 * (N * d4) + 2 * N2` and write its
5-word header, returning the base pointer `b`. -/
def allocHeaderProg (x : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog ℕ := do
  let N := Prod.fst (Prod.fst x)
  let m := Prod.snd (Prod.fst x)
  let d4 := Prod.fst (Prod.snd x)
  let N2 := Prod.snd (Prod.snd x)
  let Nd4 := N * d4
  let inputLen := 5 + 2 * Nd4 + 2 * N2
  let b ← Memory.allocDirty inputLen
  Memory.write b (4 + 2 * Nd4 + 2 * N2)
  Memory.write (b + 1) (10 * m)
  Memory.write (b + 2) m
  Memory.write (b + 3) N
  Memory.write (b + 4) N2
  pure b

/-- Safety predicate for `allocHeaderProg`. -/
abbrev AllocHeaderSafe (w : ℕ) (x : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let N := Prod.fst (Prod.fst x)
  let m := Prod.snd (Prod.fst x)
  let d4 := Prod.fst (Prod.snd x)
  let N2 := Prod.snd (Prod.snd x)
  let inputLen := 5 + 2 * (N * d4) + 2 * N2
  Fits w 10 ∧ Fits w (10 * m) ∧ Fits w (s.frontier + inputLen + 5)

theorem allocHeaderProg_realizes :
    Realizes .exact allocHeaderProg
      (appendWords (appendWords wordWords wordWords) (appendWords wordWords wordWords))
      wordWords AllocHeaderSafe (fun _ _ => 0) := by
  unfold allocHeaderProg
  realize
  all_goals first
    | exact h.1
    | exact h.1.of_le (by decide)
    | exact h.2.1
    | exact h.2.2.of_le (by omega)

/-- Environment for `fillMatsProg`: fills `X'`, `Y'`, and `allPairs N` into `[b + 5, ...)`. -/
structure FillMatsEnv where
  /-- Number of input points `N`. -/ N : ℕ
  /-- Half-dimension `dim`. -/ dim : ℕ
  /-- Number of monomials `M`. -/ M : ℕ
  /-- Padded inner dimension `4 ^ m`. -/ d4 : ℕ
  /-- Monomial table entry stride `2 * dim + 1`. -/ stride : ℕ
  /-- Base address of `A` input points. -/ aBase : ℕ
  /-- Base address of `B` input points. -/ bBase : ℕ
  /-- Base address of the matrix buffer. -/ b : ℕ

/-- Word encoding of `FillMatsEnv`. -/
word_enc_structure encFillMatsEnv : FillMatsEnv where
  N : wordWords, dim : wordWords, M : wordWords, d4 : wordWords,
  stride : wordWords, aBase : wordWords, bBase : wordWords, b : wordWords

/-- Populate `X'`, `Y'`, and `allPairs N` inside the allocated Schönhage input buffer at `env.b`.
-/
def fillMatsProg (env : FillMatsEnv) : Memory.Prog ℕ := do
  let Nd4 := env.N * env.d4
  let _ ← fillLeftProg ⟨env.N, env.dim, env.M, env.d4, env.stride, env.aBase, env.b + 5⟩
  let _ ← fillRightProg ⟨env.N, env.dim, env.M, env.d4, env.stride, env.bBase, env.b + 5 + Nd4⟩
  let _ ← fillQueriesProg (env.N, env.b + 5 + 2 * Nd4)
  pure 0

/-- Work bound for `fillMatsProg`. -/
def fillMatsWork (env : FillMatsEnv) : ℕ :=
  env.N * (env.d4 * (env.dim + 1) + 1) + env.d4 * (env.N * (env.dim + 1) + 1) +
    env.N * (env.N + 1)

/-- Safety predicate for `fillMatsProg`. -/
abbrev FillMatsSafe (w : ℕ) (env : FillMatsEnv) (s : Memory.State) : Prop :=
  let Nd4 := env.N * env.d4
  let s1 := (Memory.spec 0).clientState s
    (fillLeftProg ⟨env.N, env.dim, env.M, env.d4, env.stride, env.aBase, env.b + 5⟩)
  let s2 := (Memory.spec 0).clientState s1
    (fillRightProg ⟨env.N, env.dim, env.M, env.d4, env.stride, env.bBase, env.b + 5 + Nd4⟩)
  Fits w (env.b + 5 + 2 * Nd4) ∧
  FillLeftSafe w ⟨env.N, env.dim, env.M, env.d4, env.stride, env.aBase, env.b + 5⟩ s ∧
  FillRightSafe w ⟨env.N, env.dim, env.M, env.d4, env.stride, env.bBase, env.b + 5 + Nd4⟩ s1 ∧
  FillQueriesSafe w (env.N, env.b + 5 + 2 * Nd4) s2

theorem fillMatsProg_realizes :
    Realizes .exact fillMatsProg encFillMatsEnv wordWords
      FillMatsSafe (fun env _ => fillMatsWork env) := by
  unfold fillMatsProg
  realize [fillLeftProg_realizes, fillRightProg_realizes, fillQueriesProg_realizes]
  all_goals first
    | exact h.1
    | exact h.1.of_le (by omega)
    | exact h.2.1
    | exact h.2.2.1
    | exact h.2.2.2
    | (simp only [fillMatsWork]; omega)

/-- Phase 1 preparation client for Fast Polynomial Evaluation: reads `(N, dim, M)`, computes
`(m, 4^m)` and an upper bound `maxEnc` on coefficient encodings, allocates the Schönhage input
block at `b`, populates the header, `X'`, `Y'`, and `allPairs N`, and returns `(b, S)`. -/
def prepPolyMatProg (p : ℕ × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let N := Prod.fst p
  let dim := Prod.fst (Prod.snd p)
  let M := Prod.snd (Prod.snd p)
  let md ← clog4Prog M
  let m := Prod.fst md
  let d4 := Prod.snd md
  let stride := 1 + 2 * dim
  let aBase := 4 + M * stride
  let bBase := aBase + N * dim
  let mc ← maxCoeffProg (M, stride)
  let maxEnc := Prod.snd mc
  let N2 := N * N
  let S := N + N2 + maxEnc + 3
  let b ← allocHeaderProg ((N, m), (d4, N2))
  let _ ← fillMatsProg ⟨N, dim, M, d4, stride, aBase, bBase, b⟩
  pure (b, S)

/-- Work bound for `prepPolyMatProg`. -/
def prepPolyMatWork (p : ℕ × (ℕ × ℕ)) : ℕ :=
  let N := Prod.fst p
  let dim := Prod.fst (Prod.snd p)
  let M := Prod.snd (Prod.snd p)
  let d4 := 4 ^ Nat.clog 4 M
  M + M + N * (d4 * (dim + 1) + 1) + d4 * (N * (dim + 1) + 1) + N * (N + 1)

/-- Safety predicate for `prepPolyMatProg`. -/
abbrev PrepPolyMatSafe (w : ℕ) (p : ℕ × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let N := Prod.fst p
  let dim := Prod.fst (Prod.snd p)
  let M := Prod.snd (Prod.snd p)
  let m := Nat.clog 4 M
  let d4 := 4 ^ m
  let stride := 1 + 2 * dim
  let aBase := 4 + M * stride
  let bBase := aBase + N * dim
  let s1 := (Memory.spec 0).clientState s (clog4Prog M)
  let mc := (Memory.spec 0).clientResult s1 (maxCoeffProg (M, stride))
  let s2 := (Memory.spec 0).clientState s1 (maxCoeffProg (M, stride))
  let N2 := N * N
  let b := (Memory.spec 0).clientResult s2 (allocHeaderProg ((N, m), (d4, N2)))
  let s4 := (Memory.spec 0).clientState s2 (allocHeaderProg ((N, m), (d4, N2)))
  (Memory.spec 0).clientResult s (clog4Prog M) = (m, d4) ∧
  Clog4ProgSafe w M s ∧
  Fits w stride ∧ Fits w (bBase + 5) ∧ Fits w (N + N2 + mc.2 + 3) ∧
  MaxCoeffSafe w (M, stride) s1 ∧
  AllocHeaderSafe w ((N, m), (d4, N2)) s2 ∧
  FillMatsSafe w ⟨N, dim, M, d4, stride, aBase, bBase, b⟩ s4

theorem prepPolyMatProg_realizes :
    Realizes .exact prepPolyMatProg
      (appendWords wordWords (appendWords wordWords wordWords))
      (appendWords wordWords wordWords)
      PrepPolyMatSafe (fun p _ => prepPolyMatWork p) := by
  unfold prepPolyMatProg
  realize [clog4Prog_realizes, maxCoeffProg_realizes, allocHeaderProg_realizes,
    fillMatsProg_realizes]
  all_goals first
    | exact h.2.1
    | exact h.2.2.1
    | exact h.2.2.2.1.of_le (by omega)
    | exact h.2.2.2.2.1
    | exact h.2.2.2.2.1.of_le (by omega)
    | exact h.2.2.2.2.2.1
    | (simp only [h.1]; exact h.2.2.2.2.2.2.1)
    | (simp only [h.1]; exact h.2.2.2.2.2.2.2)
    | (simp only [h.1, prepPolyMatWork, fillMatsWork]; omega)

/-! ### Lemma 2.2: Fast Batch Polynomial Evaluation (`lem:fast_rect`) -/

private theorem fast_poly_eval_time_arith (C₁ N dim M A S mc : ℕ)
    (hN : 10 ^ 50 ≤ N) (hS_bound : S ≤ 4 * N ^ 2 + 2 * (A + 2))
    (hmc : mc ≤ M + 6 + N * (4 ^ Nat.clog 4 M * (2 * dim + 2)) +
      4 ^ Nat.clog 4 M * (N * (2 * dim + 1)) + 2 * N ^ 2) :
    C₁ * (mc + prepPolyMatWork (N, (dim, M)) + 1) + DenseMatMul.timeBound N S + 3 ≤
      (1400000000 + 200 * C₁) *
        ((dim + 1) * N * (M + 1) + (Nat.log 2 N + 1) ^ 2 * N ^ 2 +
          Nat.log 2 (A + 2) + 1) := by
  have hd4_le : 4 ^ Nat.clog 4 M ≤ 4 * M + 1 := by
    by_cases hM : M ≤ 1
    · interval_cases M <;> decide
    · have hpos : 0 < Nat.clog 4 M :=
        (Nat.lt_clog_iff_pow_lt (by decide : 1 < 4)).mpr (by omega)
      have hlt : 4 ^ (Nat.clog 4 M - 1) < M :=
        (Nat.lt_clog_iff_pow_lt (by decide : 1 < 4)).mp (by omega)
      have hpow : 4 ^ Nat.clog 4 M = 4 * 4 ^ (Nat.clog 4 M - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
      omega
  set d4 := 4 ^ Nat.clog 4 M
  have hclog_S : Nat.clog 2 S ≤ 2 * (Nat.log 2 N + 1) + Nat.log 2 (A + 2) + 5 := by
    have hpow1 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by decide) N
    have hpow2 : A + 2 < 2 ^ (Nat.log 2 (A + 2) + 1) :=
      Nat.lt_pow_succ_log_self (by decide) (A + 2)
    have hN2_lt : 4 * N ^ 2 ≤ 2 ^ (2 * (Nat.log 2 N + 1) + 2) := by
      have hsq : N ^ 2 ≤ (2 ^ (Nat.log 2 N + 1)) ^ 2 := Nat.pow_le_pow_left hpow1.le 2
      rw [← pow_mul, mul_comm (Nat.log 2 N + 1) 2] at hsq
      calc 4 * N ^ 2 ≤ 4 * 2 ^ (2 * (Nat.log 2 N + 1)) := Nat.mul_le_mul_left 4 hsq
        _ = 2 ^ (2 * (Nat.log 2 N + 1) + 2) := by rw [pow_add]; ring
    have hA_lt : 2 * (A + 2) ≤ 2 ^ (Nat.log 2 (A + 2) + 2) := by
      calc 2 * (A + 2) ≤ 2 * 2 ^ (Nat.log 2 (A + 2) + 1) := Nat.mul_le_mul_left 2 hpow2.le
        _ = 2 ^ (Nat.log 2 (A + 2) + 2) := by rw [pow_add]; ring
    have hsum_le : S ≤ 2 ^ (2 * (Nat.log 2 N + 1) + Nat.log 2 (A + 2) + 5) := by
      have ha1 : 2 ^ (2 * (Nat.log 2 N + 1) + 2) ≤
          2 ^ (2 * (Nat.log 2 N + 1) + Nat.log 2 (A + 2) + 4) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have ha2 : 2 ^ (Nat.log 2 (A + 2) + 2) ≤
          2 ^ (2 * (Nat.log 2 N + 1) + Nat.log 2 (A + 2) + 4) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      calc S ≤ 2 ^ (2 * (Nat.log 2 N + 1) + 2) + 2 ^ (Nat.log 2 (A + 2) + 2) := by omega
        _ ≤ 2 ^ (2 * (Nat.log 2 N + 1) + Nat.log 2 (A + 2) + 4) +
            2 ^ (2 * (Nat.log 2 N + 1) + Nat.log 2 (A + 2) + 4) := Nat.add_le_add ha1 ha2
        _ = 2 ^ (2 * (Nat.log 2 N + 1) + Nat.log 2 (A + 2) + 5) := by rw [pow_succ]; ring
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hsum_le
  have hphase1 : mc + prepPolyMatWork (N, (dim, M)) + 1 ≤
      100 * ((dim + 1) * N * (M + 1) + (Nat.log 2 N + 1) ^ 2 * N ^ 2 + 1) := by
    have hd4_bound : d4 ≤ 4 * (M + 1) := by omega
    have hNd4_1 : N * (d4 * (2 * dim + 2)) ≤ 8 * ((dim + 1) * N * (M + 1)) := by
      calc N * (d4 * (2 * dim + 2)) ≤ N * (4 * (M + 1) * (2 * (dim + 1))) :=
            Nat.mul_le_mul_left N (Nat.mul_le_mul hd4_bound (by omega))
        _ = 8 * ((dim + 1) * N * (M + 1)) := by ring
    have hNd4_2 : d4 * (N * (2 * dim + 1)) ≤ 8 * ((dim + 1) * N * (M + 1)) := by
      calc d4 * (N * (2 * dim + 1)) ≤ (4 * (M + 1)) * (N * (2 * (dim + 1))) :=
            Nat.mul_le_mul hd4_bound (Nat.mul_le_mul_left N (by omega))
        _ = 8 * ((dim + 1) * N * (M + 1)) := by ring
    have hNd4_3 : N * (d4 * (dim + 1) + 1) ≤ 5 * ((dim + 1) * N * (M + 1)) := by
      have h1 : N * (d4 * (dim + 1)) ≤ 4 * ((dim + 1) * N * (M + 1)) := by
        calc N * (d4 * (dim + 1)) ≤ N * (4 * (M + 1) * (dim + 1)) :=
              Nat.mul_le_mul_left N (Nat.mul_le_mul_right (dim + 1) hd4_bound)
          _ = 4 * ((dim + 1) * N * (M + 1)) := by ring
      have h2 : N ≤ (dim + 1) * N * (M + 1) := by
        have : 1 * N * 1 ≤ (dim + 1) * N * (M + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right N (Nat.succ_pos dim)) (Nat.succ_pos M)
        simpa using this
      rw [Nat.mul_add, Nat.mul_one]; omega
    have hNd4_4 : d4 * (N * (dim + 1) + 1) ≤ 8 * ((dim + 1) * N * (M + 1)) := by
      have h1 : d4 * (N * (dim + 1)) ≤ 4 * ((dim + 1) * N * (M + 1)) := by
        calc d4 * (N * (dim + 1)) ≤ 4 * (M + 1) * (N * (dim + 1)) :=
              Nat.mul_le_mul_right _ hd4_bound
          _ = 4 * ((dim + 1) * N * (M + 1)) := by ring
      have h2 : d4 ≤ 4 * ((dim + 1) * N * (M + 1)) := by
        have hN1 : 1 ≤ (dim + 1) * N := Nat.mul_pos (Nat.succ_pos dim) (by omega)
        calc d4 ≤ 4 * (M + 1) := hd4_bound
          _ = 4 * (1 * (M + 1)) := by ring
          _ ≤ 4 * (((dim + 1) * N) * (M + 1)) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right (M + 1) hN1)
          _ = 4 * ((dim + 1) * N * (M + 1)) := by ring
      rw [Nat.mul_add, Nat.mul_one]; omega
    have hM_le_prod : M ≤ (dim + 1) * N * (M + 1) := by
      have hN1 : 1 ≤ (dim + 1) * N := Nat.mul_pos (Nat.succ_pos dim) (by omega)
      calc M ≤ 1 * (M + 1) := by omega
        _ ≤ ((dim + 1) * N) * (M + 1) := Nat.mul_le_mul_right (M + 1) hN1
    have hNsq_le : N * (N + 1) ≤ 2 * ((Nat.log 2 N + 1) ^ 2 * N ^ 2) := by
      have h1 : 1 ≤ (Nat.log 2 N + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
      have h2 : N * (N + 1) ≤ 2 * N ^ 2 := by rw [sq]; nlinarith
      calc N * (N + 1) ≤ 2 * (1 * N ^ 2) := by omega
        _ ≤ 2 * ((Nat.log 2 N + 1) ^ 2 * N ^ 2) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (N ^ 2) h1)
    have hNsq_le' : N ^ 2 ≤ (Nat.log 2 N + 1) ^ 2 * N ^ 2 :=
      Nat.le_mul_of_pos_left (N ^ 2) (Nat.one_le_pow 2 _ (Nat.succ_pos _))
    dsimp only [prepPolyMatWork]
    change mc + (M + M + N * (d4 * (dim + 1) + 1) + d4 * (N * (dim + 1) + 1) + N * (N + 1)) + 1 ≤ _
    omega
  have hphase2 : DenseMatMul.timeBound N S + 3 ≤
      1400000000 * ((Nat.log 2 N + 1) ^ 2 * N ^ 2 + Nat.log 2 (A + 2) + 1) := by
    rw [DenseMatMul.timeBound_eq]
    have hsq10 : (10 * Nat.log 2 N + 1) ^ 2 ≤ 100 * (Nat.log 2 N + 1) ^ 2 := by nlinarith
    have hmul10 : 13000000 * (10 * Nat.log 2 N + 1) ^ 2 * N ^ 2 ≤
        1300000000 * ((Nat.log 2 N + 1) ^ 2 * N ^ 2) := by
      calc 13000000 * (10 * Nat.log 2 N + 1) ^ 2 * N ^ 2
          ≤ 13000000 * (100 * (Nat.log 2 N + 1) ^ 2) * N ^ 2 :=
            Nat.mul_le_mul_right (N ^ 2) (Nat.mul_le_mul_left 13000000 hsq10)
        _ = 1300000000 * ((Nat.log 2 N + 1) ^ 2 * N ^ 2) := by ring
    have hlogN_le : Nat.log 2 N + 1 ≤ (Nat.log 2 N + 1) ^ 2 * N ^ 2 := by
      have h1 : Nat.log 2 N + 1 ≤ (Nat.log 2 N + 1) ^ 2 := Nat.le_self_pow (by decide) _
      have h2 : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N (by omega)
      calc Nat.log 2 N + 1 ≤ (Nat.log 2 N + 1) ^ 2 * 1 := by omega
        _ ≤ (Nat.log 2 N + 1) ^ 2 * N ^ 2 := Nat.mul_le_mul_left _ h2
    omega
  have hC1 : C₁ * (mc + prepPolyMatWork (N, (dim, M)) + 1) ≤
      (100 * C₁) * ((dim + 1) * N * (M + 1) + (Nat.log 2 N + 1) ^ 2 * N ^ 2 +
        Nat.log 2 (A + 2) + 1) := by
    have h1 := Nat.mul_le_mul_left C₁ hphase1
    have h2 : (dim + 1) * N * (M + 1) + (Nat.log 2 N + 1) ^ 2 * N ^ 2 + 1 ≤
        (dim + 1) * N * (M + 1) + (Nat.log 2 N + 1) ^ 2 * N ^ 2 + Nat.log 2 (A + 2) + 1 := by
      omega
    calc C₁ * (mc + prepPolyMatWork (N, (dim, M)) + 1)
        ≤ C₁ * (100 * ((dim + 1) * N * (M + 1) + (Nat.log 2 N + 1) ^ 2 * N ^ 2 + 1)) := h1
      _ = (100 * C₁) * ((dim + 1) * N * (M + 1) + (Nat.log 2 N + 1) ^ 2 * N ^ 2 + 1) := by ring
      _ ≤ (100 * C₁) * ((dim + 1) * N * (M + 1) + (Nat.log 2 N + 1) ^ 2 * N ^ 2 +
          Nat.log 2 (A + 2) + 1) := Nat.mul_le_mul_left (100 * C₁) h2
  have hP2' : DenseMatMul.timeBound N S + 3 ≤
      1400000000 * ((dim + 1) * N * (M + 1) + (Nat.log 2 N + 1) ^ 2 * N ^ 2 +
        Nat.log 2 (A + 2) + 1) :=
    le_trans hphase2 (Nat.mul_le_mul_left _ (by omega))
  have htot := Nat.add_le_add hC1 hP2'
  rw [← Nat.add_mul] at htot
  have hcoef : 100 * C₁ + 1400000000 ≤ 1400000000 + 200 * C₁ := by omega
  have hassoc : C₁ * (mc + prepPolyMatWork (N, (dim, M)) + 1) + DenseMatMul.timeBound N S + 3 =
      C₁ * (mc + prepPolyMatWork (N, (dim, M)) + 1) + (DenseMatMul.timeBound N S + 3) := by omega
  rw [hassoc]
  exact le_trans htot (Nat.mul_le_mul_right _ hcoef)

private theorem clog_four_le (M : ℕ) : Nat.clog 4 M ≤ M := by
  by_cases hM1 : M ≤ 1
  · interval_cases M <;> decide
  · exact (Nat.clog_le_iff_le_pow (by decide : 1 < 4)).mpr
      (le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left (by decide) M))

private theorem four_pow_clog_four_le (M : ℕ) : 4 ^ Nat.clog 4 M ≤ 4 * M + 1 := by
  by_cases hM : M ≤ 1
  · interval_cases M <;> decide
  · have hpos : 0 < Nat.clog 4 M :=
      (Nat.lt_clog_iff_pow_lt (by decide : 1 < 4)).mpr (by omega)
    have hlt : 4 ^ (Nat.clog 4 M - 1) < M :=
      (Nat.lt_clog_iff_pow_lt (by decide : 1 < 4)).mp (by omega)
    have hpow : 4 ^ Nat.clog 4 M = 4 * 4 ^ (Nat.clog 4 M - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
    omega

/-- **Lemma 2.2 (Fast Polynomial Evaluation, Williams 2014; `lem:fast_rect`, `main.tex:282-284`)**.
There exists a single uniform, width-blind, deterministic standard-basis Word-RAM program `prog`
and constant `C` such that for every `N, dim, M, A` with `M ^ 10 ≤ N` and `10 ^ 50 ≤ N`, every
`2 * dim`-variate integer polynomial `P : MvPolynomial (Fin dim ⊕ Fin dim) ℤ` with
`P.support.card ≤ M` and coefficients bounded by `A` (represented on input by any
`ms : Fin M → MonomialSpec dim` agreeing with `P` on `{0,1}^{2 * dim}`), every pair of sets
`A_pts, B_pts : Fin N → Fin dim → Bool`, and every logarithmic word width `W` covering the dynamic
window, `prog` runs on `State.init (polyEvalInput N dim M ms A_pts B_pts)` in
`O((dim + 1) * N * (M + 1) + (Nat.log 2 N + 1) ^ 2 * N ^ 2 + Nat.log 2 (A + 2))` steps and
outputs the exact signed evaluation
`Signed.encode (MvPolynomial.eval (boolToIntVec (A_pts i) (B_pts j)) P)` for all `N^2` pairs
`(i, j) : Fin N × Fin N`. -/
theorem fast_poly_eval :
    ∃ R C : ℕ, ∃ prog : Program .standard R, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∀ (W N dim M A : ℕ) (P : MvPolynomial (Fin dim ⊕ Fin dim) ℤ)
        (ms : Fin M → MonomialSpec dim) (A_pts B_pts : Fin N → Fin dim → Bool),
        M ^ 10 ≤ N → 10 ^ 50 ≤ N →
        (∀ t : Fin M, |(ms t).coeff| ≤ (A : ℤ)) →
        (∀ a b : Fin dim → Bool,
          evalMonomialSpecs ms a b = MvPolynomial.eval (boolToIntVec a b) P) →
        let words := polyEvalInput N dim M ms A_pts B_pts
        let Smax := N + N ^ 2 + (2 * A + 1) + 3
        Fits W (words.length + 1 + 4 * MemoryWindow.dynamicWindowSize 128 Smax) →
        Fits W (4 * words.length + 4 * N * (4 * M + 1) + 4 * N ^ 2 + 4 * dim + 2 * A + 40) →
        ∃ outPtr y t,
          Executes W prog (State.init words) outPtr t ∧
          Runs W prog (State.init words) ⟨prog.length - 1, y⟩ (t - 1) ∧
          t ≤ C * ((dim + 1) * N * (M + 1) + (Nat.log 2 N + 1) ^ 2 * N ^ 2 +
            Nat.log 2 (A + 2) + 1) ∧
          (∀ i j : Fin N,
            y.mem (outPtr + (i.val * N + j.val)) =
              Signed.encode (MvPolynomial.eval (boolToIntVec (A_pts i) (B_pts j)) P)) := by
  obtain ⟨R, C₁, prog, hnw, hrf, hexec⟩ := compose_realizes_denseMatMul prepPolyMatProg_realizes
  refine ⟨R, 1400000000 + 200 * C₁, prog, hnw, hrf, ?_⟩
  intro W N dim M A P ms A_pts B_pts hM hN hcoeff heval words Smax hwin_fit haux_fit
  let m := Nat.clog 4 M
  let d4 := D m
  have hd4_eq : d4 = 4 ^ m := rfl
  have hd4_le : d4 ≤ 4 * M + 1 := four_pow_clog_four_le M
  let s₀ := Memory.State.init words
  have hlen : words.length = 3 + M * (1 + 2 * dim) + N * dim + N * dim :=
    polyEvalInput_length N dim M ms A_pts B_pts
  have hrb := polyEvalInput_mem_readback N dim M ms A_pts B_pts
  have hM_le_N : M ≤ N := by
    by_cases hM0 : M = 0
    · omega
    · exact le_trans (Nat.le_self_pow (by decide : 10 ≠ 0) M) hM
  have hN_le_N2 : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_self N
  have hd4_le_Nd4 : d4 ≤ N * (4 * M + 1) := by
    have : 1 * d4 ≤ N * (4 * M + 1) := Nat.mul_le_mul (by omega) hd4_le
    omega
  have hM_le_prod : M ≤ N * (4 * M + 1) := by
    have : 1 * M ≤ N * (4 * M + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hdim_le_words : dim ≤ words.length := by
    have : 1 * dim ≤ N * dim := Nat.mul_le_mul_right dim (by omega)
    omega
  have h4N : 4 * N * (4 * M + 1) = 4 * (N * (4 * M + 1)) := Nat.mul_assoc 4 N (4 * M + 1)
  have hclog_fit : Fits W (4 * d4 + M + 1) := by
    have h4 : 4 * d4 + M + 1 ≤ 4 * words.length + 4 * N * (4 * M + 1) + 4 * N ^ 2 +
        4 * dim + 2 * A + 40 := by
      have h1 : 4 * d4 ≤ 4 * (4 * M + 1) := Nat.mul_le_mul_left 4 hd4_le
      have h2 : 4 * (4 * M + 1) ≤ N * (4 * M + 1) :=
        Nat.mul_le_mul_right (4 * M + 1) (by omega)
      omega
    exact haux_fit.of_le h4
  have hclog := clog4Prog_spec M s₀ hclog_fit
  have hU_mem : ∀ t < M, s₀.mem (4 + t * (1 + 2 * dim)) ≤ 2 * A + 1 := by
    intro t ht
    rw [hrb.1 ⟨t, ht⟩]
    have habs : (ms ⟨t, ht⟩).coeff.natAbs ≤ A :=
      Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using hcoeff ⟨t, ht⟩)
    exact Signed.encode_le_two_mul_add_one habs
  have hfr_s0 : s₀.frontier = words.length + 1 := rfl
  have hmc_spec := maxCoeffProg_spec M (1 + 2 * dim) (2 * A + 1) s₀
    (by omega) (by rw [hfr_s0, hlen]; omega) hU_mem
    (haux_fit.of_le (by rw [hlen]; omega))
  let mc := (Memory.spec 0).clientResult s₀ (maxCoeffProg (M, 1 + 2 * dim))
  let maxEnc := mc.2
  have hmaxEnc_le : maxEnc ≤ 2 * A + 1 := hmc_spec.2.2.2.2.2
  have hX_bound : ∀ (i : Fin N) (t : Fin M), |(polyLeftMatrix ms A_pts) i t| ≤ (maxEnc : ℤ) := by
    intro i t
    rw [polyLeftMatrix_apply]
    split_ifs
    · have h1 := hmc_spec.2.2.2.2.1 t.val t.isLt
      rw [hrb.1 t] at h1
      have h2 : (ms t).coeff.natAbs ≤ Signed.encode (ms t).coeff := by
        have := Signed.encode_div_two (ms t).coeff; omega
      have h3 : (ms t).coeff.natAbs ≤ maxEnc := le_trans h2 h1
      exact by simpa [Int.natCast_natAbs] using (Int.ofNat_le.mpr h3)
    · simp
  let A_eff := maxEnc + 1
  have hX_bound' : ∀ (i : Fin N) (t : Fin M), |(polyLeftMatrix ms A_pts) i t| ≤ (A_eff : ℤ) :=
    fun i t => (hX_bound i t).trans (by exact_mod_cast Nat.le_succ maxEnc)
  have hY_bound : ∀ (t : Fin M) (j : Fin N), |(polyRightMatrix ms B_pts) t j| ≤ (A_eff : ℤ) := by
    intro t j; rw [polyRightMatrix_apply]; split_ifs <;> simp only [abs_one, abs_zero] <;> omega
  let N2 := N * N
  let Nd4 := N * d4
  let inputLen := 5 + 2 * Nd4 + 2 * N2
  let b := s₀.frontier
  have hb_eq : b = words.length + 1 := rfl
  let S := N + N2 + maxEnc + 3
  have hS_le : S ≤ Smax := by have : N2 = N ^ 2 := (sq N).symm; omega
  have hwin_S : Fits W (b + 4 * MemoryWindow.dynamicWindowSize 128 S) :=
    hwin_fit.of_le (Nat.add_le_add_left
      (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left 128 (Nat.clog_mono_right 2 hS_le)))) b)
  have hNd4_le : Nd4 ≤ N * (4 * M + 1) := Nat.mul_le_mul_left N hd4_le
  have hN2_eq : N2 = N ^ 2 := (sq N).symm
  have hm_le_M : m ≤ M := clog_four_le M
  have h10m_le : 10 * m ≤ N * (4 * M + 1) :=
    le_trans (by omega : 10 * m ≤ 10 * (4 * M + 1)) (Nat.mul_le_mul_right _ (by omega))
  let s3 := (Memory.spec 0).clientState s₀ (Memory.allocDirty inputLen)
  have hs3_eq : s3 = ⟨s₀.mem, b + inputLen⟩ := clientState_allocDirty 0 s₀ inputLen
  have hs3_fr : s3.frontier = b + inputLen := congrArg Memory.State.frontier hs3_eq
  have hs3_mem : ∀ a < b, s3.mem a = s₀.mem a :=
    fun _ _ => congrFun (congrArg Memory.State.mem hs3_eq) _
  have hw5 := mem_write_five_spec s3 b (4 + 2 * Nd4 + 2 * N2) (10 * m) m N N2
    (by rw [hs3_fr]; omega) (haux_fit.of_le (by omega)) (haux_fit.of_le (by omega))
    (haux_fit.of_le (by omega)) (haux_fit.of_le (by omega)) (haux_fit.of_le (by omega))
  let write5 : Memory.Prog Unit :=
    Memory.write b (4 + 2 * Nd4 + 2 * N2) >>= fun _ =>
      Memory.write (b + 1) (10 * m) >>= fun _ =>
      Memory.write (b + 2) m >>= fun _ =>
      Memory.write (b + 3) N >>= fun _ =>
      Memory.write (b + 4) N2
  let s4 := (Memory.spec 0).clientState s3 write5
  have hs4_fr : s4.frontier = b + inputLen := hw5.2.2.1.trans hs3_fr
  have hs4_old : ∀ a < b, s4.mem a = s₀.mem a := fun a ha =>
    (hw5.2.2.2.2.2.2.2.2 a (Or.inl ha)).trans (hs3_mem a ha)
  have hc_fit : ∀ t : Fin M, Fits W (Signed.encode (ms t).coeff) := fun t => by
    have := hU_mem t.val t.isLt
    rw [hrb.1 t] at this
    exact haux_fit.of_le (by omega)
  have hfl := fillLeftProg_spec (m := m) ms A_pts (b + 5) s4 (by rw [hb_eq, hlen]; omega)
    (by rw [hs4_fr]; change b + 5 + Nd4 ≤ b + inputLen; omega)
    (fun t => (hs4_old _ (by
      have ht := Nat.mul_le_mul_right (1 + 2 * dim) (Nat.succ_le_of_lt t.isLt)
      rw [Nat.add_one_mul] at ht; rw [hb_eq, hlen]; omega)).trans (hrb.1 t))
    (fun t k => (hs4_old _ (by
      have ht := Nat.mul_le_mul_right (1 + 2 * dim) (Nat.succ_le_of_lt t.isLt)
      rw [Nat.add_one_mul] at ht; rw [hb_eq, hlen]; omega)).trans (hrb.2.1 t k))
    (fun i k => (hs4_old _ (by
      have hi := Nat.mul_le_mul_right dim (Nat.succ_le_of_lt i.isLt)
      rw [Nat.add_one_mul] at hi; rw [hb_eq, hlen]; omega)).trans (hrb.2.2.2.1 i k))
    hc_fit (haux_fit.of_le (by
      change b + 5 + Nd4 + 2 * (4 + M * (1 + 2 * dim) + N * dim) + N + d4 + dim + 6 ≤ _
      rw [hb_eq, hlen]; omega))
  let s5 := (Memory.spec 0).clientState s4
    (fillLeftProg ⟨N, dim, M, d4, 1 + 2 * dim, 4 + M * (1 + 2 * dim), b + 5⟩)
  have hs5_fr : s5.frontier = b + inputLen := hfl.2.2.2.1.trans hs4_fr
  have hs5_old : ∀ a < b, s5.mem a = s₀.mem a := fun a ha =>
    (hfl.2.2.2.2.1 a (Or.inl (by omega))).trans (hs4_old a ha)
  have hfr_spec := fillRightProg_spec (m := m) ms B_pts (b + 5 + Nd4) s5
    (by rw [hb_eq, hlen]; omega)
    (by rw [hs5_fr]; change b + 5 + Nd4 + d4 * N ≤ b + inputLen
        rw [show d4 * N = Nd4 from Nat.mul_comm d4 N]; omega)
    (fun t k => (hs5_old _ (by
      have ht := Nat.mul_le_mul_right (1 + 2 * dim) (Nat.succ_le_of_lt t.isLt)
      rw [Nat.add_one_mul] at ht; rw [hb_eq, hlen]; omega)).trans (hrb.2.2.1 t k))
    (fun j k => (hs5_old _ (by
      have hj := Nat.mul_le_mul_right dim (Nat.succ_le_of_lt j.isLt)
      rw [Nat.add_one_mul] at hj; rw [hb_eq, hlen]; omega)).trans (hrb.2.2.2.2 j k))
    (haux_fit.of_le (by
      change b + 5 + Nd4 + d4 * N + 2 * (4 + M * (1 + 2 * dim) + 2 * (N * dim)) +
        d4 + N + dim + 6 ≤ _
      rw [hb_eq, hlen, show d4 * N = Nd4 from Nat.mul_comm d4 N]; omega))
  let s6 := (Memory.spec 0).clientState s5
    (fillRightProg ⟨N, dim, M, d4, 1 + 2 * dim, 4 + M * (1 + 2 * dim) + N * dim, b + 5 + Nd4⟩)
  have hs6_fr : s6.frontier = b + inputLen := hfr_spec.2.2.2.1.trans hs5_fr
  have hfq := fillQueriesProg_spec N (b + 5 + 2 * Nd4) s6
    (by rw [hs6_fr]; omega) (haux_fit.of_le (by omega))
  have halloc_res : (Memory.spec 0).clientResult s₀ (allocHeaderProg ((N, m), (d4, N2))) = b := by
    unfold allocHeaderProg; dsimp only
    rw [StateTransitionSpec.clientResult_bind, clientResult_allocDirty]
    rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
  have halloc_st : (Memory.spec 0).clientState s₀ (allocHeaderProg ((N, m), (d4, N2))) = s4 := by
    unfold allocHeaderProg; dsimp only
    rw [StateTransitionSpec.clientState_bind, clientResult_allocDirty]
    change (Memory.spec 0).clientState s3
      (Memory.write b (4 + 2 * Nd4 + 2 * N2) >>= fun _ =>
        Memory.write (b + 1) (10 * m) >>= fun _ =>
        Memory.write (b + 2) m >>= fun _ =>
        Memory.write (b + 3) N >>= fun _ =>
        Memory.write (b + 4) N2 >>= fun _ => pure b) = s4
    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
    change _ = (Memory.spec 0).clientState s3
      (Memory.write b (4 + 2 * Nd4 + 2 * N2) >>= fun _ =>
        Memory.write (b + 1) (10 * m) >>= fun _ =>
        Memory.write (b + 2) m >>= fun _ =>
        Memory.write (b + 3) N >>= fun _ =>
        Memory.write (b + 4) N2)
    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind]
  have halloc_vh : (Memory.spec W).ValidHistory s₀
      ((Memory.spec W).clientHistory s₀ (allocHeaderProg ((N, m), (d4, N2)))) := by
    unfold allocHeaderProg; dsimp only
    refine validHistory_allocDirty_bind (haux_fit.of_le (by omega)) ?_
    change (Memory.spec W).ValidHistory s3 ((Memory.spec W).clientHistory s3
      (write5 >>= fun _ => pure b))
    exact validHistory_bind_step hw5.1 (validHistory_pure W _ _)
  have halloc_mc : memoryCost (allocHeaderProg ((N, m), (d4, N2))) s₀ = 6 := by
    unfold allocHeaderProg; dsimp only
    change memoryCost (Memory.allocDirty inputLen >>= fun b' =>
      (Memory.write b' (4 + 2 * Nd4 + 2 * N2) >>= fun _ =>
        Memory.write (b' + 1) (10 * m) >>= fun _ =>
        Memory.write (b' + 2) m >>= fun _ =>
        Memory.write (b' + 3) N >>= fun _ =>
        Memory.write (b' + 4) N2) >>= fun _ => pure b') s₀ = 6
    rw [memoryCost_bind', clientResult_allocDirty, memoryCost_allocDirty]
    change 1 + memoryCost (write5 >>= fun _ => pure b) s3 = 6
    rw [memoryCost_bind', hw5.2.1, memoryCost_pure]
  have hfm_vh : (Memory.spec W).ValidHistory s4
      ((Memory.spec W).clientHistory s4
        (fillMatsProg ⟨N, dim, M, d4, 1 + 2 * dim, 4 + M * (1 + 2 * dim),
          4 + M * (1 + 2 * dim) + N * dim, b⟩)) := by
    unfold fillMatsProg; dsimp only
    refine validHistory_bind_step hfl.2.1 ?_
    refine validHistory_bind_step hfr_spec.2.1 ?_
    exact validHistory_bind_step hfq.2.1 (validHistory_pure W _ _)
  have hfm_st : (Memory.spec 0).clientState s4
      (fillMatsProg ⟨N, dim, M, d4, 1 + 2 * dim, 4 + M * (1 + 2 * dim),
        4 + M * (1 + 2 * dim) + N * dim, b⟩) =
      (Memory.spec 0).clientState s6 (fillQueriesProg (N, b + 5 + 2 * Nd4)) := by
    unfold fillMatsProg; dsimp only
    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
  have hfm_mc : memoryCost (fillMatsProg ⟨N, dim, M, d4, 1 + 2 * dim, 4 + M * (1 + 2 * dim),
      4 + M * (1 + 2 * dim) + N * dim, b⟩) s4 ≤
      N * (d4 * (2 * dim + 2)) + d4 * (N * (2 * dim + 1)) + 2 * N ^ 2 := by
    unfold fillMatsProg; dsimp only
    rw [memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_pure]
    have h2 : memoryCost
        (fillLeftProg ⟨N, dim, M, d4, 1 + 2 * dim, 4 + M * (1 + 2 * dim), b + 5⟩) s4 ≤
        N * (d4 * (2 * dim + 2)) := hfl.2.2.1
    have h3 : memoryCost
        (fillRightProg ⟨N, dim, M, d4, 1 + 2 * dim, 4 + M * (1 + 2 * dim) + N * dim,
          b + 5 + Nd4⟩) s5 ≤ d4 * (N * (2 * dim + 1)) := hfr_spec.2.2.1
    have h4 := hfq.2.2.1
    change memoryCost (fillLeftProg ⟨N, dim, M, d4, 1 + 2 * dim, 4 + M * (1 + 2 * dim), b + 5⟩) s4 +
      (memoryCost (fillRightProg ⟨N, dim, M, d4, 1 + 2 * dim, 4 + M * (1 + 2 * dim) + N * dim,
        b + 5 + Nd4⟩) s5 + (memoryCost (fillQueriesProg (N, b + 5 + 2 * Nd4)) s6 + 0)) ≤ _
    rw [← hN2_eq]
    omega
  have hsafe : PrepPolyMatSafe W (N, (dim, M)) s₀ := by
    dsimp only [PrepPolyMatSafe]
    refine ⟨hclog.2.2.2.2, hclog.1, haux_fit.of_le (by omega),
      haux_fit.of_le (by rw [hlen]; omega), ?_, ?_, ?_, ?_⟩
    · rw [hclog.2.2.2.1]; exact haux_fit.of_le (by change N + N2 + maxEnc + 3 ≤ _; omega)
    · rw [hclog.2.2.2.1]; exact hmc_spec.1
    · rw [hclog.2.2.2.1, hmc_spec.2.2.2.1]; dsimp only [AllocHeaderSafe]
      exact ⟨haux_fit.of_le (by omega), haux_fit.of_le (by omega),
        haux_fit.of_le (by change b + inputLen + 5 ≤ _; omega)⟩
    · rw [hclog.2.2.2.1, hmc_spec.2.2.2.1]
      change FillMatsSafe W ⟨N, dim, M, d4, 1 + 2 * dim, 4 + M * (1 + 2 * dim),
        4 + M * (1 + 2 * dim) + N * dim,
        (Memory.spec 0).clientResult s₀ (allocHeaderProg ((N, m), (d4, N2)))⟩
        ((Memory.spec 0).clientState s₀ (allocHeaderProg ((N, m), (d4, N2))))
      rw [halloc_res, halloc_st]
      exact ⟨haux_fit.of_le (by change b + 5 + 2 * Nd4 ≤ _; omega), hfl.1, hfr_spec.1, hfq.1⟩
  have hvalid : (Memory.spec W).ValidHistory s₀
      ((Memory.spec W).clientHistory s₀ (prepPolyMatProg (N, (dim, M)))) := by
    unfold prepPolyMatProg; dsimp only
    refine validHistory_bind_step hclog.2.1 ?_
    rw [hclog.2.2.2.2, hclog.2.2.2.1]; dsimp only
    refine validHistory_bind_step hmc_spec.2.1 ?_
    rw [hmc_spec.2.2.2.1]
    change (Memory.spec W).ValidHistory s₀ ((Memory.spec W).clientHistory s₀
      (allocHeaderProg ((N, m), (d4, N2)) >>= fun b' =>
        fillMatsProg ⟨N, dim, M, d4, 1 + 2 * dim, 4 + M * (1 + 2 * dim),
          4 + M * (1 + 2 * dim) + N * dim, b'⟩ >>= fun _ => pure (b', S)))
    refine validHistory_bind_step halloc_vh ?_
    rw [halloc_res, halloc_st]
    exact validHistory_bind_step hfm_vh (validHistory_pure W _ _)
  have hres_eq : (Memory.spec 0).clientResult s₀ (prepPolyMatProg (N, (dim, M))) = (b, S) := by
    unfold prepPolyMatProg; dsimp only
    rw [StateTransitionSpec.clientResult_bind, hclog.2.2.2.2, hclog.2.2.2.1]; dsimp only
    rw [StateTransitionSpec.clientResult_bind, hmc_spec.2.2.2.1]
    change (Memory.spec 0).clientResult s₀
      (allocHeaderProg ((N, m), (d4, N2)) >>= fun b' =>
        fillMatsProg ⟨N, dim, M, d4, 1 + 2 * dim, 4 + M * (1 + 2 * dim),
          4 + M * (1 + 2 * dim) + N * dim, b'⟩ >>= fun _ => pure (b', S)) = (b, S)
    rw [StateTransitionSpec.clientResult_bind, halloc_res, halloc_st]
    rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
  have hst_eq : (Memory.spec 0).clientState s₀ (prepPolyMatProg (N, (dim, M))) =
      (Memory.spec 0).clientState s6 (fillQueriesProg (N, b + 5 + 2 * Nd4)) := by
    unfold prepPolyMatProg; dsimp only
    rw [StateTransitionSpec.clientState_bind, hclog.2.2.2.2, hclog.2.2.2.1]; dsimp only
    rw [StateTransitionSpec.clientState_bind, hmc_spec.2.2.2.1]
    change (Memory.spec 0).clientState s₀
      (allocHeaderProg ((N, m), (d4, N2)) >>= fun b' =>
        fillMatsProg ⟨N, dim, M, d4, 1 + 2 * dim, 4 + M * (1 + 2 * dim),
          4 + M * (1 + 2 * dim) + N * dim, b'⟩ >>= fun _ => pure (b', S)) = _
    rw [StateTransitionSpec.clientState_bind, halloc_res, halloc_st]
    rw [StateTransitionSpec.clientState_bind, hfm_st, StateTransitionSpec.clientState_pure]
  have hmc_total : memoryCost (prepPolyMatProg (N, (dim, M))) s₀ ≤
      M + 6 + N * (d4 * (2 * dim + 2)) + d4 * (N * (2 * dim + 1)) + 2 * N ^ 2 := by
    unfold prepPolyMatProg; dsimp only
    rw [memoryCost_bind', hclog.2.2.2.2, hclog.2.2.2.1, hclog.2.2.1]; dsimp only
    rw [memoryCost_bind', hmc_spec.2.2.2.1]
    change 0 + (memoryCost (maxCoeffProg (M, 1 + 2 * dim)) s₀ +
      memoryCost (allocHeaderProg ((N, m), (d4, N2)) >>= fun b' =>
        fillMatsProg ⟨N, dim, M, d4, 1 + 2 * dim, 4 + M * (1 + 2 * dim),
          4 + M * (1 + 2 * dim) + N * dim, b'⟩ >>= fun _ => pure (b', S)) s₀) ≤ _
    rw [memoryCost_bind', halloc_res, halloc_st, halloc_mc]
    rw [memoryCost_bind', memoryCost_pure]
    have h1 := hmc_spec.2.2.1
    omega
  have hst_mem : ∀ a < QueriedProduct.inputEnd m N (N ^ 2),
      ((Memory.spec 0).clientState s₀ (prepPolyMatProg (N, (dim, M)))).mem (b + a) =
        (State.init (QueriedProduct.input false (10 * m)
          (padInnerLeft (D' := D m) (polyLeftMatrix ms A_pts))
          (padInnerRight (D' := D m) (polyRightMatrix ms B_pts))
          (allPairs N)) : State 160).data.mem a := by
    rw [hst_eq]
    refine queriedProduct_input_mem_eq (polyLeftMatrix ms A_pts) (polyRightMatrix ms B_pts) _ b
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hfq.2.2.2.2.1 _ (Or.inl (by omega))]
      dsimp only [s6]; rw [hfr_spec.2.2.2.2.1 _ (Or.inl (by omega))]
      dsimp only [s5]; rw [hfl.2.2.2.2.1 _ (Or.inl (by omega)), hw5.2.2.2.1, hN2_eq]
    · rw [hfq.2.2.2.2.1 _ (Or.inl (by omega))]
      dsimp only [s6]; rw [hfr_spec.2.2.2.2.1 _ (Or.inl (by omega))]
      dsimp only [s5]; rw [hfl.2.2.2.2.1 _ (Or.inl (by omega)), hw5.2.2.2.2.1]
    · rw [hfq.2.2.2.2.1 _ (Or.inl (by omega))]
      dsimp only [s6]; rw [hfr_spec.2.2.2.2.1 _ (Or.inl (by omega))]
      dsimp only [s5]; rw [hfl.2.2.2.2.1 _ (Or.inl (by omega)), hw5.2.2.2.2.2.1]
    · rw [hfq.2.2.2.2.1 _ (Or.inl (by omega))]
      dsimp only [s6]; rw [hfr_spec.2.2.2.2.1 _ (Or.inl (by omega))]
      dsimp only [s5]; rw [hfl.2.2.2.2.1 _ (Or.inl (by omega)), hw5.2.2.2.2.2.2.1]
    · rw [hfq.2.2.2.2.1 _ (Or.inl (by omega))]
      dsimp only [s6]; rw [hfr_spec.2.2.2.2.1 _ (Or.inl (by omega))]
      dsimp only [s5]; rw [hfl.2.2.2.2.1 _ (Or.inl (by omega)), hw5.2.2.2.2.2.2.2.1, hN2_eq]
    · intro i k
      have hlt : i.val * d4 + k.val < N * d4 := by
        have := Nat.mul_le_mul_right d4 (Nat.succ_le_of_lt i.isLt)
        rw [Nat.add_one_mul] at this; have hk : k.val < d4 := k.isLt; omega
      rw [hfq.2.2.2.2.1 _ (Or.inl (by change b + 5 + i.val * d4 + k.val < b + 5 + 2 * Nd4; omega))]
      dsimp only [s6]
      rw [hfr_spec.2.2.2.2.1 _ (Or.inl (by change b + 5 + i.val * d4 + k.val < b + 5 + Nd4; omega))]
      exact hfl.2.2.2.2.2 i k
    · intro k j
      have hlt : k.val * N + j.val < d4 * N := by
        have hk : k.val < d4 := k.isLt
        have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt hk)
        rw [Nat.add_one_mul] at this; omega
      rw [hfq.2.2.2.2.1 _ (Or.inl (by
        change b + 5 + Nd4 + k.val * N + j.val < b + 5 + 2 * Nd4
        rw [show d4 * N = Nd4 from Nat.mul_comm d4 N] at hlt; omega))]
      exact hfr_spec.2.2.2.2.2 k j
    · intro i j
      simpa only [Nat.add_assoc] using hfq.2.2.2.2.2 i j
  have hlayout : ∀ j : Fin (1 + (1 + 1)), words.getD j.val 0 =
      appendWords wordWords (appendWords wordWords wordWords) (N, (dim, M)) j := by
    intro j
    fin_cases j
    · change words.getD 0 0 = _; rw [(polyEvalInput_header N dim M ms A_pts B_pts).1]
      change N = appendWords wordWords (appendWords wordWords wordWords) (N, (dim, M))
        (Fin.castAdd 2 0)
      rw [appendWords_castAdd]; rfl
    · change words.getD 1 0 = _; rw [(polyEvalInput_header N dim M ms A_pts B_pts).2.1]
      change dim = appendWords wordWords (appendWords wordWords wordWords) (N, (dim, M))
        (Fin.natAdd 1 (Fin.castAdd 1 0))
      rw [appendWords_natAdd, appendWords_castAdd]; rfl
    · change words.getD 2 0 = _; rw [(polyEvalInput_header N dim M ms A_pts B_pts).2.2]
      change M = appendWords wordWords (appendWords wordWords wordWords) (N, (dim, M))
        (Fin.natAdd 1 (Fin.natAdd 1 0))
      rw [appendWords_natAdd, appendWords_natAdd]; rfl
  obtain ⟨y, t, hex, hrun, ht, hy⟩ := hexec W (N, (dim, M)) words (A := A_eff)
    (polyLeftMatrix ms A_pts) (polyRightMatrix ms B_pts)
    hlayout (by omega) (haux_fit.of_le (by omega))
    (polyEvalInput_inputFits ms A_pts B_pts hcoeff (haux_fit.of_le (by
      change words.length + N + dim + M + 2 * A + 4 ≤ _; omega)))
    hsafe hvalid hM hN hX_bound' hY_bound
    (by rw [hres_eq]; dsimp only [S, A_eff, N2]; rw [sq]; omega)
    (by rw [hres_eq]; exact hwin_S)
    (by rw [hres_eq]; exact hst_mem)
  rw [hres_eq] at hex ht hy
  refine ⟨b + QueriedProduct.outputBase (10 * m) m N (N ^ 2), y, t, hex, hrun, ?_, ?_⟩
  · have hS_bound : S ≤ 4 * N ^ 2 + 2 * (A + 2) := by dsimp only [S, N2]; rw [sq]; omega
    exact le_trans ht (fast_poly_eval_time_arith C₁ N dim M A S _ hN hS_bound hmc_total)
  · intro i j
    rw [hy i j, evalMonomialSpecs_eq_matrix_mul, heval]

/-- Concrete intended-domain non-vacuity witness for `fast_poly_eval`: a nontrivial `2`-monomial
integer polynomial `P(x₀, x₁, y₀, y₁) = 3 x₀ y₀ - 5 x₁ y₁` on `N = 10 ^ 50` vectors in `{0, 1}^2`
satisfies all hypotheses of `fast_poly_eval` unconditionally at logarithmic word width. -/
theorem fast_poly_eval_nonvacuous :
    ∃ (W N dim M A : ℕ) (P : MvPolynomial (Fin dim ⊕ Fin dim) ℤ)
      (ms : Fin M → MonomialSpec dim) (A_pts B_pts : Fin N → Fin dim → Bool),
      M ^ 10 ≤ N ∧ 10 ^ 50 ≤ N ∧ 0 < dim ∧ 1 < M ∧
      (∀ t : Fin M, |(ms t).coeff| ≤ (A : ℤ)) ∧
      (∀ a b : Fin dim → Bool,
        evalMonomialSpecs ms a b = MvPolynomial.eval (boolToIntVec a b) P) ∧
      let words := polyEvalInput N dim M ms A_pts B_pts
      let Smax := N + N ^ 2 + (2 * A + 1) + 3
      Fits W (words.length + 1 + 4 * MemoryWindow.dynamicWindowSize 128 Smax) ∧
      Fits W (4 * words.length + 4 * N * (4 * M + 1) + 4 * N ^ 2 + 4 * dim + 2 * A + 40) := by
  let N := 10 ^ 50
  let dim := 2
  let M := 2
  let A := 5
  let P : MvPolynomial (Fin 2 ⊕ Fin 2) ℤ :=
    MvPolynomial.C 3 * MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 0) +
    MvPolynomial.C (-5) * MvPolynomial.X (Sum.inl 1) * MvPolynomial.X (Sum.inr 1)
  let ms : Fin 2 → MonomialSpec 2 := ![
    ⟨3, fun k => decide (k = 0), fun k => decide (k = 0)⟩,
    ⟨-5, fun k => decide (k = 1), fun k => decide (k = 1)⟩]
  let A_pts : Fin N → Fin 2 → Bool := fun i k => decide (k.val = i.val % 2)
  let B_pts : Fin N → Fin 2 → Bool := fun j k => decide (k.val = j.val % 2)
  let words := polyEvalInput N dim M ms A_pts B_pts
  let Smax := N + N ^ 2 + (2 * A + 1) + 3
  let W := Nat.clog 2 (words.length + 1 + 4 * MemoryWindow.dynamicWindowSize 128 Smax +
    (4 * words.length + 4 * N * (4 * M + 1) + 4 * N ^ 2 + 4 * dim + 2 * A + 40) + 1)
  have hM10 : M ^ 10 ≤ N :=
    (Nat.pow_le_pow_left (by decide : 2 ≤ 10) 10).trans
      (Nat.pow_le_pow_right (by decide) (by decide))
  have hfit_le : ∀ u v : ℕ, u ≤ v → Fits (Nat.clog 2 (v + 1)) u := fun u v huv =>
    lt_of_lt_of_le (Nat.lt_succ_of_le huv) (Nat.le_pow_clog (by decide : 1 < 2) (v + 1))
  refine ⟨W, N, dim, M, A, P, ms, A_pts, B_pts, hM10, le_rfl, by decide, by decide, ?_, ?_,
    hfit_le _ _ (Nat.le_add_right _ _), hfit_le _ _ (Nat.le_add_left _ _)⟩
  · intro t; fin_cases t <;> decide
  · intro a b
    simp only [P, M, dim, evalMonomialSpecs_eq, Fin.sum_univ_two, evalMonomialSpec_eq, ms,
      Matrix.cons_val_zero, Matrix.cons_val_one, MvPolynomial.eval_add,
      MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, boolToIntVec_inl,
      boolToIntVec_inr]
    cases ha0 : a 0 <;> cases ha1 : a 1 <;> cases hb0 : b 0 <;> cases hb1 : b 1 <;>
      simp [ha0, ha1, hb0, hb1]

end Papers.arxiv_2410_22477
