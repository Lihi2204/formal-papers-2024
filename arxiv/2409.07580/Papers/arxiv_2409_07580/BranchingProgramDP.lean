module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surendra Ghentiyala, Venkatesan Guruswami,
   "New constructions of pseudorandom codes", arXiv:2409.07580,
   https://arxiv.org/abs/2409.07580. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_07580.Extractor
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Branching-Program Forward Dynamics & Truncated-Path DP (Lemma A.5 Preliminaries)

This module formalizes Lemma A.5 (`lem: ts-lem3`, Theorem 5 of Garg–Kothari–Liu–Raz 2021,
`appendix.tex:23-28`) and its next-bit unpredictability companion (`appendix.tex:39`) from
Ghentiyala and Guruswami, *New constructions of pseudorandom codes* (`arXiv:2409.07580`), proved
unconditionally under standard Lean axioms via chi-squared sample-complexity bounds (for small
bias) and the truncated-path convex-potential method (for large bias).

## Main definitions

* `Papers.arxiv_2409_07580.LearningBP`: layered deterministic branching program of length `m`
  and width `W` reading noisy matrix samples `(a, b) ∈ A × Bool`.
* `Papers.arxiv_2409_07580.noisyBitProb`, `bpFullDist`, `bpLearningSuccess`, `bpNextBitSuccess`:
  exact noisy-sample joint distribution, learning success probability, and next-bit prediction
  probability for a `±1`-valued matrix `M : A → X → ℝ` with bias `β ∈ [0, 1]`.

## Main results

* `l2Extractor_bp_learning_bound` (`lem: ts-lem3`, `appendix.tex:23-28`): for any `(k', ℓ')`-`L₂`
  extractor `M : A × X → {-1, 1}` with error `2^{-r'}`, any `1/100 ≤ c ≤ ln(2) / 3`, and
  `3 c / ln(2) ≤ γ² ≤ 1`, every branching program of length `m ≤ 2^r` and width
  `W ≤ 2^{c k' ℓ' / β}` has learning success probability at most `O(2^{-r})`.
* `l2Extractor_bp_nextBit_bound` (`appendix.tex:39`): under the same hypotheses, every branching
  program of length `m ≤ 2^r` and width `W ≤ 2^{c k' ℓ' / β}` predicts the next noisy bit with
  probability at most `1 / 2 + O(2^{-r})`.
-/

public section

namespace Papers.arxiv_2409_07580

open scoped BigOperators

/-! ### Layered branching programs and exact noisy-sample dynamics -/

/-- Layered deterministic branching program of length `m` and width `W` reading samples in
`A × Bool` (`appendix.tex:27`). -/
structure LearningBP (A : Type*) (m W : ℕ) where
  /-- Initial vertex at layer `0`. -/
  init : Fin W
  /-- Deterministic transition function from layer `i` state `v` on sample `(a, b)`. -/
  step : Fin m → Fin W → A → Bool → Fin W

/-- State reached by `bp` after reading the first `k ≤ m` samples of `samples`. -/
@[expose]
def LearningBP.runStep {A : Type*} {m W : ℕ} (bp : LearningBP A m W)
    (samples : Fin m → A × Bool) : ∀ k ≤ m, Fin W
  | 0, _ => bp.init
  | k + 1, hk =>
    let prev := bp.runStep samples k (Nat.le_of_succ_le hk)
    let s := samples ⟨k, hk⟩
    bp.step ⟨k, hk⟩ prev s.1 s.2

/-- Run `bp` on a sequence of `m` samples `samples : Fin m → A × Bool`. -/
@[expose]
def LearningBP.run {A : Type*} {m W : ℕ} (bp : LearningBP A m W)
    (samples : Fin m → A × Bool) : Fin W :=
  bp.runStep samples m le_rfl

/-- Noisy bit probability `Pr[b | x, a] = (1 + β * (-1)^b * M a x) / 2` for a `±1` matrix `M`
and bias `β ∈ [0, 1]` (corresponding to flip rate `(1 - β) / 2`, i.e., `β = 2 ε` for
`Ber(1/2 - ε)`). -/
@[expose]
noncomputable def noisyBitProb {A X : Type*} (M : A → X → ℝ) (β : ℝ) (a : A) (x : X) (b : Bool) :
    ℝ :=
  (1 + β * paritySign b * M a x) / 2

theorem noisyBitProb_eq_div {A X : Type*} (M : A → X → ℝ) (β : ℝ) (a : A) (x : X) (b : Bool) :
    noisyBitProb M β a x b = (1 + β * paritySign b * M a x) / 2 :=
  rfl

theorem noisyBitProb_nonneg {A X : Type*} {M : A → X → ℝ}
    (hM : ∀ a x, M a x = 1 ∨ M a x = -1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (a : A) (x : X) (b : Bool) : 0 ≤ noisyBitProb M β a x b := by
  dsimp only [noisyBitProb]
  rcases hM a x with h | h <;> cases b <;> simp [h] <;> linarith

theorem noisyBitProb_le_one {A X : Type*} {M : A → X → ℝ}
    (hM : ∀ a x, M a x = 1 ∨ M a x = -1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (a : A) (x : X) (b : Bool) : noisyBitProb M β a x b ≤ 1 := by
  dsimp only [noisyBitProb]
  rcases hM a x with h | h <;> cases b <;> simp [h] <;> linarith

theorem noisyBitProb_sum_bool {A X : Type*} (M : A → X → ℝ) (β : ℝ) (a : A) (x : X) :
    ∑ b : Bool, noisyBitProb M β a x b = 1 := by
  rw [Fintype.sum_bool]; simp [noisyBitProb]; ring

/-- Untruncated joint probability `bpFullDist bp M β i v x = Pr[state_i = v ∧ X = x]` at layer
`i ≤ m`, defined by exact forward dynamic programming from uniform `X`. -/
@[expose]
noncomputable def bpFullDist {A X : Type*} [Fintype A] [Fintype X] {m W : ℕ}
    (bp : LearningBP A m W) (M : A → X → ℝ) (β : ℝ) :
    ∀ i : ℕ, i ≤ m → Fin W → X → ℝ
  | 0, _, v, _ => if v = bp.init then 1 / (Fintype.card X : ℝ) else 0
  | i + 1, hi, w, x =>
    ∑ v : Fin W, ∑ a : A, ∑ b : Bool,
      if bp.step ⟨i, hi⟩ v a b = w then
        bpFullDist bp M β i (Nat.le_of_succ_le hi) v x *
          ((1 / (Fintype.card A : ℝ)) * noisyBitProb M β a x b)
      else 0

@[simp]
theorem bpFullDist_zero {A X : Type*} [Fintype A] [Fintype X] {m W : ℕ}
    (bp : LearningBP A m W) (M : A → X → ℝ) (β : ℝ) (h0 : 0 ≤ m) (v : Fin W) (x : X) :
    bpFullDist bp M β 0 h0 v x = if v = bp.init then 1 / (Fintype.card X : ℝ) else 0 :=
  rfl

theorem bpFullDist_succ {A X : Type*} [Fintype A] [Fintype X] {m W : ℕ}
    (bp : LearningBP A m W) (M : A → X → ℝ) (β : ℝ) {i : ℕ} (hi : i + 1 ≤ m) (w : Fin W) (x : X) :
    bpFullDist bp M β (i + 1) hi w x =
      ∑ v : Fin W, ∑ a : A, ∑ b : Bool,
        if bp.step ⟨i, hi⟩ v a b = w then
          bpFullDist bp M β i (Nat.le_of_succ_le hi) v x *
            ((1 / (Fintype.card A : ℝ)) * noisyBitProb M β a x b)
        else 0 :=
  rfl

/-- Total untruncated mass of `bpFullDist` at layer `m` equals `1`. -/
theorem bpFullDist_total_mass {A X : Type*} [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    {m W : ℕ} (bp : LearningBP A m W) (M : A → X → ℝ) (β : ℝ) :
    ∑ v : Fin W, ∑ x : X, bpFullDist bp M β m le_rfl v x = 1 := by
  have hXpos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have hApos : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  have hx : ∀ x : X, ∑ v : Fin W, bpFullDist bp M β m le_rfl v x =
      1 / (Fintype.card X : ℝ) := by
    intro x
    have hrec : ∀ k (hk : k ≤ m), ∑ v : Fin W, bpFullDist bp M β k hk v x =
        1 / (Fintype.card X : ℝ) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        simp only [bpFullDist]; rw [Finset.sum_comm]
        have h1 : ∀ u : Fin W, ∑ w : Fin W, ∑ a : A, ∑ b : Bool,
              (if bp.step ⟨k, hk⟩ u a b = w then
                bpFullDist bp M β k (Nat.le_of_succ_le hk) u x *
                  ((1 / (Fintype.card A : ℝ)) * noisyBitProb M β a x b) else 0) =
            bpFullDist bp M β k (Nat.le_of_succ_le hk) u x := fun u => by
          rw [Finset.sum_comm]
          have h2 : ∀ a : A, ∑ w : Fin W, ∑ b : Bool,
                (if bp.step ⟨k, hk⟩ u a b = w then
                  bpFullDist bp M β k (Nat.le_of_succ_le hk) u x *
                    ((1 / (Fintype.card A : ℝ)) * noisyBitProb M β a x b) else 0) =
              bpFullDist bp M β k (Nat.le_of_succ_le hk) u x * (1 / (Fintype.card A : ℝ)) :=
              fun a => by
            rw [Finset.sum_comm]
            have h3 : ∀ b : Bool, ∑ w : Fin W, (if bp.step ⟨k, hk⟩ u a b = w then
                bpFullDist bp M β k (Nat.le_of_succ_le hk) u x *
                  ((1 / (Fintype.card A : ℝ)) * noisyBitProb M β a x b) else 0) =
                bpFullDist bp M β k (Nat.le_of_succ_le hk) u x *
                  ((1 / (Fintype.card A : ℝ)) * noisyBitProb M β a x b) := fun b => by simp
            simp_rw [h3, ← mul_assoc, ← Finset.mul_sum, noisyBitProb_sum_bool, mul_one]
          simp_rw [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
        simp_rw [h1]; exact ih (Nat.le_of_succ_le hk)
    exact hrec m le_rfl
  rw [Finset.sum_comm]; simp_rw [hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp

/-- Exact learning success probability of `(bp, guess)` on the noisy learning problem `(M, β)`. -/
@[expose]
noncomputable def bpLearningSuccess {A X : Type*} [Fintype A] [Fintype X] {m W : ℕ}
    (bp : LearningBP A m W) (M : A → X → ℝ) (β : ℝ) (guess : Fin W → X) : ℝ :=
  ∑ v : Fin W, bpFullDist bp M β m le_rfl v (guess v)

theorem bpLearningSuccess_eq_sum {A X : Type*} [Fintype A] [Fintype X] {m W : ℕ}
    (bp : LearningBP A m W) (M : A → X → ℝ) (β : ℝ) (guess : Fin W → X) :
    bpLearningSuccess bp M β guess = ∑ v : Fin W, bpFullDist bp M β m le_rfl v (guess v) :=
  rfl

/-- Exact next-bit prediction probability of `(bp, pred)` on a fresh noisy sample `(a_m, b_m)`. -/
@[expose]
noncomputable def bpNextBitSuccess {A X : Type*} [Fintype A] [Fintype X] {m W : ℕ}
    (bp : LearningBP A m W) (M : A → X → ℝ) (β : ℝ) (pred : Fin W → A → Bool) : ℝ :=
  ∑ v : Fin W, ∑ a : A, (1 / (Fintype.card A : ℝ)) *
    ∑ x : X, bpFullDist bp M β m le_rfl v x * noisyBitProb M β a x (pred v a)

theorem bpNextBitSuccess_eq_sum {A X : Type*} [Fintype A] [Fintype X] {m W : ℕ}
    (bp : LearningBP A m W) (M : A → X → ℝ) (β : ℝ) (pred : Fin W → A → Bool) :
    bpNextBitSuccess bp M β pred =
      ∑ v : Fin W, ∑ a : A, (1 / (Fintype.card A : ℝ)) *
        ∑ x : X, bpFullDist bp M β m le_rfl v x * noisyBitProb M β a x (pred v a) :=
  rfl

/-! ### Small-bias chi-squared lower bound (`β ≤ 2^{-1.5 r'}`) -/

/-- Exact total-variation (L₁) bound between `bpFullDist` at bias `β` and bias `0` (independent
uniform bits) via layer-wise chi-squared growth `(1 + β²)^k`:
for every `x`, `∑_v |bpFullDist β k v x - bpFullDist 0 k v x| ≤ (1 / |X|) √((1 + β²)^k - 1)`. -/
private theorem bpFullDist_l1_sub_unif {A X : Type*} [Fintype A] [Fintype X] [Nonempty A]
    [Nonempty X] {m W : ℕ} (bp : LearningBP A m W) (M : A → X → ℝ)
    (hM : ∀ a x, M a x = 1 ∨ M a x = -1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (x : X) :
    ∀ (k : ℕ) (hk : k ≤ m),
      ∑ v : Fin W, |bpFullDist bp M β k hk v x - bpFullDist bp M 0 k hk v x| ≤
        (1 / (Fintype.card X : ℝ)) * Real.sqrt ((1 + β ^ 2) ^ k - 1) := by
  classical
  have hXpos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have hApos : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  -- First prove the chi-squared invariant `∑_{v : U v > 0} (P v)² / U v ≤ (1 / |X|) (1 + β²)^k`.
  let P : ∀ k ≤ m, Fin W → ℝ := fun k hk v => bpFullDist bp M β k hk v x
  let U : ∀ k ≤ m, Fin W → ℝ := fun k hk v => bpFullDist bp M 0 k hk v x
  have hU_nonneg : ∀ k (hk : k ≤ m) v, 0 ≤ U k hk v := by
    intro k
    induction k with
    | zero => intro _ v; dsimp only [U, bpFullDist]; split_ifs <;> positivity
    | succ k ih =>
      intro hk v
      dsimp only [U, bpFullDist]
      refine Finset.sum_nonneg fun u _ =>
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
      split_ifs
      · exact mul_nonneg (ih (Nat.le_of_succ_le hk) u)
          (mul_nonneg (by positivity) (noisyBitProb_nonneg hM le_rfl (by norm_num) a x b))
      · exact le_rfl
  have hP_nonneg : ∀ k (hk : k ≤ m) v, 0 ≤ P k hk v := by
    intro k
    induction k with
    | zero => intro _ v; dsimp only [P, bpFullDist]; split_ifs <;> positivity
    | succ k ih =>
      intro hk v
      dsimp only [P, bpFullDist]
      refine Finset.sum_nonneg fun u _ =>
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
      split_ifs
      · exact mul_nonneg (ih (Nat.le_of_succ_le hk) u)
          (mul_nonneg (by positivity) (noisyBitProb_nonneg hM hβ0 hβ1 a x b))
      · exact le_rfl
  have hsum_P : ∀ k (hk : k ≤ m), ∑ v : Fin W, P k hk v = 1 / (Fintype.card X : ℝ) := by
    intro k
    induction k with
    | zero => intro _; simp [P]
    | succ k ih =>
      intro hk
      simp only [P, bpFullDist]
      rw [Finset.sum_comm]
      have h1 : ∀ u : Fin W,
          ∑ w : Fin W, ∑ a : A, ∑ b : Bool,
            (if bp.step ⟨k, hk⟩ u a b = w then
              bpFullDist bp M β k (Nat.le_of_succ_le hk) u x *
                ((1 / (Fintype.card A : ℝ)) * noisyBitProb M β a x b) else 0) =
          bpFullDist bp M β k (Nat.le_of_succ_le hk) u x := fun u => by
        rw [Finset.sum_comm]
        have h2 : ∀ a : A,
            ∑ w : Fin W, ∑ b : Bool,
              (if bp.step ⟨k, hk⟩ u a b = w then
                bpFullDist bp M β k (Nat.le_of_succ_le hk) u x *
                  ((1 / (Fintype.card A : ℝ)) * noisyBitProb M β a x b) else 0) =
            bpFullDist bp M β k (Nat.le_of_succ_le hk) u x * (1 / (Fintype.card A : ℝ)) :=
              fun a => by
          rw [Finset.sum_comm]
          have h3 : ∀ b : Bool,
              ∑ w : Fin W, (if bp.step ⟨k, hk⟩ u a b = w then
                bpFullDist bp M β k (Nat.le_of_succ_le hk) u x *
                  ((1 / (Fintype.card A : ℝ)) * noisyBitProb M β a x b) else 0) =
              bpFullDist bp M β k (Nat.le_of_succ_le hk) u x *
                ((1 / (Fintype.card A : ℝ)) * noisyBitProb M β a x b) := fun b => by simp
          simp_rw [h3, ← mul_assoc, ← Finset.mul_sum, noisyBitProb_sum_bool, mul_one]
        simp_rw [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp
      simp_rw [h1]
      exact ih (Nat.le_of_succ_le hk)
  have hsum_U : ∀ k (hk : k ≤ m), ∑ v : Fin W, U k hk v = 1 / (Fintype.card X : ℝ) := by
    intro k
    induction k with
    | zero => intro _; simp [U]
    | succ k ih =>
      intro hk
      simp only [U, bpFullDist]
      rw [Finset.sum_comm]
      have h1 : ∀ u : Fin W,
          ∑ w : Fin W, ∑ a : A, ∑ b : Bool,
            (if bp.step ⟨k, hk⟩ u a b = w then
              bpFullDist bp M 0 k (Nat.le_of_succ_le hk) u x *
                ((1 / (Fintype.card A : ℝ)) * noisyBitProb M 0 a x b) else 0) =
          bpFullDist bp M 0 k (Nat.le_of_succ_le hk) u x := fun u => by
        rw [Finset.sum_comm]
        have h2 : ∀ a : A,
            ∑ w : Fin W, ∑ b : Bool,
              (if bp.step ⟨k, hk⟩ u a b = w then
                bpFullDist bp M 0 k (Nat.le_of_succ_le hk) u x *
                  ((1 / (Fintype.card A : ℝ)) * noisyBitProb M 0 a x b) else 0) =
            bpFullDist bp M 0 k (Nat.le_of_succ_le hk) u x * (1 / (Fintype.card A : ℝ)) :=
              fun a => by
          rw [Finset.sum_comm]
          have h3 : ∀ b : Bool,
              ∑ w : Fin W, (if bp.step ⟨k, hk⟩ u a b = w then
                bpFullDist bp M 0 k (Nat.le_of_succ_le hk) u x *
                  ((1 / (Fintype.card A : ℝ)) * noisyBitProb M 0 a x b) else 0) =
              bpFullDist bp M 0 k (Nat.le_of_succ_le hk) u x *
                ((1 / (Fintype.card A : ℝ)) * noisyBitProb M 0 a x b) := fun b => by simp
          simp_rw [h3, ← mul_assoc, ← Finset.mul_sum, noisyBitProb_sum_bool, mul_one]
        simp_rw [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp
      simp_rw [h1]
      exact ih (Nat.le_of_succ_le hk)
  -- Support containment: `U k hk v = 0 → P k hk v = 0`.
  have hsupp : ∀ k (hk : k ≤ m) v, U k hk v = 0 → P k hk v = 0 := by
    intro k
    induction k with
    | zero =>
      intro _ v h0
      dsimp only [U, P, bpFullDist] at h0 ⊢
      split_ifs at h0 ⊢ with hv
      · exact absurd h0 (by positivity)
      · rfl
    | succ k ih =>
      intro hk w h0
      dsimp only [U, P, bpFullDist] at h0 ⊢
      have hterm0 : ∀ u : Fin W, ∀ a : A, ∀ b : Bool,
          bp.step ⟨k, hk⟩ u a b = w → U k (Nat.le_of_succ_le hk) u = 0 := by
        intro u a b hstep
        have hsum_nn : ∀ u' : Fin W, 0 ≤ ∑ a' : A, ∑ b' : Bool,
            if bp.step ⟨k, hk⟩ u' a' b' = w then
              U k (Nat.le_of_succ_le hk) u' *
                ((1 / (Fintype.card A : ℝ)) * noisyBitProb M 0 a' x b')
            else 0 := fun u' => Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun b' _ => by
          split_ifs
          · refine mul_nonneg (hU_nonneg k _ u') ?_
            simp only [noisyBitProb, zero_mul, add_zero]; positivity
          · exact le_rfl
        have hu0 := (Finset.sum_eq_zero_iff_of_nonneg (fun u' _ => hsum_nn u')).mp h0 u
          (Finset.mem_univ u)
        have ha0 := (Finset.sum_eq_zero_iff_of_nonneg (fun a' _ => Finset.sum_nonneg fun b' _ => by
          split_ifs
          · refine mul_nonneg (hU_nonneg k _ u) ?_
            simp only [noisyBitProb, zero_mul, add_zero]; positivity
          · exact le_rfl)).mp hu0 a (Finset.mem_univ a)
        have hb0 := (Finset.sum_eq_zero_iff_of_nonneg (fun b' _ => by
          split_ifs
          · refine mul_nonneg (hU_nonneg k _ u) ?_
            simp only [noisyBitProb, zero_mul, add_zero]; positivity
          · exact le_rfl)).mp ha0 b (Finset.mem_univ b)
        simp only [hstep, ↓reduceIte, noisyBitProb, zero_mul, add_zero] at hb0
        have hpos : (0 : ℝ) < (1 / (Fintype.card A : ℝ)) * (1 / 2) := by positivity
        exact (mul_eq_zero.mp hb0).resolve_right hpos.ne'
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun a _ =>
        Finset.sum_eq_zero fun b _ => ?_
      split_ifs with hstep
      · have h0u : bpFullDist bp M β k (Nat.le_of_succ_le hk) u x = 0 :=
          ih (Nat.le_of_succ_le hk) u (hterm0 u a b hstep)
        rw [h0u, zero_mul]
      · rfl
  -- Chi-squared bound by induction on `k`: `∑ v, (P v)² / U v ≤ (1 / |X|) * (1 + β²)^k`
  -- (with `0 / 0 = 0`).
  have hchi : ∀ k (hk : k ≤ m),
      ∑ v : Fin W, (P k hk v) ^ 2 / U k hk v ≤ (1 / (Fintype.card X : ℝ)) * (1 + β ^ 2) ^ k := by
    intro k
    induction k with
    | zero =>
      intro _
      have hterm : ∀ v : Fin W, (P 0 (Nat.zero_le m) v) ^ 2 / U 0 (Nat.zero_le m) v =
          if v = bp.init then 1 / (Fintype.card X : ℝ) else 0 := fun v => by
        dsimp only [P, U, bpFullDist]
        by_cases hv : v = bp.init
        · simp only [hv, ↓reduceIte]; field_simp
        · simp [hv]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, pow_zero, mul_one,
        le_refl]
    | succ k ih =>
      intro hk
      -- By Cauchy–Schwarz (`(∑ p_e)² / (∑ u_e) ≤ ∑ p_e² / u_e`), merging edges decreases χ²!
      have hmerge : ∀ w : Fin W,
          (P (k + 1) hk w) ^ 2 / U (k + 1) hk w ≤
            ∑ u : Fin W, ∑ a : A, ∑ b : Bool,
              if bp.step ⟨k, hk⟩ u a b = w then
                (P k (Nat.le_of_succ_le hk) u) ^ 2 / U k (Nat.le_of_succ_le hk) u *
                  ((1 / (Fintype.card A : ℝ)) * (noisyBitProb M β a x b) ^ 2 /
                    noisyBitProb M 0 a x b)
              else 0 := by
        intro w
        by_cases hUw : U (k + 1) hk w = 0
        · rw [hUw, div_zero]
          refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun a _ =>
            Finset.sum_nonneg fun b _ => ?_
          split_ifs
          · have : 0 ≤ (P k (Nat.le_of_succ_le hk) u) ^ 2 / U k (Nat.le_of_succ_le hk) u :=
              div_nonneg (sq_nonneg _) (hU_nonneg k _ u)
            have : 0 ≤ (1 / (Fintype.card A : ℝ)) * (noisyBitProb M β a x b) ^ 2 /
                noisyBitProb M 0 a x b := by
              simp only [noisyBitProb, zero_mul, add_zero]; positivity
            positivity
          · exact le_rfl
        · have hUw_pos : 0 < U (k + 1) hk w := lt_of_le_of_ne (hU_nonneg _ _ w) (Ne.symm hUw)
          rw [div_le_iff₀ hUw_pos]
          -- Apply `Finset.sum_mul_sq_le_sq_mul_sq` over `Fin W × A × Bool`!
          let S_in : Finset (Fin W × A × Bool) := Finset.univ.filter fun e =>
            bp.step ⟨k, hk⟩ e.1 e.2.1 e.2.2 = w ∧ U k (Nat.le_of_succ_le hk) e.1 ≠ 0
          let pe : Fin W × A × Bool → ℝ := fun e =>
            P k (Nat.le_of_succ_le hk) e.1 *
              ((1 / (Fintype.card A : ℝ)) * noisyBitProb M β e.2.1 x e.2.2)
          let ue : Fin W × A × Bool → ℝ := fun e =>
            U k (Nat.le_of_succ_le hk) e.1 *
              ((1 / (Fintype.card A : ℝ)) * noisyBitProb M 0 e.2.1 x e.2.2)
          have hue_pos : ∀ e ∈ S_in, 0 < ue e := fun e he => by
            have hne := (Finset.mem_filter.mp he).2.2
            have hpos := lt_of_le_of_ne (hU_nonneg k _ e.1) (Ne.symm hne)
            dsimp only [ue, noisyBitProb]; simp only [zero_mul, add_zero]; positivity
          have hflat : ∀ (g : Fin W × A × Bool → ℝ),
              (∑ u : Fin W, ∑ a : A, ∑ b : Bool, g (u, a, b)) = ∑ e : Fin W × A × Bool, g e :=
            fun g => by
              symm; rw [Fintype.sum_prod_type]
              exact Finset.sum_congr rfl fun u _ => Fintype.sum_prod_type _
          have hP_eq : P (k + 1) hk w = ∑ e ∈ S_in, pe e := by
            dsimp only [P, bpFullDist]
            rw [hflat (fun e => if bp.step ⟨k, hk⟩ e.1 e.2.1 e.2.2 = w then
              bpFullDist bp M β k (Nat.le_of_succ_le hk) e.1 x *
                ((1 / (Fintype.card A : ℝ)) * noisyBitProb M β e.2.1 x e.2.2) else 0),
              Finset.sum_filter]
            refine Finset.sum_congr rfl fun e _ => ?_
            by_cases hs : bp.step ⟨k, hk⟩ e.1 e.2.1 e.2.2 = w
            · by_cases hu : U k (Nat.le_of_succ_le hk) e.1 = 0
              · have hp0 : bpFullDist bp M β k (Nat.le_of_succ_le hk) e.1 x = 0 :=
                  hsupp k (Nat.le_of_succ_le hk) e.1 hu
                simp [hs, hu, pe, hp0]
              · simp [hs, hu, pe, P]
            · simp [hs]
          have hU_eq : U (k + 1) hk w = ∑ e ∈ S_in, ue e := by
            dsimp only [U, bpFullDist]
            rw [hflat (fun e => if bp.step ⟨k, hk⟩ e.1 e.2.1 e.2.2 = w then
              bpFullDist bp M 0 k (Nat.le_of_succ_le hk) e.1 x *
                ((1 / (Fintype.card A : ℝ)) * noisyBitProb M 0 e.2.1 x e.2.2) else 0),
              Finset.sum_filter]
            refine Finset.sum_congr rfl fun e _ => ?_
            by_cases hs : bp.step ⟨k, hk⟩ e.1 e.2.1 e.2.2 = w
            · by_cases hu : U k (Nat.le_of_succ_le hk) e.1 = 0
              · have hu0 : bpFullDist bp M 0 k (Nat.le_of_succ_le hk) e.1 x = 0 := hu
                simp [hs, hu, ue, hu0]
              · simp [hs, hu, ue, U]
            · simp [hs]
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_in
            (fun e => pe e / Real.sqrt (ue e)) (fun e => Real.sqrt (ue e))
          have hL_cs : ∑ e ∈ S_in, pe e / Real.sqrt (ue e) * Real.sqrt (ue e) = P (k + 1) hk w := by
            rw [hP_eq]
            refine Finset.sum_congr rfl fun e he =>
              div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hue_pos e he)).ne'
          have hR1 : ∑ e ∈ S_in, (pe e / Real.sqrt (ue e)) ^ 2 =
              ∑ u : Fin W, ∑ a : A, ∑ b : Bool,
                if bp.step ⟨k, hk⟩ u a b = w then
                  (P k (Nat.le_of_succ_le hk) u) ^ 2 / U k (Nat.le_of_succ_le hk) u *
                    ((1 / (Fintype.card A : ℝ)) * (noisyBitProb M β a x b) ^ 2 /
                      noisyBitProb M 0 a x b)
                else 0 := by
            rw [hflat (fun e => if bp.step ⟨k, hk⟩ e.1 e.2.1 e.2.2 = w then
                (P k (Nat.le_of_succ_le hk) e.1) ^ 2 / U k (Nat.le_of_succ_le hk) e.1 *
                  ((1 / (Fintype.card A : ℝ)) * (noisyBitProb M β e.2.1 x e.2.2) ^ 2 /
                    noisyBitProb M 0 e.2.1 x e.2.2) else 0), Finset.sum_filter]
            refine Finset.sum_congr rfl fun e _ => ?_
            by_cases hs : bp.step ⟨k, hk⟩ e.1 e.2.1 e.2.2 = w
            · by_cases hu : U k (Nat.le_of_succ_le hk) e.1 = 0
              · simp [hs, hu, hsupp k _ e.1 hu]
              · simp only [hs, hu, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
                have hpos : 0 < ue e :=
                  hue_pos e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hu⟩)
                rw [div_pow, Real.sq_sqrt hpos.le]
                dsimp only [pe, ue]
                have hnb0 : noisyBitProb M 0 e.2.1 x e.2.2 ≠ 0 := by
                  simp [noisyBitProb]
                field_simp
            · simp [hs]
          have hR2 : ∑ e ∈ S_in, (Real.sqrt (ue e)) ^ 2 = U (k + 1) hk w := by
            rw [hU_eq]
            refine Finset.sum_congr rfl fun e he => Real.sq_sqrt (hue_pos e he).le
          rw [hL_cs, hR1, hR2] at hcs
          exact hcs
      calc ∑ w : Fin W, (P (k + 1) hk w) ^ 2 / U (k + 1) hk w
          ≤ ∑ w : Fin W, ∑ u : Fin W, ∑ a : A, ∑ b : Bool,
              if bp.step ⟨k, hk⟩ u a b = w then
                (P k (Nat.le_of_succ_le hk) u) ^ 2 / U k (Nat.le_of_succ_le hk) u *
                  ((1 / (Fintype.card A : ℝ)) * (noisyBitProb M β a x b) ^ 2 /
                    noisyBitProb M 0 a x b)
              else 0 := Finset.sum_le_sum fun w _ => hmerge w
        _ = (∑ u : Fin W, (P k (Nat.le_of_succ_le hk) u) ^ 2 / U k (Nat.le_of_succ_le hk) u) *
              (1 + β ^ 2) := by
            rw [Finset.sum_comm]
            have hstep_u : ∀ u : Fin W,
                ∑ w : Fin W, ∑ a : A, ∑ b : Bool,
                  (if bp.step ⟨k, hk⟩ u a b = w then
                    (P k (Nat.le_of_succ_le hk) u) ^ 2 / U k (Nat.le_of_succ_le hk) u *
                      ((1 / (Fintype.card A : ℝ)) * (noisyBitProb M β a x b) ^ 2 /
                        noisyBitProb M 0 a x b)
                  else 0) =
                (P k (Nat.le_of_succ_le hk) u) ^ 2 / U k (Nat.le_of_succ_le hk) u * (1 +
                  β ^ 2) := by
              intro u
              rw [Finset.sum_comm]
              have hstep_a : ∀ a : A,
                  ∑ w : Fin W, ∑ b : Bool,
                    (if bp.step ⟨k, hk⟩ u a b = w then
                      (P k (Nat.le_of_succ_le hk) u) ^ 2 / U k (Nat.le_of_succ_le hk) u *
                        ((1 / (Fintype.card A : ℝ)) * (noisyBitProb M β a x b) ^ 2 /
                          noisyBitProb M 0 a x b)
                    else 0) =
                  (P k (Nat.le_of_succ_le hk) u) ^ 2 / U k (Nat.le_of_succ_le hk) u *
                    ((1 / (Fintype.card A : ℝ)) * (1 + β ^ 2)) := fun a => by
                rw [Finset.sum_comm]
                have hstep_b : ∀ b : Bool,
                    ∑ w : Fin W, (if bp.step ⟨k, hk⟩ u a b = w then
                      (P k (Nat.le_of_succ_le hk) u) ^ 2 / U k (Nat.le_of_succ_le hk) u *
                        ((1 / (Fintype.card A : ℝ)) * (noisyBitProb M β a x b) ^ 2 /
                          noisyBitProb M 0 a x b)
                    else 0) =
                    (P k (Nat.le_of_succ_le hk) u) ^ 2 / U k (Nat.le_of_succ_le hk) u *
                      ((1 / (Fintype.card A : ℝ)) * (noisyBitProb M β a x b) ^ 2 /
                        noisyBitProb M 0 a x b) := fun b => by simp
                simp_rw [hstep_b, Fintype.sum_bool]
                rcases hM a x with hMx | hMx <;> simp [noisyBitProb, hMx] <;> ring
              simp_rw [hstep_a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              field_simp
            simp_rw [hstep_u, ← Finset.sum_mul]
        _ ≤ (1 / (Fintype.card X : ℝ)) * (1 + β ^ 2) ^ k * (1 + β ^ 2) :=
            mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hk)) (by positivity)
        _ = (1 / (Fintype.card X : ℝ)) * (1 + β ^ 2) ^ (k + 1) := by rw [pow_succ]; ring
  -- Convert χ² bound to L₁ bound via Cauchy–Schwarz!
  intro k hk
  let S_pos : Finset (Fin W) := Finset.univ.filter fun v => U k hk v ≠ 0
  have hl1_eq : ∑ v : Fin W, |P k hk v - U k hk v| = ∑ v ∈ S_pos, |P k hk v - U k hk v| := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : U k hk v = 0
    · simp [hv, hsupp k hk v hv]
    · simp [hv]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_pos
    (fun v => |P k hk v - U k hk v| / Real.sqrt (U k hk v)) (fun v => Real.sqrt (U k hk v))
  have hL : ∑ v ∈ S_pos, |P k hk v - U k hk v| / Real.sqrt (U k hk v) * Real.sqrt (U k hk v) =
      ∑ v : Fin W, |P k hk v - U k hk v| := by
    rw [hl1_eq]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hpos : 0 < U k hk v :=
      lt_of_le_of_ne (hU_nonneg k hk v) (Ne.symm (Finset.mem_filter.mp hv).2)
    exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr hpos).ne'
  have hR2 : ∑ v ∈ S_pos, (Real.sqrt (U k hk v)) ^ 2 = 1 / (Fintype.card X : ℝ) := by
    have h1 : ∑ v ∈ S_pos, (Real.sqrt (U k hk v)) ^ 2 = ∑ v : Fin W, U k hk v := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : U k hk v = 0
      · simp [hv]
      · simp [hv, Real.sq_sqrt (hU_nonneg k hk v)]
    exact h1.trans (hsum_U k hk)
  have hR1 : ∑ v ∈ S_pos, (|P k hk v - U k hk v| / Real.sqrt (U k hk v)) ^ 2 =
      (∑ v : Fin W, (P k hk v) ^ 2 / U k hk v) - 1 / (Fintype.card X : ℝ) := by
    have h1 : ∑ v ∈ S_pos, (|P k hk v - U k hk v| / Real.sqrt (U k hk v)) ^ 2 =
        ∑ v ∈ S_pos, ((P k hk v) ^ 2 / U k hk v - 2 * P k hk v + U k hk v) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hne : U k hk v ≠ 0 := (Finset.mem_filter.mp hv).2
      have hpos : 0 < U k hk v := lt_of_le_of_ne (hU_nonneg k hk v) (Ne.symm hne)
      rw [div_pow, sq_abs, Real.sq_sqrt hpos.le]
      field_simp; ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hs1 : ∑ v ∈ S_pos, (P k hk v) ^ 2 / U k hk v = ∑ v : Fin W, (P k hk v) ^ 2 / U k hk v := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : U k hk v = 0 <;> simp [hv]
    have hs2 : ∑ v ∈ S_pos, P k hk v = 1 / (Fintype.card X : ℝ) := by
      rw [← hsum_P k hk, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : U k hk v = 0
      · simp [hv, hsupp k hk v hv]
      · simp [hv]
    have hs3 : ∑ v ∈ S_pos, U k hk v = 1 / (Fintype.card X : ℝ) := by
      rw [← hsum_U k hk, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : U k hk v = 0 <;> simp [hv]
    rw [hs1, hs2, hs3]; ring
  rw [hL, hR1, hR2] at hcs
  have hsq_le : (∑ v : Fin W, |P k hk v - U k hk v|) ^ 2 ≤
      ((1 / (Fintype.card X : ℝ)) * Real.sqrt ((1 + β ^ 2) ^ k - 1)) ^ 2 := by
    have hge1 : (1 : ℝ) ≤ (1 + β ^ 2) ^ k := one_le_pow₀ (by linarith [sq_nonneg β])
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    have hsub := hchi k hk
    nlinarith [div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) hXpos.le]
  exact le_of_sq_le_sq hsq_le (by positivity)

theorem bp_small_beta_bounds {A X : Type*} [Fintype A] [Fintype X] [Nonempty A]
    [Nonempty X] {m W : ℕ} (bp : LearningBP A m W) (M : A → X → ℝ)
    (hM : ∀ a x, M a x = 1 ∨ M a x = -1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (∀ guess : Fin W → X, bpLearningSuccess bp M β guess ≤
      1 / (Fintype.card X : ℝ) + Real.sqrt ((1 + β ^ 2) ^ m - 1)) ∧
    (∀ pred : Fin W → A → Bool, bpNextBitSuccess bp M β pred ≤
      1 / 2 + β / 2) := by
  have hXpos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have hApos : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  -- Wait: `bpFullDist bp M 0 m le_rfl v x` is independent of `x`!
  have hU_indep : ∀ (k : ℕ) (hk : k ≤ m) (v : Fin W) (x y : X),
      bpFullDist bp M 0 k hk v x = bpFullDist bp M 0 k hk v y := by
    intro k
    induction k with
    | zero => intro _ v x y; simp
    | succ k ih =>
      intro hk w x y
      simp only [bpFullDist]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · rw [ih (Nat.le_of_succ_le hk) u x y]; simp [noisyBitProb]
      · rfl
  have hU_sum : ∀ (x : X), ∑ v : Fin W, bpFullDist bp M 0 m le_rfl v x =
    1 / (Fintype.card X : ℝ) := by
    intro x
    have hrec : ∀ k (hk : k ≤ m), ∑ v : Fin W, bpFullDist bp M 0 k hk v x =
      1 / (Fintype.card X : ℝ) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        simp only [bpFullDist]
        rw [Finset.sum_comm]
        have h1 : ∀ u : Fin W,
            ∑ w : Fin W, ∑ a : A, ∑ b : Bool,
              (if bp.step ⟨k, hk⟩ u a b = w then
                bpFullDist bp M 0 k (Nat.le_of_succ_le hk) u x *
                  ((1 / (Fintype.card A : ℝ)) * noisyBitProb M 0 a x b) else 0) =
            bpFullDist bp M 0 k (Nat.le_of_succ_le hk) u x := fun u => by
          rw [Finset.sum_comm]
          have h2 : ∀ a : A,
              ∑ w : Fin W, ∑ b : Bool,
                (if bp.step ⟨k, hk⟩ u a b = w then
                  bpFullDist bp M 0 k (Nat.le_of_succ_le hk) u x *
                    ((1 / (Fintype.card A : ℝ)) * noisyBitProb M 0 a x b) else 0) =
              bpFullDist bp M 0 k (Nat.le_of_succ_le hk) u x * (1 / (Fintype.card A : ℝ)) :=
                fun a => by
            rw [Finset.sum_comm]
            have h3 : ∀ b : Bool,
                ∑ w : Fin W, (if bp.step ⟨k, hk⟩ u a b = w then
                  bpFullDist bp M 0 k (Nat.le_of_succ_le hk) u x *
                    ((1 / (Fintype.card A : ℝ)) * noisyBitProb M 0 a x b) else 0) =
                bpFullDist bp M 0 k (Nat.le_of_succ_le hk) u x *
                  ((1 / (Fintype.card A : ℝ)) * noisyBitProb M 0 a x b) := fun b => by simp
            simp_rw [h3, ← mul_assoc, ← Finset.mul_sum, noisyBitProb_sum_bool, mul_one]
          simp_rw [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
        simp_rw [h1]; exact ih (Nat.le_of_succ_le hk)
    exact hrec m le_rfl
  constructor
  · intro guess
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hU_guess : ∑ v : Fin W, bpFullDist bp M 0 m le_rfl v (guess v) =
      1 / (Fintype.card X : ℝ) := by
      have : ∑ v : Fin W, bpFullDist bp M 0 m le_rfl v (guess v) =
          ∑ v : Fin W, bpFullDist bp M 0 m le_rfl v x₀ :=
        Finset.sum_congr rfl fun v _ => hU_indep m le_rfl v (guess v) x₀
      exact this.trans (hU_sum x₀)
    have hdiff : bpLearningSuccess bp M β guess - 1 / (Fintype.card X : ℝ) ≤
        ∑ x : X, ∑ v : Fin W, |bpFullDist bp M β m le_rfl v x -
          bpFullDist bp M 0 m le_rfl v x| := by
      rw [bpLearningSuccess, ← hU_guess, ← Finset.sum_sub_distrib, Finset.sum_comm]
      refine Finset.sum_le_sum fun v _ => ?_
      have h1 : bpFullDist bp M β m le_rfl v (guess v) - bpFullDist bp M 0 m le_rfl v (guess v) ≤
          |bpFullDist bp M β m le_rfl v (guess v) - bpFullDist bp M 0 m le_rfl v (guess v)| :=
        le_abs_self _
      exact h1.trans (Finset.single_le_sum
        (f := fun x => |bpFullDist bp M β m le_rfl v x - bpFullDist bp M 0 m le_rfl v x|)
        (fun x _ => abs_nonneg _) (Finset.mem_univ (guess v)))
    have hsum_x : ∑ x : X, ∑ v : Fin W,
          |bpFullDist bp M β m le_rfl v x - bpFullDist bp M 0 m le_rfl v x| ≤
        Real.sqrt ((1 + β ^ 2) ^ m - 1) := by
      calc ∑ x : X, ∑ v : Fin W, |bpFullDist bp M β m le_rfl v x - bpFullDist bp M 0 m le_rfl v x|
          ≤ ∑ _x : X, ((1 / (Fintype.card X : ℝ)) * Real.sqrt ((1 + β ^ 2) ^ m - 1)) :=
            Finset.sum_le_sum fun x _ => bpFullDist_l1_sub_unif bp M hM hβ0 hβ1 x m le_rfl
        _ = Real.sqrt ((1 + β ^ 2) ^ m - 1) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
    linarith
  · intro pred
    -- Every single bit `noisyBitProb M β a x b ≤ (1 + β) / 2`!
    have hnb_le : ∀ a x b, noisyBitProb M β a x b ≤ (1 + β) / 2 := fun a x b => by
      dsimp only [noisyBitProb]
      rcases hM a x with h | h <;> cases b <;> simp [h] <;> linarith
    have hP_nn : ∀ v x, 0 ≤ bpFullDist bp M β m le_rfl v x := by
      intro v x
      have hrec : ∀ k (hk : k ≤ m) v, 0 ≤ bpFullDist bp M β k hk v x := by
        intro k
        induction k with
        | zero => intro _ v; dsimp only [bpFullDist]; split_ifs <;> positivity
        | succ k ih =>
          intro hk w; dsimp only [bpFullDist]
          refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun a _ =>
            Finset.sum_nonneg fun b _ => ?_
          split_ifs
          · exact mul_nonneg (ih (Nat.le_of_succ_le hk) u)
              (mul_nonneg (by positivity) (noisyBitProb_nonneg hM hβ0 hβ1 a x b))
          · exact le_rfl
      exact hrec m le_rfl v
    have hP_tot : ∑ v : Fin W, ∑ x : X, bpFullDist bp M β m le_rfl v x = 1 :=
      bpFullDist_total_mass bp M β
    calc bpNextBitSuccess bp M β pred
        ≤ ∑ v : Fin W, ∑ a : A, (1 / (Fintype.card A : ℝ)) *
            ∑ x : X, bpFullDist bp M β m le_rfl v x * ((1 + β) / 2) := by
          refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (hnb_le a x (pred v a)) (hP_nn v x)) (by positivity)
      _ = (1 + β) / 2 := by
          have h1 : ∀ v : Fin W, ∑ a : A, (1 / (Fintype.card A : ℝ)) *
                ∑ x : X, bpFullDist bp M β m le_rfl v x * ((1 + β) / 2) =
              (∑ x : X, bpFullDist bp M β m le_rfl v x) * ((1 + β) / 2) := fun v => by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
              mul_one_div_cancel hApos.ne', one_mul, ← Finset.sum_mul]
          simp_rw [h1]
          rw [← Finset.sum_mul, hP_tot, one_mul]
      _ = 1 / 2 + β / 2 := by ring

/-! ### Truncated-path dynamic program and convex potential (`β > 2^{-1.5 r'}`) -/

/-- Total probability mass `∑ x, q x` of a non-negative state weight vector `q : X → ℝ`. -/
@[expose]
noncomputable def weightMass {X : Type*} [Fintype X] (q : X → ℝ) : ℝ :=
  ∑ x : X, q x

/-- Normalized likelihood ratio `|X| * q x / weightMass q` (or `0` when `weightMass q = 0`). -/
@[expose]
noncomputable def normLR {X : Type*} [Fintype X] (q : X → ℝ) (x : X) : ℝ :=
  if weightMass q = 0 then 0 else (Fintype.card X : ℝ) * q x / weightMass q

/-- Significant-vertex predicate `2^{L1} ≤ ‖normLR q‖₂` (`appendix.tex:53`). -/
@[expose]
def IsSigVertex {X : Type*} [Fintype X] (L1 : ℝ) (q : X → ℝ) : Prop :=
  (2 : ℝ) ^ L1 ≤ avgL2Norm (normLR q)

/-- Significant-value predicate `2^{L2} < normLR q x` (`appendix.tex:54`). -/
@[expose]
def IsBadVal {X : Type*} [Fintype X] (L2 : ℝ) (q : X → ℝ) (x : X) : Prop :=
  (2 : ℝ) ^ L2 < normLR q x

/-- Bad-query predicate `2^{-r'} ≤ |⟨M a, normLR q⟩|` for a vertex distribution `q`. -/
@[expose]
def IsBadQuery {A X : Type*} [Fintype X] (M : A → X → ℝ) (r' : ℝ) (q : X → ℝ) (a : A) :
    Prop :=
  (2 : ℝ) ^ (-r') ≤ |avgInner (M a) (normLR q)|

/-- Trimmed state weight vector zeroing out significant vertices and bad values. -/
@[expose]
noncomputable def trimState {X : Type*} [Fintype X] (L1 L2 : ℝ) (q : X → ℝ) : X → ℝ :=
  fun x =>
    @ite ℝ (¬ IsSigVertex L1 q ∧ ¬ IsBadVal L2 q x) (Classical.propDecidable _) (q x) 0

/-- Truncated branching-program joint distribution `Pr[T_i = v ∧ X = x]` stopping at significant
vertices, significant values, and bad queries (`appendix.tex:55-68`). -/
@[expose]
noncomputable def bpTruncDist {A X : Type*} [Fintype A] [Fintype X] {m W : ℕ}
    (bp : LearningBP A m W) (M : A → X → ℝ) (β L1 L2 r' : ℝ) :
    ∀ i : ℕ, i ≤ m → Fin W → X → ℝ
  | 0, _, v, _ => if v = bp.init then 1 / (Fintype.card X : ℝ) else 0
  | i + 1, hi, w, x =>
    ∑ v : Fin W, ∑ a : A, ∑ b : Bool,
      let q' := trimState L1 L2 (bpTruncDist bp M β L1 L2 r' i (Nat.le_of_succ_le hi) v)
      @ite ℝ (¬ IsBadQuery M r' q' a ∧ bp.step ⟨i, hi⟩ v a b = w) (Classical.propDecidable _)
        (q' x * ((1 / (Fintype.card A : ℝ)) * noisyBitProb M β a x b)) 0

theorem weightMass_eq_sum {X : Type*} [Fintype X] (q : X → ℝ) :
    weightMass q = ∑ x : X, q x :=
  rfl

@[simp]
theorem weightMass_zero {X : Type*} [Fintype X] : weightMass (0 : X → ℝ) = 0 := by
  simp [weightMass]

theorem normLR_eq_ite {X : Type*} [Fintype X] (q : X → ℝ) (x : X) :
    normLR q x = if weightMass q = 0 then 0 else (Fintype.card X : ℝ) * q x / weightMass q :=
  rfl

theorem isBadQuery_iff {A X : Type*} [Fintype X] (M : A → X → ℝ) (r' : ℝ) (q : X → ℝ) (a : A) :
    IsBadQuery M r' q a ↔ (2 : ℝ) ^ (-r') ≤ |avgInner (M a) (normLR q)| :=
  Iff.rfl

theorem trimState_of_sig {X : Type*} [Fintype X] {L1 L2 : ℝ} {q : X → ℝ}
    (h : IsSigVertex L1 q) (x : X) : trimState L1 L2 q x = 0 := by
  simp [trimState, h]

@[simp]
theorem bpTruncDist_zero {A X : Type*} [Fintype A] [Fintype X] {m W : ℕ}
    (bp : LearningBP A m W) (M : A → X → ℝ) (β L1 L2 r' : ℝ) (h0 : 0 ≤ m) (v : Fin W) (x : X) :
    bpTruncDist bp M β L1 L2 r' 0 h0 v x =
      if v = bp.init then 1 / (Fintype.card X : ℝ) else 0 :=
  rfl

theorem bpTruncDist_succ {A X : Type*} [Fintype A] [Fintype X] {m W : ℕ}
    (bp : LearningBP A m W) (M : A → X → ℝ) (β L1 L2 r' : ℝ) {i : ℕ} (hi : i + 1 ≤ m)
    (w : Fin W) (x : X) :
    bpTruncDist bp M β L1 L2 r' (i + 1) hi w x =
      ∑ v : Fin W, ∑ a : A, ∑ b : Bool,
        let q' := trimState L1 L2 (bpTruncDist bp M β L1 L2 r' i (Nat.le_of_succ_le hi) v)
        @ite ℝ (¬ IsBadQuery M r' q' a ∧ bp.step ⟨i, hi⟩ v a b = w) (Classical.propDecidable _)
          (q' x * ((1 / (Fintype.card A : ℝ)) * noisyBitProb M β a x b)) 0 :=
  rfl

theorem normLR_nonneg {X : Type*} [Fintype X] {q : X → ℝ} (hq : ∀ x, 0 ≤ q x) (x : X) :
    0 ≤ normLR q x := by
  dsimp only [normLR]; split_ifs
  · exact le_rfl
  · have hm : 0 ≤ weightMass q := Finset.sum_nonneg fun y _ => hq y
    have hqx := hq x
    positivity

theorem avgL1Norm_normLR {X : Type*} [Fintype X] [Nonempty X] {q : X → ℝ}
    (hq : ∀ x, 0 ≤ q x) (hm : 0 < weightMass q) : avgL1Norm (normLR q) = 1 := by
  have hXpos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  simp only [avgL1Norm_eq_div, normLR, hm.ne', ↓reduceIte]
  have habs : ∀ x : X, |(Fintype.card X : ℝ) * q x / weightMass q| =
      (Fintype.card X : ℝ) * q x / weightMass q := fun x => by
    have hqx := hq x
    exact abs_of_nonneg (by positivity)
  simp_rw [habs, ← Finset.sum_div, ← Finset.mul_sum]
  change ((Fintype.card X : ℝ) * weightMass q / weightMass q) / (Fintype.card X : ℝ) = 1
  field_simp

theorem avgInner_normLR {X : Type*} [Fintype X] [Nonempty X] {q : X → ℝ}
    (hm : weightMass q ≠ 0) (g : X → ℝ) :
    avgInner g (normLR q) = (∑ x : X, g x * q x) / weightMass q := by
  have hXpos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  simp only [avgInner_eq_div, normLR, hm, ↓reduceIte]
  have hterm : ∀ x : X, g x * ((Fintype.card X : ℝ) * q x / weightMass q) =
      (Fintype.card X : ℝ) * (g x * q x) / weightMass q := fun x => by ring
  simp_rw [hterm, ← Finset.sum_div, ← Finset.mul_sum]
  field_simp

theorem avgInner_normLR_comm {X : Type*} [Fintype X] [Nonempty X] {q : X → ℝ}
    (hm : weightMass q ≠ 0) (g : X → ℝ) :
    avgInner (normLR q) g = (∑ x : X, q x * g x) / weightMass q := by
  have h1 : avgInner (normLR q) g = avgInner g (normLR q) := by
    simp only [avgInner_eq_div]; congr 1; exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  rw [h1, avgInner_normLR hm]
  congr 1; exact Finset.sum_congr rfl fun x _ => mul_comm _ _

private theorem badVal_mass_le {X : Type*} [Fintype X] [Nonempty X] {q : X → ℝ}
    (hq : ∀ x, 0 ≤ q x) {L1 L2 : ℝ} (hnsig : ¬ IsSigVertex L1 q) :
    (∑ x : X, @ite ℝ (IsBadVal L2 q x) (Classical.propDecidable _) (q x) 0) ≤
      (2 : ℝ) ^ (2 * L1 - L2) * weightMass q := by
  classical
  have hXpos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  by_cases hm0 : weightMass q = 0
  · have hq0 : ∀ x, q x = 0 := fun x =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hq y)).mp hm0 x (Finset.mem_univ x)
    simp [hm0, hq0]
  · have hm : 0 < weightMass q := lt_of_le_of_ne (Finset.sum_nonneg fun y _ => hq y) (Ne.symm hm0)
    have hL2_lt : avgL2Norm (normLR q) < (2 : ℝ) ^ L1 := not_le.mp hnsig
    have hL2_sq : (∑ x : X, (normLR q x) ^ 2) / (Fintype.card X : ℝ) ≤ (2 : ℝ) ^ (2 * L1) := by
      have h1 : (avgL2Norm (normLR q)) ^ 2 ≤ ((2 : ℝ) ^ L1) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hL2_lt.le 2
      rw [avgL2Norm_sq, ← Real.rpow_natCast ((2 : ℝ) ^ L1) 2,
        ← Real.rpow_mul (by norm_num), Nat.cast_ofNat, mul_comm L1 2] at h1
      exact h1
    have hterm : ∀ x : X, (if IsBadVal L2 q x then q x else 0) ≤
        (weightMass q / ((Fintype.card X : ℝ) * (2 : ℝ) ^ L2)) * (normLR q x) ^ 2 := fun x => by
      by_cases hbad : IsBadVal L2 q x
      · simp only [hbad, ↓reduceIte]
        have hgt : (2 : ℝ) ^ L2 < normLR q x := hbad
        have hq_eq : q x = weightMass q / (Fintype.card X : ℝ) * normLR q x := by
          simp only [normLR, hm0, ↓reduceIte]; field_simp
        rw [hq_eq, sq]
        have hpos1 : 0 < (2 : ℝ) ^ L2 := by positivity
        have hmul : (2 : ℝ) ^ L2 * normLR q x ≤ normLR q x * normLR q x :=
          mul_le_mul_of_nonneg_right hgt.le (normLR_nonneg hq x)
        have hdiv : normLR q x ≤ normLR q x * normLR q x / (2 : ℝ) ^ L2 :=
          (le_div_iff₀ hpos1).mpr (by linarith)
        calc weightMass q / (Fintype.card X : ℝ) * normLR q x
            ≤ weightMass q / (Fintype.card X : ℝ) * (normLR q x * normLR q x / (2 : ℝ) ^ L2) :=
              mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ = weightMass q / ((Fintype.card X : ℝ) * (2 : ℝ) ^ L2) *
                (normLR q x * normLR q x) := by ring
      · simp only [hbad, ↓reduceIte]; positivity
    calc ∑ x : X, (if IsBadVal L2 q x then q x else 0)
        ≤ ∑ x : X, (weightMass q / ((Fintype.card X : ℝ) * (2 : ℝ) ^ L2)) * (normLR q x) ^ 2 :=
          Finset.sum_le_sum fun x _ => hterm x
      _ = weightMass q / (2 : ℝ) ^ L2 * ((∑ x : X, (normLR q x) ^ 2) / (Fintype.card X : ℝ)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ weightMass q / (2 : ℝ) ^ L2 * (2 : ℝ) ^ (2 * L1) :=
          mul_le_mul_of_nonneg_left hL2_sq (by positivity)
      _ = (2 : ℝ) ^ (2 * L1 - L2) * weightMass q := by
          rw [Real.rpow_sub (by norm_num)]; ring

theorem trimState_bounds {X : Type*} [Fintype X] [Nonempty X] {q : X → ℝ}
    (hq : ∀ x, 0 ≤ q x) {L1 L2 : ℝ} (hgap : (2 : ℝ) ^ (2 * L1 - L2) ≤ 1 / 2) :
    (∀ x, 0 ≤ trimState L1 L2 q x) ∧
    (∀ x, trimState L1 L2 q x ≤ q x) ∧
    (¬ IsSigVertex L1 q →
      (1 - (2 : ℝ) ^ (2 * L1 - L2)) * weightMass q ≤ weightMass (trimState L1 L2 q)) ∧
    (∀ x, normLR (trimState L1 L2 q) x ≤ 2 * (2 : ℝ) ^ L2) ∧
    avgL2Norm (normLR (trimState L1 L2 q)) ≤ 2 * (2 : ℝ) ^ L1 := by
  classical
  have hXpos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have hnn : ∀ x, 0 ≤ trimState L1 L2 q x := fun x => by
    dsimp only [trimState]; split_ifs
    · exact hq x
    · exact le_rfl
  have hle : ∀ x, trimState L1 L2 q x ≤ q x := fun x => by
    dsimp only [trimState]; split_ifs
    · exact le_rfl
    · exact hq x
  have hmass_ge : ¬ IsSigVertex L1 q →
      (1 - (2 : ℝ) ^ (2 * L1 - L2)) * weightMass q ≤ weightMass (trimState L1 L2 q) :=
        fun hnsig => by
    have hsplit : weightMass (trimState L1 L2 q) + (∑ x : X, if IsBadVal L2 q x then q x else 0) =
        weightMass q := by
      dsimp only [weightMass, trimState]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hb : IsBadVal L2 q x <;> simp [hnsig, hb]
    have hbad := badVal_mass_le (L2 := L2) hq hnsig
    linarith
  have hlinf : ∀ x, normLR (trimState L1 L2 q) x ≤ 2 * (2 : ℝ) ^ L2 := fun x => by
    by_cases hsig : IsSigVertex L1 q
    · have h0 : trimState L1 L2 q = 0 := funext fun y => by simp [trimState, hsig]
      have hm0 : weightMass (trimState L1 L2 q) = 0 := by simp [h0]
      simp only [normLR, hm0, ↓reduceIte]; positivity
    · by_cases hm0 : weightMass (trimState L1 L2 q) = 0
      · simp only [normLR, hm0, ↓reduceIte]; positivity
      · have hmq_pos : 0 < weightMass q := by
          by_contra hle0
          have hq0 : weightMass q = 0 :=
            le_antisymm (not_lt.mp hle0) (Finset.sum_nonneg fun y _ => hq y)
          have hm_le : weightMass (trimState L1 L2 q) ≤ weightMass q :=
            Finset.sum_le_sum fun y _ => hle y
          have : weightMass (trimState L1 L2 q) = 0 :=
            le_antisymm (hm_le.trans hq0.le) (Finset.sum_nonneg fun y _ => hnn y)
          exact hm0 this
        have hhalf : (1 / 2 : ℝ) * weightMass q ≤ weightMass (trimState L1 L2 q) := by
          have := hmass_ge hsig; nlinarith
        have hm'_pos : 0 < weightMass (trimState L1 L2 q) := by linarith
        by_cases hbad : IsBadVal L2 q x
        · have hx0 : trimState L1 L2 q x = 0 := by simp [trimState, hbad]
          simp only [normLR, hm0, hx0, mul_zero, zero_div, ↓reduceIte]; positivity
        · have hle_L2 : normLR q x ≤ (2 : ℝ) ^ L2 := not_lt.mp hbad
          simp only [normLR, hm0, ↓reduceIte]
          have htrim_eq : trimState L1 L2 q x = q x := by simp [trimState, hsig, hbad]
          rw [htrim_eq]
          have hdiv : (Fintype.card X : ℝ) * q x / weightMass (trimState L1 L2 q) ≤
              (Fintype.card X : ℝ) * q x / ((1 / 2 : ℝ) * weightMass q) :=
            div_le_div_of_nonneg_left (by have := hq x; positivity) (by positivity) hhalf
          refine hdiv.trans ?_
          have h1 : (Fintype.card X : ℝ) * q x / ((1 / 2 : ℝ) * weightMass q) = 2 * normLR q x := by
            simp only [normLR, hmq_pos.ne', ↓reduceIte]; ring
          rw [h1]; linarith
  have hl2 : avgL2Norm (normLR (trimState L1 L2 q)) ≤ 2 * (2 : ℝ) ^ L1 := by
    by_cases hsig : IsSigVertex L1 q
    · have h0 : trimState L1 L2 q = 0 := funext fun y => by simp [trimState, hsig]
      have hm0 : weightMass (trimState L1 L2 q) = 0 := by simp [h0]
      simp only [avgL2Norm_eq_sqrt, normLR, hm0, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_div, Real.sqrt_zero]
      positivity
    · by_cases hm0 : weightMass (trimState L1 L2 q) = 0
      · simp only [avgL2Norm_eq_sqrt, normLR, hm0, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_div, Real.sqrt_zero]
        positivity
      · have hmq_pos : 0 < weightMass q := by
          by_contra hle0
          have hq0 : weightMass q = 0 :=
            le_antisymm (not_lt.mp hle0) (Finset.sum_nonneg fun y _ => hq y)
          have hm_le : weightMass (trimState L1 L2 q) ≤ weightMass q :=
            Finset.sum_le_sum fun y _ => hle y
          exact hm0 (le_antisymm (hm_le.trans hq0.le) (Finset.sum_nonneg fun y _ => hnn y))
        have hhalf : (1 / 2 : ℝ) * weightMass q ≤ weightMass (trimState L1 L2 q) := by
          have := hmass_ge hsig; nlinarith
        have hm'_pos : 0 < weightMass (trimState L1 L2 q) := by linarith
        have hpt : ∀ x, normLR (trimState L1 L2 q) x ≤ 2 * normLR q x := fun x => by
          simp only [normLR, hm0, hmq_pos.ne', ↓reduceIte]
          calc (Fintype.card X : ℝ) * trimState L1 L2 q x / weightMass (trimState L1 L2 q)
              ≤ (Fintype.card X : ℝ) * q x / weightMass (trimState L1 L2 q) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hle x) hXpos.le) hm'_pos.le
            _ ≤ (Fintype.card X : ℝ) * q x / ((1 / 2 : ℝ) * weightMass q) :=
                div_le_div_of_nonneg_left (by have := hq x; positivity) (by positivity) hhalf
            _ = 2 * ((Fintype.card X : ℝ) * q x / weightMass q) := by ring
        have hsq : (∑ x : X, (normLR (trimState L1 L2 q) x) ^ 2) / (Fintype.card X : ℝ) ≤
            (2 * avgL2Norm (normLR q)) ^ 2 := by
          rw [mul_pow, avgL2Norm_sq, ← mul_div_assoc, Finset.mul_sum]
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) hXpos.le
          have h1 : (normLR (trimState L1 L2 q) x) ^ 2 ≤ (2 * normLR q x) ^ 2 :=
            pow_le_pow_left₀ (normLR_nonneg hnn x) (hpt x) 2
          linarith [mul_pow 2 (normLR q x) 2]
        have hle_2 : avgL2Norm (normLR (trimState L1 L2 q)) ≤ 2 * avgL2Norm (normLR q) := by
          have hnn2 : 0 ≤ 2 * avgL2Norm (normLR q) :=
            mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
          rw [avgL2Norm_eq_sqrt, Real.sqrt_le_left hnn2]
          exact hsq
        have hlt : avgL2Norm (normLR q) < (2 : ℝ) ^ L1 := not_le.mp hsig
        linarith
  exact ⟨hnn, hle, hmass_ge, hlinf, hl2⟩

theorem bpTruncDist_nonneg_le_full {A X : Type*} [Fintype A] [Fintype X] {m W : ℕ}
    (bp : LearningBP A m W) (M : A → X → ℝ) (hM : ∀ a x, M a x = 1 ∨ M a x = -1)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (L1 L2 r' : ℝ) :
    ∀ (k : ℕ) (hk : k ≤ m) (v : Fin W) (x : X),
      0 ≤ bpTruncDist bp M β L1 L2 r' k hk v x ∧
      bpTruncDist bp M β L1 L2 r' k hk v x ≤ bpFullDist bp M β k hk v x := by
  intro k
  induction k with
  | zero =>
    intro _ v x
    simp only [bpTruncDist, bpFullDist]
    refine ⟨by split_ifs <;> positivity, le_rfl⟩
  | succ k ih =>
    intro hk w x
    simp only [bpTruncDist, bpFullDist]
    constructor
    · refine Finset.sum_nonneg fun v _ =>
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
      split_ifs
      · have hnn : 0 ≤
        trimState L1 L2 (bpTruncDist bp M β L1 L2 r' k (Nat.le_of_succ_le hk) v) x := by
          dsimp only [trimState]; split_ifs
          · exact (ih (Nat.le_of_succ_le hk) v x).1
          · exact le_rfl
        exact mul_nonneg hnn (mul_nonneg (by positivity) (noisyBitProb_nonneg hM hβ0 hβ1 a x b))
      · exact le_rfl
    · refine Finset.sum_le_sum fun v _ =>
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      by_cases hs : bp.step ⟨k, hk⟩ v a b = w
      · by_cases hbq : ¬ IsBadQuery M r'
            (trimState L1 L2 (bpTruncDist bp M β L1 L2 r' k (Nat.le_of_succ_le hk) v)) a
        · simp only [hbq, hs, ↓reduceIte]
          have hle : trimState L1 L2 (bpTruncDist bp M β L1 L2 r' k (Nat.le_of_succ_le hk) v) x ≤
              bpFullDist bp M β k (Nat.le_of_succ_le hk) v x := by
            have h1 : trimState L1 L2 (bpTruncDist bp M β L1 L2 r' k (Nat.le_of_succ_le hk) v) x ≤
                bpTruncDist bp M β L1 L2 r' k (Nat.le_of_succ_le hk) v x := by
              dsimp only [trimState]; split_ifs
              · exact le_rfl
              · exact (ih (Nat.le_of_succ_le hk) v x).1
            exact h1.trans (ih (Nat.le_of_succ_le hk) v x).2
          exact mul_le_mul_of_nonneg_right hle
            (mul_nonneg (by positivity) (noisyBitProb_nonneg hM hβ0 hβ1 a x b))
        · simp only [hbq, hs, false_and, ↓reduceIte]
          have hnn : 0 ≤ bpFullDist bp M β k (Nat.le_of_succ_le hk) v x :=
            (ih (Nat.le_of_succ_le hk) v x).1.trans (ih (Nat.le_of_succ_le hk) v x).2
          exact mul_nonneg hnn (mul_nonneg (by positivity) (noisyBitProb_nonneg hM hβ0 hβ1 a x b))
      · simp [hs]

/-- Convexity of `t ↦ (max t 1)^q` on `ℝ` for `q : ℕ`. -/
private theorem convexOn_max_one_pow (q : ℕ) :
    ConvexOn ℝ Set.univ (fun t : ℝ => (max t 1) ^ q) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h1 : max (a * x + b * y) 1 ≤ a * max x 1 + b * max y 1 := by
    apply max_le
    · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left x 1) ha)
        (mul_le_mul_of_nonneg_left (le_max_left y 1) hb)
    · calc (1 : ℝ) = a * 1 + b * 1 := by linarith
        _ ≤ a * max x 1 + b * max y 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_right x 1) ha)
              (mul_le_mul_of_nonneg_left (le_max_right y 1) hb)
  have hpow := (convexOn_pow q).2 (Set.mem_Ici.mpr (show (0 : ℝ) ≤ max x 1 by positivity))
    (Set.mem_Ici.mpr (show (0 : ℝ) ≤ max y 1 by positivity)) ha hb hab
  have hmono : (max (a * x + b * y) 1) ^ q ≤ (a * max x 1 + b * max y 1) ^ q :=
    pow_le_pow_left₀ (by positivity) h1 q
  exact hmono.trans hpow

/-- Weighted Jensen inequality for `t ↦ (max t 1)^q` over a finite sum with nonnegative weights. -/
theorem weighted_jensen_max_one_pow {ι : Type*} (S : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (q : ℕ) :
    (∑ i ∈ S, w i) * (max ((∑ i ∈ S, w i * z i) / (∑ i ∈ S, w i)) 1) ^ q ≤
      ∑ i ∈ S, w i * (max (z i) 1) ^ q := by
  by_cases hW0 : ∑ i ∈ S, w i = 0
  · rw [hW0, zero_mul]
    exact Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (by positivity)
  · have hWpos : 0 < ∑ i ∈ S, w i := lt_of_le_of_ne (Finset.sum_nonneg hw) (Ne.symm hW0)
    have hconv := (convexOn_max_one_pow q).map_sum_le (t := S)
      (w := fun i => w i / ∑ j ∈ S, w j) (p := z)
      (fun i hi => div_nonneg (hw i hi) hWpos.le)
      (by rw [← Finset.sum_div, div_self hW0]) (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div] at hconv
    exact (le_div_iff₀ hWpos).mp hconv |> fun h => by linarith

/-- One-step `L₂`-norm bound on every vertex at layer `k + 1` of `bpTruncDist`:
since every incoming edge is non-bad (`|μ_a| < 2^{-r'} ≤ 1 / 2`), `avgL2Norm ≤ 8 * 2^{L1}`. -/
theorem normL2_bpTruncDist_le {A X : Type*} [Fintype A] [Fintype X] [Nonempty A]
    [Nonempty X] {m W : ℕ} (bp : LearningBP A m W) (M : A → X → ℝ)
    (hM : ∀ a x, M a x = 1 ∨ M a x = -1) {β L1 L2 r' : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hr' : 1 ≤ r') (hgap : (2 : ℝ) ^ (2 * L1 - L2) ≤ 1 / 2)
    (k : ℕ) (hk : k + 1 ≤ m) (w : Fin W) :
    avgL2Norm (normLR (bpTruncDist bp M β L1 L2 r' (k + 1) hk w)) ≤ 8 * (2 : ℝ) ^ L1 := by
  classical
  have hXpos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have hApos : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  set Qw := bpTruncDist bp M β L1 L2 r' (k + 1) hk w
  by_cases hmw0 : weightMass Qw = 0
  · simp only [avgL2Norm_eq_sqrt, normLR, hmw0, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_div, Real.sqrt_zero]; positivity
  · have hQw_nn : ∀ x, 0 ≤ Qw x := fun x => (bpTruncDist_nonneg_le_full bp M hM hβ0 hβ1 L1 L2 r'
      (k + 1) hk w x).1
    have hmw_pos : 0 < weightMass Qw :=
      lt_of_le_of_ne (Finset.sum_nonneg fun x _ => hQw_nn x) (Ne.symm hmw0)
    -- Express `Qw x = ∑ e ∈ E_in, pe e x` where each edge `e = (v, a, b)` has mass `me e` and
    -- conditional likelihood ratio `fe e x = (|X| * pe e x) / me e ≤ 4 * normLR (q' v) x`.
    let q' : Fin W → X → ℝ := fun v =>
      trimState L1 L2 (bpTruncDist bp M β L1 L2 r' k (Nat.le_of_succ_le hk) v)
    let E_in : Finset (Fin W × A × Bool) := Finset.univ.filter fun e =>
      ¬ IsBadQuery M r' (q' e.1) e.2.1 ∧ bp.step ⟨k, hk⟩ e.1 e.2.1 e.2.2 = w ∧
        weightMass (q' e.1) ≠ 0
    let pe : Fin W × A × Bool → X → ℝ := fun e x =>
      q' e.1 x * ((1 / (Fintype.card A : ℝ)) * noisyBitProb M β e.2.1 x e.2.2)
    let me : Fin W × A × Bool → ℝ := fun e => ∑ x : X, pe e x
    have hq'_nn : ∀ v x, 0 ≤ q' v x := fun v x =>
      (trimState_bounds (fun y => (bpTruncDist_nonneg_le_full bp M hM hβ0 hβ1 L1 L2 r' k
        (Nat.le_of_succ_le hk) v y).1) hgap).1 x
    have hQw_eq : ∀ x, Qw x = ∑ e ∈ E_in, pe e x := fun x => by
      dsimp only [Qw, bpTruncDist]
      have hflat : (∑ v : Fin W, ∑ a : A, ∑ b : Bool,
            @ite ℝ (¬ IsBadQuery M r' (q' v) a ∧ bp.step ⟨k, hk⟩ v a b = w)
              (Classical.propDecidable _) (pe (v, a, b) x) 0) =
          ∑ e : Fin W × A × Bool,
            @ite ℝ (¬ IsBadQuery M r' (q' e.1) e.2.1 ∧ bp.step ⟨k, hk⟩ e.1 e.2.1 e.2.2 = w)
              (Classical.propDecidable _) (pe e x) 0 := by
        symm; rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun v _ => Fintype.sum_prod_type _
      rw [hflat, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h1 : ¬ IsBadQuery M r' (q' e.1) e.2.1 ∧ bp.step ⟨k, hk⟩ e.1 e.2.1 e.2.2 = w
      · by_cases h2 : weightMass (q' e.1) = 0
        · have hx0 : q' e.1 x = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hq'_nn e.1 y)).mp h2 x (Finset.mem_univ x)
          simp [h1.1, h1.2, h2, hx0, pe]
        · simp [h1.1, h1.2, h2, pe]
      · simp only [h1, ↓reduceIte]
        have hnot : ¬ (¬ IsBadQuery M r' (q' e.1) e.2.1 ∧ bp.step ⟨k, hk⟩ e.1 e.2.1 e.2.2 = w ∧
            weightMass (q' e.1) ≠ 0) := fun ⟨a, b, _⟩ => h1 ⟨a, b⟩
        simp [hnot]
    have hmw_eq : weightMass Qw = ∑ e ∈ E_in, me e := by
      dsimp only [weightMass, me]
      simp_rw [hQw_eq]; exact Finset.sum_comm
    have hme_ge : ∀ e ∈ E_in, (1 / 4 : ℝ) * (1 / (Fintype.card A : ℝ)) * weightMass (q' e.1) ≤
      me e := by
      intro e he
      rcases (Finset.mem_filter.mp he).2 with ⟨hgood, _, hne⟩
      have hmq_pos : 0 < weightMass (q' e.1) :=
        lt_of_le_of_ne (Finset.sum_nonneg fun y _ => hq'_nn e.1 y) (Ne.symm hne)
      have hmu_lt : |avgInner (M e.2.1) (normLR (q' e.1))| < (2 : ℝ) ^ (-r') := not_le.mp hgood
      have h2r_le : (2 : ℝ) ^ (-r') ≤ 1 / 2 := by
        have h1 : (2 : ℝ) ^ (-r') ≤ (2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        rwa [Real.rpow_neg_one, ← one_div] at h1
      have hme_eq : me e = (1 / (Fintype.card A : ℝ)) * weightMass (q' e.1) *
          ((1 + β * paritySign e.2.2 * avgInner (M e.2.1) (normLR (q' e.1))) / 2) := by
        dsimp only [me, pe, noisyBitProb]
        rw [avgInner_normLR hne]
        have h1 : ∑ x : X, q' e.1 x * (1 / (Fintype.card A : ℝ) *
              ((1 + β * paritySign e.2.2 * M e.2.1 x) / 2)) =
            (1 / (Fintype.card A : ℝ)) * ((∑ x : X, q' e.1 x) +
              β * paritySign e.2.2 * ∑ x : X, M e.2.1 x * q' e.1 x) / 2 := by
          have : ∀ x : X, q' e.1 x * (1 / (Fintype.card A : ℝ) *
                ((1 + β * paritySign e.2.2 * M e.2.1 x) / 2)) =
              (1 / (Fintype.card A : ℝ)) * (q' e.1 x +
                β * paritySign e.2.2 * (M e.2.1 x * q' e.1 x)) / 2 :=
            fun x => by ring
          simp_rw [this, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib,
            ← Finset.mul_sum]
        rw [h1]; dsimp only [weightMass] at hne ⊢; field_simp
      rw [hme_eq]
      have hmid_ge : (1 / 4 : ℝ) ≤
        (1 + β * paritySign e.2.2 * avgInner (M e.2.1) (normLR (q' e.1))) / 2 := by
        have habs : |β * paritySign e.2.2 * avgInner (M e.2.1) (normLR (q' e.1))| ≤ 1 / 2 := by
          rw [abs_mul, abs_mul, abs_of_nonneg hβ0]
          have hps : |paritySign e.2.2| = 1 := abs_paritySign e.2.2
          rw [hps, mul_one]
          calc β * |avgInner (M e.2.1) (normLR (q' e.1))| ≤ 1 * (1 / 2) :=
                mul_le_mul hβ1 (hmu_lt.le.trans h2r_le) (abs_nonneg _) (by norm_num)
            _ = 1 / 2 := one_mul _
        linarith [(abs_le.mp habs).1]
      have := mul_le_mul_of_nonneg_left hmid_ge (show 0 ≤
        (1 / (Fintype.card A : ℝ)) * weightMass (q' e.1) by positivity)
      linarith
    have hme_pos : ∀ e ∈ E_in, 0 < me e := fun e he => by
      have hne := (Finset.mem_filter.mp he).2.2.2
      have hmq_pos : 0 < weightMass (q' e.1) :=
        lt_of_le_of_ne (Finset.sum_nonneg fun y _ => hq'_nn e.1 y) (Ne.symm hne)
      exact lt_of_lt_of_le (by positivity) (hme_ge e he)
    -- Pointwise Cauchy–Schwarz: `(Qw x)² / weightMass Qw ≤ ∑ e ∈ E_in, (pe e x)² / me e`.
    have hsq_x : ∀ x : X, (Qw x) ^ 2 / weightMass Qw ≤ ∑ e ∈ E_in, (pe e x) ^ 2 / me e :=
      fun x => by
      rw [div_le_iff₀ hmw_pos, hQw_eq x, hmw_eq]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq E_in
        (fun e => pe e x / Real.sqrt (me e)) (fun e => Real.sqrt (me e))
      have hL : ∑ e ∈ E_in, pe e x / Real.sqrt (me e) * Real.sqrt (me e) = ∑ e ∈ E_in, pe e x :=
        Finset.sum_congr rfl fun e he => div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hme_pos e he)).ne'
      have hR1 : ∑ e ∈ E_in, (pe e x / Real.sqrt (me e)) ^ 2 = ∑ e ∈ E_in, (pe e x) ^ 2 / me e :=
        Finset.sum_congr rfl fun e he => by rw [div_pow, Real.sq_sqrt (hme_pos e he).le]
      have hR2 : ∑ e ∈ E_in, (Real.sqrt (me e)) ^ 2 = ∑ e ∈ E_in, me e :=
        Finset.sum_congr rfl fun e he => Real.sq_sqrt (hme_pos e he).le
      rw [hL, hR1, hR2] at hcs; exact hcs
    -- Bound each edge's `L₂` squared norm by `16 * (2 * 2^{L1})² = 64 * 2^{2 L1}`.
    have hedge_l2 : ∀ e ∈ E_in,
        (Fintype.card X : ℝ) * (∑ x : X, (pe e x) ^ 2) / (me e) ≤
          me e * (8 * (2 : ℝ) ^ L1) ^ 2 := by
      intro e he
      have hne := (Finset.mem_filter.mp he).2.2.2
      have hmq_pos : 0 < weightMass (q' e.1) :=
        lt_of_le_of_ne (Finset.sum_nonneg fun y _ => hq'_nn e.1 y) (Ne.symm hne)
      have hle_pt : ∀ x : X, pe e x / me e ≤ 4 * (q' e.1 x / weightMass (q' e.1)) := fun x => by
        have h1 : pe e x ≤ q' e.1 x * (1 / (Fintype.card A : ℝ)) := by
          dsimp only [pe]
          have hnb := noisyBitProb_le_one hM hβ0 hβ1 e.2.1 x e.2.2
          have hmul : (1 / (Fintype.card A : ℝ)) * noisyBitProb M β e.2.1 x e.2.2 ≤
              1 / (Fintype.card A : ℝ) := by
                nlinarith [div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) hApos.le]
          exact mul_le_mul_of_nonneg_left hmul (hq'_nn e.1 x)
        have hqnn := hq'_nn e.1 x
        calc pe e x / me e ≤ (q' e.1 x * (1 / (Fintype.card A : ℝ))) / me e :=
              div_le_div_of_nonneg_right h1 (hme_pos e he).le
          _ ≤ (q' e.1 x * (1 / (Fintype.card A : ℝ))) /
                ((1 / 4 : ℝ) * (1 / (Fintype.card A : ℝ)) * weightMass (q' e.1)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (hme_ge e he)
          _ = 4 * (q' e.1 x / weightMass (q' e.1)) := by field_simp
      have hnorm_q' : avgL2Norm (normLR (q' e.1)) ≤ 2 * (2 : ℝ) ^ L1 :=
        (trimState_bounds (fun y => (bpTruncDist_nonneg_le_full bp M hM hβ0 hβ1
          L1 L2 r' k (Nat.le_of_succ_le hk) e.1 y).1) hgap).2.2.2.2
      have hsq_q' : (Fintype.card X : ℝ) * (∑ x : X, (q' e.1 x / weightMass (q' e.1)) ^ 2) ≤
          (2 * (2 : ℝ) ^ L1) ^ 2 := by
        have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm_q' 2
        rw [Real.sq_sqrt (by positivity)] at h1
        refine le_trans (le_of_eq ?_) h1
        simp only [normLR, hne, ↓reduceIte]
        have hterm : ∀ x : X, ((Fintype.card X : ℝ) * q' e.1 x / weightMass (q' e.1)) ^ 2 =
            (Fintype.card X : ℝ) ^ 2 * (q' e.1 x / weightMass (q' e.1)) ^ 2 := fun x => by ring
        simp_rw [hterm, ← Finset.mul_sum]; field_simp
      rw [div_le_iff₀ (hme_pos e he)]
      have hpe_nn : ∀ x : X, 0 ≤ pe e x := fun x =>
        mul_nonneg (hq'_nn e.1 x)
          (mul_nonneg (by positivity) (noisyBitProb_nonneg hM hβ0 hβ1 _ x _))
      have hsum_sq : (Fintype.card X : ℝ) * ∑ x : X, (pe e x / me e) ^ 2 ≤
          16 * ((2 * (2 : ℝ) ^ L1) ^ 2) := by
        calc (Fintype.card X : ℝ) * ∑ x : X, (pe e x / me e) ^ 2
            ≤ (Fintype.card X : ℝ) * ∑ x : X, (4 * (q' e.1 x / weightMass (q' e.1))) ^ 2 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
                pow_le_pow_left₀ (div_nonneg (hpe_nn x) (hme_pos e he).le) (hle_pt x) 2) hXpos.le
          _ = 16 * ((Fintype.card X : ℝ) * ∑ x : X, (q' e.1 x / weightMass (q' e.1)) ^ 2) := by
              simp_rw [mul_pow, ← Finset.mul_sum]; ring
          _ ≤ 16 * ((2 * (2 : ℝ) ^ L1) ^ 2) := mul_le_mul_of_nonneg_left hsq_q' (by norm_num)
      have hmul_me := mul_le_mul_of_nonneg_right hsum_sq (sq_nonneg (me e))
      have hL_eq : (Fintype.card X : ℝ) * (∑ x : X, (pe e x / me e) ^ 2) * (me e) ^ 2 =
          (Fintype.card X : ℝ) * ∑ x : X, (pe e x) ^ 2 := by
        have hme_ne : me e ≠ 0 := (hme_pos e he).ne'
        simp_rw [div_pow, ← Finset.sum_div]; field_simp
      rw [hL_eq] at hmul_me
      linarith
    -- Sum `hsq_x` over `x : X` and divide by `weightMass Qw`.
    have hL2_sq : (∑ x : X, (normLR Qw x) ^ 2) / (Fintype.card X : ℝ) ≤ (8 * (2 : ℝ) ^ L1) ^ 2 := by
      have hrewrite : (∑ x : X, (normLR Qw x) ^ 2) / (Fintype.card X : ℝ) =
          (Fintype.card X : ℝ) * (∑ x : X, (Qw x) ^ 2 / weightMass Qw) / weightMass Qw := by
        simp only [normLR, hmw0, ↓reduceIte]
        have h1 : ∀ x : X, ((Fintype.card X : ℝ) * Qw x / weightMass Qw) ^ 2 =
            (Fintype.card X : ℝ) ^ 2 * ((Qw x) ^ 2 / weightMass Qw) / weightMass Qw := fun x => by
          field_simp
        simp_rw [h1, ← Finset.sum_div, ← Finset.mul_sum]
        field_simp
        rw [← Finset.sum_div, mul_div_cancel₀ _ hmw0]
      rw [hrewrite, div_le_iff₀ hmw_pos]
      calc (Fintype.card X : ℝ) * ∑ x : X, (Qw x) ^ 2 / weightMass Qw
          ≤ (Fintype.card X : ℝ) * ∑ x : X, ∑ e ∈ E_in, (pe e x) ^ 2 / me e :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hsq_x x) hXpos.le
        _ = ∑ e ∈ E_in, (Fintype.card X : ℝ) * (∑ x : X, (pe e x) ^ 2) / me e := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => by rw [← Finset.sum_div, mul_div_assoc]
        _ ≤ ∑ e ∈ E_in, me e * (8 * (2 : ℝ) ^ L1) ^ 2 := Finset.sum_le_sum hedge_l2
        _ = (8 * (2 : ℝ) ^ L1) ^ 2 * weightMass Qw := by rw [← Finset.sum_mul, ← hmw_eq, mul_comm]
    rw [avgL2Norm_eq_sqrt, Real.sqrt_le_left (by positivity)]
    exact hL2_sq

/-- Elementary inequality: for `0 ≤ t ≤ 1 / 4`, `(1 + t) / (1 - t) ≤ exp (3 * t)`. -/
theorem one_add_div_one_sub_le_exp {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 4) :
    (1 + t) / (1 - t) ≤ Real.exp (3 * t) := by
  have h1 : (1 + t) / (1 - t) ≤ 1 + 3 * t := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - t)]
    nlinarith
  exact h1.trans (by linarith [Real.add_one_le_exp (3 * t)])

/-- Elementary inequality: for `0 ≤ t ≤ 1 / 4`, `1 / (1 - t) ≤ exp (2 * t)`. -/
theorem inv_one_sub_le_exp {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 4) :
    1 / (1 - t) ≤ Real.exp (2 * t) := by
  have h1 : 1 / (1 - t) ≤ 1 + 2 * t := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - t)]
    nlinarith
  exact h1.trans (by linarith [Real.add_one_le_exp (2 * t)])


/-- Inductive mass-loss bound for `bpTruncDist`: total mass dropped up to layer `m` is bounded by
`m * (2^{-k'} + 2^{2 L1 - L2}) + ∑_{i < m} ∑_{u sig} weightMass (Q_i u)`. -/
theorem truncated_mass_loss_le {A X : Type*} [Fintype A] [Fintype X] [Nonempty A]
    [Nonempty X] {m W : ℕ} (bp : LearningBP A m W) (M : A → X → ℝ) {k' ℓ' r' : ℝ}
    (hExt : IsL2Extractor M k' ℓ' r') {β L1 L2 : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hgap : (2 : ℝ) ^ (2 * L1 - L2) ≤ 1 / 2)
    (hL1_le : L1 + 1 ≤ ℓ') :
    1 - (∑ v : Fin W, weightMass (bpTruncDist bp M β L1 L2 r' m le_rfl v)) ≤
      (m : ℝ) * ((2 : ℝ) ^ (-k') + (2 : ℝ) ^ (2 * L1 - L2)) +
      ∑ i : Fin m, ∑ u : Fin W,
        @ite ℝ (IsSigVertex L1 (bpTruncDist bp M β L1 L2 r' i.val (Nat.le_of_lt i.isLt) u))
          (Classical.propDecidable _)
          (weightMass (bpTruncDist bp M β L1 L2 r' i.val (Nat.le_of_lt i.isLt) u)) 0 := by
  classical
  have hXpos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have hApos : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  have hM := hExt.1
  have hrec : ∀ (k : ℕ) (hk : k ≤ m),
      (∑ v : Fin W, weightMass (bpTruncDist bp M β L1 L2 r' k hk v)) ≤ 1 ∧
      1 - (∑ v : Fin W, weightMass (bpTruncDist bp M β L1 L2 r' k hk v)) ≤
        (k : ℝ) * ((2 : ℝ) ^ (-k') + (2 : ℝ) ^ (2 * L1 - L2)) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), ∑ u : Fin W,
          if IsSigVertex L1 (bpTruncDist bp M β L1 L2 r' i.val (Nat.le_of_lt i.isLt) u) then
            weightMass (bpTruncDist bp M β L1 L2 r' i.val (Nat.le_of_lt i.isLt) u)
          else 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      have htot : ∑ v : Fin W, weightMass (bpTruncDist bp M β L1 L2 r' 0 (Nat.zero_le m) v) =
        1 := by
        simp only [weightMass, bpTruncDist]
        have h1 : ∀ v : Fin W, ∑ _x : X, (if v = bp.init then 1 / (Fintype.card X : ℝ) else 0) =
            if v = bp.init then 1 else 0 := fun v => by
          by_cases hv : v = bp.init
          · simp only [hv, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
          · simp [hv]
        simp_rw [h1]; simp
      rw [htot]; simp
    | succ k ih =>
      intro hk
      rcases ih (Nat.le_of_succ_le hk) with ⟨htot_le, hloss_k⟩
      let Qk := bpTruncDist bp M β L1 L2 r' k (Nat.le_of_succ_le hk)
      let q' : Fin W → X → ℝ := fun v => trimState L1 L2 (Qk v)
      have hQk_nn : ∀ v x, 0 ≤ Qk v x := fun v x =>
        (bpTruncDist_nonneg_le_full bp M hM hβ0 hβ1 L1 L2 r' k (Nat.le_of_succ_le hk) v x).1
      -- Total mass at layer `k + 1` equals `∑ v, (fraction of good queries) * weightMass (q' v)`.
      have hnext_eq : ∑ w : Fin W, weightMass (bpTruncDist bp M β L1 L2 r' (k + 1) hk w) =
          ∑ v : Fin W,
            (((Finset.univ.filter fun a : A => ¬ IsBadQuery M r' (q' v) a).card : ℝ) /
              (Fintype.card A : ℝ)) * weightMass (q' v) := by
        simp only [weightMass, bpTruncDist]
        rw [Finset.sum_comm]
        have h1 : ∀ x : X, ∑ w : Fin W, ∑ v : Fin W, ∑ a : A, ∑ b : Bool,
              (@ite ℝ (¬ IsBadQuery M r' (q' v) a ∧ bp.step ⟨k, hk⟩ v a b = w)
                (Classical.propDecidable _)
                (q' v x * (1 / (Fintype.card A : ℝ) * noisyBitProb M β a x b)) 0) =
            ∑ v : Fin W, q' v x *
              (((Finset.univ.filter fun a : A => ¬ IsBadQuery M r' (q' v) a).card : ℝ) /
                (Fintype.card A : ℝ)) := fun x => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_comm]
          have ha : ∀ a : A, ∑ w : Fin W, ∑ b : Bool,
                (@ite ℝ (¬ IsBadQuery M r' (q' v) a ∧ bp.step ⟨k, hk⟩ v a b = w)
                  (Classical.propDecidable _)
                  (q' v x * (1 / (Fintype.card A : ℝ) * noisyBitProb M β a x b)) 0) =
              if ¬ IsBadQuery M r' (q' v) a then q' v x * (1 / (Fintype.card A : ℝ)) else 0 :=
                fun a => by
            rw [Finset.sum_comm]
            by_cases hbad : IsBadQuery M r' (q' v) a
            · simp [hbad]
            · conv_rhs => simp only [hbad, not_false_eq_true, ↓reduceIte]
              have hb : ∀ b : Bool, ∑ w : Fin W,
                  (@ite ℝ (¬ IsBadQuery M r' (q' v) a ∧ bp.step ⟨k, hk⟩ v a b = w)
                    (Classical.propDecidable _)
                    (q' v x * (1 / (Fintype.card A : ℝ) * noisyBitProb M β a x b)) 0) =
                  q' v x * (1 / (Fintype.card A : ℝ)) * noisyBitProb M β a x b := fun b => by
                have hite : ∀ w : Fin W,
                    (@ite ℝ (¬ IsBadQuery M r' (q' v) a ∧ bp.step ⟨k, hk⟩ v a b = w)
                      (Classical.propDecidable _)
                      (q' v x * (1 / (Fintype.card A : ℝ) * noisyBitProb M β a x b)) 0) =
                    if bp.step ⟨k, hk⟩ v a b = w then
                      q' v x * (1 / (Fintype.card A : ℝ) * noisyBitProb M β a x b) else 0 :=
                  fun w => by by_cases hs : bp.step ⟨k, hk⟩ v a b = w <;> simp [hbad, hs]
                simp_rw [hite]
                rw [Finset.sum_ite_eq]; simp [mul_assoc]
              calc ∑ b : Bool, ∑ w : Fin W,
                    (@ite ℝ (¬ IsBadQuery M r' (q' v) a ∧ bp.step ⟨k, hk⟩ v a b = w)
                      (Classical.propDecidable _)
                      (q' v x * (1 / (Fintype.card A : ℝ) * noisyBitProb M β a x b)) 0)
                  = ∑ b : Bool, (q' v x * (1 / (Fintype.card A : ℝ)) * noisyBitProb M β a x b) :=
                    Finset.sum_congr rfl fun b _ => hb b
                _ = q' v x * (1 / (Fintype.card A : ℝ)) := by
                    rw [← Finset.mul_sum, noisyBitProb_sum_bool, mul_one]
          simp_rw [ha, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
        refine (Finset.sum_congr rfl fun x _ => h1 x).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => by rw [← Finset.sum_mul]; ring
      -- Bound `∑_v weightMass (Qk v) - ∑_w weightMass (Q_{k+1} w)`.
      have hstep_drop : ∀ v : Fin W,
          weightMass (Qk v) -
            (((Finset.univ.filter fun a : A => ¬ IsBadQuery M r' (q' v) a).card : ℝ) /
              (Fintype.card A : ℝ)) * weightMass (q' v) ≤
            (if IsSigVertex L1 (Qk v) then weightMass (Qk v) else 0) +
              ((2 : ℝ) ^ (-k') + (2 : ℝ) ^ (2 * L1 - L2)) * weightMass (Qk v) := by
        intro v
        have hmq_nn : 0 ≤ weightMass (Qk v) := Finset.sum_nonneg fun x _ => hQk_nn v x
        by_cases hsig : IsSigVertex L1 (Qk v)
        · have h0 : q' v = 0 := funext fun x => by simp [q', trimState, hsig]
          have hm0 : weightMass (q' v) = 0 := by simp [h0]
          simp only [hsig, ↓reduceIte, hm0, mul_zero, sub_zero]
          have : 0 ≤ ((2 : ℝ) ^ (-k') + (2 : ℝ) ^ (2 * L1 - L2)) * weightMass (Qk v) := by
            positivity
          linarith
        · simp only [hsig, ↓reduceIte, zero_add]
          have htb := trimState_bounds (hQk_nn v) hgap
          have hmq'_nn : 0 ≤ weightMass (q' v) := Finset.sum_nonneg fun x _ => htb.1 x
          have hmq'_le : weightMass (q' v) ≤ weightMass (Qk v) :=
            Finset.sum_le_sum fun x _ => htb.2.1 x
          by_cases hmq'0 : weightMass (q' v) = 0
          · have hdrop := htb.2.2.1 hsig
            rw [hmq'0] at hdrop ⊢
            have hcoef : (1 / 2 : ℝ) ≤ 1 - (2 : ℝ) ^ (2 * L1 - L2) := by linarith
            have hhalf_le : (1 / 2 : ℝ) * weightMass (Qk v) ≤ 0 :=
              (mul_le_mul_of_nonneg_right hcoef hmq_nn).trans hdrop
            have hmq0 : weightMass (Qk v) = 0 := by linarith
            rw [hmq0]; norm_num
          · have hmq'_pos : 0 < weightMass (q' v) := lt_of_le_of_ne hmq'_nn (Ne.symm hmq'0)
            have hL2_q' : avgL2Norm (normLR (q' v)) / avgL1Norm (normLR (q' v)) ≤ (2 : ℝ) ^ ℓ' := by
              rw [avgL1Norm_normLR htb.1 hmq'_pos, div_one]
              calc avgL2Norm (normLR (q' v)) ≤ 2 * (2 : ℝ) ^ L1 := htb.2.2.2.2
                _ = (2 : ℝ) ^ (L1 + 1) := by rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
                _ ≤ (2 : ℝ) ^ ℓ' := Real.rpow_le_rpow_of_exponent_le (by norm_num) hL1_le
            have hbad_card : ((Finset.univ.filter fun a : A => IsBadQuery M r' (q' v) a).card : ℝ) ≤
                (2 : ℝ) ^ (-k') * (Fintype.card A : ℝ) := by
              have hL1 : avgL1Norm (normLR (q' v)) = 1 := avgL1Norm_normLR htb.1 hmq'_pos
              have h1 := hExt.2 (normLR (q' v)) (normLR_nonneg htb.1)
                (by rw [hL1]; norm_num) hL2_q'
              simp only [hL1, div_one] at h1
              exact h1
            have hgood_frac : 1 - (2 : ℝ) ^ (-k') ≤
                ((Finset.univ.filter fun a : A => ¬ IsBadQuery M r' (q' v) a).card : ℝ) /
                  (Fintype.card A : ℝ) := by
              have hpart : (Finset.univ.filter fun a : A => IsBadQuery M r' (q' v) a).card +
                  (Finset.univ.filter fun a : A => ¬ IsBadQuery M r' (q' v) a).card =
                    Fintype.card A := by
                simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset A))
                  (p := fun a => IsBadQuery M r' (q' v) a)
              have hcast : ((Finset.univ.filter fun a : A => IsBadQuery M r' (q' v) a).card : ℝ) +
                  ((Finset.univ.filter fun a : A => ¬ IsBadQuery M r' (q' v) a).card : ℝ) =
                  (Fintype.card A : ℝ) := by exact_mod_cast hpart
              rw [le_div_iff₀ hApos]; linarith
            have h1 : (1 - (2 : ℝ) ^ (-k')) * weightMass (q' v) ≤
                (((Finset.univ.filter fun a : A => ¬ IsBadQuery M r' (q' v) a).card : ℝ) /
                  (Fintype.card A : ℝ)) * weightMass (q' v) :=
              mul_le_mul_of_nonneg_right hgood_frac hmq'_pos.le
            have h2 := htb.2.2.1 hsig
            have h3 : (2 : ℝ) ^ (-k') * weightMass (q' v) ≤ (2 : ℝ) ^ (-k') * weightMass (Qk v) :=
              mul_le_mul_of_nonneg_left hmq'_le (by positivity)
            linarith
      have htot_next_le : ∑ w : Fin W, weightMass (bpTruncDist bp M β L1 L2 r' (k + 1) hk w) ≤
        1 := by
        rw [hnext_eq]
        calc _ ≤ ∑ v : Fin W, weightMass (Qk v) := by
              refine Finset.sum_le_sum fun v _ => ?_
              have htb := trimState_bounds (hQk_nn v) hgap
              have hfrac_le :
                  ((Finset.univ.filter fun a : A => ¬ IsBadQuery M r' (q' v) a).card : ℝ) /
                    (Fintype.card A : ℝ) ≤ 1 :=
                (div_le_one hApos).mpr (by exact_mod_cast Finset.card_filter_le _ _)
              calc _ ≤ 1 * weightMass (q' v) :=
                    mul_le_mul_of_nonneg_right hfrac_le (Finset.sum_nonneg fun x _ => htb.1 x)
                _ ≤ weightMass (Qk v) := by
                  rw [one_mul]; exact Finset.sum_le_sum fun x _ => htb.2.1 x
          _ ≤ 1 := htot_le
      refine ⟨htot_next_le, ?_⟩
      have hfilt : Finset.univ.filter (fun i : Fin m => i.val < k + 1) =
          insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin m => i.val < k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnot : (⟨k, hk⟩ : Fin m) ∉ Finset.univ.filter (fun i : Fin m => i.val < k) := by simp
      rw [hfilt, Finset.sum_insert hnot, hnext_eq]
      have hsum_drop := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hstep_drop v
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_drop
      have hmul_le : ((2 : ℝ) ^ (-k') + (2 : ℝ) ^ (2 * L1 - L2)) * ∑ v : Fin W, weightMass (Qk v) ≤
          (2 : ℝ) ^ (-k') + (2 : ℝ) ^ (2 * L1 - L2) := by
        calc _ ≤ ((2 : ℝ) ^ (-k') + (2 : ℝ) ^ (2 * L1 - L2)) * 1 :=
              mul_le_mul_of_nonneg_left htot_le (by positivity)
          _ = _ := mul_one _
      push_cast
      linarith
  have hfinal := (hrec m le_rfl).2
  have hall : Finset.univ.filter (fun i : Fin m => i.val < m) = Finset.univ := by ext i; simp
  rwa [hall] at hfinal


end Papers.arxiv_2409_07580
