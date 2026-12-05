module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Tom Gur, Siddhartha Jain, Jiawei
   Li, "Quantum Communication Advantage in TFNP", arXiv:2411.03296,
   https://arxiv.org/abs/2411.03296. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03296.DirectProductWalk
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# Rejection-Sampling Branch Evaluations and Stopped-Path Implications

This module evaluates the three branches (`none`, Alice steep, Bob steep) of `attemptStep` over
`attemptRestPMF` and proves the stopped-path implications for coin-guided walks, supporting
`attempt_prob_some_eq` in the proof of the communication direct product theorem
(`thm: direct product`, [BRWY13], `main.tex:1011-1016`) in *Quantum Communication Advantage in TFNP*
(`arXiv:2411.03296`).

## Main results

* `Papers.arxiv_2411_03296.attempt_branch_none_eq`,
  `Papers.arxiv_2411_03296.attempt_branch_steepA_eq`,
  `Papers.arxiv_2411_03296.attempt_branch_steepB_eq`: exact per-branch acceptance probabilities.
* `Papers.arxiv_2411_03296.coins_none_imp_stoppedPath`,
  `Papers.arxiv_2411_03296.coins_steepA_imp_stoppedPath`,
  `Papers.arxiv_2411_03296.coins_steepB_imp_stoppedPath`: stopped-path extraction from coin walks.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03296

open Finset
open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

section DirectProductAttemptBranches

variable {X Y : Type*} [Fintype X] [Fintype Y]

omit [Fintype X] [Fintype Y] in
theorem walkCoinsBits_length {Z : Type*} {q : Protocol X Y Z} (coins : ProtocolNode q → Bool)
    (v : ProtocolNode q) (r : ℕ) : (walkCoinsBits coins v r).length = r := by
  induction r with
  | zero => simp
  | succ r ih => simp [ih]

omit [Fintype X] [Fintype Y] in
theorem walkCoinsBits_take {Z : Type*} {q : Protocol X Y Z} (coins : ProtocolNode q → Bool)
    (v : ProtocolNode q) {s m : ℕ} (hsm : s ≤ m) :
    (walkCoinsBits coins v m).take s = walkCoinsBits coins v s := by
  induction m with
  | zero => simp [Nat.le_zero.mp hsm]
  | succ m ihm =>
    by_cases h : s = m + 1
    · subst h; rw [List.take_of_length_le (walkCoinsBits_length coins v _).le]
    · rw [walkCoinsBits_succ, List.take_append_of_le_length
        (by rw [walkCoinsBits_length]; omega)]
      exact ihm (by omega)

private abbrev accIdxPMF (L : ℕ) : PMF (∀ k : Fin L, Fin (2 ^ (k.1 + 1))) :=
  PMF.pi fun k => PMF.uniformOfFintype (Fin (2 ^ (k.1 + 1)))

private abbrev accRegAPMF {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ) (y₀ : Y) :
    PMF (ProtocolNode p × ProtocolNode p × X → Bool) :=
  PMF.pi fun q => pBiasedBit (regAccProbA D j ε K_max L y₀ q.1 q.2.1 q.2.2)
    (regAccProbA_le_one D j ε K_max L y₀ q.1 q.2.1 q.2.2)

private abbrev accRegBPMF {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ) (x₀ : X) :
    PMF (ProtocolNode p × ProtocolNode p × Y → Bool) :=
  PMF.pi fun q => pBiasedBit (regAccProbB D j ε K_max L x₀ q.1 q.2.1 q.2.2)
    (regAccProbB_le_one D j ε K_max L x₀ q.1 q.2.1 q.2.2)

private abbrev accSteepAPMF {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ) (y₀ : Y) :
    PMF (ProtocolNode p × ProtocolNode p × Fin L × X → Bool) :=
  PMF.pi fun q =>
    pBiasedBit (steepAccProbA D j ε K_max L y₀ q.1 q.2.1 q.2.2.1 q.2.2.2)
      (steepAccProbA_le_one D j ε K_max L y₀ q.1 q.2.1 q.2.2.1 q.2.2.2)

private abbrev accSteepBPMF {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ) (x₀ : X) :
    PMF (ProtocolNode p × ProtocolNode p × Fin L × Y → Bool) :=
  PMF.pi fun q =>
    pBiasedBit (steepAccProbB D j ε K_max L x₀ q.1 q.2.1 q.2.2.1 q.2.2.2)
      (steepAccProbB_le_one D j ε K_max L x₀ q.1 q.2.1 q.2.2.1 q.2.2.2)

private lemma attemptRestPMF_map_apply_eq {n : ℕ} {O : Type*}
    {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x₀ : X) (y₀ : Y) {γ : Type*}
    (f : (ProtocolNode p → Bool) × (∀ k : Fin L, Fin (2 ^ (k.1 + 1))) ×
      (ProtocolNode p × ProtocolNode p × X → Bool) ×
      (ProtocolNode p × ProtocolNode p × Y → Bool) ×
      (ProtocolNode p × ProtocolNode p × Fin L × X → Bool) ×
      (ProtocolNode p × ProtocolNode p × Fin L × Y → Bool) → γ) (c : γ) :
    ((attemptRestPMF D j ε K_max L x₀ y₀).map f) c =
      ∑ coins : ProtocolNode p → Bool, PMF.pi (ProtocolNode.refBit D) coins *
        ((pairProdDist (accIdxPMF L)
          (pairProdDist (accRegAPMF D j ε K_max L y₀)
            (pairProdDist (accRegBPMF D j ε K_max L x₀)
              (pairProdDist (accSteepAPMF D j ε K_max L y₀)
                (accSteepBPMF D j ε K_max L x₀))))).map
          fun rest => f (coins, rest)) c := by
  rw [attemptRestPMF_eq, pairProdDist_map_apply_eq]

private lemma pi_uniform_fin_apply_eq {L : ℕ} (k : Fin L) (m : Fin (2 ^ (k.1 + 1))) :
    ∑ idx : ∀ k' : Fin L, Fin (2 ^ (k'.1 + 1)),
      (if idx k = m then accIdxPMF L idx else 0) = ((2 ^ (k.1 + 1) : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  have hmap := Cslib.Probability.PMF.pi_map_eval
    (fun k' : Fin L => PMF.uniformOfFintype (Fin (2 ^ (k'.1 + 1)))) k
  have hval := congrArg (fun (P : PMF (Fin (2 ^ (k.1 + 1)))) => P m) hmap
  rw [PMF.map_apply, tsum_fintype, Cslib.Probability.PMF.uniformOfFintype_apply,
    Fintype.card_fin] at hval
  rw [← hval]
  refine Finset.sum_congr rfl fun idx _ => ?_
  by_cases h : idx k = m
  · simp [accIdxPMF, h]
  · simp [h, Ne.symm h]

private lemma pi_bool_true {α : Type*} [Fintype α] [DecidableEq α]
    (q : α → PMF Bool) (a : α) (inst : ∀ f : α → Bool, Decidable (f a = true)) :
    (∑ f : α → Bool, @ite _ (f a = true) (inst f) (PMF.pi q f) 0) = q a true := by
  have h := pi_prob_agree_on q {a} (fun _ => true)
  have hcongr : (∑ f : α → Bool, @ite _ (f a = true) (inst f) (PMF.pi q f) 0) =
      ∑ f : α → Bool, if f a = true then PMF.pi q f else 0 :=
    Finset.sum_congr rfl fun f _ => by by_cases hf : f a = true <;> simp [hf]
  rw [hcongr]
  simpa using h

theorem attempt_branch_none_eq {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x₀ : X) (y₀ : Y) (x : X) (y : Y) (v w : ProtocolNode p) :
    ((attemptRestPMF D j ε K_max L x₀ y₀).map
        fun rest => attemptStep D j ε K_max L x₀ y₀ (none, rest) v x y) (some w) =
      (∑ coins : ProtocolNode p → Bool,
        let dA := firstStop (fun t =>
          BlockState.stoppedA (walkCoins coins v t)
            (walkCoinsState D j ε K_max L x y₀ coins v t)) 0 p.depth
        let dB := firstStop (fun t =>
          BlockState.stoppedB (walkCoins coins v t)
            (walkCoinsState D j ε K_max L x₀ y coins v t)) 0 p.depth
        let d := min dA dB
        if walkCoins coins v d = w ∧
            (walkCoinsState D j ε K_max L x y₀ coins v d).steepA = false ∧
            (walkCoinsState D j ε K_max L x₀ y coins v d).steepB = false then
          PMF.pi (ProtocolNode.refBit D) coins
        else 0) *
      (ENNReal.ofReal (regAccProbA D j ε K_max L y₀ v w x) *
        ENNReal.ofReal (regAccProbB D j ε K_max L x₀ v w y)) := by
  classical
  rw [attemptRestPMF_map_apply_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun coins _ => ?_
  dsimp only
  set dA := firstStop (fun t =>
    BlockState.stoppedA (walkCoins coins v t)
      (walkCoinsState D j ε K_max L x y₀ coins v t)) 0 p.depth
  set dB := firstStop (fun t =>
    BlockState.stoppedB (walkCoins coins v t)
      (walkCoinsState D j ε K_max L x₀ y coins v t)) 0 p.depth
  set d := min dA dB
  set w0 := walkCoins coins v d
  set stA0 := walkCoinsState D j ε K_max L x y₀ coins v d
  set stB0 := walkCoinsState D j ε K_max L x₀ y coins v d
  by_cases hgood : w0 = w ∧ stA0.steepA = false ∧ stB0.steepB = false
  · rcases hgood with ⟨hw0, hsA, hsB⟩
    simp only [hw0, hsA, hsB, and_self, ↓reduceIte]
    congr 1
    -- Integrate over `accIdxPMF`, `accRegAPMF`, `accRegBPMF`, `accSteepAPMF`, `accSteepBPMF`:
    rw [pairProdDist_map_apply_eq]
    have hinner : ∀ idx, ((pairProdDist (accRegAPMF D j ε K_max L y₀)
        (pairProdDist (accRegBPMF D j ε K_max L x₀)
          (pairProdDist (accSteepAPMF D j ε K_max L y₀)
            (accSteepBPMF D j ε K_max L x₀)))).map
        fun r => attemptStep D j ε K_max L x₀ y₀ (none, coins, idx, r) v x y) (some w) =
        ENNReal.ofReal (regAccProbA D j ε K_max L y₀ v w x) *
          ENNReal.ofReal (regAccProbB D j ε K_max L x₀ v w y) := fun idx => by
      rw [pairProdDist_map_apply_eq]
      have hB : ∀ accA, ((pairProdDist (accRegBPMF D j ε K_max L x₀)
          (pairProdDist (accSteepAPMF D j ε K_max L y₀)
            (accSteepBPMF D j ε K_max L x₀))).map
          fun r => attemptStep D j ε K_max L x₀ y₀ (none, coins, idx, accA, r) v x y) (some w) =
          if accA (v, w, x) = true then
            ENNReal.ofReal (regAccProbB D j ε K_max L x₀ v w y) else 0 := fun accA => by
        rw [pairProdDist_map_apply_eq]
        have hS : ∀ accB, ((pairProdDist (accSteepAPMF D j ε K_max L y₀)
            (accSteepBPMF D j ε K_max L x₀)).map
            fun r => attemptStep D j ε K_max L x₀ y₀ (none, coins, idx, accA, accB, r) v x y)
            (some w) =
            if accA (v, w, x) = true ∧ accB (v, w, y) = true then 1 else 0 := fun accB => by
          rw [PMF.map_apply]
          have hconst : ∀ r, (some w =
              attemptStep D j ε K_max L x₀ y₀ (none, coins, idx, accA, accB, r) v x y) ↔
              (accA (v, w, x) = true ∧ accB (v, w, y) = true) := fun r => by
            rcases r with ⟨accSA, accSB⟩
            rw [attemptStep_none]; dsimp only
            change (some w = if (!stA0.steepA && accA (v, w0, x)) &&
                (!stB0.steepB && accB (v, w0, y)) then some w0 else none) ↔ _
            rw [hw0, hsA, hsB]
            simp only [Bool.not_false, Bool.true_and]
            cases accA (v, w, x) <;> cases accB (v, w, y) <;> simp
          simp_rw [hconst]
          split_ifs
          · exact PMF.tsum_coe _
          · simp
        simp_rw [hS]
        by_cases hA : accA (v, w, x) = true
        · simp only [hA, true_and, ↓reduceIte, mul_ite, mul_one, mul_zero]
          exact (pi_bool_true _ _ _).trans (by simp [pBiasedBit_apply])
        · simp [hA]
      simp_rw [hB, mul_ite, mul_zero]
      have hpull : ∑ accA, (if accA (v, w, x) = true then
          accRegAPMF D j ε K_max L y₀ accA *
            ENNReal.ofReal (regAccProbB D j ε K_max L x₀ v w y) else 0) =
          (∑ accA, if accA (v, w, x) = true then accRegAPMF D j ε K_max L y₀ accA else 0) *
            ENNReal.ofReal (regAccProbB D j ε K_max L x₀ v w y) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
      rw [hpull]
      congr 1
      exact (pi_bool_true _ _ _).trans (by simp [pBiasedBit_apply])
    simp_rw [hinner, ← Finset.sum_mul]
    have hsum1 : ∑ idx, accIdxPMF L idx = 1 :=
      (tsum_fintype _).symm.trans (PMF.tsum_coe (accIdxPMF L))
    rw [hsum1, one_mul]
  · simp only [hgood, ↓reduceIte, zero_mul]
    have hzero : ∀ rest,
        attemptStep D j ε K_max L x₀ y₀ (none, coins, rest) v x y ≠ some w := fun rest hEq => by
      rcases rest with ⟨idx, accA, accB, accSA, accSB⟩
      rw [attemptStep_none] at hEq; dsimp only at hEq
      change (if (!stA0.steepA && accA (v, w0, x)) &&
          (!stB0.steepB && accB (v, w0, y)) then some w0 else none) = some w at hEq
      split_ifs at hEq with hcond
      · have hwEq : w0 = w := Option.some.inj hEq
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        exact hgood ⟨hwEq, hcond.1.1, hcond.2.1⟩
    have hmap0 : ((pairProdDist (accIdxPMF L) (pairProdDist (accRegAPMF D j ε K_max L y₀)
        (pairProdDist (accRegBPMF D j ε K_max L x₀)
          (pairProdDist (accSteepAPMF D j ε K_max L y₀)
            (accSteepBPMF D j ε K_max L x₀))))).map
        fun rest => attemptStep D j ε K_max L x₀ y₀ (none, coins, rest) v x y) (some w) = 0 := by
      rw [PMF.map_apply, tsum_fintype]
      exact Finset.sum_eq_zero fun rest _ => by simp [(hzero rest).symm]
    rw [hmap0, mul_zero]

theorem attempt_branch_steepA_eq {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x₀ : X) (y₀ : Y) (x : X) (y : Y) (v w : ProtocolNode p) (k : Fin L) :
    ((attemptRestPMF D j ε K_max L x₀ y₀).map fun rest =>
      attemptStep D j ε K_max L x₀ y₀ (some (false, k), rest) v x y) (some w) =
    ∑ u : ProtocolNode p,
      match steepBit L (ProtocolNode.bitA D j ε K_max x u) (ProtocolNode.refBit D u) with
      | some (bStar, k') =>
          if k' = k ∧ !u.isBobNode ∧ ProtocolNode.stepChild u bStar = w then
            (∑ coins : ProtocolNode p → Bool,
              let dA := firstStop (fun t =>
                let u' := walkCoins coins v t
                let st' := walkCoinsState D j ε K_max L x y₀ coins v t
                BlockState.stoppedA u' st' ||
                  aliceSteepTrig D j ε K_max L k
                    ((finalState D j ε K_max L x y₀ v (BlockState.init L) u).cA k)
                    x u' st') 0 p.depth
              let dB := firstStop (fun t =>
                BlockState.stoppedB (walkCoins coins v t)
                  (walkCoinsState D j ε K_max L x₀ y coins v t)) 0 p.depth
              if walkCoins coins v dA = u ∧ dA < dB ∧
                  BlockState.stoppedA u (walkCoinsState D j ε K_max L x y₀ coins v dA) = false ∧
                  (walkCoinsState D j ε K_max L x y₀ coins v dA).cA k =
                    (finalState D j ε K_max L x y₀ v (BlockState.init L) u).cA k ∧
                  (finalState D j ε K_max L x y₀ v (BlockState.init L) u).cA k < 2 ^ (k.1 + 1) then
                PMF.pi (ProtocolNode.refBit D) coins
              else 0) *
            (((2 ^ (k.1 + 1) : ℕ) : ℝ≥0∞)⁻¹ *
              (ENNReal.ofReal (steepAccProbA D j ε K_max L y₀ v u k x) *
                ENNReal.ofReal (regAccProbB D j ε K_max L x₀ v u y)))
          else 0
      | none => 0 := by
  classical
  rw [attemptRestPMF_map_apply_eq]
  -- Rewrite the inner `accIdxPMF × ...` integral for each `coins`.
  have hper_coins : ∀ coins : ProtocolNode p → Bool,
      ((pairProdDist (accIdxPMF L) (pairProdDist (accRegAPMF D j ε K_max L y₀)
          (pairProdDist (accRegBPMF D j ε K_max L x₀)
            (pairProdDist (accSteepAPMF D j ε K_max L y₀)
              (accSteepBPMF D j ε K_max L x₀))))).map
        fun rest => attemptStep D j ε K_max L x₀ y₀ (some (false, k), coins,
          rest) v x y) (some w) =
      ∑ u : ProtocolNode p,
        match steepBit L (ProtocolNode.bitA D j ε K_max x u) (ProtocolNode.refBit D u) with
        | some (bStar, k') =>
            if k' = k ∧ !u.isBobNode ∧ ProtocolNode.stepChild u bStar = w then
              let dA := firstStop (fun t =>
                let u' := walkCoins coins v t
                let st' := walkCoinsState D j ε K_max L x y₀ coins v t
                BlockState.stoppedA u' st' ||
                  aliceSteepTrig D j ε K_max L k
                    ((finalState D j ε K_max L x y₀ v (BlockState.init L) u).cA k)
                    x u' st') 0 p.depth
              let dB := firstStop (fun t =>
                BlockState.stoppedB (walkCoins coins v t)
                  (walkCoinsState D j ε K_max L x₀ y coins v t)) 0 p.depth
              if walkCoins coins v dA = u ∧ dA < dB ∧
                  BlockState.stoppedA u (walkCoinsState D j ε K_max L x y₀ coins v dA) = false ∧
                  (walkCoinsState D j ε K_max L x y₀ coins v dA).cA k =
                    (finalState D j ε K_max L x y₀ v (BlockState.init L) u).cA k ∧
                  (finalState D j ε K_max L x y₀ v (BlockState.init L) u).cA k < 2 ^ (k.1 +
                    1) then
                ((2 ^ (k.1 + 1) : ℕ) : ℝ≥0∞)⁻¹ *
                  (ENNReal.ofReal (steepAccProbA D j ε K_max L y₀ v u k x) *
                    ENNReal.ofReal (regAccProbB D j ε K_max L x₀ v u y))
              else 0
            else 0
        | none => 0 := by
    intro coins
    rw [pairProdDist_map_apply_eq]
    -- For fixed `(coins, idx)`, integrate over `(accRegA, accRegB, accSteepA, accSteepB)`.
    have hper_idx : ∀ idx : ∀ k' : Fin L, Fin (2 ^ (k'.1 + 1)),
        ((pairProdDist (accRegAPMF D j ε K_max L y₀)
          (pairProdDist (accRegBPMF D j ε K_max L x₀)
            (pairProdDist (accSteepAPMF D j ε K_max L y₀)
              (accSteepBPMF D j ε K_max L x₀)))).map
          fun r => attemptStep D j ε K_max L x₀ y₀ (some (false, k), coins, idx, r) v x y)
          (some w) =
        let dA := firstStop (fun t =>
          let u' := walkCoins coins v t
          let st' := walkCoinsState D j ε K_max L x y₀ coins v t
          BlockState.stoppedA u' st' || aliceSteepTrig D j ε K_max L k (idx k).1 x u' st') 0 p.depth
        let dB := firstStop (fun t =>
          BlockState.stoppedB (walkCoins coins v t)
            (walkCoinsState D j ε K_max L x₀ y coins v t)) 0 p.depth
        let uA := walkCoins coins v dA
        let stA := walkCoinsState D j ε K_max L x y₀ coins v dA
        match steepBit L (ProtocolNode.bitA D j ε K_max x uA) (ProtocolNode.refBit D uA) with
        | some (bStar, k') =>
            if k' = k ∧ !uA.isBobNode ∧ ProtocolNode.stepChild uA bStar = w ∧
                dA < dB ∧ BlockState.stoppedA uA stA = false ∧ stA.cA k = (idx k).1 then
              ENNReal.ofReal (steepAccProbA D j ε K_max L y₀ v uA k x) *
                ENNReal.ofReal (regAccProbB D j ε K_max L x₀ v uA y)
            else 0
        | none => 0 := by
      intro idx
      dsimp only
      set dA := firstStop (fun t =>
        let u' := walkCoins coins v t
        let st' := walkCoinsState D j ε K_max L x y₀ coins v t
        BlockState.stoppedA u' st' || aliceSteepTrig D j ε K_max L k (idx k).1 x u' st') 0 p.depth
      set dB := firstStop (fun t =>
        BlockState.stoppedB (walkCoins coins v t)
          (walkCoinsState D j ε K_max L x₀ y coins v t)) 0 p.depth
      set uA := walkCoins coins v dA
      set stA := walkCoinsState D j ε K_max L x y₀ coins v dA
      cases hsb : steepBit L (ProtocolNode.bitA D j ε K_max x uA) (ProtocolNode.refBit D uA) with
      | none =>
        have h0 : ∀ r, attemptStep D j ε K_max L x₀ y₀ (some (false, k), coins, idx, r) v x y ≠
            some w := fun r => by
          rcases r with ⟨accA, accB, accSA, accSB⟩
          rw [attemptStep_some_false]; dsimp only
          have htr : aliceSteepTrig D j ε K_max L k (idx k).1 x uA stA = false := by
            simp [aliceSteepTrig_eq, hsb]
          change (if (!BlockState.stoppedA uA stA &&
              aliceSteepTrig D j ε K_max L k (idx k).1 x uA stA && accSA (v, uA, k, x)) &&
              (decide (dA < dB) && accB (v, uA, y)) then _ else none) ≠ some w
          simp [htr]
        rw [PMF.map_apply, tsum_fintype]
        exact Finset.sum_eq_zero fun r _ => by simp [(h0 r).symm]
      | some bk =>
        rcases bk with ⟨bStar, k'⟩
        by_cases hcond : k' = k ∧ !uA.isBobNode ∧ ProtocolNode.stepChild uA bStar = w ∧
            dA < dB ∧ BlockState.stoppedA uA stA = false ∧ stA.cA k = (idx k).1
        · rcases hcond with ⟨hk', hnotB, hw_eq, hdlt, hnstA, hcnt⟩
          simp only [hk', hnotB, hw_eq, hdlt, hnstA, hcnt, and_self, ↓reduceIte]
          rw [pairProdDist_map_apply_eq]
          have hA_indep : ∀ accA, ((pairProdDist (accRegBPMF D j ε K_max L x₀)
              (pairProdDist (accSteepAPMF D j ε K_max L y₀)
                (accSteepBPMF D j ε K_max L x₀))).map
              fun r => attemptStep D j ε K_max L x₀ y₀ (some (false, k), coins, idx, accA,
                r) v x y)
              (some w) =
              ENNReal.ofReal (steepAccProbA D j ε K_max L y₀ v uA k x) *
                ENNReal.ofReal (regAccProbB D j ε K_max L x₀ v uA y) := fun accA => by
            rw [pairProdDist_map_apply_eq]
            have hB : ∀ accB, ((pairProdDist (accSteepAPMF D j ε K_max L y₀)
                (accSteepBPMF D j ε K_max L x₀)).map
                fun r => attemptStep D j ε K_max L x₀ y₀
                  (some (false, k), coins, idx, accA, accB, r) v x y) (some w) =
                if accB (v, uA, y) = true then
                  ENNReal.ofReal (steepAccProbA D j ε K_max L y₀ v uA k x) else 0 :=
                    fun accB => by
              rw [pairProdDist_map_apply_eq]
              have hSA : ∀ accSA, ((accSteepBPMF D j ε K_max L x₀).map fun accSB =>
                  attemptStep D j ε K_max L x₀ y₀
                    (some (false, k), coins, idx, accA, accB, accSA, accSB) v x y) (some w) =
                  if accSA (v, uA, k, x) = true ∧ accB (v, uA, y) = true then 1 else 0 :=
                fun accSA => by
                  rw [PMF.map_apply]
                  have hiff : ∀ accSB, (some w = attemptStep D j ε K_max L x₀ y₀
                      (some (false, k), coins, idx, accA, accB, accSA, accSB) v x y) ↔
                      (accSA (v, uA, k, x) = true ∧ accB (v, uA, y) = true) := fun accSB => by
                    rw [attemptStep_some_false]; dsimp only
                    have htr : aliceSteepTrig D j ε K_max L k (idx k).1 x uA stA = true := by
                      simp [aliceSteepTrig_eq, hsb, hk', hnotB, hcnt]
                    change (some w = if (!BlockState.stoppedA uA stA &&
                        aliceSteepTrig D j ε K_max L k (idx k).1 x uA stA &&
                        accSA (v, uA, k, x)) && (decide (dA < dB) && accB (v, uA, y)) then
                        some (ProtocolNode.stepChild uA (match steepBit L
                          (ProtocolNode.bitA D j ε K_max x uA) (ProtocolNode.refBit D uA) with
                          | some (b, _) => b | none => false)) else none) ↔ _
                    rw [htr, hnstA, hsb, hw_eq]
                    simp only [hdlt, decide_true, Bool.not_false, Bool.true_and]
                    cases accSA (v, uA, k, x) <;> cases accB (v, uA, y) <;> simp
                  simp_rw [hiff]; split_ifs
                  · exact PMF.tsum_coe _
                  · simp
              simp_rw [hSA]
              by_cases hBtrue : accB (v, uA, y) = true
              · simp only [hBtrue, and_true, ↓reduceIte, mul_ite, mul_one, mul_zero]
                exact (pi_bool_true _ _ _).trans (by simp [pBiasedBit_apply])
              · simp [hBtrue]
            simp_rw [hB, mul_ite, mul_zero]
            have hpull : ∑ accB, (if accB (v, uA, y) = true then
                accRegBPMF D j ε K_max L x₀ accB *
                  ENNReal.ofReal (steepAccProbA D j ε K_max L y₀ v uA k x) else 0) =
                (∑ accB, if accB (v, uA, y) = true then accRegBPMF D j ε K_max L x₀ accB else 0) *
                  ENNReal.ofReal (steepAccProbA D j ε K_max L y₀ v uA k x) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
            rw [hpull]
            rw [mul_comm]
            congr 1
            exact (pi_bool_true _ _ _).trans (by simp [pBiasedBit_apply])
          simp_rw [hA_indep, ← Finset.sum_mul]
          have hsum1 : ∑ accA, accRegAPMF (p := p) D j ε K_max L y₀ accA = 1 :=
            (tsum_fintype _).symm.trans (PMF.tsum_coe _)
          rw [hsum1, one_mul]
        · simp only [hcond, ↓reduceIte]
          have h0 : ∀ r, attemptStep D j ε K_max L x₀ y₀ (some (false, k), coins, idx, r) v x y ≠
              some w := fun r hEq => by
            rcases r with ⟨accA, accB, accSA, accSB⟩
            rw [attemptStep_some_false] at hEq; dsimp only at hEq
            change (if (!BlockState.stoppedA uA stA &&
                aliceSteepTrig D j ε K_max L k (idx k).1 x uA stA && accSA (v, uA, k, x)) &&
                (decide (dA < dB) && accB (v, uA, y)) then
                some (ProtocolNode.stepChild uA (match steepBit L
                  (ProtocolNode.bitA D j ε K_max x uA) (ProtocolNode.refBit D uA) with
                  | some (b, _) => b | none => false)) else none) = some w at hEq
            rw [hsb] at hEq
            split_ifs at hEq with hc
            · have hwEq : ProtocolNode.stepChild uA bStar = w := Option.some.inj hEq
              simp only [aliceSteepTrig_eq, hsb, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
                decide_eq_true_eq] at hc
              exact hcond ⟨hc.1.1.2.2.1, by simp [hc.1.1.2.1], hwEq, hc.2.1, hc.1.1.1,
                hc.1.1.2.2.2⟩
          rw [PMF.map_apply, tsum_fintype]
          exact Finset.sum_eq_zero fun r _ => by simp [(h0 r).symm]
    simp_rw [hper_idx]
    -- Swap sum over `idx` with sum over `u : ProtocolNode p`: for each `idx` at most ONE `u`
    -- matches
    -- `walkCoins coins v dA = u`, and when `u` matches, `stA = finalState ... u` and `idx k` is
    -- uniquely
    -- determined by `stA.cA k`!
    have hsplit_u : ∀ idx : ∀ k' : Fin L, Fin (2 ^ (k'.1 + 1)),
        (let dA := firstStop (fun t =>
          let u' := walkCoins coins v t
          let st' := walkCoinsState D j ε K_max L x y₀ coins v t
          BlockState.stoppedA u' st' || aliceSteepTrig D j ε K_max L k (idx k).1 x u' st') 0 p.depth
         let dB := firstStop (fun t =>
          BlockState.stoppedB (walkCoins coins v t)
            (walkCoinsState D j ε K_max L x₀ y coins v t)) 0 p.depth
         let uA := walkCoins coins v dA
         let stA := walkCoinsState D j ε K_max L x y₀ coins v dA
         match steepBit L (ProtocolNode.bitA D j ε K_max x uA) (ProtocolNode.refBit D uA) with
         | some (bStar, k') =>
             if k' = k ∧ !uA.isBobNode ∧ ProtocolNode.stepChild uA bStar = w ∧
                 dA < dB ∧ BlockState.stoppedA uA stA = false ∧ stA.cA k = (idx k).1 then
               ENNReal.ofReal (steepAccProbA D j ε K_max L y₀ v uA k x) *
                 ENNReal.ofReal (regAccProbB D j ε K_max L x₀ v uA y)
             else 0
         | none => 0) =
        ∑ u : ProtocolNode p,
          match steepBit L (ProtocolNode.bitA D j ε K_max x u) (ProtocolNode.refBit D u) with
          | some (bStar, k') =>
              if k' = k ∧ !u.isBobNode ∧ ProtocolNode.stepChild u bStar = w then
                let dA := firstStop (fun t =>
                  let u' := walkCoins coins v t
                  let st' := walkCoinsState D j ε K_max L x y₀ coins v t
                  BlockState.stoppedA u' st' ||
                    aliceSteepTrig D j ε K_max L k
                      ((finalState D j ε K_max L x y₀ v (BlockState.init L) u).cA
                      k) x u' st') 0 p.depth
                let dB := firstStop (fun t =>
                  BlockState.stoppedB (walkCoins coins v t)
                    (walkCoinsState D j ε K_max L x₀ y coins v t)) 0 p.depth
                if walkCoins coins v dA = u ∧ dA < dB ∧
                    BlockState.stoppedA u (walkCoinsState D j ε K_max L x y₀ coins v dA) = false ∧
                    (walkCoinsState D j ε K_max L x y₀ coins v dA).cA k =
                      (finalState D j ε K_max L x y₀ v (BlockState.init L) u).cA k ∧
                    (idx k).1 = (finalState D j ε K_max L x y₀ v (BlockState.init L) u).cA k then
                  ENNReal.ofReal (steepAccProbA D j ε K_max L y₀ v u k x) *
                    ENNReal.ofReal (regAccProbB D j ε K_max L x₀ v u y)
                else 0
              else 0
          | none => 0 := by
      intro idx
      dsimp only
      set dA_i := firstStop (fun t =>
        let u' := walkCoins coins v t
        let st' := walkCoinsState D j ε K_max L x y₀ coins v t
        BlockState.stoppedA u' st' || aliceSteepTrig D j ε K_max L k (idx k).1 x u' st') 0 p.depth
      set dB := firstStop (fun t =>
        BlockState.stoppedB (walkCoins coins v t)
          (walkCoinsState D j ε K_max L x₀ y coins v t)) 0 p.depth
      set uA := walkCoins coins v dA_i
      set stA := walkCoinsState D j ε K_max L x y₀ coins v dA_i
      have hstA_fin_of : ∀ (t : ℕ),
          (∀ s < t, (walkCoins coins v s).isLeaf = false) →
          walkCoinsState D j ε K_max L x y₀ coins v t =
            finalState D j ε K_max L x y₀ v (BlockState.init L) (walkCoins coins v t) := by
        intro t hnl_t
        rw [walkCoinsState_eq, finalState_eq]
        have hpb : pathBitsFrom v (walkCoins coins v t) = some (walkCoinsBits coins v t) := by
          rw [← walkPath_walkCoinsBits]
          refine pathBitsFrom_walkPath_of_nonleaf _ v fun s hs => ?_
          have hs' : s < t := by rwa [walkCoinsBits_length] at hs
          rw [walkCoinsBits_take coins v hs'.le, walkPath_walkCoinsBits]
          exact hnl_t s hs'
        rw [hpb]
      rw [Finset.sum_eq_single uA]
      · cases hsb : steepBit L (ProtocolNode.bitA D j ε K_max x uA)
            (ProtocolNode.refBit D uA) with
        | none => rfl
        | some bk =>
          rcases bk with ⟨bStar, k'⟩
          dsimp only
          by_cases h1 : k' = k ∧ !uA.isBobNode ∧ ProtocolNode.stepChild uA bStar = w
          · simp only [h1, and_self, ↓reduceIte, true_and]
            by_cases h2 : dA_i < dB ∧ BlockState.stoppedA uA stA = false ∧ stA.cA k = (idx k).1
            · rcases h2 with ⟨hdlt, hnstA, hcnt⟩
              -- Every `s < dA_i` is not stoppedA, hence non-leaf!
              have hnl_dA : ∀ s < dA_i, (walkCoins coins v s).isLeaf = false := fun s hs => by
                have hspec := firstStop_spec (fun t =>
                  let u' := walkCoins coins v t
                  let st' := walkCoinsState D j ε K_max L x y₀ coins v t
                  BlockState.stoppedA u' st' ||
                    aliceSteepTrig D j ε K_max L k (idx k).1 x u' st') 0 p.depth
                  ⟨p.depth, Nat.zero_le _, by omega, by
                    have hl := walkCoins_isLeaf_of_ge coins p.depth v
                      (ProtocolNode.remDepth_le_depth v)
                    simp [BlockState.stoppedA_eq, hl]⟩
                have h0 := hspec.2 s (Nat.zero_le _) hs
                simp only [Bool.or_eq_false_iff] at h0
                by_contra hlf
                have hlfT : (walkCoins coins v s).isLeaf = true :=
                  Bool.eq_true_of_not_eq_false hlf
                have : BlockState.stoppedA (walkCoins coins v s)
                    (walkCoinsState D j ε K_max L x y₀ coins v s) = true := by
                  simp [BlockState.stoppedA_eq, hlfT]
                rw [this] at h0; cases h0.1
              have hfin : stA = finalState D j ε K_max L x y₀ v (BlockState.init L) uA :=
                hstA_fin_of dA_i hnl_dA
              have hcnt' : (finalState D j ε K_max L x y₀ v (BlockState.init L) uA).cA k =
                (idx k).1 := by
                rw [← hfin, hcnt]
              simp only [hcnt', hdlt, hnstA, hcnt, and_self, ↓reduceIte]
              split_ifs with h'
              · rfl
              · exact absurd ⟨rfl, hdlt, hnstA, hcnt, trivial⟩ h'
            · simp only [h2, ↓reduceIte]
              split_ifs with h3
              · exfalso
                rcases h3 with ⟨huEq, hdlt3, hnst3, hcnt3, hidx3⟩
                have hsame : firstStop (fun t =>
                    let u' := walkCoins coins v t
                    let st' := walkCoinsState D j ε K_max L x y₀ coins v t
                    BlockState.stoppedA u' st' ||
                      aliceSteepTrig D j ε K_max L k
                        ((finalState D j ε K_max L x y₀ v (BlockState.init L) uA).cA k) x u' st')
                    0 p.depth = dA_i := by
                  simp [dA_i, hidx3]
                rw [hsame] at hdlt3 hnst3 hcnt3
                exact h2 ⟨hdlt3, hnst3, hcnt3.trans hidx3.symm⟩
              · rfl
          · have hnot : ¬(k' = k ∧ !uA.isBobNode ∧ ProtocolNode.stepChild uA bStar = w ∧
                dA_i < dB ∧ BlockState.stoppedA uA stA = false ∧ stA.cA k = (idx k).1) :=
              fun h => h1 ⟨h.1, h.2.1, h.2.2.1⟩
            simp only [h1, hnot, ↓reduceIte]
      · intro u _ hu_ne
        cases hsb : steepBit L (ProtocolNode.bitA D j ε K_max x u) (ProtocolNode.refBit D u) with
        | none => rfl
        | some bk =>
          rcases bk with ⟨bStar, k'⟩
          dsimp only
          split_ifs with h1 h2
          · exfalso
            rcases h2 with ⟨huEq, _, _, _, hidxEq⟩
            have hsame : firstStop (fun t =>
                let u' := walkCoins coins v t
                let st' := walkCoinsState D j ε K_max L x y₀ coins v t
                BlockState.stoppedA u' st' ||
                  aliceSteepTrig D j ε K_max L k
                    ((finalState D j ε K_max L x y₀ v (BlockState.init L) u).cA k) x u' st')
                0 p.depth = dA_i := by
              simp [dA_i, hidxEq]
            rw [hsame] at huEq
            exact hu_ne huEq.symm
          · rfl
          · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hsplit_u, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    cases hsb : steepBit L (ProtocolNode.bitA D j ε K_max x u) (ProtocolNode.refBit D u) with
    | none => simp
    | some bk =>
      rcases bk with ⟨bStar, k'⟩
      by_cases h1 : k' = k ∧ !u.isBobNode ∧ ProtocolNode.stepChild u bStar = w
      · simp only [h1, and_self, ↓reduceIte]
        set dA_u := firstStop (fun t =>
          let u' := walkCoins coins v t
          let st' := walkCoinsState D j ε K_max L x y₀ coins v t
          BlockState.stoppedA u' st' ||
            aliceSteepTrig D j ε K_max L k
              ((finalState D j ε K_max L x y₀ v (BlockState.init L) u).cA k) x u' st') 0 p.depth
        set dB := firstStop (fun t =>
          BlockState.stoppedB (walkCoins coins v t)
            (walkCoinsState D j ε K_max L x₀ y coins v t)) 0 p.depth
        set cU := (finalState D j ε K_max L x y₀ v (BlockState.init L) u).cA k
        by_cases h2 : walkCoins coins v dA_u = u ∧ dA_u < dB ∧
            BlockState.stoppedA u (walkCoinsState D j ε K_max L x y₀ coins v dA_u) = false ∧
            (walkCoinsState D j ε K_max L x y₀ coins v dA_u).cA k = cU ∧
            cU < 2 ^ (k.1 + 1)
        · rcases h2 with ⟨huEq, hdlt, hnst, hcnt, hlt2⟩
          simp only [huEq, hdlt, hnst, hcnt, hlt2, true_and, and_self, ↓reduceIte]
          have hpull : ∑ idx : ∀ k' : Fin L, Fin (2 ^ (k'.1 + 1)),
              accIdxPMF L idx * (if (idx k).1 = cU then
                ENNReal.ofReal (steepAccProbA D j ε K_max L y₀ v u k x) *
                  ENNReal.ofReal (regAccProbB D j ε K_max L x₀ v u y) else 0) =
              (∑ idx : ∀ k' : Fin L, Fin (2 ^ (k'.1 + 1)),
                if idx k = ⟨cU, hlt2⟩ then accIdxPMF L idx else 0) *
                (ENNReal.ofReal (steepAccProbA D j ε K_max L y₀ v u k x) *
                  ENNReal.ofReal (regAccProbB D j ε K_max L x₀ v u y)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun idx _ => ?_
            have hiff : (idx k).1 = cU ↔ idx k = ⟨cU, hlt2⟩ := by
              constructor
              · intro h; exact Fin.ext h
              · intro h; exact congrArg Fin.val h
            simp only [hiff]; split_ifs <;> simp
          rw [hpull, pi_uniform_fin_apply_eq k ⟨cU, hlt2⟩]
        · simp only [h2, ↓reduceIte]
          refine Finset.sum_eq_zero fun idx _ => ?_
          split_ifs with h3
          · exfalso
            exact h2 ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2 ▸ (idx k).isLt⟩
          · simp
      · simp only [h1, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  simp_rw [hper_coins, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  cases steepBit L (ProtocolNode.bitA D j ε K_max x u) (ProtocolNode.refBit D u) with
  | none => simp
  | some bk =>
    rcases bk with ⟨bStar, k'⟩
    dsimp only
    split_ifs with h1
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun coins _ => by split_ifs <;> simp
    · simp

theorem attempt_branch_steepB_eq {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x₀ : X) (y₀ : Y) (x : X) (y : Y) (v w : ProtocolNode p) (k : Fin L) :
    ((attemptRestPMF D j ε K_max L x₀ y₀).map fun rest =>
      attemptStep D j ε K_max L x₀ y₀ (some (true, k), rest) v x y) (some w) =
    ∑ u : ProtocolNode p,
      match steepBit L (ProtocolNode.bitB D j ε K_max y u) (ProtocolNode.refBit D u) with
      | some (bStar, k') =>
          if k' = k ∧ u.isBobNode ∧ ProtocolNode.stepChild u bStar = w then
            (∑ coins : ProtocolNode p → Bool,
              let dB := firstStop (fun t =>
                let u' := walkCoins coins v t
                let st' := walkCoinsState D j ε K_max L x₀ y coins v t
                BlockState.stoppedB u' st' ||
                  bobSteepTrig D j ε K_max L k
                    ((finalState D j ε K_max L x₀ y v (BlockState.init L) u).cB k)
                    y u' st') 0 p.depth
              let dA := firstStop (fun t =>
                BlockState.stoppedA (walkCoins coins v t)
                  (walkCoinsState D j ε K_max L x y₀ coins v t)) 0 p.depth
              if walkCoins coins v dB = u ∧ dB < dA ∧
                  BlockState.stoppedB u (walkCoinsState D j ε K_max L x₀ y coins v dB) = false ∧
                  (walkCoinsState D j ε K_max L x₀ y coins v dB).cB k =
                    (finalState D j ε K_max L x₀ y v (BlockState.init L) u).cB k ∧
                  (finalState D j ε K_max L x₀ y v (BlockState.init L) u).cB k < 2 ^ (k.1 + 1) then
                PMF.pi (ProtocolNode.refBit D) coins
              else 0) *
            (((2 ^ (k.1 + 1) : ℕ) : ℝ≥0∞)⁻¹ *
              (ENNReal.ofReal (steepAccProbB D j ε K_max L x₀ v u k y) *
                ENNReal.ofReal (regAccProbA D j ε K_max L y₀ v u x)))
          else 0
      | none => 0 := by
  classical
  rw [attemptRestPMF_map_apply_eq]
  have hper_coins : ∀ coins : ProtocolNode p → Bool,
      ((pairProdDist (accIdxPMF L) (pairProdDist (accRegAPMF D j ε K_max L y₀)
          (pairProdDist (accRegBPMF D j ε K_max L x₀)
            (pairProdDist (accSteepAPMF D j ε K_max L y₀)
              (accSteepBPMF D j ε K_max L x₀))))).map
        fun rest => attemptStep D j ε K_max L x₀ y₀ (some (true, k), coins,
          rest) v x y) (some w) =
      ∑ u : ProtocolNode p,
        match steepBit L (ProtocolNode.bitB D j ε K_max y u) (ProtocolNode.refBit D u) with
        | some (bStar, k') =>
            if k' = k ∧ u.isBobNode ∧ ProtocolNode.stepChild u bStar = w then
              let dB := firstStop (fun t =>
                let u' := walkCoins coins v t
                let st' := walkCoinsState D j ε K_max L x₀ y coins v t
                BlockState.stoppedB u' st' ||
                  bobSteepTrig D j ε K_max L k
                    ((finalState D j ε K_max L x₀ y v (BlockState.init L) u).cB k)
                    y u' st') 0 p.depth
              let dA := firstStop (fun t =>
                BlockState.stoppedA (walkCoins coins v t)
                  (walkCoinsState D j ε K_max L x y₀ coins v t)) 0 p.depth
              if walkCoins coins v dB = u ∧ dB < dA ∧
                  BlockState.stoppedB u (walkCoinsState D j ε K_max L x₀ y coins v dB) = false ∧
                  (walkCoinsState D j ε K_max L x₀ y coins v dB).cB k =
                    (finalState D j ε K_max L x₀ y v (BlockState.init L) u).cB k ∧
                  (finalState D j ε K_max L x₀ y v (BlockState.init L) u).cB k < 2 ^ (k.1 +
                    1) then
                ((2 ^ (k.1 + 1) : ℕ) : ℝ≥0∞)⁻¹ *
                  (ENNReal.ofReal (steepAccProbB D j ε K_max L x₀ v u k y) *
                    ENNReal.ofReal (regAccProbA D j ε K_max L y₀ v u x))
              else 0
            else 0
        | none => 0 := by
    intro coins
    rw [pairProdDist_map_apply_eq]
    have hper_idx : ∀ idx : ∀ k' : Fin L, Fin (2 ^ (k'.1 + 1)),
        ((pairProdDist (accRegAPMF D j ε K_max L y₀)
          (pairProdDist (accRegBPMF D j ε K_max L x₀)
            (pairProdDist (accSteepAPMF D j ε K_max L y₀)
              (accSteepBPMF D j ε K_max L x₀)))).map
          fun r => attemptStep D j ε K_max L x₀ y₀ (some (true, k), coins, idx, r) v x y)
          (some w) =
        let dB := firstStop (fun t =>
          let u' := walkCoins coins v t
          let st' := walkCoinsState D j ε K_max L x₀ y coins v t
          BlockState.stoppedB u' st' || bobSteepTrig D j ε K_max L k (idx k).1 y u' st') 0 p.depth
        let dA := firstStop (fun t =>
          BlockState.stoppedA (walkCoins coins v t)
            (walkCoinsState D j ε K_max L x y₀ coins v t)) 0 p.depth
        let uB := walkCoins coins v dB
        let stB := walkCoinsState D j ε K_max L x₀ y coins v dB
        match steepBit L (ProtocolNode.bitB D j ε K_max y uB) (ProtocolNode.refBit D uB) with
        | some (bStar, k') =>
            if k' = k ∧ uB.isBobNode ∧ ProtocolNode.stepChild uB bStar = w ∧
                dB < dA ∧ BlockState.stoppedB uB stB = false ∧ stB.cB k = (idx k).1 then
              ENNReal.ofReal (steepAccProbB D j ε K_max L x₀ v uB k y) *
                ENNReal.ofReal (regAccProbA D j ε K_max L y₀ v uB x)
            else 0
        | none => 0 := by
      intro idx
      dsimp only
      set dB := firstStop (fun t =>
        let u' := walkCoins coins v t
        let st' := walkCoinsState D j ε K_max L x₀ y coins v t
        BlockState.stoppedB u' st' || bobSteepTrig D j ε K_max L k (idx k).1 y u' st') 0 p.depth
      set dA := firstStop (fun t =>
        BlockState.stoppedA (walkCoins coins v t)
          (walkCoinsState D j ε K_max L x y₀ coins v t)) 0 p.depth
      set uB := walkCoins coins v dB
      set stB := walkCoinsState D j ε K_max L x₀ y coins v dB
      cases hsb : steepBit L (ProtocolNode.bitB D j ε K_max y uB) (ProtocolNode.refBit D uB) with
      | none =>
        have h0 : ∀ r, attemptStep D j ε K_max L x₀ y₀ (some (true, k), coins, idx, r) v x y ≠
            some w := fun r => by
          rcases r with ⟨accA, accB, accSA, accSB⟩
          rw [attemptStep_some_true]; dsimp only
          have htr : bobSteepTrig D j ε K_max L k (idx k).1 y uB stB = false := by
            simp [bobSteepTrig_eq, hsb]
          change (if (!BlockState.stoppedB uB stB &&
              bobSteepTrig D j ε K_max L k (idx k).1 y uB stB && accSB (v, uB, k, y)) &&
              (decide (dB < dA) && accA (v, uB, x)) then _ else none) ≠ some w
          simp [htr]
        rw [PMF.map_apply, tsum_fintype]
        exact Finset.sum_eq_zero fun r _ => by simp [(h0 r).symm]
      | some bk =>
        rcases bk with ⟨bStar, k'⟩
        by_cases hcond : k' = k ∧ uB.isBobNode ∧ ProtocolNode.stepChild uB bStar = w ∧
            dB < dA ∧ BlockState.stoppedB uB stB = false ∧ stB.cB k = (idx k).1
        · rcases hcond with ⟨hk', hB, hw_eq, hdlt, hnstB, hcnt⟩
          simp only [hk', hB, hw_eq, hdlt, hnstB, hcnt, and_self, ↓reduceIte]
          rw [pairProdDist_map_apply_eq]
          have hA : ∀ accA, ((pairProdDist (accRegBPMF D j ε K_max L x₀)
              (pairProdDist (accSteepAPMF D j ε K_max L y₀)
                (accSteepBPMF D j ε K_max L x₀))).map
              fun r => attemptStep D j ε K_max L x₀ y₀ (some (true, k), coins, idx, accA,
                r) v x y)
              (some w) =
              if accA (v, uB, x) = true then
                ENNReal.ofReal (steepAccProbB D j ε K_max L x₀ v uB k y) else 0 := fun accA => by
            rw [pairProdDist_map_apply_eq]
            have hB_indep : ∀ accB, ((pairProdDist (accSteepAPMF D j ε K_max L y₀)
                (accSteepBPMF D j ε K_max L x₀)).map
                fun r => attemptStep D j ε K_max L x₀ y₀
                  (some (true, k), coins, idx, accA, accB, r) v x y) (some w) =
                if accA (v, uB, x) = true then
                  ENNReal.ofReal (steepAccProbB D j ε K_max L x₀ v uB k y) else 0 :=
                    fun accB => by
              rw [pairProdDist_map_apply_eq]
              have hSA_indep : ∀ accSA, ((accSteepBPMF D j ε K_max L x₀).map fun accSB =>
                  attemptStep D j ε K_max L x₀ y₀
                    (some (true, k), coins, idx, accA, accB, accSA, accSB) v x y) (some w) =
                  if accA (v, uB, x) = true then
                    ENNReal.ofReal (steepAccProbB D j ε K_max L x₀ v uB k y) else 0 :=
                fun accSA => by
                  rw [PMF.map_apply, tsum_fintype]
                  have hiff : ∀ accSB, (some w = attemptStep D j ε K_max L x₀ y₀
                      (some (true, k), coins, idx, accA, accB, accSA, accSB) v x y) ↔
                      (accSB (v, uB, k, y) = true ∧ accA (v, uB, x) = true) := fun accSB => by
                    rw [attemptStep_some_true]; dsimp only
                    have htr : bobSteepTrig D j ε K_max L k (idx k).1 y uB stB = true := by
                      simp [bobSteepTrig_eq, hsb, hk', hB, hcnt]
                    change (some w = if (!BlockState.stoppedB uB stB &&
                        bobSteepTrig D j ε K_max L k (idx k).1 y uB stB &&
                        accSB (v, uB, k, y)) && (decide (dB < dA) && accA (v, uB, x)) then
                        some (ProtocolNode.stepChild uB (match steepBit L
                          (ProtocolNode.bitB D j ε K_max y uB) (ProtocolNode.refBit D uB) with
                          | some (b, _) => b | none => false)) else none) ↔ _
                    rw [htr, hnstB, hsb, hw_eq]
                    simp only [hdlt, decide_true, Bool.not_false, Bool.true_and]
                    cases accSB (v, uB, k, y) <;> cases accA (v, uB, x) <;> simp
                  simp_rw [hiff]
                  by_cases hAtrue : accA (v, uB, x) = true
                  · simp only [hAtrue, and_true, ↓reduceIte]
                    exact (pi_bool_true _ _ _).trans (by simp [pBiasedBit_apply])
                  · simp [hAtrue]
              simp_rw [hSA_indep, ← Finset.sum_mul]
              have hsum1 : ∑ accSA, accSteepAPMF (p := p) D j ε K_max L y₀ accSA = 1 :=
                (tsum_fintype _).symm.trans (PMF.tsum_coe _)
              rw [hsum1, one_mul]
            simp_rw [hB_indep, ← Finset.sum_mul]
            have hsum1 : ∑ accB, accRegBPMF (p := p) D j ε K_max L x₀ accB = 1 :=
              (tsum_fintype _).symm.trans (PMF.tsum_coe _)
            rw [hsum1, one_mul]
          simp_rw [hA, mul_ite, mul_zero]
          have hpull : ∑ accA, (if accA (v, uB, x) = true then
              accRegAPMF D j ε K_max L y₀ accA *
                ENNReal.ofReal (steepAccProbB D j ε K_max L x₀ v uB k y) else 0) =
              (∑ accA, if accA (v, uB, x) = true then accRegAPMF D j ε K_max L y₀ accA else 0) *
                ENNReal.ofReal (steepAccProbB D j ε K_max L x₀ v uB k y) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
          rw [hpull]
          rw [mul_comm]
          congr 1
          exact (pi_bool_true _ _ _).trans (by simp [pBiasedBit_apply])
        · simp only [hcond, ↓reduceIte]
          have h0 : ∀ r, attemptStep D j ε K_max L x₀ y₀ (some (true, k), coins, idx, r) v x y ≠
              some w := fun r hEq => by
            rcases r with ⟨accA, accB, accSA, accSB⟩
            rw [attemptStep_some_true] at hEq; dsimp only at hEq
            change (if (!BlockState.stoppedB uB stB &&
                bobSteepTrig D j ε K_max L k (idx k).1 y uB stB && accSB (v, uB, k, y)) &&
                (decide (dB < dA) && accA (v, uB, x)) then
                some (ProtocolNode.stepChild uB (match steepBit L
                  (ProtocolNode.bitB D j ε K_max y uB) (ProtocolNode.refBit D uB) with
                  | some (b, _) => b | none => false)) else none) = some w at hEq
            rw [hsb] at hEq
            split_ifs at hEq with hc
            · have hwEq : ProtocolNode.stepChild uB bStar = w := Option.some.inj hEq
              simp only [bobSteepTrig_eq, hsb, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
                decide_eq_true_eq] at hc
              exact hcond ⟨hc.1.1.2.2.1, hc.1.1.2.1, hwEq, hc.2.1, hc.1.1.1, hc.1.1.2.2.2⟩
          rw [PMF.map_apply, tsum_fintype]
          exact Finset.sum_eq_zero fun r _ => by simp [(h0 r).symm]
    simp_rw [hper_idx]
    have hsplit_u : ∀ idx : ∀ k' : Fin L, Fin (2 ^ (k'.1 + 1)),
        (let dB := firstStop (fun t =>
          let u' := walkCoins coins v t
          let st' := walkCoinsState D j ε K_max L x₀ y coins v t
          BlockState.stoppedB u' st' || bobSteepTrig D j ε K_max L k (idx k).1 y u' st') 0 p.depth
         let dA := firstStop (fun t =>
          BlockState.stoppedA (walkCoins coins v t)
            (walkCoinsState D j ε K_max L x y₀ coins v t)) 0 p.depth
         let uB := walkCoins coins v dB
         let stB := walkCoinsState D j ε K_max L x₀ y coins v dB
         match steepBit L (ProtocolNode.bitB D j ε K_max y uB) (ProtocolNode.refBit D uB) with
         | some (bStar, k') =>
             if k' = k ∧ uB.isBobNode ∧ ProtocolNode.stepChild uB bStar = w ∧
                 dB < dA ∧ BlockState.stoppedB uB stB = false ∧ stB.cB k = (idx k).1 then
               ENNReal.ofReal (steepAccProbB D j ε K_max L x₀ v uB k y) *
                 ENNReal.ofReal (regAccProbA D j ε K_max L y₀ v uB x)
             else 0
         | none => 0) =
        ∑ u : ProtocolNode p,
          match steepBit L (ProtocolNode.bitB D j ε K_max y u) (ProtocolNode.refBit D u) with
          | some (bStar, k') =>
              if k' = k ∧ u.isBobNode ∧ ProtocolNode.stepChild u bStar = w then
                let dB := firstStop (fun t =>
                  let u' := walkCoins coins v t
                  let st' := walkCoinsState D j ε K_max L x₀ y coins v t
                  BlockState.stoppedB u' st' ||
                    bobSteepTrig D j ε K_max L k
                      ((finalState D j ε K_max L x₀ y v (BlockState.init L) u).cB
                      k) y u' st') 0 p.depth
                let dA := firstStop (fun t =>
                  BlockState.stoppedA (walkCoins coins v t)
                    (walkCoinsState D j ε K_max L x y₀ coins v t)) 0 p.depth
                if walkCoins coins v dB = u ∧ dB < dA ∧
                    BlockState.stoppedB u (walkCoinsState D j ε K_max L x₀ y coins v dB) = false ∧
                    (walkCoinsState D j ε K_max L x₀ y coins v dB).cB k =
                      (finalState D j ε K_max L x₀ y v (BlockState.init L) u).cB k ∧
                    (idx k).1 = (finalState D j ε K_max L x₀ y v (BlockState.init L) u).cB k then
                  ENNReal.ofReal (steepAccProbB D j ε K_max L x₀ v u k y) *
                    ENNReal.ofReal (regAccProbA D j ε K_max L y₀ v u x)
                else 0
              else 0
          | none => 0 := by
      intro idx
      dsimp only
      set dB_i := firstStop (fun t =>
        let u' := walkCoins coins v t
        let st' := walkCoinsState D j ε K_max L x₀ y coins v t
        BlockState.stoppedB u' st' || bobSteepTrig D j ε K_max L k (idx k).1 y u' st') 0 p.depth
      set dA := firstStop (fun t =>
        BlockState.stoppedA (walkCoins coins v t)
          (walkCoinsState D j ε K_max L x y₀ coins v t)) 0 p.depth
      set uB := walkCoins coins v dB_i
      set stB := walkCoinsState D j ε K_max L x₀ y coins v dB_i
      have hstB_fin_of : ∀ (t : ℕ),
          (∀ s < t, (walkCoins coins v s).isLeaf = false) →
          walkCoinsState D j ε K_max L x₀ y coins v t =
            finalState D j ε K_max L x₀ y v (BlockState.init L) (walkCoins coins v t) := by
        intro t hnl_t
        rw [walkCoinsState_eq, finalState_eq]
        have hpb : pathBitsFrom v (walkCoins coins v t) = some (walkCoinsBits coins v t) := by
          rw [← walkPath_walkCoinsBits]
          refine pathBitsFrom_walkPath_of_nonleaf _ v fun s hs => ?_
          have hs' : s < t := by rwa [walkCoinsBits_length] at hs
          rw [walkCoinsBits_take coins v hs'.le, walkPath_walkCoinsBits]
          exact hnl_t s hs'
        rw [hpb]
      rw [Finset.sum_eq_single uB]
      · cases hsb : steepBit L (ProtocolNode.bitB D j ε K_max y uB)
            (ProtocolNode.refBit D uB) with
        | none => rfl
        | some bk =>
          rcases bk with ⟨bStar, k'⟩
          dsimp only
          by_cases h1 : k' = k ∧ uB.isBobNode ∧ ProtocolNode.stepChild uB bStar = w
          · simp only [h1, and_self, ↓reduceIte, true_and]
            by_cases h2 : dB_i < dA ∧ BlockState.stoppedB uB stB = false ∧ stB.cB k = (idx k).1
            · rcases h2 with ⟨hdlt, hnstB, hcnt⟩
              have hnl_dB : ∀ s < dB_i, (walkCoins coins v s).isLeaf = false := fun s hs => by
                have hspec := firstStop_spec (fun t =>
                  let u' := walkCoins coins v t
                  let st' := walkCoinsState D j ε K_max L x₀ y coins v t
                  BlockState.stoppedB u' st' ||
                    bobSteepTrig D j ε K_max L k (idx k).1 y u' st') 0 p.depth
                  ⟨p.depth, Nat.zero_le _, by omega, by
                    have hl := walkCoins_isLeaf_of_ge coins p.depth v
                      (ProtocolNode.remDepth_le_depth v)
                    simp [BlockState.stoppedB_eq, hl]⟩
                have h0 := hspec.2 s (Nat.zero_le _) hs
                simp only [Bool.or_eq_false_iff] at h0
                by_contra hlf
                have hlfT : (walkCoins coins v s).isLeaf = true :=
                  Bool.eq_true_of_not_eq_false hlf
                have : BlockState.stoppedB (walkCoins coins v s)
                    (walkCoinsState D j ε K_max L x₀ y coins v s) = true := by
                  simp [BlockState.stoppedB_eq, hlfT]
                rw [this] at h0; cases h0.1
              have hfin : stB = finalState D j ε K_max L x₀ y v (BlockState.init L) uB :=
                hstB_fin_of dB_i hnl_dB
              have hcnt' : (finalState D j ε K_max L x₀ y v (BlockState.init L) uB).cB k =
                (idx k).1 := by
                rw [← hfin, hcnt]
              simp only [hcnt', hdlt, hnstB, hcnt, and_self, ↓reduceIte]
              split_ifs with h'
              · rfl
              · exact absurd ⟨rfl, hdlt, hnstB, hcnt, trivial⟩ h'
            · simp only [h2, ↓reduceIte]
              split_ifs with h3
              · exfalso
                rcases h3 with ⟨huEq, hdlt3, hnst3, hcnt3, hidx3⟩
                have hsame : firstStop (fun t =>
                    let u' := walkCoins coins v t
                    let st' := walkCoinsState D j ε K_max L x₀ y coins v t
                    BlockState.stoppedB u' st' ||
                      bobSteepTrig D j ε K_max L k
                        ((finalState D j ε K_max L x₀ y v (BlockState.init L) uB).cB k) y u' st')
                    0 p.depth = dB_i := by
                  simp [dB_i, hidx3]
                rw [hsame] at hdlt3 hnst3 hcnt3
                exact h2 ⟨hdlt3, hnst3, hcnt3.trans hidx3.symm⟩
              · rfl
          · have hnot : ¬(k' = k ∧ uB.isBobNode ∧ ProtocolNode.stepChild uB bStar = w ∧
                dB_i < dA ∧ BlockState.stoppedB uB stB = false ∧ stB.cB k = (idx k).1) :=
              fun h => h1 ⟨h.1, h.2.1, h.2.2.1⟩
            simp only [h1, hnot, ↓reduceIte]
      · intro u _ hu_ne
        cases hsb : steepBit L (ProtocolNode.bitB D j ε K_max y u) (ProtocolNode.refBit D u) with
        | none => rfl
        | some bk =>
          rcases bk with ⟨bStar, k'⟩
          dsimp only
          split_ifs with h1 h2
          · exfalso
            rcases h2 with ⟨huEq, _, _, _, hidxEq⟩
            have hsame : firstStop (fun t =>
                let u' := walkCoins coins v t
                let st' := walkCoinsState D j ε K_max L x₀ y coins v t
                BlockState.stoppedB u' st' ||
                  bobSteepTrig D j ε K_max L k
                    ((finalState D j ε K_max L x₀ y v (BlockState.init L) u).cB k) y u' st')
                0 p.depth = dB_i := by
              simp [dB_i, hidxEq]
            rw [hsame] at huEq
            exact hu_ne huEq.symm
          · rfl
          · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hsplit_u, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    cases hsb : steepBit L (ProtocolNode.bitB D j ε K_max y u) (ProtocolNode.refBit D u) with
    | none => simp
    | some bk =>
      rcases bk with ⟨bStar, k'⟩
      by_cases h1 : k' = k ∧ u.isBobNode ∧ ProtocolNode.stepChild u bStar = w
      · simp only [h1, and_self, ↓reduceIte]
        set dB_u := firstStop (fun t =>
          let u' := walkCoins coins v t
          let st' := walkCoinsState D j ε K_max L x₀ y coins v t
          BlockState.stoppedB u' st' ||
            bobSteepTrig D j ε K_max L k
              ((finalState D j ε K_max L x₀ y v (BlockState.init L) u).cB k) y u' st') 0 p.depth
        set dA := firstStop (fun t =>
          BlockState.stoppedA (walkCoins coins v t)
            (walkCoinsState D j ε K_max L x y₀ coins v t)) 0 p.depth
        set cU := (finalState D j ε K_max L x₀ y v (BlockState.init L) u).cB k
        by_cases h2 : walkCoins coins v dB_u = u ∧ dB_u < dA ∧
            BlockState.stoppedB u (walkCoinsState D j ε K_max L x₀ y coins v dB_u) = false ∧
            (walkCoinsState D j ε K_max L x₀ y coins v dB_u).cB k = cU ∧
            cU < 2 ^ (k.1 + 1)
        · rcases h2 with ⟨huEq, hdlt, hnst, hcnt, hlt2⟩
          simp only [huEq, hdlt, hnst, hcnt, hlt2, true_and, and_self, ↓reduceIte]
          have hpull : ∑ idx : ∀ k' : Fin L, Fin (2 ^ (k'.1 + 1)),
              accIdxPMF L idx * (if (idx k).1 = cU then
                ENNReal.ofReal (steepAccProbB D j ε K_max L x₀ v u k y) *
                  ENNReal.ofReal (regAccProbA D j ε K_max L y₀ v u x) else 0) =
              (∑ idx : ∀ k' : Fin L, Fin (2 ^ (k'.1 + 1)),
                if idx k = ⟨cU, hlt2⟩ then accIdxPMF L idx else 0) *
                (ENNReal.ofReal (steepAccProbB D j ε K_max L x₀ v u k y) *
                  ENNReal.ofReal (regAccProbA D j ε K_max L y₀ v u x)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun idx _ => ?_
            have hiff : (idx k).1 = cU ↔ idx k = ⟨cU, hlt2⟩ := by
              constructor
              · intro h; exact Fin.ext h
              · intro h; exact congrArg Fin.val h
            simp only [hiff]; split_ifs <;> simp
          rw [hpull, pi_uniform_fin_apply_eq k ⟨cU, hlt2⟩]
        · simp only [h2, ↓reduceIte]
          refine Finset.sum_eq_zero fun idx _ => ?_
          split_ifs with h3
          · exfalso
            exact h2 ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2 ▸ (idx k).isLt⟩
          · simp
      · simp only [h1, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  simp_rw [hper_coins, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  cases steepBit L (ProtocolNode.bitB D j ε K_max y u) (ProtocolNode.refBit D u) with
  | none => simp
  | some bk =>
    rcases bk with ⟨bStar, k'⟩
    dsimp only
    split_ifs with h1
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun coins _ => by split_ifs <;> simp
    · simp

private lemma stoppedA_walkCoinsState_indep {n : ℕ} {O : Type*}
    {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x : X) (y y₀ : Y) (coins : ProtocolNode p → Bool) (v : ProtocolNode p) (t : ℕ) :
    BlockState.stoppedA (walkCoins coins v t) (walkCoinsState D j ε K_max L x y coins v t) =
      BlockState.stoppedA (walkCoins coins v t) (walkCoinsState D j ε K_max L x y₀ coins v t) := by
  have hiA := walkState_alice_indep D j ε K_max L x y y₀ (walkCoinsBits coins v t) v
    (BlockState.init L) (BlockState.init L) ⟨rfl, rfl, rfl⟩
  simp only [BlockState.stoppedA_eq, walkCoinsState_eq, hiA.1, hiA.2.1, hiA.2.2]

private lemma stoppedB_walkCoinsState_indep {n : ℕ} {O : Type*}
    {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x x₀ : X) (y : Y) (coins : ProtocolNode p → Bool) (v : ProtocolNode p) (t : ℕ) :
    BlockState.stoppedB (walkCoins coins v t) (walkCoinsState D j ε K_max L x y coins v t) =
      BlockState.stoppedB (walkCoins coins v t) (walkCoinsState D j ε K_max L x₀ y coins v t) := by
  have hiB := walkState_bob_indep D j ε K_max L x x₀ y (walkCoinsBits coins v t) v
    (BlockState.init L) (BlockState.init L) ⟨rfl, rfl, rfl⟩
  simp only [BlockState.stoppedB_eq, walkCoinsState_eq, hiB.1, hiB.2.1, hiB.2.2]

theorem coins_none_imp_stoppedPath {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x₀ : X) (y₀ : Y) (x : X) (y : Y) (v w : ProtocolNode p)
    (coins : ProtocolNode p → Bool) :
    let dA := firstStop (fun t =>
      BlockState.stoppedA (walkCoins coins v t)
        (walkCoinsState D j ε K_max L x y₀ coins v t)) 0 p.depth
    let dB := firstStop (fun t =>
      BlockState.stoppedB (walkCoins coins v t)
        (walkCoinsState D j ε K_max L x₀ y coins v t)) 0 p.depth
    let d := min dA dB
    walkCoins coins v d = w →
    ∃ bs, pathBitsFrom v w = some bs ∧ IsStoppedPath D j ε K_max L x y v (BlockState.init L) bs ∧
      walkCoinsBits coins v d = bs := by
  intro dA dB d hwEq
  have hdA_spec := firstStop_spec (fun t =>
    BlockState.stoppedA (walkCoins coins v t)
      (walkCoinsState D j ε K_max L x y₀ coins v t)) 0 p.depth
    ⟨p.depth, Nat.zero_le _, by omega, by
      simp [BlockState.stoppedA_eq,
        walkCoins_isLeaf_of_ge coins p.depth v (ProtocolNode.remDepth_le_depth v)]⟩
  have hdB_spec := firstStop_spec (fun t =>
    BlockState.stoppedB (walkCoins coins v t)
      (walkCoinsState D j ε K_max L x₀ y coins v t)) 0 p.depth
    ⟨p.depth, Nat.zero_le _, by omega, by
      simp [BlockState.stoppedB_eq,
        walkCoins_isLeaf_of_ge coins p.depth v (ProtocolNode.remDepth_le_depth v)]⟩
  have hprev : ∀ t, t < d →
      BlockState.stopped (walkCoins coins v t) (walkCoinsState D j ε K_max L x y coins v t) =
        false := by
    intro t ht
    have htA := hdA_spec.2 t (Nat.zero_le _) (lt_of_lt_of_le ht (min_le_left _ _))
    have htB := hdB_spec.2 t (Nat.zero_le _) (lt_of_lt_of_le ht (min_le_right _ _))
    rw [BlockState.stopped_eq, stoppedA_walkCoinsState_indep D j ε K_max L x y y₀ coins v t,
      stoppedB_walkCoinsState_indep D j ε K_max L x x₀ y coins v t, htA, htB]
    rfl
  have hnl : ∀ t, t < (walkCoinsBits coins v d).length →
      (walkPath v ((walkCoinsBits coins v d).take t)).isLeaf = false := by
    intro t ht
    rw [walkCoinsBits_length] at ht
    rw [walkCoinsBits_take coins v ht.le, walkPath_walkCoinsBits]
    exact BlockState.isLeaf_eq_false_of_not_stopped (by rw [hprev t ht]; decide)
  have hpb : pathBitsFrom v w = some (walkCoinsBits coins v d) := by
    rw [← hwEq, ← walkPath_walkCoinsBits]
    exact pathBitsFrom_walkPath_of_nonleaf _ v hnl
  have hstop_d : BlockState.stopped (walkCoins coins v d)
      (walkCoinsState D j ε K_max L x y coins v d) = true := by
    rcases min_cases dA dB with ⟨hd, _⟩ | ⟨hd, _⟩
    · rw [BlockState.stopped_eq, stoppedA_walkCoinsState_indep D j ε K_max L x y y₀ coins v d]
      have hd' : d = dA := hd; rw [hd']
      exact Bool.or_eq_true_iff.mpr (Or.inl hdA_spec.1)
    · rw [BlockState.stopped_eq, stoppedB_walkCoinsState_indep D j ε K_max L x x₀ y coins v d]
      have hd' : d = dB := hd; rw [hd']
      exact Bool.or_eq_true_iff.mpr (Or.inr hdB_spec.1)
  refine ⟨walkCoinsBits coins v d, hpb, ⟨fun t ht => ?_, ?_⟩, rfl⟩
  · rw [walkCoinsBits_length] at ht
    rw [walkCoinsBits_take coins v ht.le, walkPath_walkCoinsBits]
    exact hprev t ht
  · rw [walkPath_walkCoinsBits]; exact hstop_d

theorem coins_steepA_imp_stoppedPath {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x₀ : X) (y₀ : Y) (x : X) (y : Y) (v w : ProtocolNode p)
    (k : Fin L) (u : ProtocolNode p) (bStar : Bool) (coins : ProtocolNode p → Bool) :
    steepBit L (ProtocolNode.bitA D j ε K_max x u) (ProtocolNode.refBit D u) = some (bStar, k) →
    !u.isBobNode = true → ProtocolNode.stepChild u bStar = w →
    let dA := firstStop (fun t =>
      let u' := walkCoins coins v t
      let st' := walkCoinsState D j ε K_max L x y₀ coins v t
      BlockState.stoppedA u' st' ||
        aliceSteepTrig D j ε K_max L k
          ((finalState D j ε K_max L x y₀ v (BlockState.init L) u).cA k) x u' st') 0 p.depth
    let dB := firstStop (fun t =>
      BlockState.stoppedB (walkCoins coins v t)
        (walkCoinsState D j ε K_max L x₀ y coins v t)) 0 p.depth
    walkCoins coins v dA = u → dA < dB →
    BlockState.stoppedA u (walkCoinsState D j ε K_max L x y₀ coins v dA) = false →
    ∃ bs_pre, pathBitsFrom v w = some (bs_pre ++ [bStar]) ∧
      IsStoppedPath D j ε K_max L x y v (BlockState.init L) (bs_pre ++ [bStar]) ∧
      walkPath v bs_pre = u ∧ walkCoinsBits coins v dA = bs_pre := by
  intro hsb hnotB hwEq dA dB huEq hdlt hnstA
  have hdA_spec := firstStop_spec (fun t =>
    let u' := walkCoins coins v t
    let st' := walkCoinsState D j ε K_max L x y₀ coins v t
    BlockState.stoppedA u' st' ||
      aliceSteepTrig D j ε K_max L k
        ((finalState D j ε K_max L x y₀ v (BlockState.init L) u).cA k) x u' st') 0 p.depth
    ⟨p.depth, Nat.zero_le _, by omega, by
      simp [BlockState.stoppedA_eq,
        walkCoins_isLeaf_of_ge coins p.depth v (ProtocolNode.remDepth_le_depth v)]⟩
  have hdB_spec := firstStop_spec (fun t =>
    BlockState.stoppedB (walkCoins coins v t)
      (walkCoinsState D j ε K_max L x₀ y coins v t)) 0 p.depth
    ⟨p.depth, Nat.zero_le _, by omega, by
      simp [BlockState.stoppedB_eq,
        walkCoins_isLeaf_of_ge coins p.depth v (ProtocolNode.remDepth_le_depth v)]⟩
  have hprev : ∀ t, t ≤ dA →
      BlockState.stopped (walkCoins coins v t) (walkCoinsState D j ε K_max L x y coins v t) =
        false := by
    intro t ht
    have htB := hdB_spec.2 t (Nat.zero_le _) (lt_of_le_of_lt ht hdlt)
    have htA : BlockState.stoppedA (walkCoins coins v t)
        (walkCoinsState D j ε K_max L x y₀ coins v t) = false := by
      by_cases hEq : t = dA
      · subst hEq; rwa [huEq]
      · have h0 := hdA_spec.2 t (Nat.zero_le _) (lt_of_le_of_ne ht hEq)
        exact (Bool.or_eq_false_iff.mp h0).1
    rw [BlockState.stopped_eq, stoppedA_walkCoinsState_indep D j ε K_max L x y y₀ coins v t,
      stoppedB_walkCoinsState_indep D j ε K_max L x x₀ y coins v t, htA, htB]
    rfl
  set bs_pre := walkCoinsBits coins v dA
  have hnl : ∀ t, t < (bs_pre ++ [bStar]).length →
      (walkPath v ((bs_pre ++ [bStar]).take t)).isLeaf = false := by
    intro t ht
    simp only [List.length_append, List.length_singleton, bs_pre, walkCoinsBits_length] at ht
    rw [List.take_append_of_le_length (by rw [walkCoinsBits_length]; omega),
      walkCoinsBits_take coins v (by omega), walkPath_walkCoinsBits]
    exact BlockState.isLeaf_eq_false_of_not_stopped (by rw [hprev t (by omega)]; decide)
  have hpb : pathBitsFrom v w = some (bs_pre ++ [bStar]) := by
    rw [← hwEq, ← huEq, ← walkPath_walkCoinsBits]
    have hw_path : ProtocolNode.stepChild (walkPath v bs_pre) bStar =
        walkPath v (bs_pre ++ [bStar]) := by simp [walkPath_append]
    rw [hw_path]
    exact pathBitsFrom_walkPath_of_nonleaf _ v hnl
  have hsp : IsStoppedPath D j ε K_max L x y v (BlockState.init L) (bs_pre ++ [bStar]) := by
    refine ⟨fun t ht => ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton, bs_pre, walkCoinsBits_length] at ht
      rw [List.take_append_of_le_length (by rw [walkCoinsBits_length]; omega),
        walkCoinsBits_take coins v (by omega), walkPath_walkCoinsBits]
      exact hprev t (by omega)
    · rw [walkPath_append, walkState_append, walkPath_walkCoinsBits, huEq]
      simp only [walkPath_cons, walkPath_nil, walkState_cons, walkState_nil,
        BlockState.stopped_eq, BlockState.stoppedA_eq, BlockState.step_eq]
      have huB : u.isBobNode = false := by simpa using hnotB
      simp [huB, hsb]
  exact ⟨bs_pre, hpb, hsp, by rw [walkPath_walkCoinsBits, huEq], rfl⟩

theorem coins_steepB_imp_stoppedPath {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x₀ : X) (y₀ : Y) (x : X) (y : Y) (v w : ProtocolNode p)
    (k : Fin L) (u : ProtocolNode p) (bStar : Bool) (coins : ProtocolNode p → Bool) :
    steepBit L (ProtocolNode.bitB D j ε K_max y u) (ProtocolNode.refBit D u) = some (bStar, k) →
    u.isBobNode = true → ProtocolNode.stepChild u bStar = w →
    let dB := firstStop (fun t =>
      let u' := walkCoins coins v t
      let st' := walkCoinsState D j ε K_max L x₀ y coins v t
      BlockState.stoppedB u' st' ||
        bobSteepTrig D j ε K_max L k
          ((finalState D j ε K_max L x₀ y v (BlockState.init L) u).cB k) y u' st') 0 p.depth
    let dA := firstStop (fun t =>
      BlockState.stoppedA (walkCoins coins v t)
        (walkCoinsState D j ε K_max L x y₀ coins v t)) 0 p.depth
    walkCoins coins v dB = u → dB < dA →
    BlockState.stoppedB u (walkCoinsState D j ε K_max L x₀ y coins v dB) = false →
    ∃ bs_pre, pathBitsFrom v w = some (bs_pre ++ [bStar]) ∧
      IsStoppedPath D j ε K_max L x y v (BlockState.init L) (bs_pre ++ [bStar]) ∧
      walkPath v bs_pre = u ∧ walkCoinsBits coins v dB = bs_pre := by
  intro hsb hB hwEq dB dA huEq hdlt hnstB
  have hdB_spec := firstStop_spec (fun t =>
    let u' := walkCoins coins v t
    let st' := walkCoinsState D j ε K_max L x₀ y coins v t
    BlockState.stoppedB u' st' ||
      bobSteepTrig D j ε K_max L k
        ((finalState D j ε K_max L x₀ y v (BlockState.init L) u).cB k) y u' st') 0 p.depth
    ⟨p.depth, Nat.zero_le _, by omega, by
      simp [BlockState.stoppedB_eq,
        walkCoins_isLeaf_of_ge coins p.depth v (ProtocolNode.remDepth_le_depth v)]⟩
  have hdA_spec := firstStop_spec (fun t =>
    BlockState.stoppedA (walkCoins coins v t)
      (walkCoinsState D j ε K_max L x y₀ coins v t)) 0 p.depth
    ⟨p.depth, Nat.zero_le _, by omega, by
      simp [BlockState.stoppedA_eq,
        walkCoins_isLeaf_of_ge coins p.depth v (ProtocolNode.remDepth_le_depth v)]⟩
  have hprev : ∀ t, t ≤ dB →
      BlockState.stopped (walkCoins coins v t) (walkCoinsState D j ε K_max L x y coins v t) =
        false := by
    intro t ht
    have htA := hdA_spec.2 t (Nat.zero_le _) (lt_of_le_of_lt ht hdlt)
    have htB : BlockState.stoppedB (walkCoins coins v t)
        (walkCoinsState D j ε K_max L x₀ y coins v t) = false := by
      by_cases hEq : t = dB
      · subst hEq; rwa [huEq]
      · have h0 := hdB_spec.2 t (Nat.zero_le _) (lt_of_le_of_ne ht hEq)
        exact (Bool.or_eq_false_iff.mp h0).1
    rw [BlockState.stopped_eq, stoppedA_walkCoinsState_indep D j ε K_max L x y y₀ coins v t,
      stoppedB_walkCoinsState_indep D j ε K_max L x x₀ y coins v t, htA, htB]
    rfl
  set bs_pre := walkCoinsBits coins v dB
  have hnl : ∀ t, t < (bs_pre ++ [bStar]).length →
      (walkPath v ((bs_pre ++ [bStar]).take t)).isLeaf = false := by
    intro t ht
    simp only [List.length_append, List.length_singleton, bs_pre, walkCoinsBits_length] at ht
    rw [List.take_append_of_le_length (by rw [walkCoinsBits_length]; omega),
      walkCoinsBits_take coins v (by omega), walkPath_walkCoinsBits]
    exact BlockState.isLeaf_eq_false_of_not_stopped (by rw [hprev t (by omega)]; decide)
  have hpb : pathBitsFrom v w = some (bs_pre ++ [bStar]) := by
    rw [← hwEq, ← huEq, ← walkPath_walkCoinsBits]
    have hw_path : ProtocolNode.stepChild (walkPath v bs_pre) bStar =
        walkPath v (bs_pre ++ [bStar]) := by simp [walkPath_append]
    rw [hw_path]
    exact pathBitsFrom_walkPath_of_nonleaf _ v hnl
  have hsp : IsStoppedPath D j ε K_max L x y v (BlockState.init L) (bs_pre ++ [bStar]) := by
    refine ⟨fun t ht => ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton, bs_pre, walkCoinsBits_length] at ht
      rw [List.take_append_of_le_length (by rw [walkCoinsBits_length]; omega),
        walkCoinsBits_take coins v (by omega), walkPath_walkCoinsBits]
      exact hprev t (by omega)
    · rw [walkPath_append, walkState_append, walkPath_walkCoinsBits, huEq]
      simp only [walkPath_cons, walkPath_nil, walkState_cons, walkState_nil,
        BlockState.stopped_eq, BlockState.stoppedB_eq, BlockState.step_eq]
      simp [hB, hsb]
  exact ⟨bs_pre, hpb, hsp, by rw [walkPath_walkCoinsBits, huEq], rfl⟩

end DirectProductAttemptBranches

end Papers.arxiv_2411_03296
