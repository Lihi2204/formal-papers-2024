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

public import Papers.arxiv_2411_03296.DirectProduct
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
# Coin-Guided Tree Walks and Single-Attempt Rejection Sampler for Direct Product

This module develops coin-guided protocol tree walks, exact path-probability formulas for
`blockDist`, and the public-coin rejection-sampling step (`AttemptSeed`, `attemptSeedPMF`,
`attemptStep`, `attemptKernel`) used in the proof of the communication direct product theorem
(`thm: direct product`, [BRWY13], `main.tex:1011-1016`) in *Quantum Communication Advantage in TFNP*
(`arXiv:2411.03296`).

## Main definitions

* `Papers.arxiv_2411_03296.walkCoins`, `Papers.arxiv_2411_03296.walkPath`,
  `Papers.arxiv_2411_03296.IsStoppedPath`: coin-guided walks and stopped-path characterization.
* `Papers.arxiv_2411_03296.AttemptSeed`, `Papers.arxiv_2411_03296.attemptSeedPMF`,
  `Papers.arxiv_2411_03296.attemptStep`, `Papers.arxiv_2411_03296.attemptKernel`:
  single-attempt rejection sampler and transition kernel.

## Main results

* `Papers.arxiv_2411_03296.blockDist_apply_eq_pathStepProb`: exact path-probability formula for
  `blockDist`.
* `Papers.arxiv_2411_03296.prob_walkCoinsBits_eq`: exact probability of following a bit-path under
  independent reference coins.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03296

open Finset
open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

section DirectProductWalk

variable {X Y Z : Type*} [Fintype X] [Fintype Y]

/-! ### 1. Finite product-measure helpers and Alice/Bob state independence -/

/-- Probability under a finite product measure `PMF.pi q` of agreeing with `target` on `S`. -/
theorem pi_prob_agree_on {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (q : α → PMF β) (S : Finset α) (target : α → β) :
    ∑ f : α → β, (if ∀ a ∈ S, f a = target a then PMF.pi q f else 0) =
      ∏ a ∈ S, q a (target a) := by
  have h1 : ∏ a : α, (if a ∈ S then q a (target a) else ∑ b : β, q a b) =
      ∏ a ∈ S, q a (target a) := by
    have hsum : ∀ a : α, ∑ b : β, q a b = 1 := fun a =>
      (tsum_fintype (fun b : β => q a b)).symm.trans (PMF.tsum_coe (q a))
    simp_rw [hsum, Finset.prod_ite_mem, Finset.univ_inter]
  have h2 : ∀ a : α, (if a ∈ S then q a (target a) else ∑ b : β, q a b) =
      ∑ b : β, if a ∈ S → b = target a then q a b else 0 := fun a => by
    by_cases ha : a ∈ S
    · simp only [ha, ↓reduceIte, true_implies]
      rw [Finset.sum_eq_single (target a)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [ha]
  rw [← h1]
  simp_rw [h2]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs with h
  · rw [PMF.pi_apply]
    refine Finset.prod_congr rfl fun a _ => ?_
    split_ifs with ha
    · rfl
    · exfalso; exact ha fun haS => h a haS
  · push Not at h
    obtain ⟨a, haS, hne⟩ := h
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    simp [haS, hne]

/-- First time `t` in `[start, start + fuel]` where `P t = true`, defaulting to `start + fuel`. -/
@[expose] def firstStop (P : ℕ → Bool) : ℕ → ℕ → ℕ
  | t, 0 => t
  | t, fuel + 1 => if P t then t else firstStop P (t + 1) fuel

theorem firstStop_le (P : ℕ → Bool) : ∀ t fuel, firstStop P t fuel ≤ t + fuel
  | t, 0 => le_rfl
  | t, fuel + 1 => by
      unfold firstStop
      split_ifs
      · omega
      · have := firstStop_le P (t + 1) fuel; omega

theorem firstStop_ge (P : ℕ → Bool) : ∀ t fuel, t ≤ firstStop P t fuel
  | t, 0 => le_rfl
  | t, fuel + 1 => by
      unfold firstStop
      split_ifs
      · exact le_rfl
      · have := firstStop_ge P (t + 1) fuel; omega

theorem firstStop_eq_of_first (P : ℕ → Bool) :
    ∀ t fuel k, t ≤ k → k ≤ t + fuel → (∀ i, t ≤ i → i < k → P i = false) → P k = true →
      firstStop P t fuel = k
  | t, 0, k, htk, hkf, _, _ => by simp only [firstStop]; omega
  | t, fuel + 1, k, htk, hkf, hprev, hk => by
      unfold firstStop
      by_cases hEq : t = k
      · subst hEq; simp [hk]
      · have hlt : t < k := lt_of_le_of_ne htk hEq
        rw [hprev t le_rfl hlt]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact firstStop_eq_of_first P (t + 1) fuel k (by omega) (by omega)
          (fun i hi1 hi2 => hprev i (by omega) hi2) hk

theorem firstStop_spec (P : ℕ → Bool) :
    ∀ t fuel, (∃ k, t ≤ k ∧ k ≤ t + fuel ∧ P k = true) →
      P (firstStop P t fuel) = true ∧ ∀ i, t ≤ i → i < firstStop P t fuel → P i = false
  | t, 0, ⟨k, h1, h2, hk⟩ => by
      have : k = t := by omega
      subst this
      exact ⟨hk, fun _ hi1 hi2 => by simp [firstStop] at hi2; omega⟩
  | t, fuel + 1, ⟨k, h1, h2, hk⟩ => by
      unfold firstStop
      cases hPt : P t
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hlt : t < k := by
          by_contra hle; have : k = t := by omega
          subst this; rw [hPt] at hk; cases hk
        obtain ⟨hres, hprev⟩ := firstStop_spec P (t + 1) fuel ⟨k, by omega, by omega, hk⟩
        refine ⟨hres, fun i hi1 hi2 => ?_⟩
        by_cases hiEq : i = t
        · subst hiEq; exact hPt
        · exact hprev i (by omega) hi2
      · simp only [↓reduceIte]
        exact ⟨hPt, fun _ hi1 hi2 => by omega⟩

theorem walkState_alice_indep {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x : X) (y₁ y₂ : Y) :
    ∀ (bs : List Bool) (v : ProtocolNode p) (st₁ st₂ : BlockState L),
      st₁.rA = st₂.rA ∧ st₁.cA = st₂.cA ∧ st₁.steepA = st₂.steepA →
      (walkState D j ε K_max L x y₁ v st₁ bs).rA = (walkState D j ε K_max L x y₂ v st₂ bs).rA ∧
      (walkState D j ε K_max L x y₁ v st₁ bs).cA = (walkState D j ε K_max L x y₂ v st₂ bs).cA ∧
      (walkState D j ε K_max L x y₁ v st₁ bs).steepA =
        (walkState D j ε K_max L x y₂ v st₂ bs).steepA
  | [], _, _, _, h => h
  | b :: bs, v, st₁, st₂, ⟨hr, hc, hs⟩ => by
      refine walkState_alice_indep D j ε K_max L x y₁ y₂ bs (ProtocolNode.stepChild v b) _ _ ?_
      unfold BlockState.step
      dsimp only
      split_ifs with hB
      · cases steepBit L (ProtocolNode.bitB D j ε K_max y₁ v) (ProtocolNode.refBit D v) <;>
        cases steepBit L (ProtocolNode.bitB D j ε K_max y₂ v) (ProtocolNode.refBit D v) <;>
        exact ⟨hr, hc, hs⟩
      · cases steepBit L (ProtocolNode.bitA D j ε K_max x v) (ProtocolNode.refBit D v) with
        | none => exact ⟨by rw [hr], hc, hs⟩
        | some bk => exact ⟨by rw [hr], by rw [hc], rfl⟩

theorem walkState_bob_indep {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x₁ x₂ : X) (y : Y) :
    ∀ (bs : List Bool) (v : ProtocolNode p) (st₁ st₂ : BlockState L),
      st₁.rB = st₂.rB ∧ st₁.cB = st₂.cB ∧ st₁.steepB = st₂.steepB →
      (walkState D j ε K_max L x₁ y v st₁ bs).rB = (walkState D j ε K_max L x₂ y v st₂ bs).rB ∧
      (walkState D j ε K_max L x₁ y v st₁ bs).cB = (walkState D j ε K_max L x₂ y v st₂ bs).cB ∧
      (walkState D j ε K_max L x₁ y v st₁ bs).steepB =
        (walkState D j ε K_max L x₂ y v st₂ bs).steepB
  | [], _, _, _, h => h
  | b :: bs, v, st₁, st₂, ⟨hr, hc, hs⟩ => by
      refine walkState_bob_indep D j ε K_max L x₁ x₂ y bs (ProtocolNode.stepChild v b) _ _ ?_
      unfold BlockState.step
      dsimp only
      split_ifs with hB
      · cases steepBit L (ProtocolNode.bitB D j ε K_max y v) (ProtocolNode.refBit D v) with
        | none => exact ⟨by rw [hr], hc, hs⟩
        | some bk => exact ⟨by rw [hr], by rw [hc], rfl⟩
      · cases steepBit L (ProtocolNode.bitA D j ε K_max x₁ v) (ProtocolNode.refBit D v) <;>
        cases steepBit L (ProtocolNode.bitA D j ε K_max x₂ v) (ProtocolNode.refBit D v) <;>
        exact ⟨hr, hc, hs⟩

theorem walkState_rA_nonneg {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x : X) (y : Y) :
    ∀ (bs : List Bool) (v : ProtocolNode p) (st : BlockState L),
      0 ≤ st.rA → 0 ≤ (walkState D j ε K_max L x y v st bs).rA
  | [], _, _, h => h
  | b :: bs, v, _, h =>
      walkState_rA_nonneg D j ε K_max L x y bs _ _
        (BlockState.step_rA_nonneg D j ε K_max L x y v b h)

theorem walkState_rB_nonneg {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x : X) (y : Y) :
    ∀ (bs : List Bool) (v : ProtocolNode p) (st : BlockState L),
      0 ≤ st.rB → 0 ≤ (walkState D j ε K_max L x y v st bs).rB
  | [], _, _, h => h
  | b :: bs, v, _, h =>
      walkState_rB_nonneg D j ε K_max L x y bs _ _
        (BlockState.step_rB_nonneg D j ε K_max L x y v b h)

theorem finalState_rA_nonneg {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x : X) (y : Y) (v w : ProtocolNode p) :
    0 ≤ (finalState D j ε K_max L x y v (BlockState.init L) w).rA := by
  rw [finalState_eq]
  cases pathBitsFrom v w with
  | none => simp
  | some bs => exact walkState_rA_nonneg D j ε K_max L x y bs v _ (by simp)

theorem finalState_rB_nonneg {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x : X) (y : Y) (v w : ProtocolNode p) :
    0 ≤ (finalState D j ε K_max L x y v (BlockState.init L) w).rB := by
  rw [finalState_eq]
  cases pathBitsFrom v w with
  | none => simp
  | some bs => exact walkState_rB_nonneg D j ε K_max L x y bs v _ (by simp)

theorem finalState_alice_indep {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x : X) (y₁ y₂ : Y) (v w : ProtocolNode p) :
    let s₁ := finalState D j ε K_max L x y₁ v (BlockState.init L) w
    let s₂ := finalState D j ε K_max L x y₂ v (BlockState.init L) w
    s₁.rA = s₂.rA ∧ s₁.cA = s₂.cA ∧ s₁.steepA = s₂.steepA := by
  rw [finalState_eq, finalState_eq]
  cases pathBitsFrom v w with
  | none => exact ⟨rfl, rfl, rfl⟩
  | some bs => exact walkState_alice_indep D j ε K_max L x y₁ y₂ bs v _ _ ⟨rfl, rfl, rfl⟩

theorem finalState_bob_indep {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x₁ x₂ : X) (y : Y) (v w : ProtocolNode p) :
    let s₁ := finalState D j ε K_max L x₁ y v (BlockState.init L) w
    let s₂ := finalState D j ε K_max L x₂ y v (BlockState.init L) w
    s₁.rB = s₂.rB ∧ s₁.cB = s₂.cB ∧ s₁.steepB = s₂.steepB := by
  rw [finalState_eq, finalState_eq]
  cases pathBitsFrom v w with
  | none => exact ⟨rfl, rfl, rfl⟩
  | some bs => exact walkState_bob_indep D j ε K_max L x₁ x₂ y bs v _ _ ⟨rfl, rfl, rfl⟩

/-! ### 2. Coin-guided walk along `ProtocolNode p` and exact path probability identities -/

/-- Follow `coins : ProtocolNode p → Bool` for `t` steps starting from `v`. -/
@[expose] def walkCoins {p : Protocol X Y Z} (coins : ProtocolNode p → Bool) (v : ProtocolNode p) :
    ℕ → ProtocolNode p
  | 0 => v
  | t + 1 =>
      let u := walkCoins coins v t
      ProtocolNode.stepChild u (coins u)

/-- Path of bits followed by `walkCoins coins v` for `t` steps. -/
@[expose] def walkCoinsBits {p : Protocol X Y Z} (coins : ProtocolNode p → Bool)
    (v : ProtocolNode p) : ℕ → List Bool
  | 0 => []
  | t + 1 => walkCoinsBits coins v t ++ [coins (walkCoins coins v t)]

omit [Fintype X] [Fintype Y] in
@[simp]
theorem walkCoinsBits_zero {p : Protocol X Y Z} (coins : ProtocolNode p → Bool)
    (v : ProtocolNode p) : walkCoinsBits coins v 0 = [] := rfl

omit [Fintype X] [Fintype Y] in
@[simp]
theorem walkCoinsBits_succ {p : Protocol X Y Z} (coins : ProtocolNode p → Bool)
    (v : ProtocolNode p) (t : ℕ) :
    walkCoinsBits coins v (t + 1) = walkCoinsBits coins v t ++ [coins (walkCoins coins v t)] := rfl

/-- Follow an explicit list of bits `bs` starting from `v`. -/
@[expose] def walkPath {p : Protocol X Y Z} : ProtocolNode p → List Bool → ProtocolNode p
  | v, [] => v
  | v, b :: bs => walkPath (ProtocolNode.stepChild v b) bs

omit [Fintype X] [Fintype Y] in
@[simp]
theorem walkPath_nil {p : Protocol X Y Z} (v : ProtocolNode p) : walkPath v [] = v := rfl

omit [Fintype X] [Fintype Y] in
@[simp]
theorem walkPath_cons {p : Protocol X Y Z} (v : ProtocolNode p) (b : Bool) (bs : List Bool) :
    walkPath v (b :: bs) = walkPath (ProtocolNode.stepChild v b) bs := rfl

omit [Fintype X] [Fintype Y] in
theorem walkPath_append {p : Protocol X Y Z} (v : ProtocolNode p) (bs₁ bs₂ : List Bool) :
    walkPath v (bs₁ ++ bs₂) = walkPath (walkPath v bs₁) bs₂ := by
  induction bs₁ generalizing v with
  | nil => rfl
  | cons b bs ih => exact ih _

theorem walkState_append {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x : X) (y : Y) (v : ProtocolNode p) (st : BlockState L) (bs₁ bs₂ : List Bool) :
    walkState D j ε K_max L x y v st (bs₁ ++ bs₂) =
      walkState D j ε K_max L x y (walkPath v bs₁) (walkState D j ε K_max L x y v st bs₁) bs₂ := by
  induction bs₁ generalizing v st with
  | nil => rfl
  | cons b bs ih => exact ih _ _

omit [Fintype X] [Fintype Y] in
theorem walkPath_walkCoinsBits {p : Protocol X Y Z} (coins : ProtocolNode p → Bool)
    (v : ProtocolNode p) (t : ℕ) :
    walkPath v (walkCoinsBits coins v t) = walkCoins coins v t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [walkCoinsBits, walkPath_append, ih, walkPath, walkCoins]

omit [Fintype X] [Fintype Y] in
theorem walkCoins_isLeaf_of_ge {p : Protocol X Y Z} (coins : ProtocolNode p → Bool) :
    ∀ (t : ℕ) (v : ProtocolNode p), v.remDepth ≤ t → (walkCoins coins v t).isLeaf = true
  | 0, v, h => by
      cases hl : v.isLeaf
      · exfalso
        have hlt := ProtocolNode.remDepth_stepChild_lt hl false
        omega
      · simp [walkCoins, hl]
  | t + 1, v, h => by
      by_cases hl : (walkCoins coins v t).isLeaf = true
      · have hstep : ProtocolNode.stepChild (walkCoins coins v t) (coins (walkCoins coins v t)) =
            walkCoins coins v t := by
          have hgen : ∀ {q : Protocol X Y Z} (u : ProtocolNode q) (b : Bool),
              u.isLeaf = true → ProtocolNode.stepChild u b = u := by
            intro q u b hu
            induction u with
            | @root q =>
              cases q <;> simp at hu ⊢
            | aliceFalse u ih => exact congrArg _ (ih hu)
            | aliceTrue u ih => exact congrArg _ (ih hu)
            | bobFalse u ih => exact congrArg _ (ih hu)
            | bobTrue u ih => exact congrArg _ (ih hu)
          exact hgen _ _ hl
        simpa [walkCoins, hstep] using hl
      · -- `walkCoins coins v (t + 1)` strictly decreases `remDepth` at each non-leaf step!
        have hdrop : ∀ s, (walkCoins coins v s).isLeaf = false →
            (walkCoins coins v (s + 1)).remDepth + 1 ≤ (walkCoins coins v s).remDepth := by
          intro s hs
          exact ProtocolNode.remDepth_stepChild_lt hs _
        have hle : ∀ s, (walkCoins coins v s).isLeaf = false →
            (walkCoins coins v s).remDepth + s ≤ v.remDepth := by
          intro s
          induction s with
          | zero => intro _; simp [walkCoins]
          | succ s ihs =>
            intro hs1
            have hs0 : (walkCoins coins v s).isLeaf = false := by
              by_contra hleaf
              have hleafT : (walkCoins coins v s).isLeaf = true :=
                Bool.eq_true_of_not_eq_false hleaf
              have hgen : ∀ {q : Protocol X Y Z} (u : ProtocolNode q) (b : Bool),
                  u.isLeaf = true → ProtocolNode.stepChild u b = u := by
                intro q u b hu
                induction u with
                | @root q =>
                  cases q <;> simp at hu ⊢
                | aliceFalse u ih => exact congrArg _ (ih hu)
                | aliceTrue u ih => exact congrArg _ (ih hu)
                | bobFalse u ih => exact congrArg _ (ih hu)
                | bobTrue u ih => exact congrArg _ (ih hu)
              have heq : walkCoins coins v (s + 1) = walkCoins coins v s := hgen _ _ hleafT
              rw [heq, hleafT] at hs1; cases hs1
            have h1 := ihs hs0
            have h2 := hdrop s hs0
            omega
        by_contra hnot
        have hf : (walkCoins coins v (t + 1)).isLeaf = false := Bool.eq_false_iff.mpr hnot
        have h1 := hle (t + 1) hf
        have hpos : 0 < (walkCoins coins v (t + 1)).remDepth :=
          Nat.pos_of_ne_zero (fun h0 => by
            have := ProtocolNode.remDepth_stepChild_lt hf false; omega)
        omega

/-- State reached along `walkCoins coins v` after `t` steps from `BlockState.init L`. -/
@[expose] def walkCoinsState {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x : X) (y : Y) (coins : ProtocolNode p → Bool) (v : ProtocolNode p) (t : ℕ) : BlockState L :=
  walkState D j ε K_max L x y v (BlockState.init L) (walkCoinsBits coins v t)

theorem walkCoinsState_eq {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x : X) (y : Y) (coins : ProtocolNode p → Bool) (v : ProtocolNode p) (t : ℕ) :
    walkCoinsState D j ε K_max L x y coins v t =
      walkState D j ε K_max L x y v (BlockState.init L) (walkCoinsBits coins v t) := rfl

omit [Fintype X] [Fintype Y] in
theorem pathBitsFrom_walkPath_of_nonleaf {p : Protocol X Y Z} :
    ∀ (bs : List Bool) (v : ProtocolNode p),
      (∀ t, t < bs.length → (walkPath v (bs.take t)).isLeaf = false) →
      pathBitsFrom v (walkPath v bs) = some bs
  | [], v, _ => pathBitsFrom_self v
  | b :: bs, v, hnl => by
      have hv : v.isLeaf = false := hnl 0 (by simp)
      refine pathBitsFrom_stepChild hv b _ bs ?_
      refine pathBitsFrom_walkPath_of_nonleaf bs (ProtocolNode.stepChild v b) ?_
      intro t ht
      have h1 := hnl (t + 1) (by simpa using Nat.succ_lt_succ ht)
      simpa [List.take_succ_cons, walkPath] using h1

omit [Fintype X] [Fintype Y] in
theorem walkPath_of_pathBitsFrom :
    ∀ {q : Protocol X Y Z} (bs : List Bool) (v w : ProtocolNode q),
      pathBitsFrom v w = some bs → walkPath v bs = w
  | _, [], v, w, h => by
      induction v with
      | @root q =>
        cases w with
        | root => rfl
        | _ => simp [pathBitsFrom] at h
      | aliceFalse u ih =>
        cases w with
        | aliceFalse w' => exact congrArg _ (ih w' h)
        | _ => simp [pathBitsFrom] at h
      | aliceTrue u ih =>
        cases w with
        | aliceTrue w' => exact congrArg _ (ih w' h)
        | _ => simp [pathBitsFrom] at h
      | bobFalse u ih =>
        cases w with
        | bobFalse w' => exact congrArg _ (ih w' h)
        | _ => simp [pathBitsFrom] at h
      | bobTrue u ih =>
        cases w with
        | bobTrue w' => exact congrArg _ (ih w' h)
        | _ => simp [pathBitsFrom] at h
  | _, b :: bs, v, w, h => by
      exact walkPath_of_pathBitsFrom bs (ProtocolNode.stepChild v b) w
        (pathBitsFrom_stepChild_of_cons h)

/-- A path `bs` from `(v, st)` is a *stopped block path* if no strict prefix is stopped and the
endpoint is stopped. -/
@[expose] def IsStoppedPath {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x : X) (y : Y) (v : ProtocolNode p) (st : BlockState L) (bs : List Bool) : Prop :=
  (∀ t, t < bs.length →
    BlockState.stopped (walkPath v (bs.take t))
      (walkState D j ε K_max L x y v st (bs.take t)) = false) ∧
  BlockState.stopped (walkPath v bs) (walkState D j ε K_max L x y v st bs) = true

/-- Product of `refBit D` along a bit list `bs` starting at `v`. -/
@[expose] def pathRefProb {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) : ProtocolNode p → List Bool → ℝ≥0∞
  | _, [] => 1
  | v, b :: bs => ProtocolNode.refBit D v b * pathRefProb D (ProtocolNode.stepChild v b) bs

omit [Fintype X] [Fintype Y] in
@[simp]
theorem pathRefProb_nil {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (v : ProtocolNode p) : pathRefProb D v [] = 1 := rfl

omit [Fintype X] [Fintype Y] in
@[simp]
theorem pathRefProb_cons {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (v : ProtocolNode p) (b : Bool) (bs : List Bool) :
    pathRefProb D v (b :: bs) =
      ProtocolNode.refBit D v b * pathRefProb D (ProtocolNode.stepChild v b) bs := rfl

/-- Product of `stepBit` along a bit list `bs` starting at `v`. -/
@[expose] def pathStepProb {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (x : X) (y : Y) :
    ProtocolNode p → List Bool → ℝ≥0∞
  | _, [] => 1
  | v, b :: bs =>
      ProtocolNode.stepBit D j ε K_max x y v b *
        pathStepProb D j ε K_max x y (ProtocolNode.stepChild v b) bs

@[simp]
theorem pathStepProb_nil {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (x : X) (y : Y)
    (v : ProtocolNode p) : pathStepProb D j ε K_max x y v [] = 1 := rfl

@[simp]
theorem pathStepProb_cons {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (x : X) (y : Y)
    (v : ProtocolNode p) (b : Bool) (bs : List Bool) :
    pathStepProb D j ε K_max x y v (b :: bs) =
      ProtocolNode.stepBit D j ε K_max x y v b *
        pathStepProb D j ε K_max x y (ProtocolNode.stepChild v b) bs := rfl

omit [Fintype X] [Fintype Y] in
theorem pathRefProb_append {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (v : ProtocolNode p) (bs₁ bs₂ : List Bool) :
    pathRefProb D v (bs₁ ++ bs₂) = pathRefProb D v bs₁ * pathRefProb D (walkPath v bs₁) bs₂ := by
  induction bs₁ generalizing v with
  | nil => simp [pathRefProb, walkPath]
  | cons b bs ih => simp [pathRefProb, walkPath, ih, mul_assoc]

theorem pathStepProb_append {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (x : X) (y : Y)
    (v : ProtocolNode p) (bs₁ bs₂ : List Bool) :
    pathStepProb D j ε K_max x y v (bs₁ ++ bs₂) =
      pathStepProb D j ε K_max x y v bs₁ * pathStepProb D j ε K_max x y (walkPath v bs₁) bs₂ := by
  induction bs₁ generalizing v with
  | nil => simp [pathStepProb, walkPath]
  | cons b bs ih => simp [pathStepProb, walkPath, ih, mul_assoc]

/-- Exact likelihood-ratio factorization along ANY bit path `bs`:
`(pathStepProb v bs).toReal * (st.rA * st.rB) =
  (walkState v st bs).rA * (walkState v st bs).rB * (pathRefProb v bs).toReal`. -/
theorem pathStepProb_toReal_eq_ratios {n : ℕ} {O : Type*}
    {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) {ε : ℝ} (hε : ε < 1 / 2)
    (K_max : ℝ) (L : ℕ) (x : X) (y : Y) :
    ∀ (bs : List Bool) (v : ProtocolNode p) (st : BlockState L),
      (pathStepProb D j ε K_max x y v bs).toReal * (st.rA * st.rB) =
        (walkState D j ε K_max L x y v st bs).rA * (walkState D j ε K_max L x y v st bs).rB *
          (pathRefProb D v bs).toReal
  | [], v, st => by simp [pathStepProb, pathRefProb, walkState]
  | b :: bs, v, st => by
      have ih := pathStepProb_toReal_eq_ratios D j hε K_max L x y bs
        (ProtocolNode.stepChild v b) (BlockState.step D j ε K_max L x y v b st)
      simp only [pathStepProb, pathRefProb, walkState_cons, ENNReal.toReal_mul]
      have hstep :
          (ProtocolNode.stepBit D j ε K_max x y v b).toReal * (st.rA * st.rB) =
            (BlockState.step D j ε K_max L x y v b st).rA *
              (BlockState.step D j ε K_max L x y v b st).rB *
              (ProtocolNode.refBit D v b).toReal := by
        rw [ProtocolNode.stepBit_eq, BlockState.step_eq]
        dsimp only
        split_ifs with hB
        · have hr := ref_mul_safeRatio (ProtocolNode.bitB_support_subset D j hε K_max y v) b
          cases steepBit L (ProtocolNode.bitB D j ε K_max y v) (ProtocolNode.refBit D v) <;>
          · dsimp only; rw [← hr]; ring
        · have hr := ref_mul_safeRatio (ProtocolNode.bitA_support_subset D j hε K_max x v) b
          cases steepBit L (ProtocolNode.bitA D j ε K_max x v) (ProtocolNode.refBit D v) <;>
          · dsimp only; rw [← hr]; ring
      calc (ProtocolNode.stepBit D j ε K_max x y v b).toReal *
              (pathStepProb D j ε K_max x y (ProtocolNode.stepChild v b) bs).toReal *
              (st.rA * st.rB)
          = (pathStepProb D j ε K_max x y (ProtocolNode.stepChild v b) bs).toReal *
              ((ProtocolNode.stepBit D j ε K_max x y v b).toReal * (st.rA * st.rB)) := by ring
        _ = (pathStepProb D j ε K_max x y (ProtocolNode.stepChild v b) bs).toReal *
              ((BlockState.step D j ε K_max L x y v b st).rA *
                (BlockState.step D j ε K_max L x y v b st).rB *
                (ProtocolNode.refBit D v b).toReal) := by rw [hstep]
        _ = ((pathStepProb D j ε K_max x y (ProtocolNode.stepChild v b) bs).toReal *
              ((BlockState.step D j ε K_max L x y v b st).rA *
                (BlockState.step D j ε K_max L x y v b st).rB)) *
              (ProtocolNode.refBit D v b).toReal := by ring
        _ = _ := by rw [ih]; ring

/-- Exact evaluation of `blockDist` on ANY node `w`: equals `pathStepProb v bs` if
`pathBitsFrom v w = some bs` is a stopped path, and `0` otherwise. -/
theorem blockDist_apply_eq_pathStepProb {n : ℕ} {O : Type*}
    {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x : X) (y : Y) :
    ∀ (v : ProtocolNode p) (st : BlockState L) (w : ProtocolNode p),
      blockDist D j ε K_max L x y v st w =
        match pathBitsFrom v w with
        | some bs =>
            @ite ℝ≥0∞ (IsStoppedPath D j ε K_max L x y v st bs) (Classical.propDecidable _)
              (pathStepProb D j ε K_max x y v bs) 0
        | none => 0 := by
  classical
  suffices h : ∀ d : ℕ, ∀ (v : ProtocolNode p) (st : BlockState L) (w : ProtocolNode p),
      v.remDepth = d →
      blockDist D j ε K_max L x y v st w =
        match pathBitsFrom v w with
        | some bs =>
            if IsStoppedPath D j ε K_max L x y v st bs then pathStepProb D j ε K_max x y v bs
            else 0
        | none => 0 from fun v st w => h v.remDepth v st w rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro v st w hd
    cases hv : BlockState.stopped v st with
    | true =>
      rw [blockDist_of_stopped D j ε K_max L x y hv, PMF.pure_apply]
      by_cases hw : w = v
      · subst hw
        rw [pathBitsFrom_self]
        have hsp : IsStoppedPath D j ε K_max L x y w st [] :=
          ⟨fun _ ht => absurd ht (by simp), by simpa using hv⟩
        simp [hsp, pathStepProb]
      · simp only [hw, ↓reduceIte]
        cases hpb : pathBitsFrom v w with
        | none => rfl
        | some bs =>
          cases bs with
          | nil =>
            exfalso
            have := walkPath_of_pathBitsFrom [] v w hpb
            exact hw this.symm
          | cons b bs' =>
            have hnot : ¬IsStoppedPath D j ε K_max L x y v st (b :: bs') := fun hsp => by
              have h0 := hsp.1 0 (by simp)
              simp only [List.take_zero, walkPath_nil, walkState_nil] at h0
              rw [hv] at h0; cases h0
            simp [hnot]
    | false =>
      rw [blockDist_of_not_stopped D j ε K_max L x y hv, PMF.bind_apply, tsum_fintype,
        Fintype.sum_bool]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hnl : v.isLeaf = false :=
        BlockState.isLeaf_eq_false_of_not_stopped (Bool.eq_false_iff.mp hv)
      have hstF : BlockState.stopped v st = false := hv
      have ihF := ih _ (hd ▸ ProtocolNode.remDepth_stepChild_lt hnl false)
        (ProtocolNode.stepChild v false) (BlockState.step D j ε K_max L x y v false st) w rfl
      have ihT := ih _ (hd ▸ ProtocolNode.remDepth_stepChild_lt hnl true)
        (ProtocolNode.stepChild v true) (BlockState.step D j ε K_max L x y v true st) w rfl
      rw [ihF, ihT]
      cases hpb : pathBitsFrom v w with
      | none =>
        have hnf : pathBitsFrom (ProtocolNode.stepChild v false) w = none := by
          cases hf : pathBitsFrom (ProtocolNode.stepChild v false) w with
          | none => rfl
          | some bs => rw [pathBitsFrom_stepChild hnl false w bs hf] at hpb; cases hpb
        have hnt : pathBitsFrom (ProtocolNode.stepChild v true) w = none := by
          cases ht : pathBitsFrom (ProtocolNode.stepChild v true) w with
          | none => rfl
          | some bs => rw [pathBitsFrom_stepChild hnl true w bs ht] at hpb; cases hpb
        simp [hnf, hnt]
      | some bs =>
        cases bs with
        | nil =>
          have hEq : w = v := (walkPath_of_pathBitsFrom [] v w hpb).symm
          subst hEq
          have hnf : pathBitsFrom (ProtocolNode.stepChild w false) w = none := by
            cases hf : pathBitsFrom (ProtocolNode.stepChild w false) w with
            | none => rfl
            | some bs =>
              have := pathBitsFrom_stepChild hnl false w bs hf
              rw [pathBitsFrom_self] at this; cases this
          have hnt : pathBitsFrom (ProtocolNode.stepChild w true) w = none := by
            cases ht : pathBitsFrom (ProtocolNode.stepChild w true) w with
            | none => rfl
            | some bs =>
              have := pathBitsFrom_stepChild hnl true w bs ht
              rw [pathBitsFrom_self] at this; cases this
          have hnot : ¬IsStoppedPath D j ε K_max L x y w st [] := fun hsp => by
            have := hsp.2
            simp only [walkPath_nil, walkState_nil] at this
            rw [hv] at this; cases this
          simp [hnf, hnt, hnot]
        | cons b bs' =>
          have hchild_eq : pathBitsFrom (ProtocolNode.stepChild v b) w = some bs' := by
            have hw' : walkPath v (b :: bs') = w := walkPath_of_pathBitsFrom (b :: bs') v w hpb
            exact pathBitsFrom_stepChild_of_cons hpb
          have hother : pathBitsFrom (ProtocolNode.stepChild v (!b)) w = none := by
            cases ho : pathBitsFrom (ProtocolNode.stepChild v (!b)) w with
            | none => rfl
            | some bs'' =>
              have := pathBitsFrom_stepChild hnl (!b) w bs'' ho
              rw [hpb] at this; cases b <;> simp at this
          have hsp_iff : IsStoppedPath D j ε K_max L x y v st (b :: bs') ↔
              IsStoppedPath D j ε K_max L x y (ProtocolNode.stepChild v b)
                (BlockState.step D j ε K_max L x y v b st) bs' := by
            constructor
            · rintro ⟨h1, h2⟩
              refine ⟨fun t ht => ?_, h2⟩
              have := h1 (t + 1) (by simpa using Nat.succ_lt_succ ht)
              simpa [List.take_succ_cons] using this
            · rintro ⟨h1, h2⟩
              refine ⟨fun t ht => ?_, h2⟩
              cases t with
              | zero => simpa using hstF
              | succ t =>
                have := h1 t (by simpa using Nat.lt_of_succ_lt_succ ht)
                simpa [List.take_succ_cons] using this
          cases b
          · simp only [Bool.not_false] at hother
            rw [hchild_eq, hother]; dsimp only; rw [hsp_iff]
            split_ifs <;> simp [pathStepProb]
          · simp only [Bool.not_true] at hother
            rw [hchild_eq, hother]; dsimp only; rw [hsp_iff]
            split_ifs <;> simp [pathStepProb]

omit [Fintype X] [Fintype Y] in
/-- Probability under `coins ~ PMF.pi (refBit D)` that `walkCoinsBits coins v bs.length = bs`
for a bit list `bs` along non-leaf nodes equals `pathRefProb D v bs`. -/
theorem prob_walkCoinsBits_eq {n : ℕ} {O : Type*}
    {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (v : ProtocolNode p) (bs : List Bool)
    (hnl : ∀ t, t < bs.length → (walkPath v (bs.take t)).isLeaf = false) :
    ∑ coins : ProtocolNode p → Bool,
      (if walkCoinsBits coins v bs.length = bs then PMF.pi (ProtocolNode.refBit D) coins else 0) =
      pathRefProb D v bs := by
  classical
  -- Nodes `u t = walkPath v (bs.take t)` for `t < bs.length` have strictly decreasing `remDepth`,
  -- hence are pairwise distinct!
  let u : Fin bs.length → ProtocolNode p := fun t => walkPath v (bs.take t.1)
  have hdec : ∀ t₁ t₂ : Fin bs.length, t₁.1 < t₂.1 → (u t₂).remDepth < (u t₁).remDepth := by
    intro t₁ t₂ hlt
    have hstep : ∀ s (hs : s + 1 < bs.length),
        (walkPath v (bs.take (s + 1))).remDepth < (walkPath v (bs.take s)).remDepth := by
      intro s hs
      have htake : bs.take (s + 1) = bs.take s ++ [bs[s]] :=
        List.take_succ_eq_append_getElem (Nat.lt_of_succ_lt hs)
      rw [htake, walkPath_append, walkPath, walkPath]
      exact ProtocolNode.remDepth_stepChild_lt (hnl s (Nat.lt_of_succ_lt hs)) _
    have hind : ∀ k, t₁.1 + k + 1 < bs.length →
        (walkPath v (bs.take (t₁.1 + k + 1))).remDepth < (walkPath v (bs.take t₁.1)).remDepth := by
      intro k
      induction k with
      | zero => intro h0; exact hstep t₁.1 h0
      | succ k ih =>
        intro hk
        exact (hstep (t₁.1 + k + 1) hk).trans (ih (by omega))
    have hEq : t₂.1 = t₁.1 + (t₂.1 - t₁.1 - 1) + 1 := by omega
    have := hind (t₂.1 - t₁.1 - 1) (by omega)
    simpa [u, ← hEq] using this
  have hu_inj : Function.Injective u := by
    intro t₁ t₂ hEq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have := hdec t₁ t₂ hlt; rw [hEq] at this; exact lt_irrefl _ this
    · have := hdec t₂ t₁ hgt; rw [hEq] at this; exact lt_irrefl _ this
  let S : Finset (ProtocolNode p) := Finset.univ.image u
  let target : ProtocolNode p → Bool := fun node =>
    if h : ∃ t : Fin bs.length, u t = node then bs[h.choose.1] else false
  have htarget_u : ∀ t : Fin bs.length, target (u t) = bs[t.1] := fun t => by
    have hex : ∃ t' : Fin bs.length, u t' = u t := ⟨t, rfl⟩
    simp only [target, hex, ↓reduceDIte]
    have hEq : hex.choose = t := hu_inj hex.choose_spec
    simp [hEq]
  have hiff : ∀ coins : ProtocolNode p → Bool,
      walkCoinsBits coins v bs.length = bs ↔ ∀ node ∈ S, coins node = target node := by
    intro coins
    constructor
    · intro hEq node hnode
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hnode
      rw [htarget_u]
      have hlen : (walkCoinsBits coins v bs.length).length = bs.length := by
        have hL : ∀ k, (walkCoinsBits coins v k).length = k := fun k => by
          induction k with
          | zero => rfl
          | succ k ih => simp [walkCoinsBits, ih]
        exact hL _
      have hpref : ∀ k (hk : k ≤ bs.length), walkCoinsBits coins v k = bs.take k := by
        intro k hk
        have htake_c : ∀ m, k ≤ m → (walkCoinsBits coins v m).take k = walkCoinsBits coins v k := by
          intro m
          induction m with
          | zero => intro h0; simp [Nat.le_zero.mp h0, walkCoinsBits]
          | succ m ihm =>
            intro hm
            by_cases hkm : k = m + 1
            · subst hkm
              have hL : (walkCoinsBits coins v (m + 1)).length = m + 1 := by
                have hL' : ∀ r, (walkCoinsBits coins v r).length = r := fun r => by
                  induction r with
                  | zero => rfl
                  | succ r ihr => simp [walkCoinsBits, ihr]
                exact hL' _
              rw [List.take_of_length_le hL.le]
            · rw [walkCoinsBits, List.take_append_of_le_length]
              · exact ihm (by omega)
              · have hL' : ∀ r, (walkCoinsBits coins v r).length = r := fun r => by
                  induction r with
                  | zero => rfl
                  | succ r ihr => simp [walkCoinsBits, ihr]
                rw [hL']; omega
        rw [← htake_c bs.length hk, hEq]
      have hsucc := hpref (t.1 + 1) (Nat.succ_le_of_lt t.2)
      have ht_take := hpref t.1 t.2.le
      have htake_bs : bs.take (t.1 + 1) = bs.take t.1 ++ [bs[t.1]] :=
        List.take_succ_eq_append_getElem t.2
      rw [walkCoinsBits, ht_take, htake_bs] at hsucc
      have hlast := List.append_cancel_left hsucc
      have hbit : coins (walkCoins coins v t.1) = bs[t.1] := List.cons.inj hlast |>.1
      have hu_eq : walkCoins coins v t.1 = u t := by
        rw [← walkPath_walkCoinsBits, ht_take]
      rwa [hu_eq] at hbit
    · intro hall
      have hind : ∀ k (hk : k ≤ bs.length), walkCoinsBits coins v k = bs.take k := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [walkCoinsBits, ih (by omega), List.take_succ_eq_append_getElem (by omega)]
          congr 1; congr 1
          have hu_eq : walkCoins coins v k = u ⟨k, by omega⟩ := by
            rw [← walkPath_walkCoinsBits, ih (by omega)]
          rw [hu_eq, hall (u ⟨k, by omega⟩) (Finset.mem_image_of_mem u (Finset.mem_univ _)),
            htarget_u]
      simpa using hind bs.length le_rfl
  have hsum_eq :
      ∑ coins : ProtocolNode p → Bool,
        (if walkCoinsBits coins v bs.length = bs then PMF.pi (ProtocolNode.refBit D) coins else 0) =
      ∑ coins : ProtocolNode p → Bool,
        (if ∀ node ∈ S, coins node =
          target node then PMF.pi (ProtocolNode.refBit D) coins else 0) :=
    Finset.sum_congr rfl fun coins _ => by simp only [hiff coins]
  rw [hsum_eq, pi_prob_agree_on]
  rw [Finset.prod_image (fun a _ b _ hab => hu_inj hab)]
  have hprod : ∏ t : Fin bs.length, ProtocolNode.refBit D (u t) (target (u t)) =
      pathRefProb D v bs := by
    simp_rw [htarget_u]
    dsimp only [u]
    clear hdec hu_inj S target htarget_u hiff hsum_eq u
    induction bs generalizing v with
    | nil => simp [pathRefProb]
    | cons b bs ih =>
      change (∏ x : Fin (bs.length + 1),
          ProtocolNode.refBit D (walkPath v (List.take x.1 (b :: bs)))
            ((b :: bs)[x.1]'(by simpa using x.2))) =
        pathRefProb D v (b :: bs)
      rw [Fin.prod_univ_succ]
      simp only [List.take_zero, walkPath, Fin.val_zero, List.getElem_cons_zero, pathRefProb]
      congr 1
      have ih' := ih (ProtocolNode.stepChild v b) (fun t ht => by
        have := hnl (t + 1) (by simpa using Nat.succ_lt_succ ht)
        simpa [List.take_succ_cons, walkPath] using this)
      exact ih'
  exact hprod

/-! ### 3. Public-coin seed, single-attempt rejection sampler, and exact acceptance probability -/

/-- One-attempt public-coin seed type (independent of `(x, y)`). -/
abbrev AttemptSeed {X Y O : Type*} {n : ℕ} (p : Protocol (Fin n → X) (Fin n → Y) O) (L : ℕ) :
    Type _ :=
  Option (Bool × Fin L) ×
  (ProtocolNode p → Bool) ×
  (∀ k : Fin L, Fin (2 ^ (k.1 + 1))) ×
  (ProtocolNode p × ProtocolNode p × X → Bool) ×
  (ProtocolNode p × ProtocolNode p × Y → Bool) ×
  (ProtocolNode p × ProtocolNode p × Fin L × X → Bool) ×
  (ProtocolNode p × ProtocolNode p × Fin L × Y → Bool)

/-- Alice's acceptance probability for a regular block endpoint `(v, w)` on input `x`. -/
@[expose] def regAccProbA {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ) (y₀ : Y)
    (v w : ProtocolNode p) (x : X) : ℝ :=
  min 1 ((finalState D j ε K_max L x y₀ v (BlockState.init L) w).rA / 16)

theorem regAccProbA_eq {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ) (y₀ : Y)
    (v w : ProtocolNode p) (x : X) :
    regAccProbA D j ε K_max L y₀ v w x =
      min 1 ((finalState D j ε K_max L x y₀ v (BlockState.init L) w).rA / 16) := rfl

theorem regAccProbA_le_one {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ) (y₀ : Y)
    (v w : ProtocolNode p) (x : X) : regAccProbA D j ε K_max L y₀ v w x ≤ 1 :=
  min_le_left _ _

/-- Bob's acceptance probability for a regular block endpoint `(v, w)` on input `y`. -/
@[expose] def regAccProbB {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ) (x₀ : X)
    (v w : ProtocolNode p) (y : Y) : ℝ :=
  min 1 ((finalState D j ε K_max L x₀ y v (BlockState.init L) w).rB / 16)

theorem regAccProbB_eq {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ) (x₀ : X)
    (v w : ProtocolNode p) (y : Y) :
    regAccProbB D j ε K_max L x₀ v w y =
      min 1 ((finalState D j ε K_max L x₀ y v (BlockState.init L) w).rB / 16) := rfl

theorem regAccProbB_le_one {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ) (x₀ : X)
    (v w : ProtocolNode p) (y : Y) : regAccProbB D j ε K_max L x₀ v w y ≤ 1 :=
  min_le_left _ _

/-- Alice's acceptance probability for a steep jump in bucket `k` at parent `u` from `v`. -/
@[expose] def steepAccProbA {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ) (y₀ : Y)
    (v u : ProtocolNode p) (k : Fin L) (x : X) : ℝ :=
  let bStar := match steepBit L (ProtocolNode.bitA D j ε K_max x u) (ProtocolNode.refBit D u) with
    | some (b, _) => b
    | none => false
  min 1 ((finalState D j ε K_max L x y₀ v (BlockState.init L) u).rA *
    (ProtocolNode.bitA D j ε K_max x u bStar).toReal * (2 : ℝ) ^ (k.1 + 1) / 16)

theorem steepAccProbA_eq {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ) (y₀ : Y)
    (v u : ProtocolNode p) (k : Fin L) (x : X) :
    steepAccProbA D j ε K_max L y₀ v u k x =
      let bStar :=
        match steepBit L (ProtocolNode.bitA D j ε K_max x u) (ProtocolNode.refBit D u) with
        | some (b, _) => b
        | none => false
      min 1 ((finalState D j ε K_max L x y₀ v (BlockState.init L) u).rA *
        (ProtocolNode.bitA D j ε K_max x u bStar).toReal * (2 : ℝ) ^ (k.1 + 1) / 16) := rfl

theorem steepAccProbA_le_one {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ) (y₀ : Y)
    (v u : ProtocolNode p) (k : Fin L) (x : X) : steepAccProbA D j ε K_max L y₀ v u k x ≤ 1 :=
  min_le_left _ _

/-- Bob's acceptance probability for a steep jump in bucket `k` at parent `u` from `v`. -/
@[expose] def steepAccProbB {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ) (x₀ : X)
    (v u : ProtocolNode p) (k : Fin L) (y : Y) : ℝ :=
  let bStar := match steepBit L (ProtocolNode.bitB D j ε K_max y u) (ProtocolNode.refBit D u) with
    | some (b, _) => b
    | none => false
  min 1 ((finalState D j ε K_max L x₀ y v (BlockState.init L) u).rB *
    (ProtocolNode.bitB D j ε K_max y u bStar).toReal * (2 : ℝ) ^ (k.1 + 1) / 16)

theorem steepAccProbB_eq {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ) (x₀ : X)
    (v u : ProtocolNode p) (k : Fin L) (y : Y) :
    steepAccProbB D j ε K_max L x₀ v u k y =
      let bStar :=
        match steepBit L (ProtocolNode.bitB D j ε K_max y u) (ProtocolNode.refBit D u) with
        | some (b, _) => b
        | none => false
      min 1 ((finalState D j ε K_max L x₀ y v (BlockState.init L) u).rB *
        (ProtocolNode.bitB D j ε K_max y u bStar).toReal * (2 : ℝ) ^ (k.1 + 1) / 16) := rfl

theorem steepAccProbB_le_one {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ) (x₀ : X)
    (v u : ProtocolNode p) (k : Fin L) (y : Y) : steepAccProbB D j ε K_max L x₀ v u k y ≤ 1 :=
  min_le_left _ _

/-- Product distribution on the 6 non-option components of `AttemptSeed p L`. -/
@[expose] def attemptRestPMF {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x₀ : X) (y₀ : Y) :
    PMF ((ProtocolNode p → Bool) ×
      (∀ k : Fin L, Fin (2 ^ (k.1 + 1))) ×
      (ProtocolNode p × ProtocolNode p × X → Bool) ×
      (ProtocolNode p × ProtocolNode p × Y → Bool) ×
      (ProtocolNode p × ProtocolNode p × Fin L × X → Bool) ×
      (ProtocolNode p × ProtocolNode p × Fin L × Y → Bool)) :=
  let μCoins : PMF (ProtocolNode p → Bool) := PMF.pi (ProtocolNode.refBit D)
  let μIdx : PMF (∀ k : Fin L, Fin (2 ^ (k.1 + 1))) :=
    PMF.pi fun k => PMF.uniformOfFintype (Fin (2 ^ (k.1 + 1)))
  let μRegA : PMF (ProtocolNode p × ProtocolNode p × X → Bool) :=
    PMF.pi fun q => pBiasedBit (regAccProbA D j ε K_max L y₀ q.1 q.2.1 q.2.2)
      (regAccProbA_le_one D j ε K_max L y₀ q.1 q.2.1 q.2.2)
  let μRegB : PMF (ProtocolNode p × ProtocolNode p × Y → Bool) :=
    PMF.pi fun q => pBiasedBit (regAccProbB D j ε K_max L x₀ q.1 q.2.1 q.2.2)
      (regAccProbB_le_one D j ε K_max L x₀ q.1 q.2.1 q.2.2)
  let μSteepA : PMF (ProtocolNode p × ProtocolNode p × Fin L × X → Bool) :=
    PMF.pi fun q =>
      pBiasedBit (steepAccProbA D j ε K_max L y₀ q.1 q.2.1 q.2.2.1 q.2.2.2)
        (steepAccProbA_le_one D j ε K_max L y₀ q.1 q.2.1 q.2.2.1 q.2.2.2)
  let μSteepB : PMF (ProtocolNode p × ProtocolNode p × Fin L × Y → Bool) :=
    PMF.pi fun q =>
      pBiasedBit (steepAccProbB D j ε K_max L x₀ q.1 q.2.1 q.2.2.1 q.2.2.2)
        (steepAccProbB_le_one D j ε K_max L x₀ q.1 q.2.1 q.2.2.1 q.2.2.2)
  pairProdDist μCoins
    (pairProdDist μIdx
      (pairProdDist μRegA
        (pairProdDist μRegB
          (pairProdDist μSteepA μSteepB))))

theorem attemptRestPMF_eq {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x₀ : X) (y₀ : Y) :
    attemptRestPMF D j ε K_max L x₀ y₀ =
      pairProdDist (PMF.pi (ProtocolNode.refBit D))
        (pairProdDist (PMF.pi fun k : Fin L => PMF.uniformOfFintype (Fin (2 ^ (k.1 + 1))))
          (pairProdDist
            (PMF.pi fun q : ProtocolNode p × ProtocolNode p × X =>
              pBiasedBit (regAccProbA D j ε K_max L y₀ q.1 q.2.1 q.2.2)
                (regAccProbA_le_one D j ε K_max L y₀ q.1 q.2.1 q.2.2))
            (pairProdDist
              (PMF.pi fun q : ProtocolNode p × ProtocolNode p × Y =>
                pBiasedBit (regAccProbB D j ε K_max L x₀ q.1 q.2.1 q.2.2)
                  (regAccProbB_le_one D j ε K_max L x₀ q.1 q.2.1 q.2.2))
              (pairProdDist
                (PMF.pi fun q : ProtocolNode p × ProtocolNode p × Fin L × X =>
                  pBiasedBit (steepAccProbA D j ε K_max L y₀ q.1 q.2.1 q.2.2.1 q.2.2.2)
                    (steepAccProbA_le_one D j ε K_max L y₀ q.1 q.2.1 q.2.2.1 q.2.2.2))
                (PMF.pi fun q : ProtocolNode p × ProtocolNode p × Fin L × Y =>
                  pBiasedBit (steepAccProbB D j ε K_max L x₀ q.1 q.2.1 q.2.2.1 q.2.2.2)
                    (steepAccProbB_le_one D j ε K_max L x₀ q.1 q.2.1 q.2.2.1 q.2.2.2)))))) := rfl

/-- Product distribution on `AttemptSeed p L` (independent of `(x, y)`). -/
@[expose] def attemptSeedPMF {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x₀ : X) (y₀ : Y) : PMF (AttemptSeed p L) :=
  pairProdDist (PMF.uniformOfFintype (Option (Bool × Fin L)))
    (attemptRestPMF D j ε K_max L x₀ y₀)

theorem attemptSeedPMF_eq {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x₀ : X) (y₀ : Y) :
    attemptSeedPMF (p := p) D j ε K_max L x₀ y₀ =
      pairProdDist (PMF.uniformOfFintype (Option (Bool × Fin L)))
        (attemptRestPMF (p := p) D j ε K_max L x₀ y₀) := rfl

/-- Alice's local steep trigger predicate for bucket `k` at `(u, st)`. -/
@[expose] def aliceSteepTrig {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (k : Fin L) (targetIdx : ℕ) (x : X) (u : ProtocolNode p) (st : BlockState L) : Bool :=
  !u.isBobNode &&
    match steepBit L (ProtocolNode.bitA D j ε K_max x u) (ProtocolNode.refBit D u) with
    | some (_, k') => (k' == k) && decide (st.cA k = targetIdx)
    | none => false

theorem aliceSteepTrig_eq {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (k : Fin L) (targetIdx : ℕ) (x : X) (u : ProtocolNode p) (st : BlockState L) :
    aliceSteepTrig D j ε K_max L k targetIdx x u st =
      (!u.isBobNode &&
        match steepBit L (ProtocolNode.bitA D j ε K_max x u) (ProtocolNode.refBit D u) with
        | some (_, k') => (k' == k) && decide (st.cA k = targetIdx)
        | none => false) := rfl

/-- Bob's local steep trigger predicate for bucket `k` at `(u, st)`. -/
@[expose] def bobSteepTrig {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (k : Fin L) (targetIdx : ℕ) (y : Y) (u : ProtocolNode p) (st : BlockState L) : Bool :=
  u.isBobNode &&
    match steepBit L (ProtocolNode.bitB D j ε K_max y u) (ProtocolNode.refBit D u) with
    | some (_, k') => (k' == k) && decide (st.cB k = targetIdx)
    | none => false

theorem bobSteepTrig_eq {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (k : Fin L) (targetIdx : ℕ) (y : Y) (u : ProtocolNode p) (st : BlockState L) :
    bobSteepTrig D j ε K_max L k targetIdx y u st =
      (u.isBobNode &&
        match steepBit L (ProtocolNode.bitB D j ε K_max y u) (ProtocolNode.refBit D u) with
        | some (_, k') => (k' == k) && decide (st.cB k = targetIdx)
        | none => false) := rfl

/-- Deterministic outcome `Option (ProtocolNode p)` of one rejection-sampling attempt from `v`. -/
@[expose] def attemptStep {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x₀ : X) (y₀ : Y) (s : AttemptSeed p L) (v : ProtocolNode p) (x : X) (y : Y) :
    Option (ProtocolNode p) :=
  let ⟨opt, coins, idx, accRegA, accRegB, accSteepA, accSteepB⟩ := s
  let dA_reg := firstStop (fun t =>
    BlockState.stoppedA (walkCoins coins v t)
      (walkCoinsState D j ε K_max L x y₀ coins v t)) 0 p.depth
  let dB_reg := firstStop (fun t =>
    BlockState.stoppedB (walkCoins coins v t)
      (walkCoinsState D j ε K_max L x₀ y coins v t)) 0 p.depth
  match opt with
  | none =>
      let d := min dA_reg dB_reg
      let w := walkCoins coins v d
      let okA := !(walkCoinsState D j ε K_max L x y₀ coins v d).steepA && accRegA (v, w, x)
      let okB := !(walkCoinsState D j ε K_max L x₀ y coins v d).steepB && accRegB (v, w, y)
      if okA && okB then some w else none
  | some (false, k) =>
      let dA := firstStop (fun t =>
        let u := walkCoins coins v t
        let st := walkCoinsState D j ε K_max L x y₀ coins v t
        BlockState.stoppedA u st || aliceSteepTrig D j ε K_max L k (idx k).1 x u st) 0 p.depth
      let uA := walkCoins coins v dA
      let stA := walkCoinsState D j ε K_max L x y₀ coins v dA
      let forcedA := !BlockState.stoppedA uA stA &&
        aliceSteepTrig D j ε K_max L k (idx k).1 x uA stA
      let bStar := match steepBit L (ProtocolNode.bitA D j ε K_max x uA)
        (ProtocolNode.refBit D uA) with
        | some (b, _) => b
        | none => false
      let okA := forcedA && accSteepA (v, uA, k, x)
      let okB := decide (dA < dB_reg) && accRegB (v, uA, y)
      if okA && okB then some (ProtocolNode.stepChild uA bStar) else none
  | some (true, k) =>
      let dB := firstStop (fun t =>
        let u := walkCoins coins v t
        let st := walkCoinsState D j ε K_max L x₀ y coins v t
        BlockState.stoppedB u st || bobSteepTrig D j ε K_max L k (idx k).1 y u st) 0 p.depth
      let uB := walkCoins coins v dB
      let stB := walkCoinsState D j ε K_max L x₀ y coins v dB
      let forcedB := !BlockState.stoppedB uB stB && bobSteepTrig D j ε K_max L k (idx k).1 y uB stB
      let bStar := match steepBit L (ProtocolNode.bitB D j ε K_max y uB)
        (ProtocolNode.refBit D uB) with
        | some (b, _) => b
        | none => false
      let okB := forcedB && accSteepB (v, uB, k, y)
      let okA := decide (dB < dA_reg) && accRegA (v, uB, x)
      if okB && okA then some (ProtocolNode.stepChild uB bStar) else none

theorem attemptStep_none {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x₀ : X) (y₀ : Y) (coins : ProtocolNode p → Bool)
    (idx : ∀ k : Fin L, Fin (2 ^ (k.1 + 1)))
    (accRegA : ProtocolNode p × ProtocolNode p × X → Bool)
    (accRegB : ProtocolNode p × ProtocolNode p × Y → Bool)
    (accSteepA : ProtocolNode p × ProtocolNode p × Fin L × X → Bool)
    (accSteepB : ProtocolNode p × ProtocolNode p × Fin L × Y → Bool)
    (v : ProtocolNode p) (x : X) (y : Y) :
    attemptStep D j ε K_max L x₀ y₀
      (none, coins, idx, accRegA, accRegB, accSteepA, accSteepB) v x y =
      let dA_reg := firstStop (fun t =>
        BlockState.stoppedA (walkCoins coins v t)
          (walkCoinsState D j ε K_max L x y₀ coins v t)) 0 p.depth
      let dB_reg := firstStop (fun t =>
        BlockState.stoppedB (walkCoins coins v t)
          (walkCoinsState D j ε K_max L x₀ y coins v t)) 0 p.depth
      let d := min dA_reg dB_reg
      let w := walkCoins coins v d
      let okA := !(walkCoinsState D j ε K_max L x y₀ coins v d).steepA && accRegA (v, w, x)
      let okB := !(walkCoinsState D j ε K_max L x₀ y coins v d).steepB && accRegB (v, w, y)
      if okA && okB then some w else none := rfl

theorem attemptStep_some_false {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x₀ : X) (y₀ : Y) (k : Fin L) (coins : ProtocolNode p → Bool)
    (idx : ∀ k : Fin L, Fin (2 ^ (k.1 + 1)))
    (accRegA : ProtocolNode p × ProtocolNode p × X → Bool)
    (accRegB : ProtocolNode p × ProtocolNode p × Y → Bool)
    (accSteepA : ProtocolNode p × ProtocolNode p × Fin L × X → Bool)
    (accSteepB : ProtocolNode p × ProtocolNode p × Fin L × Y → Bool)
    (v : ProtocolNode p) (x : X) (y : Y) :
    attemptStep D j ε K_max L x₀ y₀
      (some (false, k), coins, idx, accRegA, accRegB, accSteepA, accSteepB) v x y =
      let dB_reg := firstStop (fun t =>
        BlockState.stoppedB (walkCoins coins v t)
          (walkCoinsState D j ε K_max L x₀ y coins v t)) 0 p.depth
      let dA := firstStop (fun t =>
        let u := walkCoins coins v t
        let st := walkCoinsState D j ε K_max L x y₀ coins v t
        BlockState.stoppedA u st || aliceSteepTrig D j ε K_max L k (idx k).1 x u st) 0 p.depth
      let uA := walkCoins coins v dA
      let stA := walkCoinsState D j ε K_max L x y₀ coins v dA
      let forcedA := !BlockState.stoppedA uA stA &&
        aliceSteepTrig D j ε K_max L k (idx k).1 x uA stA
      let bStar := match steepBit L (ProtocolNode.bitA D j ε K_max x uA)
        (ProtocolNode.refBit D uA) with
        | some (b, _) => b
        | none => false
      let okA := forcedA && accSteepA (v, uA, k, x)
      let okB := decide (dA < dB_reg) && accRegB (v, uA, y)
      if okA && okB then some (ProtocolNode.stepChild uA bStar) else none := rfl

theorem attemptStep_some_true {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x₀ : X) (y₀ : Y) (k : Fin L) (coins : ProtocolNode p → Bool)
    (idx : ∀ k : Fin L, Fin (2 ^ (k.1 + 1)))
    (accRegA : ProtocolNode p × ProtocolNode p × X → Bool)
    (accRegB : ProtocolNode p × ProtocolNode p × Y → Bool)
    (accSteepA : ProtocolNode p × ProtocolNode p × Fin L × X → Bool)
    (accSteepB : ProtocolNode p × ProtocolNode p × Fin L × Y → Bool)
    (v : ProtocolNode p) (x : X) (y : Y) :
    attemptStep D j ε K_max L x₀ y₀
      (some (true, k), coins, idx, accRegA, accRegB, accSteepA, accSteepB) v x y =
      let dA_reg := firstStop (fun t =>
        BlockState.stoppedA (walkCoins coins v t)
          (walkCoinsState D j ε K_max L x y₀ coins v t)) 0 p.depth
      let dB := firstStop (fun t =>
        let u := walkCoins coins v t
        let st := walkCoinsState D j ε K_max L x₀ y coins v t
        BlockState.stoppedB u st || bobSteepTrig D j ε K_max L k (idx k).1 y u st) 0 p.depth
      let uB := walkCoins coins v dB
      let stB := walkCoinsState D j ε K_max L x₀ y coins v dB
      let forcedB := !BlockState.stoppedB uB stB && bobSteepTrig D j ε K_max L k (idx k).1 y uB stB
      let bStar := match steepBit L (ProtocolNode.bitB D j ε K_max y uB)
        (ProtocolNode.refBit D uB) with
        | some (b, _) => b
        | none => false
      let okB := forcedB && accSteepB (v, uB, k, y)
      let okA := decide (dB < dA_reg) && accRegA (v, uB, x)
      if okB && okA then some (ProtocolNode.stepChild uB bStar) else none := rfl

/-- One-attempt Markov transition kernel on `ProtocolNode p`: stays at a leaf, otherwise updates
via `attemptStep`. -/
@[expose] def attemptKernel {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x₀ : X) (y₀ : Y) (x : X) (y : Y) (v : ProtocolNode p) : PMF (ProtocolNode p) :=
  if v.isLeaf then PMF.pure v
  else (attemptSeedPMF D j ε K_max L x₀ y₀).map fun s =>
    (attemptStep D j ε K_max L x₀ y₀ s v x y).getD v

theorem attemptKernel_eq {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x₀ : X) (y₀ : Y) (x : X) (y : Y) (v : ProtocolNode p) :
    attemptKernel D j ε K_max L x₀ y₀ x y v =
      if v.isLeaf then PMF.pure v
      else (attemptSeedPMF D j ε K_max L x₀ y₀).map fun s =>
        (attemptStep D j ε K_max L x₀ y₀ s v x y).getD v := rfl

/-- Helper: `bitA` is either equal to `refBit` or satisfies the `clipBit` lower bound. -/
theorem bitA_clip_or_eq {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) {ε : ℝ} (hε : ε < 1 / 2)
    (K_max : ℝ) (x : X) (u : ProtocolNode p) :
    ProtocolNode.bitA D j ε K_max x u = ProtocolNode.refBit D u ∨
      ∀ b : Bool, (ProtocolNode.bitA D j ε K_max x u b).toReal = 0 ∨
        ε < (ProtocolNode.bitA D j ε K_max x u b).toReal := by
  rw [ProtocolNode.bitA_eq, ProtocolNode.refBit_eq]
  cases h : u.subprotocol with
  | output _ => left; rfl
  | bob _ _ _ => left; rfl
  | alice s _ _ =>
    dsimp only
    split_ifs
    · right; intro b; exact clipBit_zero_or_gt hε _ b
    · left; rfl

/-- Helper: `bitB` is either equal to `refBit` or satisfies the `clipBit` lower bound. -/
theorem bitB_clip_or_eq {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) {ε : ℝ} (hε : ε < 1 / 2)
    (K_max : ℝ) (y : Y) (u : ProtocolNode p) :
    ProtocolNode.bitB D j ε K_max y u = ProtocolNode.refBit D u ∨
      ∀ b : Bool, (ProtocolNode.bitB D j ε K_max y u b).toReal = 0 ∨
        ε < (ProtocolNode.bitB D j ε K_max y u b).toReal := by
  rw [ProtocolNode.bitB_eq, ProtocolNode.refBit_eq]
  cases h : u.subprotocol with
  | output _ => left; rfl
  | alice _ _ _ => left; rfl
  | bob s _ _ =>
    dsimp only
    split_ifs
    · right; intro b; exact clipBit_zero_or_gt hε _ b
    · left; rfl

/-- Monotonicity of `cA k` and `cB k` along `walkState`, plus strict increase at steep nodes. -/
theorem walkState_cA_mono {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x : X) (y : Y) (k : Fin L) :
    ∀ (bs : List Bool) (v : ProtocolNode p) (st : BlockState L),
      st.cA k ≤ (walkState D j ε K_max L x y v st bs).cA k
  | [], _, _ => le_rfl
  | b :: bs, v, st => by
      have h1 : st.cA k ≤ (BlockState.step D j ε K_max L x y v b st).cA k := by
        rw [BlockState.step_eq]
        dsimp only
        split_ifs
        · cases steepBit L (ProtocolNode.bitB D j ε K_max y v) (ProtocolNode.refBit D v) <;>
            exact le_rfl
        · cases steepBit L (ProtocolNode.bitA D j ε K_max x v) (ProtocolNode.refBit D v) with
          | none => exact le_rfl
          | some bk =>
            dsimp only
            by_cases hk : k = bk.2
            · subst hk; simp
            · simp [Function.update_of_ne hk]
      exact h1.trans (walkState_cA_mono D j ε K_max L x y k bs _ _)

theorem walkState_cB_mono {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x : X) (y : Y) (k : Fin L) :
    ∀ (bs : List Bool) (v : ProtocolNode p) (st : BlockState L),
      st.cB k ≤ (walkState D j ε K_max L x y v st bs).cB k
  | [], _, _ => le_rfl
  | b :: bs, v, st => by
      have h1 : st.cB k ≤ (BlockState.step D j ε K_max L x y v b st).cB k := by
        rw [BlockState.step_eq]
        dsimp only
        split_ifs
        · cases steepBit L (ProtocolNode.bitB D j ε K_max y v) (ProtocolNode.refBit D v) with
          | none => exact le_rfl
          | some bk =>
            dsimp only
            by_cases hk : k = bk.2
            · subst hk; simp
            · simp [Function.update_of_ne hk]
        · cases steepBit L (ProtocolNode.bitA D j ε K_max x v) (ProtocolNode.refBit D v) <;>
            exact le_rfl
      exact h1.trans (walkState_cB_mono D j ε K_max L x y k bs _ _)

/-- Helper: extracting the `toReal` acceptance probability of one fixed coin coordinate in a product
of independent `PMF.pi`s! -/
theorem pairProdDist_map_apply_eq {α β γ : Type*} [Fintype α] [Finite β]
    (P : PMF α) (Q : PMF β) (f : α × β → γ) (c : γ) :
    ((pairProdDist P Q).map f) c =
      ∑ a : α, P a * (Q.map fun b => f (a, b)) c := by
  classical
  have := Fintype.ofFinite β
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [PMF.map_apply, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [pairProdDist_apply]
  split_ifs <;> simp


end DirectProductWalk

end Papers.arxiv_2411_03296
