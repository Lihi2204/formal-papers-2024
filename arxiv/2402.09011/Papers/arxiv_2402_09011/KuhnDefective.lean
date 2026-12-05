module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Gil, "Improved Deterministic
   Distributed Maximum Weight Independent Set Approximation in Sparse Graphs", arXiv:2402.09011,
   https://arxiv.org/abs/2402.09011. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09011.LinialColoring

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kuhn `⌊Δ / (2p)⌋`-Defective `O(p²)`-Coloring in `O(log* N)` CONGEST Rounds

This module formalizes Kuhn's deterministic `CONGEST` defective coloring subroutine (`[Kuhn09]`)
built on the 1-round polynomial color-reduction engine of `LinialColoring.lean`: given a graph `G`
with `G.maxDegree ≤ Δ`, unique identifiers `uid : V → Fin N`, and `1 ≤ p`, `kuhnDefectiveProtocol`
runs in `2 * Nat.logStar N + 3` rounds (1 integer word `< max 2 N` per message) and computes a
`((128 * p)²)`-coloring with monochromatic degree at most `Δ / (2 * p)` at every vertex.

## Main definitions

* `kuhnDefectiveState`, `kuhnDefectiveBound`, `kuhnDefectiveSchedule`, `kuhnDefectiveProtocol`:
  static telescoping-defect polynomial schedule and synchronous `CONGEST` `BroadcastProtocol`.

## Main results

* `kuhnDefective_spec`: `⌊Δ / (2p)⌋`-defective `((128 * p)²)`-coloring in
  `2 * Nat.logStar N + 3` synchronous `CONGEST` rounds.
-/

public section

namespace Papers.arxiv_2402_09011

open Cslib.Distributed.LocalGraph Finset

section KuhnDefective

/-- Static palette upper bound and `(q, r)` schedule for Kuhn's defective coloring with parameter
`p ≥ 1`. -/
@[expose] def kuhnDefectiveState (p N : ℕ) : ℕ → ℕ × (ℕ × ℕ)
  | 0 => (N, (0, 0))
  | t + 1 =>
    let m := (kuhnDefectiveState p N t).1
    let T := 2 * Nat.logStar N
    let qr : ℕ × ℕ :=
      if t < T then
        let s := T - t
        let r := max 1 (Nat.clog 2 m)
        (nextPrimeAfter (8 * p * s * (s + 1) * r), r)
      else if t = T then
        let r := max 1 (Nat.clog 2 m)
        (nextPrimeAfter (16 * p * r), r)
      else if t = T + 1 then
        (nextPrimeAfter (128 * p), 8)
      else
        (nextPrimeAfter (64 * p), 4)
    if qr.1 * qr.1 < m then (qr.1 * qr.1, qr) else (m, (0, 0))

/-- Active palette size bound after `t` rounds of Kuhn's defective-coloring schedule. -/
@[expose] def kuhnDefectiveBound (p N t : ℕ) : ℕ :=
  (kuhnDefectiveState p N t).1

/-- Prime-degree pair `(q, r)` executed in round `t` of Kuhn's defective-coloring protocol. -/
@[expose] def kuhnDefectiveSchedule (p N t : ℕ) : ℕ × ℕ :=
  (kuhnDefectiveState p N (t + 1)).2

private theorem kuhnDefectiveBound_antitone (p N : ℕ) :
    ∀ t, kuhnDefectiveBound p N (t + 1) ≤ kuhnDefectiveBound p N t := by
  intro t
  unfold kuhnDefectiveBound
  rw [kuhnDefectiveState]
  set m := (kuhnDefectiveState p N t).1
  set qr : ℕ × ℕ :=
    if t < 2 * Nat.logStar N then
      let s := 2 * Nat.logStar N - t
      let r := max 1 (Nat.clog 2 m)
      (nextPrimeAfter (8 * p * s * (s + 1) * r), r)
    else if t = 2 * Nat.logStar N then
      let r := max 1 (Nat.clog 2 m)
      (nextPrimeAfter (16 * p * r), r)
    else if t = 2 * Nat.logStar N + 1 then
      (nextPrimeAfter (128 * p), 8)
    else
      (nextPrimeAfter (64 * p), 4)
  by_cases h : qr.1 * qr.1 < m
  · simp only [h, ↓reduceIte]
    exact h.le
  · simp only [h, ↓reduceIte]
    exact le_rfl

private theorem kuhnDefectiveBound_le_N (p N : ℕ) :
    ∀ t, kuhnDefectiveBound p N t ≤ N := by
  intro t
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact (kuhnDefectiveBound_antitone p N t).trans ih

private theorem kuhnDefectiveSchedule_sq_le (p N t : ℕ) :
    (kuhnDefectiveSchedule p N t).1 = 0 ∨
      (kuhnDefectiveSchedule p N t).1 * (kuhnDefectiveSchedule p N t).1 ≤ max 2 N := by
  unfold kuhnDefectiveSchedule
  rw [kuhnDefectiveState]
  set m := (kuhnDefectiveState p N t).1
  set qr : ℕ × ℕ :=
    if t < 2 * Nat.logStar N then
      let s := 2 * Nat.logStar N - t
      let r := max 1 (Nat.clog 2 m)
      (nextPrimeAfter (8 * p * s * (s + 1) * r), r)
    else if t = 2 * Nat.logStar N then
      let r := max 1 (Nat.clog 2 m)
      (nextPrimeAfter (16 * p * r), r)
    else if t = 2 * Nat.logStar N + 1 then
      (nextPrimeAfter (128 * p), 8)
    else
      (nextPrimeAfter (64 * p), 4)
  by_cases h : qr.1 * qr.1 < m
  · simp only [h, ↓reduceIte]
    exact Or.inr (h.le.trans ((kuhnDefectiveBound_le_N p N t).trans (le_max_right 2 N)))
  · simp only [h, ↓reduceIte]
    exact Or.inl trivial

private theorem kuhnDefective_step_le {p N t : ℕ} (hp : 1 ≤ p)
    (ht : t < 2 * Nat.logStar N) :
    let s := 2 * Nat.logStar N - t
    let r := max 1 (Nat.clog 2 (kuhnDefectiveBound p N t))
    kuhnDefectiveBound p N (t + 1) ≤ (16 * p * s * (s + 1) * r) ^ 2 := by
  intro s r
  change (kuhnDefectiveState p N (t + 1)).1 ≤ (16 * p * s * (s + 1) * r) ^ 2
  rw [kuhnDefectiveState]
  simp only [ht, ↓reduceIte]
  have hr_eq : max 1 (Nat.clog 2 (kuhnDefectiveState p N t).1) = r := rfl
  have hs_eq : 2 * Nat.logStar N - t = s := rfl
  rw [hr_eq, hs_eq]
  set q := nextPrimeAfter (8 * p * s * (s + 1) * r)
  have hpos : 1 ≤ 8 * p * s * (s + 1) * r := by
    have hs : 1 ≤ s := by omega
    have hr : 1 ≤ r := le_max_left 1 _
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hp) hs) (by omega)) hr
  have hq : q ≤ 16 * p * s * (s + 1) * r := by
    have := nextPrimeAfter_le_two_mul hpos
    linarith
  have hqq : q * q ≤ (16 * p * s * (s + 1) * r) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul hq hq
  by_cases hlt : q * q < (kuhnDefectiveState p N t).1
  · simp only [hlt, ↓reduceIte]
    exact hqq
  · simp only [hlt, ↓reduceIte]
    omega

private theorem kuhnDefective_two_step_drop {p N : ℕ} (hp : 1 ≤ p)
    {t : ℕ} (ht : t + 1 < 2 * Nat.logStar N) {z : ℕ}
    (hzP : (384 * p) ^ 2 ≤ z) (hs_le : 2 * Nat.logStar N - t ≤ 2 * z)
    (hm : kuhnDefectiveBound p N t ≤ 2 ^ (2 ^ z)) :
    kuhnDefectiveBound p N (t + 2) ≤ 2 ^ z := by
  have hz64 : 64 ≤ z := by
    have : 64 ≤ (384 * p) ^ 2 := by nlinarith
    omega
  set s := 2 * Nat.logStar N - t
  have hs1 : s * (s + 1) ≤ 6 * z ^ 2 := by nlinarith
  have hm1 : kuhnDefectiveBound p N (t + 1) ≤ 2 ^ (4 * z) := by
    have h1 := kuhnDefective_step_le hp (by omega : t < 2 * Nat.logStar N)
    have hr1 : max 1 (Nat.clog 2 (kuhnDefectiveBound p N t)) ≤ 2 ^ z := by
      have := clog_two_le_of_le_two_pow hm
      have : 1 ≤ 2 ^ z := Nat.one_le_two_pow
      omega
    have hq1 : 16 * p * s * (s + 1) * max 1 (Nat.clog 2 (kuhnDefectiveBound p N t)) ≤
        96 * p * z ^ 2 * 2 ^ z := by
      have hss : 16 * p * (s * (s + 1)) ≤ 16 * p * (6 * z ^ 2) :=
        Nat.mul_le_mul_left _ hs1
      have hrew : 16 * p * s * (s + 1) = 16 * p * (s * (s + 1)) := by ring
      rw [hrew]
      exact (Nat.mul_le_mul hss hr1).trans_eq (by ring)
    have h96 : (96 * p) ^ 2 ≤ z := by nlinarith
    have hz5 : z ^ 5 ≤ 2 ^ (2 * z) := by
      have h7 : z ^ 7 ≤ 2 ^ z := pow_seven_le_two_pow hz64
      have h57 : z ^ 5 ≤ z ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
      exact (h57.trans h7).trans (Nat.pow_le_pow_right (by decide) (by omega))
    calc
      kuhnDefectiveBound p N (t + 1)
        ≤ (16 * p * s * (s + 1) * max 1 (Nat.clog 2 (kuhnDefectiveBound p N t))) ^ 2 := h1
      _ ≤ (96 * p * z ^ 2 * 2 ^ z) ^ 2 := Nat.pow_le_pow_left hq1 2
      _ = (96 * p) ^ 2 * z ^ 4 * (2 ^ z) ^ 2 := by ring
      _ ≤ z * z ^ 4 * (2 ^ z) ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h96)
      _ = z ^ 5 * 2 ^ (2 * z) := by rw [← pow_mul]; ring
      _ ≤ 2 ^ (2 * z) * 2 ^ (2 * z) := Nat.mul_le_mul_right _ hz5
      _ = 2 ^ (4 * z) := by rw [← pow_add]; congr 1; ring
  have h2 := kuhnDefective_step_le hp ht
  set s' := 2 * Nat.logStar N - (t + 1)
  have hs'1 : s' * (s' + 1) ≤ 6 * z ^ 2 := by
    have : s' ≤ 2 * z := by omega
    nlinarith
  have hr2 : max 1 (Nat.clog 2 (kuhnDefectiveBound p N (t + 1))) ≤ 4 * z := by
    have := clog_two_le_of_le_two_pow hm1
    omega
  have hq2 : 16 * p * s' * (s' + 1) * max 1 (Nat.clog 2 (kuhnDefectiveBound p N (t + 1))) ≤
      384 * p * z ^ 3 := by
    have hss : 16 * p * (s' * (s' + 1)) ≤ 16 * p * (6 * z ^ 2) :=
      Nat.mul_le_mul_left _ hs'1
    have hrew : 16 * p * s' * (s' + 1) = 16 * p * (s' * (s' + 1)) := by ring
    rw [hrew]
    exact (Nat.mul_le_mul hss hr2).trans_eq (by ring)
  calc
    kuhnDefectiveBound p N (t + 2)
      ≤ (16 * p * s' * (s' + 1) * max 1 (Nat.clog 2 (kuhnDefectiveBound p N (t + 1)))) ^ 2 := h2
    _ ≤ (384 * p * z ^ 3) ^ 2 := Nat.pow_le_pow_left hq2 2
    _ = (384 * p) ^ 2 * z ^ 6 := by ring
    _ ≤ z * z ^ 6 := Nat.mul_le_mul_right _ hzP
    _ = z ^ 7 := by ring
    _ ≤ 2 ^ z := pow_seven_le_two_pow hz64

private theorem kuhnDefectiveBound_tower_end {p N : ℕ} (hp : 1 ≤ p) :
    kuhnDefectiveBound p N (2 * Nat.logStar N) ≤ 2 ^ ((384 * p) ^ 2) := by
  let L := (384 * p) ^ 2
  have hL64 : 64 ≤ L := by dsimp only [L]; nlinarith
  have htower : ∀ j ≤ Nat.logStar N,
      kuhnDefectiveBound p N (2 * j) ≤ max (2 ^ L) (Nat.twoTower (Nat.logStar N - j)) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [Nat.mul_zero, Nat.sub_zero]
      exact (Nat.le_twoTower_logStar N).trans (le_max_right _ _)
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hsub : Nat.logStar N - j = (Nat.logStar N - (j + 1)) + 1 := by omega
      rw [hsub] at hprev
      rw [show 2 * (j + 1) = 2 * j + 2 by omega]
      have ht : 2 * j + 1 < 2 * Nat.logStar N := by omega
      have h2L : 2 ^ L ≤ 2 ^ (2 ^ L) := Nat.pow_le_pow_right (by decide) Nat.lt_two_pow_self.le
      cases hk : Nat.logStar N - (j + 1) with
      | zero =>
        rw [hk] at hprev
        have hs_le : 2 * Nat.logStar N - 2 * j ≤ 2 * L := by omega
        have hle_2L : kuhnDefectiveBound p N (2 * j) ≤ 2 ^ (2 ^ L) := by
          rcases le_max_iff.1 hprev with h1 | h2
          · exact h1.trans h2L
          · exact h2.trans (by
              have : Nat.twoTower 1 = 2 := rfl
              rw [this]
              exact le_trans (by decide : 2 ≤ 2 ^ 64)
                ((Nat.pow_le_pow_right (by decide) hL64).trans h2L))
        exact (kuhnDefective_two_step_drop hp ht le_rfl hs_le hle_2L).trans (le_max_left _ _)
      | succ s =>
        rw [hk] at hprev
        by_cases hsL : L ≤ Nat.twoTower s
        · have hs_le : 2 * Nat.logStar N - 2 * j ≤ 2 * Nat.twoTower s := by
            have hadd2 : ∀ k, 2 ≤ k → k + 2 ≤ Nat.twoTower k := by
              intro k hk
              induction k with
              | zero => omega
              | succ k ihk =>
                by_cases hk2 : k = 1
                · subst hk2; decide
                · have hk_ge : 2 ≤ k := by omega
                  have h1 := ihk hk_ge
                  have h2 : Nat.twoTower k < 2 ^ Nat.twoTower k := Nat.lt_two_pow_self
                  change k + 3 ≤ 2 ^ Nat.twoTower k
                  omega
            have hs_ge2 : 2 ≤ s := by
              by_contra hlt2
              push Not at hlt2
              have htw : Nat.twoTower s ≤ 2 := by
                cases s with
                | zero => decide
                | succ s' =>
                  cases s' with
                  | zero => decide
                  | succ _ => omega
              omega
            have h1 := hadd2 s hs_ge2
            omega
          have hle_tow : kuhnDefectiveBound p N (2 * j) ≤ Nat.twoTower (s + 2) := by
            rcases le_max_iff.1 hprev with h1 | h2
            · exact h1.trans (Nat.pow_le_pow_right (by decide)
                (hsL.trans Nat.lt_two_pow_self.le))
            · exact h2
          exact (kuhnDefective_two_step_drop hp ht hsL hs_le hle_tow).trans (le_max_right _ _)
        · have hs_le : 2 * Nat.logStar N - 2 * j ≤ 2 * L := by
            have hlt_t := Nat.lt_twoTower s
            omega
          have hle_2L : kuhnDefectiveBound p N (2 * j) ≤ 2 ^ (2 ^ L) := by
            rcases le_max_iff.1 hprev with h1 | h2
            · exact h1.trans h2L
            · exact h2.trans (Nat.pow_le_pow_right (by decide)
                (Nat.pow_le_pow_right (by decide) (by omega)))
          exact (kuhnDefective_two_step_drop hp ht le_rfl hs_le hle_2L).trans (le_max_left _ _)
  have h := htower (Nat.logStar N) le_rfl
  simp only [Nat.sub_self, Nat.twoTower_zero] at h
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  rw [max_eq_left h1] at h
  exact h

theorem kuhnDefectiveBound_final {p N : ℕ} (hp : 1 ≤ p) :
    kuhnDefectiveBound p N (linialRounds N) ≤ (128 * p) ^ 2 := by
  have hstep : kuhnDefectiveBound p N (2 * Nat.logStar N + 3) ≤
      nextPrimeAfter (64 * p) * nextPrimeAfter (64 * p) := by
    unfold kuhnDefectiveBound
    rw [kuhnDefectiveState]
    have h1 : ¬ 2 * Nat.logStar N + 2 < 2 * Nat.logStar N := by omega
    have h2 : ¬ 2 * Nat.logStar N + 2 = 2 * Nat.logStar N := by omega
    have h3 : ¬ 2 * Nat.logStar N + 2 = 2 * Nat.logStar N + 1 := by omega
    simp only [h1, h2, h3, ↓reduceIte]
    split_ifs with hlt
    · exact le_rfl
    · omega
  have hq : nextPrimeAfter (64 * p) ≤ 128 * p := by
    have := nextPrimeAfter_le_two_mul (by omega : 1 ≤ 64 * p)
    omega
  exact hstep.trans (by rw [sq]; exact Nat.mul_le_mul hq hq)

private theorem kuhnDefectiveSchedule_step_props {p N t : ℕ} (hp : 1 ≤ p)
    (ht : t < linialRounds N) :
    let qr := kuhnDefectiveSchedule p N t
    let m := kuhnDefectiveBound p N t
    (qr.1 = 0 ∧ kuhnDefectiveBound p N (t + 1) = m) ∨
    (qr.1.Prime ∧ m ≤ qr.1 ^ (qr.2 + 1) ∧ kuhnDefectiveBound p N (t + 1) = qr.1 * qr.1 ∧
      ((t < 2 * Nat.logStar N ∧
        8 * p * (2 * Nat.logStar N - t) * (2 * Nat.logStar N - t + 1) * qr.2 < qr.1) ∨
       (2 * Nat.logStar N ≤ t ∧ 16 * p * qr.2 < qr.1))) := by
  have hT1_le : kuhnDefectiveBound p N (2 * Nat.logStar N + 1) ≤ (32 * p * (384 * p) ^ 2) ^ 2 := by
    have h2T := kuhnDefectiveBound_tower_end (N := N) hp
    have hr : max 1 (Nat.clog 2 (kuhnDefectiveBound p N (2 * Nat.logStar N))) ≤ (384 * p) ^ 2 := by
      have := clog_two_le_of_le_two_pow h2T
      have : 1 ≤ (384 * p) ^ 2 := by nlinarith
      omega
    unfold kuhnDefectiveBound
    rw [kuhnDefectiveState]
    have hlt : ¬ 2 * Nat.logStar N < 2 * Nat.logStar N := by omega
    simp only [hlt, ↓reduceIte]
    set r := max 1 (Nat.clog 2 (kuhnDefectiveState p N (2 * Nat.logStar N)).1)
    have hq : nextPrimeAfter (16 * p * r) ≤ 32 * p * (384 * p) ^ 2 := by
      have hr1 : 1 ≤ r := le_max_left 1 _
      have hr' : r ≤ (384 * p) ^ 2 := hr
      have h1 := nextPrimeAfter_le_two_mul (by nlinarith : 1 ≤ 16 * p * r)
      have h2 : 2 * (16 * p * r) ≤ 32 * p * (384 * p) ^ 2 := by
        have := Nat.mul_le_mul_left (32 * p) hr'
        linarith
      exact h1.trans h2
    have hqq : nextPrimeAfter (16 * p * r) * nextPrimeAfter (16 * p * r) ≤
        (32 * p * (384 * p) ^ 2) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul hq hq
    split_ifs with hstep
    · exact hqq
    · omega
  have hT1_pow : kuhnDefectiveBound p N (2 * Nat.logStar N + 1) ≤
      (nextPrimeAfter (128 * p)) ^ (8 + 1) := by
    have hqgt : 128 * p ≤ nextPrimeAfter (128 * p) := (lt_nextPrimeAfter _).le
    have h1 : (32 * p * (384 * p) ^ 2) ^ 2 ≤ (128 * p) ^ 9 := by
      have hrew1 : (32 * p * (384 * p) ^ 2) ^ 2 = (32 * 384 ^ 2) ^ 2 * p ^ 6 := by ring
      have hrew2 : (128 * p) ^ 9 = 128 ^ 9 * p ^ 9 := by ring
      rw [hrew1, hrew2]
      have hcoef : (32 * 384 ^ 2) ^ 2 ≤ 128 ^ 9 := by decide
      have hp69 : p ^ 6 ≤ p ^ 9 := Nat.pow_le_pow_right hp (by omega)
      exact Nat.mul_le_mul hcoef hp69
    exact hT1_le.trans (h1.trans (Nat.pow_le_pow_left hqgt 9))
  have hT2_pow : kuhnDefectiveBound p N (2 * Nat.logStar N + 2) ≤
      (nextPrimeAfter (64 * p)) ^ (4 + 1) := by
    have hstep : kuhnDefectiveBound p N (2 * Nat.logStar N + 2) ≤
        nextPrimeAfter (128 * p) * nextPrimeAfter (128 * p) := by
      unfold kuhnDefectiveBound
      rw [kuhnDefectiveState]
      have h1 : ¬ 2 * Nat.logStar N + 1 < 2 * Nat.logStar N := by omega
      have h2 : ¬ 2 * Nat.logStar N + 1 = 2 * Nat.logStar N := by omega
      simp only [h1, h2, ↓reduceIte]
      split_ifs with hlt
      · exact le_rfl
      · omega
    have hq128 : nextPrimeAfter (128 * p) ≤ 256 * p := by
      have := nextPrimeAfter_le_two_mul (by omega : 1 ≤ 128 * p); omega
    have hm2 : kuhnDefectiveBound p N (2 * Nat.logStar N + 2) ≤ (256 * p) ^ 2 :=
      hstep.trans (by rw [sq]; exact Nat.mul_le_mul hq128 hq128)
    have hq64 : 64 * p ≤ nextPrimeAfter (64 * p) := (lt_nextPrimeAfter _).le
    have h1 : (256 * p) ^ 2 ≤ (64 * p) ^ 5 := by
      have hrew1 : (256 * p) ^ 2 = 256 ^ 2 * p ^ 2 := by ring
      have hrew2 : (64 * p) ^ 5 = 64 ^ 5 * p ^ 5 := by ring
      rw [hrew1, hrew2]
      exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hp (by omega))
    exact hm2.trans (h1.trans (Nat.pow_le_pow_left hq64 5))
  unfold kuhnDefectiveSchedule kuhnDefectiveBound
  rw [kuhnDefectiveState]
  by_cases h1 : t < 2 * Nat.logStar N
  · simp only [h1, ↓reduceIte]
    set m := (kuhnDefectiveState p N t).1
    set s := 2 * Nat.logStar N - t
    set r := max 1 (Nat.clog 2 m)
    set q := nextPrimeAfter (8 * p * s * (s + 1) * r)
    by_cases hlt : q * q < m
    · simp only [hlt, ↓reduceIte]
      exact Or.inr ⟨nextPrimeAfter_prime _, le_pow_succ_clog (nextPrimeAfter_prime _).two_le,
        trivial, Or.inl ⟨trivial, lt_nextPrimeAfter _⟩⟩
    · simp only [hlt, ↓reduceIte]
      exact Or.inl ⟨trivial, trivial⟩
  · by_cases h2 : t = 2 * Nat.logStar N
    · subst h2
      have h1' : ¬ 2 * Nat.logStar N < 2 * Nat.logStar N := by omega
      simp only [h1', ↓reduceIte]
      set m := (kuhnDefectiveState p N (2 * Nat.logStar N)).1
      set r := max 1 (Nat.clog 2 m)
      set q := nextPrimeAfter (16 * p * r)
      by_cases hlt : q * q < m
      · simp only [hlt, ↓reduceIte]
        exact Or.inr ⟨nextPrimeAfter_prime _, le_pow_succ_clog (nextPrimeAfter_prime _).two_le,
          trivial, Or.inr ⟨le_rfl, lt_nextPrimeAfter _⟩⟩
      · simp only [hlt, ↓reduceIte]
        exact Or.inl ⟨trivial, trivial⟩
    · by_cases h3 : t = 2 * Nat.logStar N + 1
      · subst h3
        have h1' : ¬ 2 * Nat.logStar N + 1 < 2 * Nat.logStar N := by omega
        have h2' : ¬ 2 * Nat.logStar N + 1 = 2 * Nat.logStar N := by omega
        simp only [h1', h2', ↓reduceIte]
        by_cases hlt :
            nextPrimeAfter (128 * p) * nextPrimeAfter (128 * p) <
              (kuhnDefectiveState p N (2 * Nat.logStar N + 1)).1
        · simp only [hlt, ↓reduceIte]
          refine Or.inr ⟨nextPrimeAfter_prime _, hT1_pow, trivial, Or.inr ⟨by omega, ?_⟩⟩
          have := lt_nextPrimeAfter (128 * p)
          omega
        · simp only [hlt, ↓reduceIte]
          exact Or.inl ⟨trivial, trivial⟩
      · have h4 : t = 2 * Nat.logStar N + 2 := by rw [linialRounds_eq] at ht; omega
        subst h4
        have h1' : ¬ 2 * Nat.logStar N + 2 < 2 * Nat.logStar N := by omega
        have h2' : ¬ 2 * Nat.logStar N + 2 = 2 * Nat.logStar N := by omega
        have h3' : ¬ 2 * Nat.logStar N + 2 = 2 * Nat.logStar N + 1 := by omega
        simp only [h1', h2', h3', ↓reduceIte]
        by_cases hlt :
            nextPrimeAfter (64 * p) * nextPrimeAfter (64 * p) <
              (kuhnDefectiveState p N (2 * Nat.logStar N + 2)).1
        · simp only [hlt, ↓reduceIte]
          refine Or.inr ⟨nextPrimeAfter_prime _, hT2_pow, trivial, Or.inr ⟨by omega, ?_⟩⟩
          have := lt_nextPrimeAfter (64 * p)
          omega
        · simp only [hlt, ↓reduceIte]
          exact Or.inl ⟨trivial, trivial⟩

/-- Telescoping bound `∑_{s=1}^T 1 / (s * (s + 1)) = 1 - 1 / (T + 1) ≤ 1`. -/
private theorem sum_inv_mul_succ_le_one (T : ℕ) :
    (∑ t ∈ Finset.range T, (1 : ℝ) / (((T - t : ℕ) : ℝ) * (((T - t : ℕ) : ℝ) + 1))) ≤ 1 := by
  have haux : ∀ n : ℕ,
      (∑ k ∈ Finset.range n, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1))) =
        1 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp [h1, h2]
      ring
  have hbij :
      (∑ t ∈ Finset.range T, (1 : ℝ) / (((T - t : ℕ) : ℝ) * (((T - t : ℕ) : ℝ) + 1))) =
      (∑ k ∈ Finset.range T, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1))) := by
    refine Finset.sum_bij (fun t _ => T - 1 - t) ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.mem_range] at ht ⊢; omega
    · intro a ha b hb hEq; simp only [Finset.mem_range] at ha hb; omega
    · intro k hk
      simp only [Finset.mem_range] at hk
      exact ⟨T - 1 - k, Finset.mem_range.2 (by omega), by omega⟩
    · intro t ht
      simp only [Finset.mem_range] at ht
      have heq : T - t = (T - 1 - t) + 1 := by omega
      rw [heq]
  rw [hbij, haux T]
  have : (0 : ℝ) ≤ 1 / ((T : ℝ) + 1) := by positivity
  linarith

/-- Kuhn's `⌊Δ / (2p)⌋`-defective `((128 * p)²)`-coloring `CONGEST` protocol. -/
@[expose] def kuhnDefectiveProtocol (p N : ℕ) :
    BroadcastProtocol (Fin N) (Fin (max 2 N)) (Fin (max 2 N)) ℕ :=
  polyScheduleProtocolBounded (kuhnDefectiveSchedule p N) N

/-- **Kuhn Defective Coloring Specification** (`[Kuhn09]`): on any graph `G` with `G.maxDegree ≤ Δ`,
injective UIDs `uid : V → Fin N`, and `1 ≤ p`, `kuhnDefectiveProtocol p N` runs in
`2 * Nat.logStar N + 3` synchronous `CONGEST` rounds (1 word `< max 2 N` per message) and outputs
a `((128 * p)²)`-coloring with monochromatic degree at most `Δ / (2 * p)` at every vertex. -/
theorem kuhnDefective_spec {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ p N : ℕ} (hp : 1 ≤ p) (hΔ : G.maxDegree ≤ Δ) (uid : V → Fin N)
    (huid : Function.Injective uid) :
    ProtocolHasCongestBandwidth (kuhnDefectiveProtocol p N) 1 (max 2 N) 0 ∧
    (∀ v : V,
      ((G.neighborFinset v).filter fun u =>
        (kuhnDefectiveProtocol p N).run G uid (linialRounds N) u =
          (kuhnDefectiveProtocol p N).run G uid (linialRounds N) v).card ≤ Δ / (2 * p)) ∧
    ∀ v : V, (kuhnDefectiveProtocol p N).run G uid (linialRounds N) v < (128 * p) ^ 2 := by
  refine ⟨protocolHasCongestBandwidth_polyScheduleBounded _ _, ?_⟩
  let P := polyScheduleProtocol (kuhnDefectiveSchedule p N) N
  let T := 2 * Nat.logStar N
  have heq : ∀ v, (kuhnDefectiveProtocol p N).run G uid (linialRounds N) v =
      P.state G uid (linialRounds N) v := fun v =>
    polyScheduleBounded_eq_unbounded G (kuhnDefectiveSchedule p N) N uid
      (kuhnDefectiveSchedule_sq_le p N) (linialRounds N) v
  let stepCost : ℕ → ℝ := fun t =>
    if t < T then (Δ : ℝ) / (8 * (p : ℝ) * (((T - t : ℕ) : ℝ) * (((T - t : ℕ) : ℝ) + 1)))
    else (Δ : ℝ) / (16 * (p : ℝ))
  have hinv : ∀ t ≤ linialRounds N,
      (∀ v : V,
        (((G.neighborFinset v).filter fun u =>
          P.state G uid t u = P.state G uid t v).card : ℝ) ≤
            ∑ i ∈ Finset.range t, stepCost i) ∧
      (∀ v : V, P.state G uid t v < kuhnDefectiveBound p N t) := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨fun v => ?_, fun v => (uid v).2⟩
      have h0 : ((G.neighborFinset v).filter fun u =>
          P.state G uid 0 u = P.state G uid 0 v).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u hu hEq
        exact ((SimpleGraph.mem_neighborFinset G v u).1 hu).ne' (huid (Fin.ext hEq))
      rw [h0]
      simp
    | succ t ih =>
      obtain ⟨ih_def, ih_lt⟩ := ih (by omega)
      have hst : ∀ v, P.state G uid (t + 1) v =
          polyColorStep (kuhnDefectiveSchedule p N t).1 (kuhnDefectiveSchedule p N t).2
            (P.state G uid t v) ((G.neighborFinset v).val.map (P.state G uid t)) := fun v => by
        rw [BroadcastProtocol.state_succ]
        rfl
      have hcost_nn : 0 ≤ stepCost t := by
        dsimp only [stepCost]
        split_ifs <;> positivity
      rcases kuhnDefectiveSchedule_step_props (N := N) hp (by omega : t < linialRounds N) with
        ⟨hq0, hm_eq⟩ | ⟨hqP, hpow, hm_eq, hqgt⟩
      · refine ⟨fun v => ?_, fun v => ?_⟩
        · have hsame : ((G.neighborFinset v).filter fun u =>
              P.state G uid (t + 1) u = P.state G uid (t + 1) v) =
              ((G.neighborFinset v).filter fun u =>
                P.state G uid t u = P.state G uid t v) := by
            ext u
            simp only [Finset.mem_filter, hst u, hst v, hq0, polyColorStep_zero]
          rw [hsame, Finset.sum_range_succ]
          linarith [ih_def v]
        · simp only [hst v, hq0, polyColorStep_zero, hm_eq]
          exact ih_lt v
      · refine ⟨fun v => ?_, fun v => ?_⟩
        · have hle := card_polyColorStep_eq_le (G.neighborFinset v) hqP
            (lt_of_lt_of_le (ih_lt v) hpow)
            (fun w _ => lt_of_lt_of_le (ih_lt w) hpow)
            (nbrsOf := fun w => (G.neighborFinset w).val.map (P.state G uid t)) rfl
          have hfilt_eq :
              ((G.neighborFinset v).filter fun u =>
                P.state G uid (t + 1) u = P.state G uid (t + 1) v) =
              ((G.neighborFinset v).filter fun u =>
                polyColorStep (kuhnDefectiveSchedule p N t).1 (kuhnDefectiveSchedule p N t).2
                  (P.state G uid t u) ((G.neighborFinset u).val.map (P.state G uid t)) =
                polyColorStep (kuhnDefectiveSchedule p N t).1 (kuhnDefectiveSchedule p N t).2
                  (P.state G uid t v) ((G.neighborFinset v).val.map (P.state G uid t))) := by
            ext u; simp only [Finset.mem_filter, hst u, hst v]
          rw [hfilt_eq]
          have hcast :
              ((((G.neighborFinset v).filter fun u =>
                polyColorStep (kuhnDefectiveSchedule p N t).1 (kuhnDefectiveSchedule p N t).2
                  (P.state G uid t u) ((G.neighborFinset u).val.map (P.state G uid t)) =
                polyColorStep (kuhnDefectiveSchedule p N t).1 (kuhnDefectiveSchedule p N t).2
                  (P.state G uid t v) ((G.neighborFinset v).val.map (P.state G uid t))).card : ℝ)) ≤
              (((G.neighborFinset v).filter fun u =>
                P.state G uid t u = P.state G uid t v).card : ℝ) +
              (((G.neighborFinset v).card * (kuhnDefectiveSchedule p N t).2 /
                (kuhnDefectiveSchedule p N t).1 : ℕ) : ℝ) := by
            exact_mod_cast hle
          have hdiv_le :
              (((G.neighborFinset v).card * (kuhnDefectiveSchedule p N t).2 /
                (kuhnDefectiveSchedule p N t).1 : ℕ) : ℝ) ≤ stepCost t := by
            have h1 : (((G.neighborFinset v).card * (kuhnDefectiveSchedule p N t).2 /
                (kuhnDefectiveSchedule p N t).1 : ℕ) : ℝ) ≤
                ((G.neighborFinset v).card : ℝ) * ((kuhnDefectiveSchedule p N t).2 : ℝ) /
                  ((kuhnDefectiveSchedule p N t).1 : ℝ) := by
              rw [le_div_iff₀ (Nat.cast_pos.2 hqP.pos)]
              exact_mod_cast Nat.div_mul_le_self _ _
            have hdeg : ((G.neighborFinset v).card : ℝ) ≤ (Δ : ℝ) := by
              exact_mod_cast
                (G.card_neighborFinset_eq_degree v ▸ (G.degree_le_maxDegree v).trans hΔ)
            have h2 : ((G.neighborFinset v).card : ℝ) * ((kuhnDefectiveSchedule p N t).2 : ℝ) /
                ((kuhnDefectiveSchedule p N t).1 : ℝ) ≤
                (Δ : ℝ) * ((kuhnDefectiveSchedule p N t).2 : ℝ) /
                  ((kuhnDefectiveSchedule p N t).1 : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdeg (Nat.cast_nonneg _))
                (Nat.cast_nonneg _)
            refine (h1.trans h2).trans ?_
            rcases hqgt with ⟨htT, hqbig⟩ | ⟨htT, hqbig⟩
            · have htT' : t < T := htT
              simp only [stepCost, htT', ↓reduceIte]
              have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp
              have hs_pos : (0 : ℝ) < ((T - t : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
              have hden_pos : (0 : ℝ) < 8 * (p : ℝ) *
                  (((T - t : ℕ) : ℝ) * (((T - t : ℕ) : ℝ) + 1)) := by positivity
              rw [div_le_div_iff₀ (Nat.cast_pos.2 hqP.pos) hden_pos]
              have hqR : 8 * (p : ℝ) * (((T - t : ℕ) : ℝ) * (((T - t : ℕ) : ℝ) + 1)) *
                  ((kuhnDefectiveSchedule p N t).2 : ℝ) ≤
                  ((kuhnDefectiveSchedule p N t).1 : ℝ) := by
                have hcast' :
                    ((8 * p * (T - t) * (T - t + 1) *
                      (kuhnDefectiveSchedule p N t).2 : ℕ) : ℝ) ≤
                      ((kuhnDefectiveSchedule p N t).1 : ℝ) := Nat.cast_le.2 hqbig.le
                push_cast at hcast'
                linarith
              nlinarith [Nat.cast_nonneg (α := ℝ) Δ]
            · have hnot : ¬ t < T := by omega
              simp only [stepCost, hnot, ↓reduceIte]
              have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp
              rw [div_le_div_iff₀ (Nat.cast_pos.2 hqP.pos) (by positivity)]
              have hqR : 16 * (p : ℝ) * ((kuhnDefectiveSchedule p N t).2 : ℝ) ≤
                  ((kuhnDefectiveSchedule p N t).1 : ℝ) := by
                have hcast' : ((16 * p * (kuhnDefectiveSchedule p N t).2 : ℕ) : ℝ) ≤
                    ((kuhnDefectiveSchedule p N t).1 : ℝ) := Nat.cast_le.2 hqbig.le
                push_cast at hcast'
                linarith
              nlinarith [Nat.cast_nonneg (α := ℝ) Δ]
          rw [Finset.sum_range_succ]
          linarith [ih_def v]
        · rw [hst v, hm_eq]
          exact polyColorStep_lt hqP.pos _ _ _
  obtain ⟨hdef, hlt⟩ := hinv (linialRounds N) le_rfl
  refine ⟨fun v => ?_, fun v => by
    rw [heq v]; exact lt_of_lt_of_le (hlt v) (kuhnDefectiveBound_final hp)⟩
  have hsum_le : (∑ i ∈ Finset.range (linialRounds N), stepCost i) ≤ (Δ : ℝ) / (2 * (p : ℝ)) := by
    have hsplit : (∑ i ∈ Finset.range (T + 3), stepCost i) =
        (∑ i ∈ Finset.range T, stepCost i) + stepCost T + stepCost (T + 1) + stepCost (T + 2) := by
      simp only [Finset.sum_range_succ, add_assoc]
    change (∑ i ∈ Finset.range (T + 3), stepCost i) ≤ _
    rw [hsplit]
    have hfirst : (∑ i ∈ Finset.range T, stepCost i) ≤ (Δ : ℝ) / (8 * (p : ℝ)) := by
      have hrew : (∑ i ∈ Finset.range T, stepCost i) =
          (Δ : ℝ) / (8 * (p : ℝ)) *
            ∑ i ∈ Finset.range T, (1 : ℝ) / (((T - i : ℕ) : ℝ) * (((T - i : ℕ) : ℝ) + 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hiT : i < T := Finset.mem_range.1 hi
        simp only [stepCost, hiT, ↓reduceIte]
        rw [div_mul_div_comm, mul_one, mul_assoc]
      rw [hrew]
      have h1 := sum_inv_mul_succ_le_one T
      have hnn : (0 : ℝ) ≤ (Δ : ℝ) / (8 * (p : ℝ)) := by positivity
      nlinarith
    have hT0 : stepCost T = (Δ : ℝ) / (16 * (p : ℝ)) := by simp [stepCost]
    have hT1 : stepCost (T + 1) = (Δ : ℝ) / (16 * (p : ℝ)) := by
      have hnot : ¬ T + 1 < T := by omega
      simp [stepCost, hnot]
    have hT2 : stepCost (T + 2) = (Δ : ℝ) / (16 * (p : ℝ)) := by
      have hnot : ¬ T + 2 < T := by omega
      simp [stepCost, hnot]
    rw [hT0, hT1, hT2]
    have hnn : (0 : ℝ) ≤ (Δ : ℝ) / (p : ℝ) := by positivity
    linarith [show (Δ : ℝ) / (8 * (p : ℝ)) + (Δ : ℝ) / (16 * (p : ℝ)) +
        (Δ : ℝ) / (16 * (p : ℝ)) + (Δ : ℝ) / (16 * (p : ℝ)) =
        5 / 16 * ((Δ : ℝ) / (p : ℝ)) by ring,
      show (Δ : ℝ) / (2 * (p : ℝ)) = 1 / 2 * ((Δ : ℝ) / (p : ℝ)) by ring]
  have hcardR : (((G.neighborFinset v).filter fun u =>
      (kuhnDefectiveProtocol p N).run G uid (linialRounds N) u =
        (kuhnDefectiveProtocol p N).run G uid (linialRounds N) v).card : ℝ) ≤
      (Δ : ℝ) / (2 * (p : ℝ)) := by
    have hsame : ((G.neighborFinset v).filter fun u =>
        (kuhnDefectiveProtocol p N).run G uid (linialRounds N) u =
          (kuhnDefectiveProtocol p N).run G uid (linialRounds N) v) =
        ((G.neighborFinset v).filter fun u =>
          P.state G uid (linialRounds N) u = P.state G uid (linialRounds N) v) := by
      ext u; simp only [Finset.mem_filter, heq u, heq v]
    rw [hsame]
    exact (hdef v).trans hsum_le
  have hmulR : (((G.neighborFinset v).filter fun u =>
      (kuhnDefectiveProtocol p N).run G uid (linialRounds N) u =
        (kuhnDefectiveProtocol p N).run G uid (linialRounds N) v).card : ℝ) * (2 * (p : ℝ)) ≤
      (Δ : ℝ) :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (p : ℝ))).1 hcardR
  have hmulN : ((G.neighborFinset v).filter fun u =>
      (kuhnDefectiveProtocol p N).run G uid (linialRounds N) u =
        (kuhnDefectiveProtocol p N).run G uid (linialRounds N) v).card * (2 * p) ≤ Δ := by
    exact_mod_cast hmulR
  exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * p)).2 hmulN

end KuhnDefective

end Papers.arxiv_2402_09011
