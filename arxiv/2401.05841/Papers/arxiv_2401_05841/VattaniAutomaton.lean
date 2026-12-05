module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Brüning, Anne Driemel, Alperen
   Ergür, Heiko Röglin, "On the number of iterations of the DBA algorithm", arXiv:2401.05841,
   https://arxiv.org/abs/2401.05841. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Basic
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Combinatorial Automaton of the Vattani Lower-Bound Construction (`arXiv:2401.05841`)

This module formalizes the exact 9-state local transition automaton governing the `g` gadgets
`G_1, ..., G_g` in Vattani's planar `k`-means construction (`main.tex:422-462`), proves an exact
closed-form formula for the configuration at every step `t : ℕ`, and deduces that the automaton
requires exactly `2^(g + 3) - 10` iterations before converging to the fixed point `(S6, ..., S6)`.

## Main definitions

* `GadgetState`: the 9 cluster configurations `S0..S8` visited by each gadget `G_i`.
* `vattaniStep`: one synchronous transition step of the `g`-gadget automaton.
* `expectedState`: closed-form state of gadget `i` at iteration `t`.
* `IsValidConfig`: structural invariant preserved at every iteration.

## Main results

* `vattaniStep_iterate_eq_expected`: `vattaniStep^[t] initCfg = expectedCfg g t` for all `t`.
* `vattaniStep_ne_self_of_lt`: the automaton does not converge before step `2^(g + 3) - 10`.
* `vattaniStep_converged_at`: the automaton reaches the all-`S6` fixed point at `2^(g + 3) - 10`.
-/

public section

namespace Papers.arxiv_2401_05841

/-- The 9 local cluster states visited by a gadget `G_i` in Vattani's construction:
* `S0`: `({P, Q, B, C, D, E}, {A})` (initial idle state),
* `S1`: `({Q, B, C, D, E}, {A})` (`P_i` stolen by `G_{i-1}`),
* `S2`: `({C, D, E}, {A, B})` (`P_i, Q_i` held by `G_{i-1}`),
* `S3`: `({D, E}, {P, Q, A, B, C})` (halfway stable state),
* `S4`: `({D, E}, {Q, A, B, C})` (`P_i` stolen by `G_{i-1}` a second time),
* `S5`: `({E}, {A, B, C, D})` (`P_i, Q_i` held by `G_{i-1}`, `c_a` reaches `S_i`),
* `S6`: `({P, Q, E}, {A, B, C, D})` (final converged state),
* `S7`: `({P, Q, E}, {A, B, C, D, P_{i+1}})` (firing: stole `P_{i+1}`),
* `S8`: `({P, Q, E}, {A, B, C, D, P_{i+1}, Q_{i+1}})` (firing step 2: about to reset to `S0`). -/
inductive GadgetState : Type
  | S0 | S1 | S2 | S3 | S4 | S5 | S6 | S7 | S8
  deriving DecidableEq, Repr

/-- Whether gadget `i`'s state is waiting for a left trigger (`S0` or `S3`). -/
def GadgetState.isReady : GadgetState → Bool
  | .S0 | .S3 => true
  | _ => false

/-- Whether gadget `i`'s state is the trigger state `S5`. -/
def GadgetState.isS5 : GadgetState → Bool
  | .S5 => true
  | _ => false

/-- The initial configuration of `g` gadgets: every gadget starts in `S0`. -/
def initCfg (g : ℕ) : Fin g → GadgetState := fun _ ↦ .S0

/-- The final converged configuration of `g` gadgets: every gadget is in `S6`. -/
def finalCfg (g : ℕ) : Fin g → GadgetState := fun _ ↦ .S6

/-- One synchronous transition step of the `g`-gadget Vattani automaton. -/
def vattaniStep {g : ℕ} (cfg : Fin g → GadgetState) : Fin g → GadgetState := fun i ↦
  let leftFire : Bool :=
    if h : i.val = 0 then true else (cfg ⟨i.val - 1, by omega⟩).isS5
  let rightReady : Bool :=
    if h : i.val + 1 < g then (cfg ⟨i.val + 1, h⟩).isReady else false
  match cfg i with
  | .S0 => cond leftFire .S1 .S0
  | .S1 => .S2
  | .S2 => .S3
  | .S3 => cond leftFire .S4 .S3
  | .S4 => .S5
  | .S5 => cond rightReady .S7 .S6
  | .S6 => .S6
  | .S7 => .S8
  | .S8 => .S0

/-- Pointwise transition formula for `vattaniStep cfg i`. -/
theorem vattaniStep_apply {g : ℕ} (cfg : Fin g → GadgetState) (i : Fin g) :
    vattaniStep cfg i =
      match cfg i with
      | .S0 =>
          if (if _ : i.val = 0 then true else cfg ⟨i.val - 1, by omega⟩ = .S5)
          then .S1 else .S0
      | .S1 => .S2
      | .S2 => .S3
      | .S3 =>
          if (if _ : i.val = 0 then true else cfg ⟨i.val - 1, by omega⟩ = .S5)
          then .S4 else .S3
      | .S4 => .S5
      | .S5 =>
          if (if h : i.val + 1 < g then
            cfg ⟨i.val + 1, h⟩ = .S0 ∨ cfg ⟨i.val + 1, h⟩ = .S3 else false)
          then .S7 else .S6
      | .S6 => .S6
      | .S7 => .S8
      | .S8 => .S0 := by
  unfold vattaniStep
  cases cfg i <;> dsimp only
  · by_cases hi0 : i.val = 0
    · simp [hi0]
    · simp only [hi0, ↓reduceDIte]
      cases h : cfg ⟨i.val - 1, by omega⟩ <;> simp [GadgetState.isS5]
  · by_cases hi0 : i.val = 0
    · simp [hi0]
    · simp only [hi0, ↓reduceDIte]
      cases h : cfg ⟨i.val - 1, by omega⟩ <;> simp [GadgetState.isS5]
  · by_cases hi1 : i.val + 1 < g
    · simp only [hi1, ↓reduceDIte]
      cases h : cfg ⟨i.val + 1, hi1⟩ <;> simp [GadgetState.isReady]
    · simp [hi1]

/-- The stop time at which gadget `i` (0-indexed) enters the terminal state `S6` in a `g`-gadget
system: `2^(g + 3) - 2^(i + 3) + 2 * i - 2`. -/
def stopTime (g i : ℕ) : ℕ :=
  2 ^ (g + 3) - 2 ^ (i + 3) + 2 * i - 2

/-- The first iteration at which gadget `i ≥ 1` enters `S1`: `2^(i + 2) + 2 * i - 4`. -/
def startTime (i : ℕ) : ℕ :=
  2 ^ (i + 2) + 2 * i - 4

/-- Closed-form state of gadget `i` at step `t` in a `g`-gadget system. -/
def expectedState (g t i : ℕ) : GadgetState :=
  if stopTime g i ≤ t then .S6
  else if i = 0 then
    match t % 8 with
    | 0 => .S0
    | 1 => .S1
    | 2 => .S2
    | 3 => .S3
    | 4 => .S4
    | 5 => .S5
    | 6 => .S7
    | _ => .S8
  else if t < startTime i then .S0
  else
    let period := 2 ^ (i + 3)
    let half := 2 ^ (i + 2)
    let r := (t - startTime i) % period
    if r = 0 then .S1
    else if r = 1 then .S2
    else if r < half then .S3
    else if r = half then .S4
    else if r = half + 1 then .S5
    else if r = half + 2 then .S7
    else if r = half + 3 then .S8
    else .S0

/-- Closed-form configuration of `g` gadgets at iteration `t`. -/
def expectedCfg (g t : ℕ) : Fin g → GadgetState :=
  fun i ↦ expectedState g t i.val

private theorem pow_two_ge_mul (k : ℕ) : 2 ^ (k + 2) ≥ 4 := by
  have : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

private theorem pow_two_succ_eq (k : ℕ) : 2 ^ (k + 1) = 2 * 2 ^ k := by
  rw [pow_succ]; ring

private theorem startTime_pos {i : ℕ} (hi : 1 ≤ i) : 6 ≤ startTime i := by
  unfold startTime
  have : 2 ^ 3 ≤ 2 ^ (i + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

private theorem stopTime_ge_six {g i : ℕ} (hi : i < g) : 6 ≤ stopTime g i := by
  unfold stopTime
  have h1 : 2 ^ (i + 3) ≤ 2 ^ (g + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (g + 3) = 2 * 2 ^ (g + 2) := pow_two_succ_eq (g + 2)
  have h3 : 8 ≤ 2 ^ (i + 3) := by
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show 3 ≤ i + 3 by omega)
    omega
  omega

private theorem stopTime_succ {g i : ℕ} (hi : i + 1 < g) :
    stopTime g i = stopTime g (i + 1) + 2 ^ (i + 3) - 2 := by
  unfold stopTime
  rw [show i + 1 + 3 = i + 4 by omega]
  have h1 : 2 ^ (i + 4) ≤ 2 ^ (g + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (i + 4) = 2 * 2 ^ (i + 3) := pow_two_succ_eq (i + 3)
  have h3 : 8 ≤ 2 ^ (i + 3) := by
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show 3 ≤ i + 3 by omega)
    omega
  omega

private theorem stopTime_sub_startTime_exact {g i : ℕ} (hi1 : 1 ≤ i) (hig : i < g) :
    stopTime g i = startTime i + (2 ^ (g - i) - 2) * 2 ^ (i + 3) + 2 ^ (i + 2) + 2 := by
  unfold stopTime startTime
  have hpow : 2 ^ (g + 3) = 2 ^ (g - i) * 2 ^ (i + 3) := by
    rw [← pow_add]; congr 1; omega
  have h2 : 2 ^ (i + 3) = 2 * 2 ^ (i + 2) := pow_two_succ_eq (i + 2)
  have hgi : 2 ≤ 2 ^ (g - i) := by
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show 1 ≤ g - i by omega)
    omega
  have h8 : 8 ≤ 2 ^ (i + 2) := by
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show 3 ≤ i + 2 by omega)
    omega
  have hdist : (2 ^ (g - i) - 2) * 2 ^ (i + 3) + 2 * 2 ^ (i + 3) = 2 ^ (g - i) * 2 ^ (i + 3) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hgi]
  omega

/-- Exact closed form for `stopTime g 0`: `2^(g + 3) - 10`. -/
theorem stopTime_zero (g : ℕ) : stopTime g 0 = 2 ^ (g + 3) - 10 := by
  unfold stopTime
  omega

private theorem expectedState_zero_eq_S5_iff {g t : ℕ} :
    expectedState g t 0 = .S5 ↔ t < stopTime g 0 ∧ t % 8 = 5 := by
  unfold expectedState
  by_cases hstop : stopTime g 0 ≤ t
  · simp [hstop]
  · simp only [hstop, ↓reduceIte, not_le.mp hstop, true_and]
    have hlt : t % 8 < 8 := Nat.mod_lt _ (by norm_num)
    interval_cases (t % 8) <;> simp

private theorem expectedState_pos_eq_S5_iff {g t i : ℕ} (hi : 1 ≤ i) :
    expectedState g t i = .S5 ↔
      t < stopTime g i ∧ startTime i ≤ t ∧ (t - startTime i) % 2 ^ (i + 3) = 2 ^ (i + 2) + 1 := by
  unfold expectedState
  have hi0 : i ≠ 0 := by omega
  have hhalf : 8 ≤ 2 ^ (i + 2) := by
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show 3 ≤ i + 2 by omega)
    omega
  by_cases hstop : stopTime g i ≤ t
  · simp [hstop]
  · by_cases hstart : t < startTime i
    · simp [hstop, hi0, hstart]
    · simp only [hstop, hi0, hstart, ↓reduceIte, not_le.mp hstop, not_lt.mp hstart, true_and]
      set r := (t - startTime i) % 2 ^ (i + 3)
      by_cases h0 : r = 0
      · simp [h0]
      · by_cases h1 : r = 1
        · simp [h1]
        · by_cases hlt : r < 2 ^ (i + 2)
          · simp [h0, h1, hlt]; omega
          · by_cases heq : r = 2 ^ (i + 2)
            · simp [heq]
            · by_cases heq1 : r = 2 ^ (i + 2) + 1
              · simp [heq1]
              · by_cases heq2 : r = 2 ^ (i + 2) + 2
                · simp [heq2]
                · by_cases heq3 : r = 2 ^ (i + 2) + 3
                  · simp [heq3]
                  · simp [h0, h1, hlt, heq, heq1, heq2, heq3]

private theorem startTime_succ {i : ℕ} (hi : 1 ≤ i) :
    startTime (i + 1) = startTime i + 2 ^ (i + 2) + 2 := by
  unfold startTime
  rw [show i + 1 + 2 = i + 3 by omega]
  have h1 : 2 ^ (i + 3) = 2 * 2 ^ (i + 2) := pow_two_succ_eq (i + 2)
  have h2 : 8 ≤ 2 ^ (i + 2) := by
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show 3 ≤ i + 2 by omega)
    omega
  omega

private theorem leftFire_iff {g t i : ℕ} (hi : 1 ≤ i) (hig : i < g) :
    expectedState g t (i - 1) = .S5 ↔
      t < stopTime g (i - 1) ∧ startTime i ≤ t + 1 ∧
        (t + 1 - startTime i) % 2 ^ (i + 2) = 0 := by
  rcases eq_or_lt_of_le hi with rfl | hi2
  · rw [Nat.sub_self, expectedState_zero_eq_S5_iff]
    have hst : startTime 1 = 6 := by unfold startTime; norm_num
    rw [hst]
    have hpow : 2 ^ (1 + 2) = 8 := by norm_num
    rw [hpow]
    constructor
    · rintro ⟨hlt, hmod⟩
      exact ⟨hlt, by omega, by omega⟩
    · rintro ⟨hlt, hge, hmod⟩
      exact ⟨hlt, by omega⟩
  · have him1 : 1 ≤ i - 1 := by omega
    rw [expectedState_pos_eq_S5_iff him1]
    have hidx1 : i - 1 + 3 = i + 2 := by omega
    have hidx2 : i - 1 + 2 = i + 1 := by omega
    have hst : startTime i = startTime (i - 1) + 2 ^ (i + 1) + 2 := by
      have := startTime_succ him1
      rwa [show i - 1 + 1 = i by omega, hidx2] at this
    have hpow : 2 ^ (i + 2) = 2 * 2 ^ (i + 1) := pow_two_succ_eq (i + 1)
    have h8 : 4 ≤ 2 ^ (i + 1) := by
      have := pow_two_ge_mul (i - 1)
      rw [hidx2] at this
      omega
    rw [hidx1, hidx2]
    constructor
    · rintro ⟨hlt, hge, hmod⟩
      have hge' : startTime i ≤ t + 1 := by
        have : 2 ^ (i + 1) + 1 ≤ t - startTime (i - 1) := by
          rw [← hmod]; exact Nat.mod_le _ _
        omega
      refine ⟨hlt, hge', ?_⟩
      have hsub : t - startTime (i - 1) = (t + 1 - startTime i) + (2 ^ (i + 1) + 1) := by omega
      rw [hsub] at hmod
      have hmod' : ((t + 1 - startTime i) % 2 ^ (i + 2) + (2 ^ (i + 1) + 1)) % 2 ^ (i + 2) =
          2 ^ (i + 1) + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 ^ (i + 1) + 1 < 2 ^ (i + 2))] at hmod
        exact hmod
      have hltm := Nat.mod_lt (t + 1 - startTime i) (by omega : 0 < 2 ^ (i + 2))
      by_cases hsum : (t + 1 - startTime i) % 2 ^ (i + 2) + (2 ^ (i + 1) + 1) < 2 ^ (i + 2)
      · rw [Nat.mod_eq_of_lt hsum] at hmod'; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod'; omega
    · rintro ⟨hlt, hge', hmod'⟩
      refine ⟨hlt, by omega, ?_⟩
      have hsub : t - startTime (i - 1) = (t + 1 - startTime i) + (2 ^ (i + 1) + 1) := by omega
      rw [hsub, Nat.add_mod, hmod', zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega : 2 ^ (i + 1) + 1 < 2 ^ (i + 2))]

private theorem rightReady_at_S5 {g t i : ℕ} (hi : i < g)
    (hS5 : expectedState g t i = .S5) :
    (if i + 1 < g then (expectedState g t (i + 1)).isReady else false) =
      decide (t + 1 < stopTime g i) := by
  by_cases hlt : i + 1 < g
  · simp only [hlt, ↓reduceIte]
    have hstop_eq := stopTime_succ hlt
    have hpow : 8 ≤ 2 ^ (i + 3) := by
      have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show 3 ≤ i + 3 by omega)
      omega
    have hfire : t < stopTime g i ∧ startTime (i + 1) ≤ t + 1 ∧
        (t + 1 - startTime (i + 1)) % 2 ^ (i + 3) = 0 := by
      have := (leftFire_iff (g := g) (t := t) (i := i + 1) (by omega) hlt).mp
      simpa using this hS5
    -- Check whether `t < stopTime g (i + 1)` vs `stopTime g (i + 1) ≤ t`!
    by_cases hlast : t + 1 < stopTime g i
    · simp only [hlast, decide_true]
      -- Since `t < stopTime g i - 1` and `(t + 1 - startTime (i+1)) % 2^(i+3) = 0`,
      -- we must actually have `t < stopTime g (i + 1)`!
      have hstop_succ_exact := stopTime_sub_startTime_exact (show 1 ≤ i + 1 by omega) hlt
      have h23 : 2 ^ (i + 1 + 2) = 2 ^ (i + 3) := rfl
      rw [h23] at hstop_succ_exact
      have hdiv : ∃ q, t + 1 - startTime (i + 1) = q * 2 ^ (i + 3) :=
        ⟨(t + 1 - startTime (i + 1)) / 2 ^ (i + 3),
          (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hfire.2.2)).symm⟩
      obtain ⟨q, hq⟩ := hdiv
      have hstop_t : t < stopTime g (i + 1) := by
        have h24 : 2 ^ (i + 1 + 3) = 2 * 2 ^ (i + 3) := pow_two_succ_eq (i + 3)
        have hgi : 2 ≤ 2 ^ (g - (i + 1)) := by
          have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show 1 ≤ g - (i + 1) by omega)
          omega
        have hst_i : stopTime g i - startTime (i + 1) =
            (2 * (2 ^ (g - (i + 1)) - 2) + 2) * 2 ^ (i + 3) := by
          have : stopTime g i = startTime (i + 1) +
              (2 ^ (g - (i + 1)) - 2) * (2 * 2 ^ (i + 3)) + 2 * 2 ^ (i + 3) := by
            rw [hstop_eq, hstop_succ_exact, h24]
            omega
          rw [this]
          have : startTime (i + 1) + (2 ^ (g - (i + 1)) - 2) * (2 * 2 ^ (i + 3)) +
              2 * 2 ^ (i + 3) - startTime (i + 1) =
              (2 ^ (g - (i + 1)) - 2) * (2 * 2 ^ (i + 3)) + 2 * 2 ^ (i + 3) := by omega
          rw [this]; ring
        have hqlt : q < 2 * (2 ^ (g - (i + 1)) - 2) + 2 := by
          by_contra hge
          have hge' : 2 * (2 ^ (g - (i + 1)) - 2) + 2 ≤ q := Nat.le_of_not_lt hge
          have hmul := Nat.mul_le_mul_right (2 ^ (i + 3)) hge'
          omega
        have hqle : q ≤ 2 * (2 ^ (g - (i + 1)) - 2) + 1 := by omega
        have hmul := Nat.mul_le_mul_right (2 ^ (i + 3)) hqle
        rw [hstop_succ_exact, h24]
        have : (2 * (2 ^ (g - (i + 1)) - 2) + 1) * 2 ^ (i + 3) =
            (2 ^ (g - (i + 1)) - 2) * (2 * 2 ^ (i + 3)) + 2 ^ (i + 3) := by ring
        omega
      -- Now compute `expectedState g t (i + 1)`!
      unfold expectedState
      have hne0 : i + 1 ≠ 0 := by omega
      simp only [not_le.mpr hstop_t, hne0, ↓reduceIte]
      by_cases hst : t < startTime (i + 1)
      · simp [hst, GadgetState.isReady]
      · simp only [hst, ↓reduceIte]
        have h24 : 2 ^ (i + 1 + 3) = 2 * 2 ^ (i + 3) := pow_two_succ_eq (i + 3)
        have hge : startTime (i + 1) ≤ t := Nat.le_of_not_lt hst
        have hqpos : 1 ≤ q := by
          by_contra h0
          have : q = 0 := by omega
          subst this; omega
        have htsub : t - startTime (i + 1) = q * 2 ^ (i + 3) - 1 := by omega
        rw [htsub, h24, h23]
        -- Look at `(q * P - 1) % (2 * P)`: if `q` is odd it is `P - 1` (`< P`, `≥ 2`, so `S3`),
        -- if `q` is even (`q ≥ 2`) it is `2 * P - 1` (`≥ P + 4`, so `S0`)!
        rcases Nat.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have hk : 1 ≤ k := by omega
          have hmod : ((k + k) * 2 ^ (i + 3) - 1) % (2 * 2 ^ (i + 3)) = 2 * 2 ^ (i + 3) - 1 := by
            have heq : (k + k) * 2 ^ (i + 3) - 1 =
                (k - 1) * (2 * 2 ^ (i + 3)) + (2 * 2 ^ (i + 3) - 1) := by
              have hprod : (k - 1) * (2 * 2 ^ (i + 3)) + 2 * 2 ^ (i + 3) =
                  (k + k) * 2 ^ (i + 3) := by
                have h1 : (k - 1) * (2 * 2 ^ (i + 3)) + 2 * 2 ^ (i + 3) =
                    (k - 1 + 1) * (2 * 2 ^ (i + 3)) := by ring
                rw [h1, Nat.sub_add_cancel hk]; ring
              omega
            rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          simp [show ¬(2 * 2 ^ (i + 3) - 1 = 0) by omega,
            show ¬(2 * 2 ^ (i + 3) - 1 = 1) by omega,
            show ¬(2 * 2 ^ (i + 3) - 1 < 2 ^ (i + 3)) by omega,
            show ¬(2 * 2 ^ (i + 3) - 1 = 2 ^ (i + 3)) by omega,
            show ¬(2 * 2 ^ (i + 3) - 1 = 2 ^ (i + 3) + 1) by omega,
            show ¬(2 * 2 ^ (i + 3) - 1 = 2 ^ (i + 3) + 2) by omega,
            show ¬(2 * 2 ^ (i + 3) - 1 = 2 ^ (i + 3) + 3) by omega,
            GadgetState.isReady]
        · have hmod : ((2 * k + 1) * 2 ^ (i + 3) - 1) % (2 * 2 ^ (i + 3)) = 2 ^ (i + 3) - 1 := by
            have heq : (2 * k + 1) * 2 ^ (i + 3) - 1 =
                k * (2 * 2 ^ (i + 3)) + (2 ^ (i + 3) - 1) := by
              have : (2 * k + 1) * 2 ^ (i + 3) = k * (2 * 2 ^ (i + 3)) + 2 ^ (i + 3) := by ring
              omega
            rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          simp [show ¬(2 ^ (i + 3) - 1 = 0) by omega,
            show ¬(2 ^ (i + 3) - 1 = 1) by omega,
            show 2 ^ (i + 3) - 1 < 2 ^ (i + 3) by omega,
            GadgetState.isReady]
    · simp only [hlast, decide_false]
      have hge_stop : stopTime g (i + 1) ≤ t := by omega
      simp [expectedState, hge_stop, GadgetState.isReady]
  · simp only [hlt, ↓reduceIte]
    -- `i + 1 = g`, so `expectedState g t i = S5` implies `t + 1 = stopTime g i`!
    have hig : i = g - 1 := by omega
    have hlt_stop : t < stopTime g i := by
      by_cases hi0 : i = 0
      · subst hi0; exact (expectedState_zero_eq_S5_iff.mp hS5).1
      · exact ((expectedState_pos_eq_S5_iff (by omega)).mp hS5).1
    have ht_eq : t + 1 = stopTime g i := by
      by_cases hi0 : i = 0
      · subst hi0
        have hg1 : g = 1 := by omega
        subst hg1
        have hst0 : stopTime 1 0 = 6 := by unfold stopTime; norm_num
        have hmod := (expectedState_zero_eq_S5_iff.mp hS5).2
        omega
      · have hgi1 : g - i = 1 := by omega
        have hst := stopTime_sub_startTime_exact (show 1 ≤ i by omega) hi
        rw [hgi1] at hst
        simp only [pow_one, Nat.sub_self, zero_mul, add_zero] at hst
        obtain ⟨hlt', hge', hmod'⟩ := (expectedState_pos_eq_S5_iff (show 1 ≤ i by omega)).mp hS5
        have hdiv := Nat.mod_add_div (t - startTime i) (2 ^ (i + 3))
        have hpow : 2 ^ (i + 3) = 2 * 2 ^ (i + 2) := pow_two_succ_eq (i + 2)
        have h8 : 8 ≤ 2 ^ (i + 2) := by
          have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show 3 ≤ i + 2 by omega)
          omega
        have hq0 : (t - startTime i) / 2 ^ (i + 3) = 0 := by
          by_contra hne
          have h1 : 1 ≤ (t - startTime i) / 2 ^ (i + 3) := Nat.pos_of_ne_zero hne
          have hmul := Nat.mul_le_mul_left (2 ^ (i + 3)) h1
          omega
        rw [hq0, mul_zero, add_zero] at hdiv
        omega
    simp [show ¬(t + 1 < stopTime g i) by omega]

/-- Single-step soundness of `expectedCfg`:
`vattaniStep (expectedCfg g t) = expectedCfg g (t + 1)`. -/
theorem vattaniStep_expectedCfg (g t : ℕ) :
    vattaniStep (expectedCfg g t) = expectedCfg g (t + 1) := by
  funext ⟨i, hi⟩
  dsimp only [vattaniStep, expectedCfg]
  by_cases hstop : stopTime g i ≤ t
  · have hstop1 : stopTime g i ≤ t + 1 := by omega
    simp [expectedState, hstop, hstop1]
  · have hlt_stop : t < stopTime g i := Nat.lt_of_not_ge hstop
    by_cases hi0 : i = 0
    · subst hi0
      have hst0 : stopTime g 0 = 2 ^ (g + 3) - 10 := stopTime_zero g
      have hmod_stop : stopTime g 0 % 8 = 6 := by
        rw [hst0]
        have hpow : 2 ^ (g + 3) = 8 * 2 ^ g := by rw [pow_add]; ring
        have hge : 2 ≤ 2 ^ g := by
          have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show 1 ≤ g by omega)
          omega
        rw [hpow]
        have : 8 * 2 ^ g - 10 = 8 * (2 ^ g - 2) + 6 := by omega
        rw [this]; omega
      have hlt8 : t % 8 < 8 := Nat.mod_lt _ (by norm_num)
      -- Split on `t % 8`:
      by_cases ht5 : t % 8 = 5
      · have hS5 : expectedState g t 0 = .S5 :=
          expectedState_zero_eq_S5_iff.mpr ⟨hlt_stop, ht5⟩
        have hrr := rightReady_at_S5 hi hS5
        simp only [hS5, dite_eq_ite, hrr]
        by_cases hlast : t + 1 < stopTime g 0
        · simp [expectedState, show ¬(stopTime g 0 ≤ t + 1) by omega,
            show (t + 1) % 8 = 6 by omega, hlast]
        · simp [expectedState, show stopTime g 0 ≤ t + 1 by omega, hlast]
      · have hlt1 : t + 1 < stopTime g 0 := by omega
        have hst_t : expectedState g t 0 =
            match t % 8 with
            | 0 => .S0 | 1 => .S1 | 2 => .S2 | 3 => .S3
            | 4 => .S4 | 5 => .S5 | 6 => .S7 | _ => .S8 := by
          simp [expectedState, show ¬(stopTime g 0 ≤ t) by omega]
        have hst_t1 : expectedState g (t + 1) 0 =
            match (t + 1) % 8 with
            | 0 => .S0 | 1 => .S1 | 2 => .S2 | 3 => .S3
            | 4 => .S4 | 5 => .S5 | 6 => .S7 | _ => .S8 := by
          simp [expectedState, show ¬(stopTime g 0 ≤ t + 1) by omega]
        simp only [↓reduceDIte]
        rw [hst_t, hst_t1]
        have hm : (t + 1) % 8 = (t % 8 + 1) % 8 := by omega
        rw [hm]
        interval_cases (t % 8) <;> simp_all
    · -- Case `i ≥ 1`:
      have hi1 : 1 ≤ i := by omega
      have hhalf : 8 ≤ 2 ^ (i + 2) := by
        have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show 3 ≤ i + 2 by omega)
        omega
      have hper : 2 ^ (i + 3) = 2 * 2 ^ (i + 2) := pow_two_succ_eq (i + 2)
      have hstop_exact := stopTime_sub_startTime_exact hi1 hi
      -- Check if `expectedState g t i = S5`:
      by_cases hS5 : expectedState g t i = .S5
      · have hrr := rightReady_at_S5 hi hS5
        simp only [hS5, dite_eq_ite, hrr]
        obtain ⟨_, hge_st, hmod5⟩ := (expectedState_pos_eq_S5_iff hi1).mp hS5
        by_cases hlast : t + 1 < stopTime g i
        · simp only [hlast, decide_true, Bool.cond_true]
          unfold expectedState
          have hst1 : ¬(t + 1 < startTime i) := by omega
          have hmod6 : (t + 1 - startTime i) % 2 ^ (i + 3) = 2 ^ (i + 2) + 2 := by
            have heq : t + 1 - startTime i = (t - startTime i) + 1 := by omega
            rw [heq, Nat.add_mod, hmod5, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ (i + 3)),
              Nat.mod_eq_of_lt (by omega)]
          simp only [show ¬(stopTime g i ≤ t + 1) by omega, hi0, hst1, ↓reduceIte, hmod6]
          split_ifs <;> first | rfl | omega
        · simp [expectedState, show stopTime g i ≤ t + 1 by omega, hlast]
      · -- Not `S5`, so `t + 1 < stopTime g i`!
        have hlt1 : t + 1 < stopTime g i := by
          by_contra hge
          have ht_eq : t = stopTime g i - 1 := by omega
          apply hS5
          rw [expectedState_pos_eq_S5_iff hi1]
          refine ⟨hlt_stop, by omega, ?_⟩
          have hsub : t - startTime i =
              (2 ^ (g - i) - 2) * 2 ^ (i + 3) + (2 ^ (i + 2) + 1) := by omega
          rw [hsub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        -- Compute `leftFire`:
        have hlf : (expectedState g t (i - 1)).isS5 =
            decide (startTime i ≤ t + 1 ∧ (t + 1 - startTime i) % 2 ^ (i + 2) = 0) := by
          have hstop_prev : t < stopTime g (i - 1) := by
            have := stopTime_succ (g := g) (i := i - 1) (by omega)
            rw [show i - 1 + 1 = i by omega] at this
            have h8' : 8 ≤ 2 ^ (i - 1 + 3) := by
              have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show 3 ≤ i - 1 + 3 by omega)
              omega
            omega
          have hiff : expectedState g t (i - 1) = .S5 ↔
              startTime i ≤ t + 1 ∧ (t + 1 - startTime i) % 2 ^ (i + 2) = 0 := by
            simp only [leftFire_iff hi1 hi, hstop_prev, true_and]
          have his : (expectedState g t (i - 1)).isS5 =
              decide (expectedState g t (i - 1) = .S5) := by
            cases expectedState g t (i - 1) <;> rfl
          rw [his]
          exact decide_eq_decide.mpr hiff
        simp only [hi0, ↓reduceDIte]
        by_cases hst : t < startTime i
        · -- `expectedState g t i = S0`:
          have hs_t : expectedState g t i = .S0 := by simp [expectedState, hstop, hi0, hst]
          rw [hs_t, hlf]
          by_cases hst1 : t + 1 = startTime i
          · simp only [hst1, le_refl, Nat.sub_self, Nat.zero_mod, and_self, decide_true,
              Bool.cond_true]
            unfold expectedState
            simp [show ¬(stopTime g i ≤ startTime i) by omega, hi0]
          · have hst1' : t + 1 < startTime i := by omega
            simp only [show ¬(startTime i ≤ t + 1) by omega, false_and, decide_false,
              Bool.cond_false]
            simp [expectedState, show ¬(stopTime g i ≤ t + 1) by omega, hi0, hst1']
        · -- `startTime i ≤ t`:
          have hge_st : startTime i ≤ t := Nat.le_of_not_lt hst
          have hst1 : ¬(t + 1 < startTime i) := by omega
          have heq1 : t + 1 - startTime i = (t - startTime i) + 1 := by omega
          set r := (t - startTime i) % 2 ^ (i + 3)
          have hrlt : r < 2 ^ (i + 3) := Nat.mod_lt _ (by omega)
          have hr1 : (t + 1 - startTime i) % 2 ^ (i + 3) =
              if r + 1 < 2 ^ (i + 3) then r + 1 else 0 := by
            rw [heq1, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ (i + 3))]
            change (r + 1) % 2 ^ (i + 3) = _
            by_cases hlt' : r + 1 < 2 ^ (i + 3)
            · simp [hlt', Nat.mod_eq_of_lt hlt']
            · have heqr : r + 1 = 2 ^ (i + 3) := by omega
              simp [heqr]
          have hrmod : ((t + 1 - startTime i) % 2 ^ (i + 2) = 0) ↔
              (r + 1 = 2 ^ (i + 2) ∨ r + 1 = 2 ^ (i + 3)) := by
            have hdiv : 2 ^ (i + 2) ∣ 2 ^ (i + 3) := ⟨2, by rw [hper]; ring⟩
            rw [← Nat.mod_mod_of_dvd (t + 1 - startTime i) hdiv, hr1]
            by_cases hlt' : r + 1 < 2 ^ (i + 3)
            · simp only [hlt', ↓reduceIte]
              constructor
              · intro h0
                by_cases hle : r + 1 < 2 ^ (i + 2)
                · rw [Nat.mod_eq_of_lt hle] at h0; omega
                · have hsub : (r + 1) % 2 ^ (i + 2) = r + 1 - 2 ^ (i + 2) := by
                    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                  rw [hsub] at h0; left; omega
              · rintro (h | h)
                · rw [h, Nat.mod_self]
                · omega
            · simp only [hlt', ↓reduceIte, Nat.zero_mod, true_iff]
              right; omega
          have hlf' : (expectedState g t (i - 1)).isS5 =
              decide (r + 1 = 2 ^ (i + 2) ∨ r + 1 = 2 ^ (i + 3)) := by
            rw [hlf]
            simp [show startTime i ≤ t + 1 by omega, hrmod]
          -- Now case-split on `r` without nested `split_ifs` explosion!
          have hs_t : expectedState g t i =
              if r = 0 then .S1 else if r = 1 then .S2 else if r < 2 ^ (i + 2) then .S3
              else if r = 2 ^ (i + 2) then .S4 else if r = 2 ^ (i + 2) + 1 then .S5
              else if r = 2 ^ (i + 2) + 2 then .S7 else if r = 2 ^ (i + 2) + 3 then .S8
              else .S0 := by
            simp [expectedState, hstop, hi0, hst, r]
          have hs_t1 : expectedState g (t + 1) i =
              let r' := (t + 1 - startTime i) % 2 ^ (i + 3)
              if r' = 0 then .S1 else if r' = 1 then .S2 else if r' < 2 ^ (i + 2) then .S3
              else if r' = 2 ^ (i + 2) then .S4 else if r' = 2 ^ (i + 2) + 1 then .S5
              else if r' = 2 ^ (i + 2) + 2 then .S7 else if r' = 2 ^ (i + 2) + 3 then .S8
              else .S0 := by
            simp [expectedState, show ¬(stopTime g i ≤ t + 1) by omega, hi0, hst1]
          have hne5 : r ≠ 2 ^ (i + 2) + 1 := by
            intro h5
            apply hS5; rw [hs_t]
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_left h5]
          rw [hs_t, hs_t1, hlf', hr1]
          dsimp only
          by_cases h0 : r = 0
          · rw [ite_eq_left h0, ite_eq_left (show r + 1 < 2 ^ (i + 3) by omega),
              ite_eq_right (by omega), ite_eq_left (by omega)]
          · by_cases h1 : r = 1
            · rw [ite_eq_right h0, ite_eq_left h1, ite_eq_left (show r + 1 < 2 ^ (i + 3) by omega),
                ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
            · by_cases hlt2 : r < 2 ^ (i + 2)
              · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left hlt2,
                  ite_eq_left (show r + 1 < 2 ^ (i + 3) by omega)]
                by_cases hlast3 : r + 1 = 2 ^ (i + 2)
                · rw [ite_eq_right (by omega), ite_eq_right (by omega),
                    ite_eq_right (by omega), ite_eq_left hlast3]
                  simp [hlast3]
                · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
                  simp [show ¬(r + 1 = 2 ^ (i + 2) ∨ r + 1 = 2 ^ (i + 3)) by omega]
              · by_cases heq4 : r = 2 ^ (i + 2)
                · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right hlt2, ite_eq_left heq4,
                    ite_eq_left (show r + 1 < 2 ^ (i + 3) by omega),
                    ite_eq_right (by omega), ite_eq_right (by omega),
                    ite_eq_right (by omega), ite_eq_right (by omega),
                    ite_eq_left (by omega)]
                · by_cases heq7 : r = 2 ^ (i + 2) + 2
                  · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right hlt2,
                      ite_eq_right heq4, ite_eq_right hne5, ite_eq_left heq7,
                      ite_eq_left (show r + 1 < 2 ^ (i + 3) by omega),
                      ite_eq_right (by omega), ite_eq_right (by omega),
                      ite_eq_right (by omega), ite_eq_right (by omega),
                      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
                  · by_cases heq8 : r = 2 ^ (i + 2) + 3
                    · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right hlt2,
                        ite_eq_right heq4, ite_eq_right hne5,
                        ite_eq_right heq7, ite_eq_left heq8,
                        ite_eq_left (show r + 1 < 2 ^ (i + 3) by omega),
                        ite_eq_right (by omega), ite_eq_right (by omega),
                        ite_eq_right (by omega), ite_eq_right (by omega),
                        ite_eq_right (by omega), ite_eq_right (by omega),
                        ite_eq_right (by omega)]
                    · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right hlt2,
                        ite_eq_right heq4, ite_eq_right hne5,
                        ite_eq_right heq7, ite_eq_right heq8]
                      by_cases hwrap : r + 1 < 2 ^ (i + 3)
                      · rw [ite_eq_left hwrap,
                          ite_eq_right (by omega), ite_eq_right (by omega),
                          ite_eq_right (by omega), ite_eq_right (by omega),
                          ite_eq_right (by omega), ite_eq_right (by omega),
                          ite_eq_right (by omega)]
                        simp [show ¬(r + 1 = 2 ^ (i + 2) ∨ r + 1 = 2 ^ (i + 3)) by omega]
                      · rw [ite_eq_right hwrap, ite_eq_left rfl]
                        simp [show r + 1 = 2 ^ (i + 2) ∨ r + 1 = 2 ^ (i + 3) by omega]

/-- At `t = 0`, `expectedCfg g 0` equals `initCfg g`. -/
theorem expectedCfg_zero (g : ℕ) : expectedCfg g 0 = initCfg g := by
  funext ⟨i, hi⟩
  simp only [expectedCfg, initCfg, expectedState]
  have hstop : ¬(stopTime g i ≤ 0) := by have := stopTime_ge_six hi; omega
  simp only [hstop, ↓reduceIte]
  by_cases hi0 : i = 0
  · subst hi0; simp
  · have hst : 0 < startTime i := by have := startTime_pos (show 1 ≤ i by omega); omega
    simp [hi0, hst]

/-- Exact closed form for the `t`-th iterate of `vattaniStep` from `initCfg g`. -/
theorem vattaniStep_iterate_eq_expected (g t : ℕ) :
    vattaniStep^[t] (initCfg g) = expectedCfg g t := by
  induction t with
  | zero => exact (expectedCfg_zero g).symm
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, vattaniStep_expectedCfg]

/-- Before step `2^(g + 3) - 10`, the Vattani automaton strictly changes state at every step
(specifically, gadget `0` changes state at every step `t < 2^(g + 3) - 10`). -/
theorem vattaniStep_ne_self_of_lt {g : ℕ} (hg : 1 ≤ g) {t : ℕ} (ht : t < 2 ^ (g + 3) - 10) :
    vattaniStep (expectedCfg g t) ≠ expectedCfg g t := by
  rw [vattaniStep_expectedCfg]
  intro heq
  have h0 := congrFun heq ⟨0, hg⟩
  simp only [expectedCfg] at h0
  have hst0 := stopTime_zero g
  have hlt1 : ¬(stopTime g 0 ≤ t) := by omega
  by_cases hlast : stopTime g 0 ≤ t + 1
  · have ht_eq : t = stopTime g 0 - 1 := by omega
    have hmod : t % 8 = 5 := by
      have hpow : 2 ^ (g + 3) = 8 * 2 ^ g := by rw [pow_add]; ring
      have h2 : 2 ≤ 2 ^ g := by
        have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show 1 ≤ g by omega)
        omega
      omega
    have hs1 : expectedState g (t + 1) 0 = .S6 := by simp [expectedState, hlast]
    have hs0 : expectedState g t 0 = .S5 := expectedState_zero_eq_S5_iff.mpr ⟨by omega, hmod⟩
    rw [hs1, hs0] at h0
    exact GadgetState.noConfusion h0
  · simp only [expectedState, hlast, hlt1, ↓reduceIte] at h0
    have hm : (t + 1) % 8 = (t % 8 + 1) % 8 := by omega
    rw [hm] at h0
    have hlt8 : t % 8 < 8 := Nat.mod_lt _ (by norm_num)
    interval_cases (t % 8) <;> simp_all

/-- At step `2^(g + 3) - 10`, every gadget has reached the terminal state `S6`. -/
theorem expectedCfg_converged (g : ℕ) :
    expectedCfg g (2 ^ (g + 3) - 10) = finalCfg g := by
  funext ⟨i, hi⟩
  simp only [expectedCfg, finalCfg, expectedState]
  have hle : stopTime g i ≤ 2 ^ (g + 3) - 10 := by
    unfold stopTime
    -- Show `2^(i + 3) - 2 * i ≥ 8` for all `i : ℕ`
    have haux : ∀ k : ℕ, 2 * k + 8 ≤ 2 ^ (k + 3) := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [show k + 1 + 3 = k + 3 + 1 by omega, pow_two_succ_eq]
        omega
    have h1 := haux i
    have h2 : 2 ^ (i + 3) ≤ 2 ^ (g + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (g + 3) = 2 * 2 ^ (g + 2) := pow_two_succ_eq (g + 2)
    omega
  simp [hle]

/-- The terminal configuration `finalCfg g` is a fixed point of `vattaniStep`. -/
theorem vattaniStep_finalCfg (g : ℕ) : vattaniStep (finalCfg g) = finalCfg g := by
  funext i
  simp [vattaniStep, finalCfg]

/-- Coupling invariant satisfied by every reachable configuration `expectedCfg g t`:
adjacent gadgets obey exact synchronization between `S7`/`S8` on the left and `S1`/`S2`/`S4`/`S5`
on the right, `S6` propagates to the right, and the final gadget never enters `S7` or `S8`. -/
def IsValidConfig {g : ℕ} (cfg : Fin g → GadgetState) : Prop :=
  (∀ i : Fin g, ∀ h : i.val + 1 < g,
    (cfg i = .S7 ↔ cfg ⟨i.val + 1, h⟩ = .S1 ∨ cfg ⟨i.val + 1, h⟩ = .S4) ∧
    (cfg i = .S8 ↔ cfg ⟨i.val + 1, h⟩ = .S2 ∨ cfg ⟨i.val + 1, h⟩ = .S5)) ∧
  (∀ i : Fin g, ∀ h : i.val + 1 < g,
    cfg i = .S6 → cfg ⟨i.val + 1, h⟩ = .S6) ∧
  (∀ i : Fin g, i.val + 1 = g → cfg i ≠ .S7 ∧ cfg i ≠ .S8)

/-- Adjacent-gadget synchronization implied by `IsValidConfig`. -/
theorem IsValidConfig.adj {g : ℕ} {cfg : Fin g → GadgetState} (hcfg : IsValidConfig cfg)
    (i : Fin g) (h : i.val + 1 < g) :
    (cfg i = .S7 ↔ cfg ⟨i.val + 1, h⟩ = .S1 ∨ cfg ⟨i.val + 1, h⟩ = .S4) ∧
    (cfg i = .S8 ↔ cfg ⟨i.val + 1, h⟩ = .S2 ∨ cfg ⟨i.val + 1, h⟩ = .S5) :=
  hcfg.1 i h

/-- Rightward propagation of `S6` implied by `IsValidConfig`. -/
theorem IsValidConfig.propagates_S6 {g : ℕ} {cfg : Fin g → GadgetState} (hcfg : IsValidConfig cfg)
    (i : Fin g) (h : i.val + 1 < g) (h6 : cfg i = .S6) : cfg ⟨i.val + 1, h⟩ = .S6 :=
  hcfg.2.1 i h h6

/-- The final gadget never enters `S7` or `S8` under `IsValidConfig`. -/
theorem IsValidConfig.last_ne {g : ℕ} {cfg : Fin g → GadgetState} (hcfg : IsValidConfig cfg)
    (i : Fin g) (hlast : i.val + 1 = g) : cfg i ≠ .S7 ∧ cfg i ≠ .S8 :=
  hcfg.2.2 i hlast

private def singleStep (s : GadgetState) (lf rr : Bool) : GadgetState :=
  match s with
  | .S0 => cond lf .S1 .S0
  | .S1 => .S2
  | .S2 => .S3
  | .S3 => cond lf .S4 .S3
  | .S4 => .S5
  | .S5 => cond rr .S7 .S6
  | .S6 => .S6
  | .S7 => .S8
  | .S8 => .S0

private theorem singleStep_S7_iff (si ss : GadgetState) (lf rr : Bool) :
    singleStep si lf ss.isReady = .S7 ↔
      singleStep ss si.isS5 rr = .S1 ∨ singleStep ss si.isS5 rr = .S4 := by
  cases si <;> cases ss <;> cases lf <;> cases rr <;> decide

private theorem singleStep_S8_iff (si ss : GadgetState) (lf0 lf1 rr0 rr1 : Bool) :
    singleStep (singleStep si lf0 ss.isReady) lf1 (singleStep ss si.isS5 rr0).isReady = .S8 ↔
      singleStep (singleStep ss si.isS5 rr0) (singleStep si lf0 ss.isReady).isS5 rr1 = .S2 ∨
      singleStep (singleStep ss si.isS5 rr0) (singleStep si lf0 ss.isReady).isS5 rr1 = .S5 := by
  cases si <;> cases ss <;> cases lf0 <;> cases lf1 <;> cases rr0 <;> cases rr1 <;> decide

private theorem singleStep_last_ne_S7 (s : GadgetState) (lf : Bool) :
    singleStep s lf false ≠ .S7 := by
  cases s <;> cases lf <;> decide

private theorem singleStep_last_ne_S8 (s : GadgetState) (lf0 lf1 : Bool) :
    singleStep (singleStep s lf0 false) lf1 false ≠ .S8 := by
  cases s <;> cases lf0 <;> cases lf1 <;> decide

private theorem singleStep_init_S8_iff (lf1 lf2 rr1 rr2 : Bool) :
    singleStep .S0 lf1 rr1 = .S8 ↔
      singleStep .S0 lf2 rr2 = .S2 ∨ singleStep .S0 lf2 rr2 = .S5 := by
  cases lf1 <;> cases lf2 <;> cases rr1 <;> cases rr2 <;> decide

private theorem vattaniStep_eq_singleStep {g : ℕ} (cfg : Fin g → GadgetState) (i : Fin g) :
    vattaniStep cfg i =
      singleStep (cfg i)
        (if _h : i.val = 0 then true else (cfg ⟨i.val - 1, by omega⟩).isS5)
        (if h : i.val + 1 < g then (cfg ⟨i.val + 1, h⟩).isReady else false) :=
  rfl

/-- Every reachable configuration `expectedCfg g t` satisfies `IsValidConfig`. -/
theorem isValidConfig_expectedCfg (g t : ℕ) : IsValidConfig (expectedCfg g t) := by
  refine ⟨fun ⟨i, hi⟩ hsucc ↦ ?_, fun ⟨i, hi⟩ hsucc h6 ↦ ?_, fun ⟨i, hi⟩ hlast ↦ ?_⟩
  · dsimp only at hsucc
    constructor
    · cases t with
      | zero => rw [expectedCfg_zero]; simp [initCfg]
      | succ t =>
        have hi_eq := (congrFun (vattaniStep_expectedCfg g t) ⟨i, hi⟩).symm.trans
          (vattaniStep_eq_singleStep (expectedCfg g t) ⟨i, hi⟩)
        have hs_eq := (congrFun (vattaniStep_expectedCfg g t) ⟨i + 1, hsucc⟩).symm.trans
          (vattaniStep_eq_singleStep (expectedCfg g t) ⟨i + 1, hsucc⟩)
        simp only [show i + 1 ≠ 0 by omega, Nat.add_sub_cancel, ↓reduceDIte, hsucc] at hi_eq hs_eq
        rw [hi_eq, hs_eq]
        exact singleStep_S7_iff _ _ _ _
    · cases t with
      | zero => rw [expectedCfg_zero]; simp [initCfg]
      | succ t =>
        cases t with
        | zero =>
          have h1 := vattaniStep_expectedCfg g 0
          rw [expectedCfg_zero] at h1
          have hi_eq := (congrFun h1 ⟨i, hi⟩).symm.trans
            (vattaniStep_eq_singleStep (initCfg g) ⟨i, hi⟩)
          have hs_eq := (congrFun h1 ⟨i + 1, hsucc⟩).symm.trans
            (vattaniStep_eq_singleStep (initCfg g) ⟨i + 1, hsucc⟩)
          rw [hi_eq, hs_eq]
          exact singleStep_init_S8_iff _ _ _ _
        | succ t =>
          have hi1 := (congrFun (vattaniStep_expectedCfg g (t + 1)) ⟨i, hi⟩).symm.trans
            (vattaniStep_eq_singleStep (expectedCfg g (t + 1)) ⟨i, hi⟩)
          have hs1 := (congrFun (vattaniStep_expectedCfg g (t + 1)) ⟨i + 1, hsucc⟩).symm.trans
            (vattaniStep_eq_singleStep (expectedCfg g (t + 1)) ⟨i + 1, hsucc⟩)
          have hi0 := (congrFun (vattaniStep_expectedCfg g t) ⟨i, hi⟩).symm.trans
            (vattaniStep_eq_singleStep (expectedCfg g t) ⟨i, hi⟩)
          have hs0 := (congrFun (vattaniStep_expectedCfg g t) ⟨i + 1, hsucc⟩).symm.trans
            (vattaniStep_eq_singleStep (expectedCfg g t) ⟨i + 1, hsucc⟩)
          simp only [show i + 1 ≠ 0 by omega, Nat.add_sub_cancel, ↓reduceDIte, hsucc]
            at hi1 hs1 hi0 hs0
          rw [hi1, hs1, hi0, hs0]
          exact singleStep_S8_iff _ _ _ _ _ _
  · dsimp only [expectedCfg] at hsucc h6 ⊢
    have hstop : stopTime g i ≤ t := by
      by_contra hlt
      have hlt' : ¬(stopTime g i ≤ t) := hlt
      unfold expectedState at h6
      simp only [hlt', ↓reduceIte] at h6
      by_cases hi0 : i = 0
      · simp only [hi0, ↓reduceIte] at h6
        have hm := Nat.mod_lt t (by norm_num : 0 < 8)
        interval_cases (t % 8) <;> simp at h6
      · simp only [hi0, ↓reduceIte] at h6
        split_ifs at h6
    have hst_succ := stopTime_succ hsucc
    have h8 : 8 ≤ 2 ^ (i + 3) := by
      have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show 3 ≤ i + 3 by omega)
      omega
    have hle : stopTime g (i + 1) ≤ t := by omega
    simp [expectedState, hle]
  · dsimp only at hlast
    have hno : ¬(i + 1 < g) := by omega
    cases t with
    | zero => rw [expectedCfg_zero]; simp [initCfg]
    | succ t =>
      have h1 := (congrFun (vattaniStep_expectedCfg g t) ⟨i, hi⟩).symm.trans
        (vattaniStep_eq_singleStep (expectedCfg g t) ⟨i, hi⟩)
      simp only [hno, ↓reduceDIte] at h1
      refine ⟨h1 ▸ singleStep_last_ne_S7 _ _, ?_⟩
      cases t with
      | zero =>
        rw [expectedCfg_zero] at h1
        rw [h1]
        simp only [initCfg]
        cases (if _h : i = 0 then true else GadgetState.S0.isS5) <;> decide
      | succ t =>
        have h0 := (congrFun (vattaniStep_expectedCfg g t) ⟨i, hi⟩).symm.trans
          (vattaniStep_eq_singleStep (expectedCfg g t) ⟨i, hi⟩)
        simp only [hno, ↓reduceDIte] at h0
        rw [h1, h0]
        exact singleStep_last_ne_S8 _ _ _

end Papers.arxiv_2401_05841
