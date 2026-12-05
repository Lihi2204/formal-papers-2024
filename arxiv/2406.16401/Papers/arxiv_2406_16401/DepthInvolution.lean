module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sen-Peng Eu, Tung-Shan Fu, Yuan-Hsun Lo,
   "Bijective Enumeration and Sign-Imbalance for Permutation Depth and Excedances",
   arXiv:2406.16401, https://arxiv.org/abs/2406.16401v1, DOI:
   https://doi.org/10.4204/EPTCS.403.19. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16401.BianeBijection
public import Papers.arxiv_2406_16401.EulerParity

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Sign-Reversing Involution and Sign-Imbalance for Permutation Depth

This module formalizes the sign-reversing involution on merged-horizontal weighted Motzkin paths
and permutations, establishing the sign-imbalance identity for permutation depth and its relation
to Euler's excedance parity theorem in *Bijective Enumeration and Sign-Imbalance for Permutation
Depth and Excedances* by Sen-Peng Eu, Tung-Shan Fu, and Yuan-Hsun Lo (`arXiv:2406.16401v1`):

1. **Bit-pair encoding of combined Motzkin steps**: `CombinedMotzkinStep.excBit`,
   `CombinedMotzkinStep.coExcBit`, and `CombinedMotzkinStep.ofBits`, identifying the four step
   types `(up, horiz1, horiz23, down)` with pairs `(Bool × Bool)` and expressing `labelBound` and
   `nextHeight?` purely in terms of bit values.
2. **Path-level sign-reversing involution**: `combinedMotzkinInvolution`, swapping the leftmost
   disagreeing adjacent bit pair `(excBit (step k), coExcBit (step (k + 1)))` while preserving all
   rank label values, reversing the parities of `tWeight`, `sWeight`, and `qWeight` simultaneously
   by the same step `±1` on every non-fixed path, together with the area identity
   `CombinedWeightedMotzkinPath.tWeight_eq_sum_height`.
3. **Permutation-level involution and depth sign-imbalance**: `depthBalanceInvolution` via
   `bianeCombinedBijection`, simultaneous `±1` variation of `depth`, `excedanceCount`, and
   `inversionCount` (`depthBalanceInvolution_stat_diff`, `depthBalanceInvolution_ne_self_iff`),
   fixed-point enumeration (`card_fixedPoints_depthBalanceInvolution_of_odd`,
   `card_fixedPoints_depthBalanceInvolution_of_even`), the alternating depth sum over any
   commutative ring (`sum_perm_neg_one_pow_depth_of_odd`, `sum_perm_neg_one_pow_depth_of_even`,
   `sum_perm_neg_one_pow_depth`, `sum_perm_neg_one_pow_depth_zero`), and cardinality balance
   corollaries (`card_even_depth_eq_card_odd_depth_of_even`,
   `card_even_depth_eq_card_odd_depth_add_eulerZigzag_of_odd`).

## Main declarations

* `CombinedMotzkinStep.excBit`, `CombinedMotzkinStep.coExcBit`, `CombinedMotzkinStep.ofBits`,
  `CombinedMotzkinStep.ofBits_excBit_coExcBit`, `CombinedMotzkinStep.excBit_ofBits`,
  `CombinedMotzkinStep.coExcBit_ofBits`, `CombinedMotzkinStep.labelBound_eq_add_coExcBit`,
  `CombinedMotzkinStep.nextHeight?_eq_some_iff`.
* `CombinedWeightedMotzkinPath.tWeight_eq_sum_height`,
  `combinedMotzkinInvolution`, `combinedMotzkinInvolution_involutive`,
  `combinedMotzkinInvolution_apply_apply`, `combinedMotzkinInvolution_stat_diff`.
* `depthBalanceInvolution`, `depthBalanceInvolution_def`,
  `depthBalanceInvolution_involutive`, `depthBalanceInvolution_apply_apply`,
  `depthBalanceInvolution_stat_diff`, `depthBalanceInvolution_ne_self_iff`.
* `fixedPoint_depthBalanceInvolution_stats`,
  `depthBalanceInvolution_ne_self_of_even`,
  `card_fixedPoints_depthBalanceInvolution_of_odd`,
  `card_fixedPoints_depthBalanceInvolution_of_even`,
  `card_fixedPoints_depthBalanceInvolution`.
* `sum_perm_neg_one_pow_depth_of_odd`, `sum_perm_neg_one_pow_depth_of_even`,
  `sum_perm_neg_one_pow_depth`, `sum_perm_neg_one_pow_depth_zero`,
  `card_even_depth_eq_card_odd_depth_of_even`,
  `card_even_depth_eq_card_odd_depth_add_eulerZigzag_of_odd`,
  `depthBalance_witnesses`.

## Source correspondence

- `Bijective-Enumeration-formatted-abstract.tex`
  (`arXiv:2406.16401v1`, Section 1.2):
  - Lines 198–200: parity sign-imbalance between even-depth and odd-depth permutations
    (`card_even_depth_eq_card_odd_depth_of_even`,
    `card_even_depth_eq_card_odd_depth_add_eulerZigzag_of_odd`).
  - Theorem 1.2, lines 208–227: sign-reversing involution on
    $\mathfrak{S}_n$, simultaneous $\pm 1$ change in $(\mathrm{depth}, \mathrm{exc}, \mathrm{inv})$,
    fixed-point count $E_n$ for odd $n$ and $0$ for even $n \ge 2$, and part (i)
    (`depthBalanceInvolution`, `depthBalanceInvolution_stat_diff`,
    `card_fixedPoints_depthBalanceInvolution_of_odd`,
    `card_fixedPoints_depthBalanceInvolution_of_even`,
    `sum_perm_neg_one_pow_depth_of_odd`, `sum_perm_neg_one_pow_depth_of_even`,
    `sum_perm_neg_one_pow_depth`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_16401

open scoped Nat
open Equiv (Perm)

/-! ### Bit-pair encoding of combined Motzkin steps -/

namespace CombinedMotzkinStep

/-- Excedance bit of a `CombinedMotzkinStep`: `true` on `up` and `horiz1`, `false` on `horiz23`
and `down`. -/
def excBit : CombinedMotzkinStep → Bool
  | .up => true
  | .horiz1 => true
  | .horiz23 => false
  | .down => false

@[simp, grind =] theorem excBit_up : excBit .up = true := by rfl
@[simp, grind =] theorem excBit_horiz1 : excBit .horiz1 = true := by rfl
@[simp, grind =] theorem excBit_horiz23 : excBit .horiz23 = false := by rfl
@[simp, grind =] theorem excBit_down : excBit .down = false := by rfl

/-- Co-excedance bit of a `CombinedMotzkinStep`: `true` on `up` and `horiz23`, `false` on `horiz1`
and `down`. -/
def coExcBit : CombinedMotzkinStep → Bool
  | .up => true
  | .horiz1 => false
  | .horiz23 => true
  | .down => false

@[simp, grind =] theorem coExcBit_up : coExcBit .up = true := by rfl
@[simp, grind =] theorem coExcBit_horiz1 : coExcBit .horiz1 = false := by rfl
@[simp, grind =] theorem coExcBit_horiz23 : coExcBit .horiz23 = true := by rfl
@[simp, grind =] theorem coExcBit_down : coExcBit .down = false := by rfl

/-- Reconstructs a `CombinedMotzkinStep` from its `(excBit, coExcBit)` Boolean pair. -/
def ofBits : Bool → Bool → CombinedMotzkinStep
  | true, true => .up
  | true, false => .horiz1
  | false, true => .horiz23
  | false, false => .down

/-- Reconstructing from `excBit` and `coExcBit` recovers the original step. -/
@[simp, grind =] theorem ofBits_excBit_coExcBit (s : CombinedMotzkinStep) :
    ofBits (excBit s) (coExcBit s) = s := by
  cases s <;> rfl

/-- The excedance bit of `ofBits e c` is `e`. -/
@[simp, grind =] theorem excBit_ofBits (e c : Bool) : excBit (ofBits e c) = e := by
  cases e <;> cases c <;> rfl

/-- The co-excedance bit of `ofBits e c` is `c`. -/
@[simp, grind =] theorem coExcBit_ofBits (e c : Bool) : coExcBit (ofBits e c) = c := by
  cases e <;> cases c <;> rfl

/-- Rank-label bound of `s` at starting height `y` in terms of `coExcBit s`. -/
theorem labelBound_eq_add_coExcBit (y : ℕ) (s : CombinedMotzkinStep) :
    s.labelBound y = y + (coExcBit s).toNat := by
  cases s <;> simp

/-- Height-transition characterization of `CombinedMotzkinStep.nextHeight?` in terms of `excBit`
and `coExcBit`. -/
theorem nextHeight?_eq_some_iff (y y' : ℕ) (s : CombinedMotzkinStep) :
    s.nextHeight? y = some y' ↔
      1 ≤ y + (coExcBit s).toNat ∧ y' = y + (excBit s).toNat + (coExcBit s).toNat - 1 := by
  cases s with
  | up => simp; omega
  | horiz23 => simp; omega
  | horiz1 =>
    cases y with
    | zero => simp
    | succ m => simp; omega
  | down =>
    cases y with
    | zero => simp
    | succ m => simp; omega

end CombinedMotzkinStep

/-! ### Area identity and step-statistic formulas on `CombinedWeightedMotzkinPath` -/

/-- The `t`-exponent of a `CombinedWeightedMotzkinPath` equals the sum of its starting step heights
(the area under the underlying Motzkin path). -/
theorem CombinedWeightedMotzkinPath.tWeight_eq_sum_height {n : ℕ}
    (ν : CombinedWeightedMotzkinPath n) :
    ν.tWeight = ∑ i : Fin n, ν.height i.castSucc := by
  let pot (m : ℕ) : ℕ := m * (m + 1)
  have hstep_pot : ∀ i : Fin n,
      2 * ν.stepTWeight i + pot (ν.height i.castSucc) =
        2 * ν.height i.castSucc + pot (ν.height i.succ) := by
    intro i
    have hs := ν.height_step i
    rw [ν.stepTWeight_def]
    cases hst : ν.step i with
    | up =>
      rw [hst] at hs
      have hy : ν.height i.succ = ν.height i.castSucc + 1 :=
        (Option.some.inj (by simpa using hs)).symm
      simp only [CombinedMotzkinStep.stepHeight_up, hy, pot]
      have : 2 * (ν.height i.castSucc + 1) - 1 = 2 * ν.height i.castSucc + 1 := by omega
      rw [this]
      ring
    | horiz23 =>
      rw [hst] at hs
      have hy : ν.height i.succ = ν.height i.castSucc :=
        (Option.some.inj (by simpa using hs)).symm
      simp only [CombinedMotzkinStep.stepHeight_horiz23, hy, pot]
    | horiz1 =>
      rw [hst] at hs
      rcases hy0 : ν.height i.castSucc with _ | m
      · rw [hy0] at hs; simp at hs
      · rw [hy0] at hs
        have hy : ν.height i.succ = m + 1 := (Option.some.inj (by simpa using hs)).symm
        simp only [CombinedMotzkinStep.stepHeight_horiz1, hy, pot]
    | down =>
      rw [hst] at hs
      rcases hy0 : ν.height i.castSucc with _ | m
      · rw [hy0] at hs; simp at hs
      · rw [hy0] at hs
        have hy : ν.height i.succ = m := (Option.some.inj (by simpa using hs)).symm
        simp only [hy, pot]
        ring
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hstep_pot i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← ν.tWeight_def] at hsum
  have hpot_eq : (∑ i : Fin n, pot (ν.height i.castSucc)) =
      ∑ i : Fin n, pot (ν.height i.succ) := by
    have h1 := Fin.sum_univ_castSucc (fun t : Fin (n + 1) ↦ pot (ν.height t))
    have h2 := Fin.sum_univ_succ (fun t : Fin (n + 1) ↦ pot (ν.height t))
    rw [ν.height_last] at h1
    rw [ν.height_zero] at h2
    dsimp only [pot] at h1 h2 ⊢
    omega
  omega

private lemma stepSWeight_eq_excBit {n : ℕ} (ν : CombinedWeightedMotzkinPath n) (i : Fin n) :
    ν.stepSWeight i = (CombinedMotzkinStep.excBit (ν.step i)).toNat := by
  rw [ν.stepSWeight_def]
  cases ν.step i <;> rfl

private def rawStepQ (s : CombinedMotzkinStep) (y r : ℕ) : ℕ :=
  let h := s.stepHeight y
  match s with
  | .up => r
  | .down => 2 * h - 1 + r
  | .horiz1 => h + r
  | .horiz23 => h + r

private lemma stepQWeight_eq_rawStepQ {n : ℕ} (ν : CombinedWeightedMotzkinPath n) (i : Fin n) :
    ν.stepQWeight i = rawStepQ (ν.step i) (ν.height i.castSucc) (ν.label i).val := by
  rw [ν.stepQWeight_def]
  rfl

private lemma rawStepQ_eq_int {s : CombinedMotzkinStep} {y r : ℕ}
    (hy : 1 ≤ y + (CombinedMotzkinStep.coExcBit s).toNat) :
    (rawStepQ s y r : ℤ) =
      (2 - ((CombinedMotzkinStep.excBit s).toNat : ℤ) - (CombinedMotzkinStep.coExcBit s).toNat) *
          (y : ℤ) -
        (1 - ((CombinedMotzkinStep.excBit s).toNat : ℤ)) *
          (1 - (CombinedMotzkinStep.coExcBit s).toNat) +
        (r : ℤ) := by
  cases s with
  | up => simp [rawStepQ]
  | horiz23 => simp [rawStepQ]
  | horiz1 => simp [rawStepQ]
  | down =>
    simp only [CombinedMotzkinStep.coExcBit_down, Bool.toNat_false, add_zero] at hy
    simp only [rawStepQ, CombinedMotzkinStep.stepHeight_down, CombinedMotzkinStep.excBit_down,
      CombinedMotzkinStep.coExcBit_down, Bool.toNat_false, Nat.cast_zero, sub_zero]
    omega

private lemma stepQWeight_eq_int {n : ℕ} (ν : CombinedWeightedMotzkinPath n) (i : Fin n) :
    (ν.stepQWeight i : ℤ) =
      (2 - ((CombinedMotzkinStep.excBit (ν.step i)).toNat : ℤ) -
          (CombinedMotzkinStep.coExcBit (ν.step i)).toNat) * (ν.height i.castSucc : ℤ) -
        (1 - ((CombinedMotzkinStep.excBit (ν.step i)).toNat : ℤ)) *
          (1 - (CombinedMotzkinStep.coExcBit (ν.step i)).toNat) +
        ((ν.label i).val : ℤ) := by
  rw [stepQWeight_eq_rawStepQ]
  exact rawStepQ_eq_int
    ((CombinedMotzkinStep.nextHeight?_eq_some_iff _ _ _).mp (ν.height_step i)).1

/-! ### Path-level sign-reversing involution `combinedMotzkinInvolution` -/

section PathInvolution

private def activePairs {n : ℕ} (ν : CombinedWeightedMotzkinPath n) : Finset (Fin (n - 1)) :=
  Finset.univ.filter fun p : Fin (n - 1) ↦
    CombinedMotzkinStep.excBit (ν.step ⟨p.val, by omega⟩) ≠
      CombinedMotzkinStep.coExcBit (ν.step ⟨p.val + 1, by omega⟩)

private lemma mem_activePairs_iff {n : ℕ} {ν : CombinedWeightedMotzkinPath n}
    {p : Fin (n - 1)} :
    p ∈ activePairs ν ↔
      CombinedMotzkinStep.excBit (ν.step ⟨p.val, by omega⟩) ≠
        CombinedMotzkinStep.coExcBit (ν.step ⟨p.val + 1, by omega⟩) := by
  simp [activePairs]

private lemma bool_toNat_add_of_ne {a b : Bool} (hne : a ≠ b) : a.toNat + b.toNat = 1 := by
  cases a <;> cases b <;> simp_all

private def swapStep {n : ℕ} (ν : CombinedWeightedMotzkinPath n) (k : ℕ) (hk : k + 1 < n)
    (i : Fin n) : CombinedMotzkinStep :=
  let s₀ := ν.step ⟨k, by omega⟩
  let s₁ := ν.step ⟨k + 1, hk⟩
  if i.val = k then
    CombinedMotzkinStep.ofBits (CombinedMotzkinStep.coExcBit s₁) (CombinedMotzkinStep.coExcBit s₀)
  else if i.val = k + 1 then
    CombinedMotzkinStep.ofBits (CombinedMotzkinStep.excBit s₁) (CombinedMotzkinStep.excBit s₀)
  else
    ν.step i

private lemma swapStep_eq_first {n : ℕ} (ν : CombinedWeightedMotzkinPath n) (k : ℕ)
    (hk : k + 1 < n) {i : Fin n} (hi : i.val = k) :
    swapStep ν k hk i =
      CombinedMotzkinStep.ofBits (CombinedMotzkinStep.coExcBit (ν.step ⟨k + 1, hk⟩))
        (CombinedMotzkinStep.coExcBit (ν.step ⟨k, Nat.lt_of_succ_lt hk⟩)) := by
  dsimp only [swapStep]
  rw [ite_eq_left hi]

private lemma swapStep_eq_second {n : ℕ} (ν : CombinedWeightedMotzkinPath n) (k : ℕ)
    (hk : k + 1 < n) {i : Fin n} (hi : i.val = k + 1) :
    swapStep ν k hk i =
      CombinedMotzkinStep.ofBits (CombinedMotzkinStep.excBit (ν.step ⟨k + 1, hk⟩))
        (CombinedMotzkinStep.excBit (ν.step ⟨k, Nat.lt_of_succ_lt hk⟩)) := by
  have hne : i.val ≠ k := by omega
  dsimp only [swapStep]
  rw [ite_eq_right hne, ite_eq_left hi]

private lemma swapStep_eq_other {n : ℕ} (ν : CombinedWeightedMotzkinPath n) (k : ℕ)
    (hk : k + 1 < n) {i : Fin n} (hi0 : i.val ≠ k) (hi1 : i.val ≠ k + 1) :
    swapStep ν k hk i = ν.step i := by
  dsimp only [swapStep]
  rw [ite_eq_right hi0, ite_eq_right hi1]

private def swapHeight {n : ℕ} (ν : CombinedWeightedMotzkinPath n) (k : ℕ) (hk : k + 1 < n)
    (t : Fin (n + 1)) : ℕ :=
  let s₀ := ν.step ⟨k, Nat.lt_of_succ_lt hk⟩
  let s₁ := ν.step ⟨k + 1, hk⟩
  if t.val = k + 1 then
    ν.height (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n).castSucc +
      (CombinedMotzkinStep.coExcBit s₁).toNat + (CombinedMotzkinStep.coExcBit s₀).toNat - 1
  else
    ν.height t

private lemma swapHeight_eq_mid {n : ℕ} (ν : CombinedWeightedMotzkinPath n) (k : ℕ)
    (hk : k + 1 < n) {t : Fin (n + 1)} (ht : t.val = k + 1) :
    swapHeight ν k hk t =
      ν.height (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n).castSucc +
        (CombinedMotzkinStep.coExcBit (ν.step ⟨k + 1, hk⟩)).toNat +
        (CombinedMotzkinStep.coExcBit (ν.step ⟨k, Nat.lt_of_succ_lt hk⟩)).toNat - 1 := by
  dsimp only [swapHeight]
  rw [ite_eq_left ht]

private lemma swapHeight_eq_other {n : ℕ} (ν : CombinedWeightedMotzkinPath n) (k : ℕ)
    (hk : k + 1 < n) {t : Fin (n + 1)} (ht : t.val ≠ k + 1) :
    swapHeight ν k hk t = ν.height t := by
  dsimp only [swapHeight]
  rw [ite_eq_right ht]

private lemma swapHeight_step {n : ℕ} (ν : CombinedWeightedMotzkinPath n) (k : ℕ)
    (hk : k + 1 < n)
    (hne : CombinedMotzkinStep.excBit (ν.step ⟨k, Nat.lt_of_succ_lt hk⟩) ≠
      CombinedMotzkinStep.coExcBit (ν.step ⟨k + 1, hk⟩))
    (i : Fin n) :
    (swapStep ν k hk i).nextHeight? (swapHeight ν k hk i.castSucc) =
      some (swapHeight ν k hk i.succ) := by
  have hs₀ := (CombinedMotzkinStep.nextHeight?_eq_some_iff _ _ _).mp
    (ν.height_step ⟨k, Nat.lt_of_succ_lt hk⟩)
  have hs₁ := (CombinedMotzkinStep.nextHeight?_eq_some_iff _ _ _).mp
    (ν.height_step ⟨k + 1, hk⟩)
  have hsum : (CombinedMotzkinStep.excBit (ν.step ⟨k, Nat.lt_of_succ_lt hk⟩)).toNat +
      (CombinedMotzkinStep.coExcBit (ν.step ⟨k + 1, hk⟩)).toNat = 1 :=
    bool_toNat_add_of_ne hne
  have hmid : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n).succ = (⟨k + 1, hk⟩ : Fin n).castSucc :=
    Fin.ext (by simp)
  by_cases hik : i.val = k
  · have hcs_ne : i.castSucc.val ≠ k + 1 := by simp [hik]
    have hcs_eq : i.castSucc = (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n).castSucc := Fin.ext hik
    have hsucc_eq : i.succ.val = k + 1 := by simp [hik]
    rw [swapStep_eq_first ν k hk hik, swapHeight_eq_other ν k hk hcs_ne, hcs_eq,
      swapHeight_eq_mid ν k hk hsucc_eq, CombinedMotzkinStep.nextHeight?_eq_some_iff,
      CombinedMotzkinStep.coExcBit_ofBits, CombinedMotzkinStep.excBit_ofBits]
    exact ⟨hs₀.1, rfl⟩
  · by_cases hik1 : i.val = k + 1
    · have hcs_eq : i.castSucc.val = k + 1 := hik1
      have hsucc_ne : i.succ.val ≠ k + 1 := by simp [hik1]
      have hsucc_eq : i.succ = (⟨k + 1, hk⟩ : Fin n).succ := Fin.ext (by simp [hik1])
      rw [swapStep_eq_second ν k hk hik1, swapHeight_eq_mid ν k hk hcs_eq,
        swapHeight_eq_other ν k hk hsucc_ne, hsucc_eq, CombinedMotzkinStep.nextHeight?_eq_some_iff,
        CombinedMotzkinStep.coExcBit_ofBits, CombinedMotzkinStep.excBit_ofBits]
      rw [hmid] at hs₀
      omega
    · have hcs_ne : i.castSucc.val ≠ k + 1 := hik1
      have hsucc_ne : i.succ.val ≠ k + 1 := by simp; omega
      rw [swapStep_eq_other ν k hk hik hik1, swapHeight_eq_other ν k hk hcs_ne,
        swapHeight_eq_other ν k hk hsucc_ne]
      exact ν.height_step i

private lemma swapStep_labelBound {n : ℕ} (ν : CombinedWeightedMotzkinPath n) (k : ℕ)
    (hk : k + 1 < n)
    (hne : CombinedMotzkinStep.excBit (ν.step ⟨k, Nat.lt_of_succ_lt hk⟩) ≠
      CombinedMotzkinStep.coExcBit (ν.step ⟨k + 1, hk⟩))
    (i : Fin n) :
    (swapStep ν k hk i).labelBound (swapHeight ν k hk i.castSucc) =
      (ν.step i).labelBound (ν.height i.castSucc) := by
  have hs₀ := (CombinedMotzkinStep.nextHeight?_eq_some_iff _ _ _).mp
    (ν.height_step ⟨k, Nat.lt_of_succ_lt hk⟩)
  have hsum : (CombinedMotzkinStep.excBit (ν.step ⟨k, Nat.lt_of_succ_lt hk⟩)).toNat +
      (CombinedMotzkinStep.coExcBit (ν.step ⟨k + 1, hk⟩)).toNat = 1 :=
    bool_toNat_add_of_ne hne
  by_cases hik : i.val = k
  · have hi : i = ⟨k, Nat.lt_of_succ_lt hk⟩ := Fin.ext hik
    have hcs_ne : i.castSucc.val ≠ k + 1 := by simp [hik]
    rw [swapStep_eq_first ν k hk hik, swapHeight_eq_other ν k hk hcs_ne,
      CombinedMotzkinStep.labelBound_eq_add_coExcBit,
      CombinedMotzkinStep.labelBound_eq_add_coExcBit, CombinedMotzkinStep.coExcBit_ofBits, hi]
  · by_cases hik1 : i.val = k + 1
    · have hi : i = ⟨k + 1, hk⟩ := Fin.ext hik1
      have hmid : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n).succ = (⟨k + 1, hk⟩ : Fin n).castSucc :=
        Fin.ext (by simp)
      rw [swapStep_eq_second ν k hk hik1, swapHeight_eq_mid ν k hk hik1,
        CombinedMotzkinStep.labelBound_eq_add_coExcBit,
        CombinedMotzkinStep.labelBound_eq_add_coExcBit, CombinedMotzkinStep.coExcBit_ofBits, hi]
      rw [hmid] at hs₀
      omega
    · rw [swapStep_eq_other ν k hk hik hik1, swapHeight_eq_other ν k hk hik1]

private def swapPair {n : ℕ} (ν : CombinedWeightedMotzkinPath n) (k : ℕ) (hk : k + 1 < n)
    (hne : CombinedMotzkinStep.excBit (ν.step ⟨k, Nat.lt_of_succ_lt hk⟩) ≠
      CombinedMotzkinStep.coExcBit (ν.step ⟨k + 1, hk⟩)) :
    CombinedWeightedMotzkinPath n where
  step := swapStep ν k hk
  height := swapHeight ν k hk
  height_zero := by
    rw [swapHeight_eq_other ν k hk (by simp), ν.height_zero]
  height_last := by
    rw [swapHeight_eq_other ν k hk (by simp; omega), ν.height_last]
  height_step := swapHeight_step ν k hk hne
  label i := (ν.label i).cast (swapStep_labelBound ν k hk hne i).symm

@[simp] private lemma step_swapPair {n : ℕ} (ν : CombinedWeightedMotzkinPath n) (k : ℕ)
    (hk : k + 1 < n)
    (hne : CombinedMotzkinStep.excBit (ν.step ⟨k, Nat.lt_of_succ_lt hk⟩) ≠
      CombinedMotzkinStep.coExcBit (ν.step ⟨k + 1, hk⟩))
    (i : Fin n) :
    (swapPair ν k hk hne).step i = swapStep ν k hk i :=
  rfl

@[simp] private lemma height_swapPair {n : ℕ} (ν : CombinedWeightedMotzkinPath n) (k : ℕ)
    (hk : k + 1 < n)
    (hne : CombinedMotzkinStep.excBit (ν.step ⟨k, Nat.lt_of_succ_lt hk⟩) ≠
      CombinedMotzkinStep.coExcBit (ν.step ⟨k + 1, hk⟩))
    (t : Fin (n + 1)) :
    (swapPair ν k hk hne).height t = swapHeight ν k hk t :=
  rfl

private lemma swapPair_congr_idx {n : ℕ} (ν : CombinedWeightedMotzkinPath n) {k₁ k₂ : ℕ}
    (hk₁ : k₁ + 1 < n) (hk₂ : k₂ + 1 < n)
    (hne₁ : CombinedMotzkinStep.excBit (ν.step ⟨k₁, Nat.lt_of_succ_lt hk₁⟩) ≠
      CombinedMotzkinStep.coExcBit (ν.step ⟨k₁ + 1, hk₁⟩))
    (hne₂ : CombinedMotzkinStep.excBit (ν.step ⟨k₂, Nat.lt_of_succ_lt hk₂⟩) ≠
      CombinedMotzkinStep.coExcBit (ν.step ⟨k₂ + 1, hk₂⟩))
    (heq : k₁ = k₂) :
    swapPair ν k₁ hk₁ hne₁ = swapPair ν k₂ hk₂ hne₂ := by
  subst heq
  rfl

/-- Sign-reversing involution on `CombinedWeightedMotzkinPath n`: locates the smallest index `k`
with `k + 1 < n` and `excBit (ν.step k) ≠ coExcBit (ν.step (k + 1))` and swaps those two bits
while keeping all other bits and all rank label values fixed. -/
def combinedMotzkinInvolution {n : ℕ} (ν : CombinedWeightedMotzkinPath n) :
    CombinedWeightedMotzkinPath n :=
  if h : (activePairs ν).Nonempty then
    let p := (activePairs ν).min' h
    swapPair ν p.val (by omega) ((mem_activePairs_iff).mp (Finset.min'_mem _ h))
  else
    ν

private lemma activePairs_swapPair_min {n : ℕ} (ν : CombinedWeightedMotzkinPath n)
    (h : (activePairs ν).Nonempty) :
    let p := (activePairs ν).min' h
    let ν' := swapPair ν p.val (by omega) ((mem_activePairs_iff).mp (Finset.min'_mem _ h))
    ∃ h' : (activePairs ν').Nonempty, (activePairs ν').min' h' = p := by
  intro p ν'
  have hp_mem : p ∈ activePairs ν := Finset.min'_mem _ h
  have hne := (mem_activePairs_iff).mp hp_mem
  have hp_mem' : p ∈ activePairs ν' := by
    rw [mem_activePairs_iff]
    have h0 : ν'.step ⟨p.val, by omega⟩ =
        CombinedMotzkinStep.ofBits (CombinedMotzkinStep.coExcBit (ν.step ⟨p.val + 1, by omega⟩))
          (CombinedMotzkinStep.coExcBit (ν.step ⟨p.val, by omega⟩)) :=
      swapStep_eq_first ν p.val (by omega) rfl
    have h1 : ν'.step ⟨p.val + 1, by omega⟩ =
        CombinedMotzkinStep.ofBits (CombinedMotzkinStep.excBit (ν.step ⟨p.val + 1, by omega⟩))
          (CombinedMotzkinStep.excBit (ν.step ⟨p.val, by omega⟩)) :=
      swapStep_eq_second ν p.val (by omega) rfl
    rw [h0, h1, CombinedMotzkinStep.excBit_ofBits, CombinedMotzkinStep.coExcBit_ofBits]
    exact hne.symm
  refine ⟨⟨p, hp_mem'⟩, le_antisymm (Finset.min'_le _ p hp_mem') ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  set q := (activePairs ν').min' ⟨p, hp_mem'⟩
  have hq_mem' : q ∈ activePairs ν' := Finset.min'_mem _ ⟨p, hp_mem'⟩
  have hqp : q.val < p.val := hlt
  have hstep_q : ν'.step ⟨q.val, by omega⟩ = ν.step ⟨q.val, by omega⟩ :=
    swapStep_eq_other ν p.val (by omega) (by dsimp; omega) (by dsimp; omega)
  have hco_q1 : CombinedMotzkinStep.coExcBit (ν'.step ⟨q.val + 1, by omega⟩) =
      CombinedMotzkinStep.coExcBit (ν.step ⟨q.val + 1, by omega⟩) := by
    by_cases hq1 : q.val + 1 = p.val
    · have hfin : (⟨q.val + 1, by omega⟩ : Fin n) = ⟨p.val, by omega⟩ := Fin.ext hq1
      have h0 : ν'.step ⟨p.val, by omega⟩ =
          CombinedMotzkinStep.ofBits (CombinedMotzkinStep.coExcBit (ν.step ⟨p.val + 1, by omega⟩))
            (CombinedMotzkinStep.coExcBit (ν.step ⟨p.val, by omega⟩)) :=
        swapStep_eq_first ν p.val (by omega) rfl
      rw [hfin, h0, CombinedMotzkinStep.coExcBit_ofBits]
    · have hst : ν'.step ⟨q.val + 1, by omega⟩ = ν.step ⟨q.val + 1, by omega⟩ :=
        swapStep_eq_other ν p.val (by omega) hq1 (by dsimp; omega)
      rw [hst]
  have hq_mem : q ∈ activePairs ν := by
    rw [mem_activePairs_iff] at hq_mem' ⊢
    rwa [hstep_q, hco_q1] at hq_mem'
  exact not_le_of_gt hlt (Finset.min'_le _ q hq_mem)

private lemma swapPair_swapPair {n : ℕ} (ν : CombinedWeightedMotzkinPath n) (k : ℕ)
    (hk : k + 1 < n)
    (hne : CombinedMotzkinStep.excBit (ν.step ⟨k, Nat.lt_of_succ_lt hk⟩) ≠
      CombinedMotzkinStep.coExcBit (ν.step ⟨k + 1, hk⟩))
    (hne' : CombinedMotzkinStep.excBit ((swapPair ν k hk hne).step ⟨k, Nat.lt_of_succ_lt hk⟩) ≠
      CombinedMotzkinStep.coExcBit ((swapPair ν k hk hne).step ⟨k + 1, hk⟩)) :
    swapPair (swapPair ν k hk hne) k hk hne' = ν := by
  refine CombinedWeightedMotzkinPath.ext (funext fun i ↦ ?_) fun _ ↦ rfl
  set ν' := swapPair ν k hk hne
  have h0 : ν'.step ⟨k, Nat.lt_of_succ_lt hk⟩ =
      CombinedMotzkinStep.ofBits (CombinedMotzkinStep.coExcBit (ν.step ⟨k + 1, hk⟩))
        (CombinedMotzkinStep.coExcBit (ν.step ⟨k, Nat.lt_of_succ_lt hk⟩)) :=
    swapStep_eq_first ν k hk rfl
  have h1 : ν'.step ⟨k + 1, hk⟩ =
      CombinedMotzkinStep.ofBits (CombinedMotzkinStep.excBit (ν.step ⟨k + 1, hk⟩))
        (CombinedMotzkinStep.excBit (ν.step ⟨k, Nat.lt_of_succ_lt hk⟩)) :=
    swapStep_eq_second ν k hk rfl
  by_cases hik : i.val = k
  · have hi : i = ⟨k, Nat.lt_of_succ_lt hk⟩ := Fin.ext hik
    change swapStep ν' k hk i = ν.step i
    rw [swapStep_eq_first ν' k hk hik, h0, h1, hi]
    simp
  · by_cases hik1 : i.val = k + 1
    · have hi : i = ⟨k + 1, hk⟩ := Fin.ext hik1
      change swapStep ν' k hk i = ν.step i
      rw [swapStep_eq_second ν' k hk hik1, h0, h1, hi]
      simp
    · change swapStep ν' k hk i = ν.step i
      rw [swapStep_eq_other ν' k hk hik hik1]
      exact swapStep_eq_other ν k hk hik hik1

/-- Applying `combinedMotzkinInvolution` twice returns the original path. -/
@[simp, grind =] theorem combinedMotzkinInvolution_apply_apply {n : ℕ}
    (ν : CombinedWeightedMotzkinPath n) :
    combinedMotzkinInvolution (combinedMotzkinInvolution ν) = ν := by
  by_cases h : (activePairs ν).Nonempty
  · set p := (activePairs ν).min' h
    set ν' := swapPair ν p.val (by omega) ((mem_activePairs_iff).mp (Finset.min'_mem _ h))
    obtain ⟨h', hmin'⟩ := activePairs_swapPair_min ν h
    have hdef1 : combinedMotzkinInvolution ν = ν' := by
      dsimp only [combinedMotzkinInvolution]
      rw [dite_eq_left h]
    have hdef2 : combinedMotzkinInvolution ν' =
        swapPair ν' ((activePairs ν').min' h').val (by omega)
          ((mem_activePairs_iff).mp (Finset.min'_mem _ h')) := by
      dsimp only [combinedMotzkinInvolution]
      rw [dite_eq_left h']
    have hp_mem' : p ∈ activePairs ν' := by
      dsimp only [p]
      rw [← hmin']
      exact Finset.min'_mem _ h'
    rw [hdef1, hdef2, swapPair_congr_idx ν' (by omega) (by omega) _
      ((mem_activePairs_iff).mp hp_mem') (congrArg Fin.val hmin')]
    exact swapPair_swapPair ν p.val (by omega) _ _
  · have hdef : combinedMotzkinInvolution ν = ν := by
      dsimp only [combinedMotzkinInvolution]
      rw [dite_eq_right h]
    rw [hdef, hdef]

/-- `combinedMotzkinInvolution` is an involution on `CombinedWeightedMotzkinPath n`. -/
theorem combinedMotzkinInvolution_involutive (n : ℕ) :
    Function.Involutive (combinedMotzkinInvolution (n := n)) :=
  combinedMotzkinInvolution_apply_apply

private lemma sum_eq_add_of_ne {α M : Type*} [Fintype α] [AddCommMonoid M]
    (a b : α) (hab : a ≠ b) (g : α → M) (h : ∀ x, x ≠ a → x ≠ b → g x = 0) :
    ∑ x : α, g x = g a + g b := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    Finset.sum_eq_zero fun x hx ↦ h x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      (Finset.mem_erase.mp hx).1,
    add_zero]

private lemma swapPair_stat_diff {n : ℕ} (ν : CombinedWeightedMotzkinPath n) (k : ℕ)
    (hk : k + 1 < n)
    (hne : CombinedMotzkinStep.excBit (ν.step ⟨k, Nat.lt_of_succ_lt hk⟩) ≠
      CombinedMotzkinStep.coExcBit (ν.step ⟨k + 1, hk⟩)) :
    let ν' := swapPair ν k hk hne
    let δ : ℤ := ((CombinedMotzkinStep.excBit (ν.step ⟨k, Nat.lt_of_succ_lt hk⟩)).toNat : ℤ) -
      (CombinedMotzkinStep.coExcBit (ν.step ⟨k + 1, hk⟩)).toNat
    (ν.tWeight : ℤ) - ν'.tWeight = δ ∧
      (ν.sWeight : ℤ) - ν'.sWeight = δ ∧
      (ν.qWeight : ℤ) - ν'.qWeight = δ ∧
      (δ = 1 ∨ δ = -1) := by
  intro ν' δ
  let i₀ : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
  let i₁ : Fin n := ⟨k + 1, hk⟩
  have hi_ne : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  have hs₀ := (CombinedMotzkinStep.nextHeight?_eq_some_iff _ _ _).mp (ν.height_step i₀)
  have hmid : i₀.succ = i₁.castSucc := Fin.ext (by simp [i₀, i₁])
  rw [hmid] at hs₀
  have hsum_bits : (CombinedMotzkinStep.excBit (ν.step i₀)).toNat +
      (CombinedMotzkinStep.coExcBit (ν.step i₁)).toNat = 1 :=
    bool_toNat_add_of_ne hne
  have hst0 : ν'.step i₀ =
      CombinedMotzkinStep.ofBits (CombinedMotzkinStep.coExcBit (ν.step i₁))
        (CombinedMotzkinStep.coExcBit (ν.step i₀)) :=
    swapStep_eq_first ν k hk rfl
  have hst1 : ν'.step i₁ =
      CombinedMotzkinStep.ofBits (CombinedMotzkinStep.excBit (ν.step i₁))
        (CombinedMotzkinStep.excBit (ν.step i₀)) :=
    swapStep_eq_second ν k hk rfl
  have hh0 : ν'.height i₀.castSucc = ν.height i₀.castSucc :=
    swapHeight_eq_other ν k hk (by simp [i₀])
  have hh1 : ν'.height i₁.castSucc =
      ν.height i₀.castSucc + (CombinedMotzkinStep.coExcBit (ν.step i₁)).toNat +
        (CombinedMotzkinStep.coExcBit (ν.step i₀)).toNat - 1 :=
    swapHeight_eq_mid ν k hk rfl
  have hδ_mem : δ = 1 ∨ δ = -1 := by
    dsimp only [δ]
    change ((CombinedMotzkinStep.excBit (ν.step i₀)).toNat : ℤ) -
      (CombinedMotzkinStep.coExcBit (ν.step i₁)).toNat = 1 ∨
      ((CombinedMotzkinStep.excBit (ν.step i₀)).toNat : ℤ) -
        (CombinedMotzkinStep.coExcBit (ν.step i₁)).toNat = -1
    cases hb0 : CombinedMotzkinStep.excBit (ν.step i₀) <;>
      cases hb1 : CombinedMotzkinStep.coExcBit (ν.step i₁) <;>
      simp_all
  have ht : (ν.tWeight : ℤ) - ν'.tWeight = δ := by
    rw [ν.tWeight_eq_sum_height, ν'.tWeight_eq_sum_height, Nat.cast_sum, Nat.cast_sum,
      ← Finset.sum_sub_distrib]
    rw [sum_eq_add_of_ne i₀ i₁ hi_ne]
    · rw [hh0, sub_self, zero_add, hh1]
      change (ν.height i₁.castSucc : ℤ) - _ =
        ((CombinedMotzkinStep.excBit (ν.step i₀)).toNat : ℤ) -
          (CombinedMotzkinStep.coExcBit (ν.step i₁)).toNat
      omega
    · intro x _ hx1
      have hxv : x.castSucc.val ≠ k + 1 := fun hv ↦ hx1 (Fin.ext hv)
      have hx_ht : ν'.height x.castSucc = ν.height x.castSucc := swapHeight_eq_other ν k hk hxv
      rw [hx_ht, sub_self]
  have hs : (ν.sWeight : ℤ) - ν'.sWeight = δ := by
    rw [ν.sWeight_def, ν'.sWeight_def, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    rw [sum_eq_add_of_ne i₀ i₁ hi_ne]
    · rw [stepSWeight_eq_excBit, stepSWeight_eq_excBit, stepSWeight_eq_excBit,
        stepSWeight_eq_excBit, hst0, hst1, CombinedMotzkinStep.excBit_ofBits,
        CombinedMotzkinStep.excBit_ofBits, sub_self, add_zero]
    · intro x hx0 hx1
      have h0 : x.val ≠ k := fun hv ↦ hx0 (Fin.ext hv)
      have h1 : x.val ≠ k + 1 := fun hv ↦ hx1 (Fin.ext hv)
      have hx_st : ν'.step x = ν.step x := swapStep_eq_other ν k hk h0 h1
      rw [stepSWeight_eq_excBit, stepSWeight_eq_excBit, hx_st, sub_self]
  have hq : (ν.qWeight : ℤ) - ν'.qWeight = δ := by
    rw [ν.qWeight_def, ν'.qWeight_def, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    rw [sum_eq_add_of_ne i₀ i₁ hi_ne]
    · rw [stepQWeight_eq_int ν i₀, stepQWeight_eq_rawStepQ ν' i₀,
        stepQWeight_eq_int ν i₁, stepQWeight_eq_rawStepQ ν' i₁]
      have hl0 : (ν'.label i₀).val = (ν.label i₀).val := rfl
      have hl1 : (ν'.label i₁).val = (ν.label i₁).val := rfl
      rw [hl0, hl1, hst0, hst1, hh0, hh1]
      have hy0' : 1 ≤ ν.height i₀.castSucc +
          (CombinedMotzkinStep.coExcBit
            (CombinedMotzkinStep.ofBits (CombinedMotzkinStep.coExcBit (ν.step i₁))
              (CombinedMotzkinStep.coExcBit (ν.step i₀)))).toNat := by
        rw [CombinedMotzkinStep.coExcBit_ofBits]
        exact hs₀.1
      have hy1' : 1 ≤ (ν.height i₀.castSucc + (CombinedMotzkinStep.coExcBit (ν.step i₁)).toNat +
            (CombinedMotzkinStep.coExcBit (ν.step i₀)).toNat - 1) +
          (CombinedMotzkinStep.coExcBit
            (CombinedMotzkinStep.ofBits (CombinedMotzkinStep.excBit (ν.step i₁))
              (CombinedMotzkinStep.excBit (ν.step i₀)))).toNat := by
        rw [CombinedMotzkinStep.coExcBit_ofBits]
        have := hs₀.1
        omega
      rw [rawStepQ_eq_int hy0', rawStepQ_eq_int hy1']
      simp only [CombinedMotzkinStep.excBit_ofBits, CombinedMotzkinStep.coExcBit_ofBits]
      change _ = ((CombinedMotzkinStep.excBit (ν.step i₀)).toNat : ℤ) -
        (CombinedMotzkinStep.coExcBit (ν.step i₁)).toNat
      have hs0_1 := hs₀.1
      have hs0_2 := hs₀.2
      cases he0 : CombinedMotzkinStep.excBit (ν.step i₀) <;>
        cases hc1 : CombinedMotzkinStep.coExcBit (ν.step i₁) <;>
        cases hc0 : CombinedMotzkinStep.coExcBit (ν.step i₀) <;>
        cases he1 : CombinedMotzkinStep.excBit (ν.step i₁)
      all_goals rw [he0, hc1] at hsum_bits; rw [hc0] at hs0_1; rw [he0, hc0] at hs0_2
      all_goals simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero] at *
      all_goals omega
    · intro x hx0 hx1
      have h0 : x.val ≠ k := fun hv ↦ hx0 (Fin.ext hv)
      have h1 : x.val ≠ k + 1 := fun hv ↦ hx1 (Fin.ext hv)
      have hlb : (ν'.label x).val = (ν.label x).val := rfl
      have hx_st : ν'.step x = ν.step x := swapStep_eq_other ν k hk h0 h1
      have hx_ht : ν'.height x.castSucc = ν.height x.castSucc := swapHeight_eq_other ν k hk h1
      rw [stepQWeight_eq_rawStepQ ν x, stepQWeight_eq_rawStepQ ν' x, hlb, hx_st, hx_ht, sub_self]
  exact ⟨ht, hs, hq, hδ_mem⟩

/-- Simultaneous statistic-difference law for `combinedMotzkinInvolution`: `tWeight`, `sWeight`,
and `qWeight` all change by the same integer in `{1, 0, -1}`, and the change lies in `{1, -1}`
iff the path is not a fixed point. -/
theorem combinedMotzkinInvolution_stat_diff {n : ℕ} (ν : CombinedWeightedMotzkinPath n) :
    ((ν.tWeight : ℤ) - (combinedMotzkinInvolution ν).tWeight =
        (ν.sWeight : ℤ) - (combinedMotzkinInvolution ν).sWeight) ∧
      ((ν.sWeight : ℤ) - (combinedMotzkinInvolution ν).sWeight =
        (ν.qWeight : ℤ) - (combinedMotzkinInvolution ν).qWeight) ∧
      ((ν.tWeight : ℤ) - (combinedMotzkinInvolution ν).tWeight ∈ ({1, 0, -1} : Set ℤ)) ∧
      (combinedMotzkinInvolution ν ≠ ν ↔
        (ν.tWeight : ℤ) - (combinedMotzkinInvolution ν).tWeight ∈ ({1, -1} : Set ℤ)) := by
  by_cases h : (activePairs ν).Nonempty
  · set p := (activePairs ν).min' h
    have hp : CombinedMotzkinStep.excBit (ν.step ⟨p.val, by omega⟩) ≠
        CombinedMotzkinStep.coExcBit (ν.step ⟨p.val + 1, by omega⟩) :=
      (mem_activePairs_iff).mp (Finset.min'_mem _ h)
    have hdef : combinedMotzkinInvolution ν = swapPair ν p.val (by omega) hp := by
      dsimp only [combinedMotzkinInvolution]
      rw [dite_eq_left h]
    obtain ⟨ht, hs, hq, hδ⟩ := swapPair_stat_diff ν p.val (by omega) hp
    rw [hdef]
    have hne_self : swapPair ν p.val (by omega) hp ≠ ν := by
      intro heq
      rw [heq, sub_self] at ht
      rcases hδ with h1 | hm1 <;> omega
    refine ⟨ht.trans hs.symm, hs.trans hq.symm, ?_, ?_⟩
    · rw [ht]
      rcases hδ with h1 | hm1
      · simp [h1]
      · simp [hm1]
    · rw [ht]
      refine ⟨fun _ ↦ ?_, fun _ ↦ hne_self⟩
      rcases hδ with h1 | hm1
      · simp [h1]
      · simp [hm1]
  · have hdef : combinedMotzkinInvolution ν = ν := by
      dsimp only [combinedMotzkinInvolution]
      rw [dite_eq_right h]
    rw [hdef]
    simp

private lemma combinedMotzkinInvolution_eq_self_iff {n : ℕ}
    (ν : CombinedWeightedMotzkinPath n) :
    combinedMotzkinInvolution ν = ν ↔
      ∀ (k : ℕ) (hk : k + 1 < n),
        CombinedMotzkinStep.excBit (ν.step ⟨k, by omega⟩) =
          CombinedMotzkinStep.coExcBit (ν.step ⟨k + 1, hk⟩) := by
  constructor
  · intro hfp k hk
    by_contra hne
    have hmem : (⟨k, by omega⟩ : Fin (n - 1)) ∈ activePairs ν :=
      (mem_activePairs_iff).mpr hne
    have hnonempty : (activePairs ν).Nonempty := ⟨⟨k, by omega⟩, hmem⟩
    set p := (activePairs ν).min' hnonempty
    have hp : CombinedMotzkinStep.excBit (ν.step ⟨p.val, by omega⟩) ≠
        CombinedMotzkinStep.coExcBit (ν.step ⟨p.val + 1, by omega⟩) :=
      (mem_activePairs_iff).mp (Finset.min'_mem _ hnonempty)
    have hdef : combinedMotzkinInvolution ν = swapPair ν p.val (by omega) hp := by
      dsimp only [combinedMotzkinInvolution]
      rw [dite_eq_left hnonempty]
    obtain ⟨ht, _, _, hδ⟩ := swapPair_stat_diff ν p.val (by omega) hp
    rw [← hdef, hfp, sub_self] at ht
    rcases hδ with h1 | hm1 <;> omega
  · intro hall
    have hemp : ¬ (activePairs ν).Nonempty := by
      rintro ⟨p, hp⟩
      exact (mem_activePairs_iff.mp hp) (hall p.val (by omega))
    dsimp only [combinedMotzkinInvolution]
    rw [dite_eq_right hemp]

private lemma fixedPoint_prefix_height {n : ℕ} (ν : CombinedWeightedMotzkinPath n) (hn : 1 ≤ n)
    (hfp : combinedMotzkinInvolution ν = ν) :
    let eNat (j : ℕ) : ℕ :=
      if hj : j < n then (CombinedMotzkinStep.excBit (ν.step ⟨j, hj⟩)).toNat else 0
    eNat (n - 1) = 0 ∧
      ∀ (k : ℕ) (hk : k < n),
        ν.height ⟨k + 1, by omega⟩ + (k + 1) =
          1 + 2 * (∑ j ∈ Finset.range k, eNat j) + eNat k := by
  intro eNat
  have hall := (combinedMotzkinInvolution_eq_self_iff ν).mp hfp
  have hn0 : 0 < n := by omega
  have hc0 : (CombinedMotzkinStep.coExcBit (ν.step ⟨0, hn0⟩)).toNat = 1 := by
    have hs0 := (CombinedMotzkinStep.nextHeight?_eq_some_iff _ _ _).mp (ν.height_step ⟨0, hn0⟩)
    have hz : ν.height (⟨0, hn0⟩ : Fin n).castSucc = 0 := ν.height_zero
    rw [hz] at hs0
    cases hb : CombinedMotzkinStep.coExcBit (ν.step ⟨0, hn0⟩) <;> simp_all
  have he_last : eNat (n - 1) = 0 := by
    have hlt : n - 1 < n := by omega
    have hsl := (CombinedMotzkinStep.nextHeight?_eq_some_iff _ _ _).mp
      (ν.height_step ⟨n - 1, hlt⟩)
    have hsucc_last : (⟨n - 1, hlt⟩ : Fin n).succ = Fin.last n := Fin.ext (by simp; omega)
    rw [hsucc_last, ν.height_last] at hsl
    dsimp only [eNat]
    rw [dite_eq_left hlt]
    omega
  refine ⟨he_last, ?_⟩
  intro k hk
  induction k with
  | zero =>
    have hs0 := (CombinedMotzkinStep.nextHeight?_eq_some_iff _ _ _).mp (ν.height_step ⟨0, hn0⟩)
    have hz : ν.height (⟨0, hn0⟩ : Fin n).castSucc = 0 := ν.height_zero
    have h1 : (⟨0, hn0⟩ : Fin n).succ = ⟨0 + 1, by omega⟩ := rfl
    rw [hz, h1, hc0] at hs0
    dsimp only [eNat]
    rw [Finset.sum_range_zero, dite_eq_left hn0]
    omega
  | succ k ih =>
    have hk' : k < n := by omega
    have ihk := ih hk'
    have hsk := (CombinedMotzkinStep.nextHeight?_eq_some_iff _ _ _).mp
      (ν.height_step ⟨k + 1, hk⟩)
    have hcs : (⟨k + 1, hk⟩ : Fin n).castSucc = ⟨k + 1, by omega⟩ := rfl
    have hsc : (⟨k + 1, hk⟩ : Fin n).succ = ⟨k + 1 + 1, by omega⟩ := rfl
    rw [hcs, hsc] at hsk
    have hco : CombinedMotzkinStep.coExcBit (ν.step ⟨k + 1, hk⟩) =
        CombinedMotzkinStep.excBit (ν.step ⟨k, hk'⟩) :=
      (hall k hk).symm
    rw [hco] at hsk
    rw [Finset.sum_range_succ]
    have hek : eNat k = (CombinedMotzkinStep.excBit (ν.step ⟨k, hk'⟩)).toNat :=
      by dsimp only [eNat]; rw [dite_eq_left hk']
    have hek1 : eNat (k + 1) = (CombinedMotzkinStep.excBit (ν.step ⟨k + 1, hk⟩)).toNat :=
      by dsimp only [eNat]; rw [dite_eq_left hk]
    rw [hek] at ihk ⊢
    rw [hek1]
    have h1_le := hsk.1
    have h2_eq := hsk.2
    omega

private lemma sum_range_add_one_mul_two (N : ℕ) :
    2 * (∑ k ∈ Finset.range N, (k + 1)) = N * (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma fixedPoint_sWeight_and_even_tWeight {n : ℕ} (ν : CombinedWeightedMotzkinPath n)
    (hn : 1 ≤ n) (hfp : combinedMotzkinInvolution ν = ν) :
    n = 2 * ν.sWeight + 1 ∧ Even ν.tWeight := by
  obtain ⟨he_last, hpref⟩ := fixedPoint_prefix_height ν hn hfp
  let eNat (j : ℕ) : ℕ :=
    if hj : j < n then (CombinedMotzkinStep.excBit (ν.step ⟨j, hj⟩)).toNat else 0
  have hs_sum : ∑ j ∈ Finset.range n, eNat j = ν.sWeight := by
    rw [ν.sWeight_def, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [stepSWeight_eq_excBit]
    dsimp only [eNat]
    rw [dite_eq_left i.isLt]
  have hn_eq : n = 2 * ν.sWeight + 1 := by
    have hlast := hpref (n - 1) (by omega)
    have hfin_last : (⟨n - 1 + 1, by omega⟩ : Fin (n + 1)) = Fin.last n :=
      Fin.ext (by simp; omega)
    have hsub : n - 1 + 1 = n := by omega
    rw [hfin_last, ν.height_last, zero_add] at hlast
    change n - 1 + 1 = 1 + 2 * (∑ j ∈ Finset.range (n - 1), eNat j) + eNat (n - 1) at hlast
    have hsplit : ∑ j ∈ Finset.range n, eNat j =
        (∑ j ∈ Finset.range (n - 1), eNat j) + eNat (n - 1) := by
      conv_lhs => rw [← hsub, Finset.sum_range_succ]
    change eNat (n - 1) = 0 at he_last
    omega
  refine ⟨hn_eq, ?_⟩
  set m := ν.sWeight
  have ht_sum : ν.tWeight = ∑ k : Fin (2 * m), ν.height ⟨k.val + 1, by omega⟩ := by
    rw [ν.tWeight_eq_sum_height]
    have hfin_split : (∑ i : Fin n, ν.height i.castSucc) =
        ν.height 0 + ∑ k : Fin (n - 1), ν.height ⟨k.val + 1, by omega⟩ := by
      rcases n with _ | m'
      · omega
      · rw [Fin.sum_univ_succ]
        rfl
    rw [hfin_split, ν.height_zero, zero_add]
    have hnm : n - 1 = 2 * m := by omega
    exact Finset.sum_bij (fun (k : Fin (n - 1)) _ ↦ (⟨k.val, by omega⟩ : Fin (2 * m)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun b _ ↦ ⟨⟨b.val, by omega⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hsum_pref :
      (∑ k : Fin (2 * m), (ν.height ⟨k.val + 1, by omega⟩ + (k.val + 1))) =
        ∑ k : Fin (2 * m), (1 + 2 * (∑ j ∈ Finset.range k.val, eNat j) + eNat k.val) :=
    Finset.sum_congr rfl fun k _ ↦ hpref k.val (by omega)
  rw [Finset.sum_add_distrib, ← ht_sum] at hsum_pref
  have htri : ∑ k : Fin (2 * m), (k.val + 1) = m * (2 * m + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ r + 1)]
    have h2 := sum_range_add_one_mul_two (2 * m)
    have hmul : 2 * m * (2 * m + 1) = 2 * (m * (2 * m + 1)) := by ring
    rw [hmul] at h2
    omega
  have he_range : ∑ k : Fin (2 * m), eNat k.val = m := by
    rw [Fin.sum_univ_eq_sum_range eNat]
    have hsplit : ∑ j ∈ Finset.range n, eNat j =
        (∑ j ∈ Finset.range (2 * m), eNat j) + eNat (n - 1) := by
      have hn_succ : n = 2 * m + 1 := hn_eq
      conv_lhs => rw [hn_succ, Finset.sum_range_succ]
      rw [show 2 * m = n - 1 by omega]
    change eNat (n - 1) = 0 at he_last
    omega
  have hrhs :
      (∑ k : Fin (2 * m), (1 + 2 * (∑ j ∈ Finset.range k.val, eNat j) + eNat k.val)) =
        2 * m + 2 * (∑ k : Fin (2 * m), ∑ j ∈ Finset.range k.val, eNat j) + m := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, ← Finset.mul_sum, he_range]
  rw [htri, hrhs] at hsum_pref
  have hm_expand : m * (2 * m + 1) = 2 * (m * m) + m := by ring
  rw [hm_expand] at hsum_pref
  exact Nat.even_iff.mpr (by omega)

end PathInvolution

/-! ### Permutation-level involution `depthBalanceInvolution` and depth sign-imbalance -/

section PermInvolution

/-- Sign-reversing involution on `Perm (Fin n)` obtained by conjugating
`combinedMotzkinInvolution` along Biane's merged-horizontal bijection `bianeCombinedBijection`. -/
noncomputable def depthBalanceInvolution {n : ℕ} (σ : Perm (Fin n)) : Perm (Fin n) :=
  (bianeCombinedBijection n).symm (combinedMotzkinInvolution (bianeCombinedBijection n σ))

/-- Definitional expansion of `depthBalanceInvolution`. -/
theorem depthBalanceInvolution_def {n : ℕ} (σ : Perm (Fin n)) :
    depthBalanceInvolution σ =
      (bianeCombinedBijection n).symm (combinedMotzkinInvolution (bianeCombinedBijection n σ)) := by
  rfl

/-- Applying `depthBalanceInvolution` twice returns the original permutation. -/
@[simp, grind =] theorem depthBalanceInvolution_apply_apply {n : ℕ} (σ : Perm (Fin n)) :
    depthBalanceInvolution (depthBalanceInvolution σ) = σ := by
  rw [depthBalanceInvolution_def, depthBalanceInvolution_def,
    (bianeCombinedBijection n).apply_symm_apply, combinedMotzkinInvolution_apply_apply,
    (bianeCombinedBijection n).symm_apply_apply]

/-- `depthBalanceInvolution` is an involution on `Perm (Fin n)`. -/
theorem depthBalanceInvolution_involutive (n : ℕ) :
    Function.Involutive (depthBalanceInvolution (n := n)) :=
  depthBalanceInvolution_apply_apply

/-- Under `depthBalanceInvolution`, `depth`, `excedanceCount`, and `inversionCount` all change by
the exact same integer in `{1, 0, -1}`. -/
theorem depthBalanceInvolution_stat_diff {n : ℕ} (σ : Perm (Fin n)) :
    ((depth σ : ℤ) - depth (depthBalanceInvolution σ) =
        (σ.excedanceCount : ℤ) - (depthBalanceInvolution σ).excedanceCount) ∧
      ((σ.excedanceCount : ℤ) - (depthBalanceInvolution σ).excedanceCount =
        (inversionCount σ : ℤ) - inversionCount (depthBalanceInvolution σ)) ∧
      ((depth σ : ℤ) - depth (depthBalanceInvolution σ) ∈ ({1, 0, -1} : Set ℤ)) := by
  obtain ⟨h1, h2, h3, _⟩ := combinedMotzkinInvolution_stat_diff (bianeCombinedBijection n σ)
  rw [depthBalanceInvolution_def]
  simp only [depth_bianeCombinedBijection_symm, excedanceCount_bianeCombinedBijection_symm,
    inversionCount_bianeCombinedBijection_symm]
  simp only [tWeight_bianeCombinedBijection, sWeight_bianeCombinedBijection,
    qWeight_bianeCombinedBijection] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- A permutation `σ : Perm (Fin n)` is moved by `depthBalanceInvolution` iff `depth σ` changes by
`±1` (reversing the parities of `depth`, `excedanceCount`, and `inversionCount` simultaneously). -/
theorem depthBalanceInvolution_ne_self_iff {n : ℕ} (σ : Perm (Fin n)) :
    depthBalanceInvolution σ ≠ σ ↔
      (depth σ : ℤ) - depth (depthBalanceInvolution σ) ∈ ({1, -1} : Set ℤ) := by
  have h := (combinedMotzkinInvolution_stat_diff (bianeCombinedBijection n σ)).2.2.2
  rw [depthBalanceInvolution_def, depth_bianeCombinedBijection_symm]
  simp only [tWeight_bianeCombinedBijection] at h
  refine Iff.trans ?_ h
  constructor
  · intro hne heq
    apply hne
    rw [heq, (bianeCombinedBijection n).symm_apply_apply]
  · intro hne heq
    apply hne
    have h' := congrArg (bianeCombinedBijection n) heq
    simpa only [(bianeCombinedBijection n).apply_symm_apply] using h'

private lemma fixedPoint_perm_props {n : ℕ} {σ : Perm (Fin n)} (hn : 1 ≤ n)
    (hfp : depthBalanceInvolution σ = σ) :
    n = 2 * σ.excedanceCount + 1 ∧ Even (depth σ) := by
  have hpath : combinedMotzkinInvolution (bianeCombinedBijection n σ) =
      bianeCombinedBijection n σ := by
    have h := congrArg (bianeCombinedBijection n) hfp
    rwa [depthBalanceInvolution_def, (bianeCombinedBijection n).apply_symm_apply] at h
  obtain ⟨hs, ht⟩ := fixedPoint_sWeight_and_even_tWeight (bianeCombinedBijection n σ) hn hpath
  simpa only [sWeight_bianeCombinedBijection, tWeight_bianeCombinedBijection] using
    And.intro hs ht

/-- For `1 ≤ n`, every fixed point `σ` of `depthBalanceInvolution` occurs only for odd `n`, has
`σ.excedanceCount = (n - 1) / 2`, and has even `depth σ`. -/
theorem fixedPoint_depthBalanceInvolution_stats {n : ℕ} {σ : Perm (Fin n)} (hn : 1 ≤ n)
    (hfp : depthBalanceInvolution σ = σ) :
    Odd n ∧ σ.excedanceCount = (n - 1) / 2 ∧ Even (depth σ) := by
  obtain ⟨hn_odd, heven_d⟩ := fixedPoint_perm_props hn hfp
  exact ⟨⟨σ.excedanceCount, hn_odd⟩, by omega, heven_d⟩

/-- For nonzero even `n`, `depthBalanceInvolution` moves every permutation in `Perm (Fin n)`. -/
theorem depthBalanceInvolution_ne_self_of_even {n : ℕ} (heven : Even n) (hne : n ≠ 0)
    (σ : Perm (Fin n)) :
    depthBalanceInvolution σ ≠ σ := by
  intro hfp
  obtain ⟨hodd, _, _⟩ := fixedPoint_depthBalanceInvolution_stats (Nat.pos_of_ne_zero hne) hfp
  exact (Nat.not_odd_iff_even.mpr heven) hodd

private lemma neg_one_pow_add_of_sub_mem {R : Type*} [Ring R] {a b : ℕ}
    (h : (a : ℤ) - (b : ℤ) ∈ ({1, -1} : Set ℤ)) :
    (-1 : R) ^ a + (-1 : R) ^ b = 0 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h1 | hm1
  · have hab : a = b + 1 := by omega
    rw [hab, pow_succ, mul_neg_one, neg_add_cancel]
  · have hba : b = a + 1 := by omega
    rw [hba, pow_succ, mul_neg_one, add_neg_cancel]

private lemma sum_perm_eq_sum_fixedPoints {R : Type*} [AddCommGroup R] {n : ℕ}
    (f : Perm (Fin n) → R)
    (hcancel : ∀ σ : Perm (Fin n), depthBalanceInvolution σ ≠ σ →
      f σ + f (depthBalanceInvolution σ) = 0) :
    ∑ σ : Perm (Fin n), f σ =
      ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) ↦ depthBalanceInvolution σ = σ), f σ := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun σ : Perm (Fin n) ↦ depthBalanceInvolution σ = σ) f]
  suffices hzero :
      (∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) ↦ ¬ depthBalanceInvolution σ = σ), f σ) =
        0 by
    rw [hzero, add_zero]
  refine Finset.sum_involution (fun σ _ ↦ depthBalanceInvolution σ)
    (fun σ hσ ↦ hcancel σ (Finset.mem_filter.mp hσ).2)
    (fun σ hσ _ ↦ (Finset.mem_filter.mp hσ).2)
    (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hfp ↦ by
      rw [depthBalanceInvolution_apply_apply] at hfp
      exact (Finset.mem_filter.mp hσ).2 hfp.symm⟩)
    (fun σ _ ↦ depthBalanceInvolution_apply_apply σ)

/-- For nonzero even `n`, `depthBalanceInvolution` is fixed-point-free on `Perm (Fin n)`. -/
theorem card_fixedPoints_depthBalanceInvolution_of_even {n : ℕ} (heven : Even n) (hne : n ≠ 0) :
    (Finset.univ.filter fun σ : Perm (Fin n) ↦ depthBalanceInvolution σ = σ).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _ hfp
  obtain ⟨hn_odd, _⟩ := fixedPoint_perm_props (Nat.pos_of_ne_zero hne) hfp
  obtain ⟨m, rfl⟩ := heven
  omega

/-- For odd `n`, the number of fixed points of `depthBalanceInvolution` on `Perm (Fin n)` equals
the Euler zigzag number `Nat.eulerZigzag n`. -/
theorem card_fixedPoints_depthBalanceInvolution_of_odd {n : ℕ} (hn : Odd n) :
    (Finset.univ.filter fun σ : Perm (Fin n) ↦ depthBalanceInvolution σ = σ).card =
      Nat.eulerZigzag n := by
  have hn1 : 1 ≤ n := by obtain ⟨m, rfl⟩ := hn; omega
  have hsum_exc :
      ∑ σ : Perm (Fin n), (-1 : ℤ) ^ σ.excedanceCount =
        ((Finset.univ.filter fun σ : Perm (Fin n) ↦ depthBalanceInvolution σ = σ).card : ℤ) *
          (-1 : ℤ) ^ ((n - 1) / 2) := by
    rw [sum_perm_eq_sum_fixedPoints (fun σ ↦ (-1 : ℤ) ^ σ.excedanceCount)]
    · rw [Finset.sum_congr rfl fun σ hσ ↦ by
        obtain ⟨hs, _⟩ := fixedPoint_perm_props hn1 (Finset.mem_filter.mp hσ).2
        have hexc : σ.excedanceCount = (n - 1) / 2 := by omega
        rw [hexc]]
      rw [Finset.sum_const, nsmul_eq_mul]
    · intro σ hne
      have hd := (depthBalanceInvolution_ne_self_iff σ).mp hne
      have heq := (depthBalanceInvolution_stat_diff σ).1
      rw [heq] at hd
      exact neg_one_pow_add_of_sub_mem hd
  rw [sum_perm_neg_one_pow_excedanceCount_of_odd hn, mul_comm] at hsum_exc
  have hunit : (-1 : ℤ) ^ ((n - 1) / 2) ≠ 0 := pow_ne_zero _ (by decide)
  exact Nat.cast_injective (mul_right_cancel₀ hunit hsum_exc.symm)

/-- Fixed-point count of `depthBalanceInvolution` on `Perm (Fin n)` for all `1 ≤ n`:
`Nat.eulerZigzag n` if `n` is odd and `0` if `n` is even. -/
theorem card_fixedPoints_depthBalanceInvolution {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun σ : Perm (Fin n) ↦ depthBalanceInvolution σ = σ).card =
      if Odd n then Nat.eulerZigzag n else 0 := by
  rcases Nat.even_or_odd n with heven | hodd
  · rw [ite_eq_right (Nat.not_odd_iff_even.mpr heven)]
    exact card_fixedPoints_depthBalanceInvolution_of_even heven (by omega)
  · rw [ite_eq_left hodd]
    exact card_fixedPoints_depthBalanceInvolution_of_odd hodd

/-- Boundary value at `n = 0`: $\sum_{\sigma \in \mathfrak{S}_0} (-1)^{\mathrm{depth}(\sigma)} = 1$
over any commutative ring `R`. -/
theorem sum_perm_neg_one_pow_depth_zero {R : Type*} [CommRing R] :
    ∑ σ : Perm (Fin 0), (-1 : R) ^ depth σ = 1 := by
  simp [Finset.univ_unique]

/-- **Depth sign-imbalance identity** (even case): over any commutative ring `R` and for every
nonzero even `n`,
$$
  \sum_{\sigma \in \mathfrak{S}_n} (-1)^{\mathrm{depth}(\sigma)} = 0.
$$ -/
theorem sum_perm_neg_one_pow_depth_of_even {R : Type*} [CommRing R] {n : ℕ}
    (heven : Even n) (hne : n ≠ 0) :
    ∑ σ : Perm (Fin n), (-1 : R) ^ depth σ = 0 := by
  rw [sum_perm_eq_sum_fixedPoints (fun σ ↦ (-1 : R) ^ depth σ)]
  · have hemp :
        (Finset.univ.filter fun σ : Perm (Fin n) ↦ depthBalanceInvolution σ = σ) = ∅ :=
      Finset.card_eq_zero.mp (card_fixedPoints_depthBalanceInvolution_of_even heven hne)
    rw [hemp, Finset.sum_empty]
  · intro σ hne_fp
    exact neg_one_pow_add_of_sub_mem ((depthBalanceInvolution_ne_self_iff σ).mp hne_fp)

/-- **Depth sign-imbalance identity** (odd case): over any commutative ring `R` and for every odd
`n`,
$$
  \sum_{\sigma \in \mathfrak{S}_n} (-1)^{\mathrm{depth}(\sigma)} = E_n.
$$ -/
theorem sum_perm_neg_one_pow_depth_of_odd {R : Type*} [CommRing R] {n : ℕ} (hn : Odd n) :
    ∑ σ : Perm (Fin n), (-1 : R) ^ depth σ = (Nat.eulerZigzag n : R) := by
  have hn1 : 1 ≤ n := by obtain ⟨m, rfl⟩ := hn; omega
  rw [sum_perm_eq_sum_fixedPoints (fun σ ↦ (-1 : R) ^ depth σ)]
  · rw [Finset.sum_congr rfl fun σ hσ ↦ by
      obtain ⟨_, heven_d⟩ := fixedPoint_perm_props hn1 (Finset.mem_filter.mp hσ).2
      exact Even.neg_one_pow heven_d]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_fixedPoints_depthBalanceInvolution_of_odd hn]
  · intro σ hne_fp
    exact neg_one_pow_add_of_sub_mem ((depthBalanceInvolution_ne_self_iff σ).mp hne_fp)

/-- **Permutation depth sign-imbalance theorem**: over any commutative ring `R` and for every
`1 ≤ n`,
$$
  \sum_{\sigma \in \mathfrak{S}_n} (-1)^{\mathrm{depth}(\sigma)} =
  \begin{cases}
    E_n & \text{if } n \text{ is odd},\\
    0 & \text{if } n \text{ is even}.
  \end{cases}
$$ -/
theorem sum_perm_neg_one_pow_depth {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    ∑ σ : Perm (Fin n), (-1 : R) ^ depth σ =
      if Odd n then (Nat.eulerZigzag n : R) else 0 := by
  rcases Nat.even_or_odd n with heven | hodd
  · rw [ite_eq_right (Nat.not_odd_iff_even.mpr heven)]
    exact sum_perm_neg_one_pow_depth_of_even heven (by omega)
  · rw [ite_eq_left hodd]
    exact sum_perm_neg_one_pow_depth_of_odd hodd

private lemma sum_neg_one_pow_depth_eq_card_sub_card (n : ℕ) :
    (∑ σ : Perm (Fin n), (-1 : ℤ) ^ depth σ) =
      ((Finset.univ.filter fun σ : Perm (Fin n) ↦ Even (depth σ)).card : ℤ) -
        ((Finset.univ.filter fun σ : Perm (Fin n) ↦ Odd (depth σ)).card : ℤ) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun σ : Perm (Fin n) ↦ Even (depth σ)) (fun σ ↦ (-1 : ℤ) ^ depth σ)]
  have hev :
      (∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) ↦ Even (depth σ)), (-1 : ℤ) ^ depth σ) =
        ((Finset.univ.filter fun σ : Perm (Fin n) ↦ Even (depth σ)).card : ℤ) := by
    rw [Finset.sum_congr rfl fun σ hσ ↦ Even.neg_one_pow (Finset.mem_filter.mp hσ).2,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hodd_filter :
      (Finset.univ.filter fun σ : Perm (Fin n) ↦ ¬ Even (depth σ)) =
        Finset.univ.filter fun σ : Perm (Fin n) ↦ Odd (depth σ) := by
    ext σ
    simp [Nat.not_even_iff_odd]
  have hod :
      (∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) ↦ Odd (depth σ)), (-1 : ℤ) ^ depth σ) =
        -((Finset.univ.filter fun σ : Perm (Fin n) ↦ Odd (depth σ)).card : ℤ) := by
    rw [Finset.sum_congr rfl fun σ hσ ↦ Odd.neg_one_pow (Finset.mem_filter.mp hσ).2,
      Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  rw [hodd_filter, hev, hod, sub_eq_add_neg]

/-- For nonzero even `n`, even-depth and odd-depth permutations in `Perm (Fin n)` are
equinumerous. -/
theorem card_even_depth_eq_card_odd_depth_of_even {n : ℕ} (heven : Even n) (hne : n ≠ 0) :
    (Finset.univ.filter fun σ : Perm (Fin n) ↦ Even (depth σ)).card =
      (Finset.univ.filter fun σ : Perm (Fin n) ↦ Odd (depth σ)).card := by
  have h := sum_neg_one_pow_depth_eq_card_sub_card n
  rw [sum_perm_neg_one_pow_depth_of_even heven hne] at h
  omega

/-- For odd `n`, the number of even-depth permutations in `Perm (Fin n)` exceeds the number of
odd-depth permutations by `Nat.eulerZigzag n`. -/
theorem card_even_depth_eq_card_odd_depth_add_eulerZigzag_of_odd {n : ℕ} (hn : Odd n) :
    (Finset.univ.filter fun σ : Perm (Fin n) ↦ Even (depth σ)).card =
      (Finset.univ.filter fun σ : Perm (Fin n) ↦ Odd (depth σ)).card + Nat.eulerZigzag n := by
  have h := sum_neg_one_pow_depth_eq_card_sub_card n
  rw [sum_perm_neg_one_pow_depth_of_odd hn] at h
  omega

end PermInvolution

/-! ### Non-degenerate witnesses -/

section Witnesses

/-- Non-vacuity witnesses on `Perm (Fin 3)` and `Perm (Fin 4)` verifying the depth sign-imbalance
sums, fixed-point counts, even/odd depth cardinalities, and concrete non-fixed orbits starting at
`1 : Perm (Fin 3)` and `1 : Perm (Fin 4)`. -/
theorem depthBalance_witnesses :
    (∑ σ : Perm (Fin 3), (-1 : ℤ) ^ depth σ) = 2 ∧
      (∑ σ : Perm (Fin 4), (-1 : ℤ) ^ depth σ) = 0 ∧
      (Finset.univ.filter fun σ : Perm (Fin 3) ↦ depthBalanceInvolution σ = σ).card = 2 ∧
      (Finset.univ.filter fun σ : Perm (Fin 4) ↦ depthBalanceInvolution σ = σ).card = 0 ∧
      (Finset.univ.filter fun σ : Perm (Fin 3) ↦ Even (depth σ)).card = 4 ∧
      (Finset.univ.filter fun σ : Perm (Fin 3) ↦ Odd (depth σ)).card = 2 ∧
      (Finset.univ.filter fun σ : Perm (Fin 4) ↦ Even (depth σ)).card = 12 ∧
      (Finset.univ.filter fun σ : Perm (Fin 4) ↦ Odd (depth σ)).card = 12 ∧
      depth (depthBalanceInvolution (1 : Perm (Fin 3))) = 1 ∧
      (depthBalanceInvolution (1 : Perm (Fin 3))).excedanceCount = 1 ∧
      inversionCount (depthBalanceInvolution (1 : Perm (Fin 3))) = 1 ∧
      depth (depthBalanceInvolution (1 : Perm (Fin 4))) = 1 := by
  have hs3 : (∑ σ : Perm (Fin 3), (-1 : ℤ) ^ depth σ) = 2 := by
    rw [sum_perm_neg_one_pow_depth_of_odd (n := 3) (by decide), Nat.eulerZigzag_three]
    rfl
  have hs4 : (∑ σ : Perm (Fin 4), (-1 : ℤ) ^ depth σ) = 0 :=
    sum_perm_neg_one_pow_depth_of_even (n := 4) (by decide) (by omega)
  have hf3 : (Finset.univ.filter fun σ : Perm (Fin 3) ↦ depthBalanceInvolution σ = σ).card = 2 := by
    rw [card_fixedPoints_depthBalanceInvolution_of_odd (n := 3) (by decide), Nat.eulerZigzag_three]
  have hf4 : (Finset.univ.filter fun σ : Perm (Fin 4) ↦ depthBalanceInvolution σ = σ).card = 0 :=
    card_fixedPoints_depthBalanceInvolution_of_even (n := 4) (by decide) (by omega)
  have htot3 :
      (Finset.univ.filter fun σ : Perm (Fin 3) ↦ Even (depth σ)).card +
        (Finset.univ.filter fun σ : Perm (Fin 3) ↦ Odd (depth σ)).card = 6 := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Perm (Fin 3))))
      (fun σ : Perm (Fin 3) ↦ Even (depth σ))
    have hnot :
        (Finset.univ.filter fun σ : Perm (Fin 3) ↦ ¬ Even (depth σ)) =
          Finset.univ.filter fun σ : Perm (Fin 3) ↦ Odd (depth σ) := by
      ext σ; simp [Nat.not_even_iff_odd]
    rw [hnot, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h
    simpa [Nat.factorial] using h
  have hbal3 := card_even_depth_eq_card_odd_depth_add_eulerZigzag_of_odd (n := 3) (by decide)
  rw [Nat.eulerZigzag_three] at hbal3
  have htot4 :
      (Finset.univ.filter fun σ : Perm (Fin 4) ↦ Even (depth σ)).card +
        (Finset.univ.filter fun σ : Perm (Fin 4) ↦ Odd (depth σ)).card = 24 := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Perm (Fin 4))))
      (fun σ : Perm (Fin 4) ↦ Even (depth σ))
    have hnot :
        (Finset.univ.filter fun σ : Perm (Fin 4) ↦ ¬ Even (depth σ)) =
          Finset.univ.filter fun σ : Perm (Fin 4) ↦ Odd (depth σ) := by
      ext σ; simp [Nat.not_even_iff_odd]
    rw [hnot, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h
    simpa [Nat.factorial] using h
  have hbal4 := card_even_depth_eq_card_odd_depth_of_even (n := 4) (by decide) (by omega)
  have hne_id3 : depthBalanceInvolution (1 : Perm (Fin 3)) ≠ 1 := by
    intro hfp
    obtain ⟨_, hexc, _⟩ := fixedPoint_depthBalanceInvolution_stats (by omega) hfp
    have h0 : (1 : Perm (Fin 3)).excedanceCount = 0 := by simp
    omega
  have hd_mem := (depthBalanceInvolution_ne_self_iff (1 : Perm (Fin 3))).mp hne_id3
  rw [depth_one, Nat.cast_zero, zero_sub] at hd_mem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd_mem
  have hd1 : depth (depthBalanceInvolution (1 : Perm (Fin 3))) = 1 := by
    rcases hd_mem with h1 | hm1 <;> omega
  obtain ⟨hse, hsi, _⟩ := depthBalanceInvolution_stat_diff (1 : Perm (Fin 3))
  have he0 : (1 : Perm (Fin 3)).excedanceCount = 0 := by simp
  rw [depth_one, hd1, he0] at hse
  rw [he0, inversionCount_one] at hsi
  have hne_id4 : depthBalanceInvolution (1 : Perm (Fin 4)) ≠ 1 :=
    depthBalanceInvolution_ne_self_of_even (n := 4) (by decide) (by omega) 1
  have hd_mem4 := (depthBalanceInvolution_ne_self_iff (1 : Perm (Fin 4))).mp hne_id4
  rw [depth_one, Nat.cast_zero, zero_sub] at hd_mem4
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd_mem4
  have hd4 : depth (depthBalanceInvolution (1 : Perm (Fin 4))) = 1 := by
    rcases hd_mem4 with h1 | hm1 <;> omega
  exact ⟨hs3, hs4, hf3, hf4, by omega, by omega, by omega, by omega, hd1, by omega, by omega, hd4⟩

end Witnesses

end Papers.arxiv_2406_16401
