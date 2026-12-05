module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G V Sumukha Bharadwaj, S Raja, "Randomized
   Black-Box PIT for Small Depth +-Regular Non-commutative Circuits", arXiv:2411.06569,
   https://arxiv.org/abs/2411.06569. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06569.StepOneStructured

import Mathlib.Algebra.BigOperators.Fin

/-!
# Refutation of Lemma `gen-proj` via the commutator depth-5 `+`-regular circuit

This module provides an unconditional, `sorry`-free disproof under standard Lean axioms of
**Lemma `gen-proj`** (`main.tex:681-687`, Appendix A `main.tex:1122-1189`) of `arXiv:2411.06569`
over every field `K` (of arbitrary characteristic):

1. `dualPowerMulLayer`, `commutatorMulLayer`, and `commutatorCircuit K k m`: genuine depth-5
   (`ΣΠ*ΣΠ*Σ`) `+`-regular non-commutative circuit in `2` variables with total node count
   `s = 2k + m + 9` (`internalGateCount = 2k + m + 7`), computing
   `f = (x₀ + x₁)^(2^k) · (x₀^(2^k))^(2^m) - (x₀^(2^k))^(2^m) · (x₀ + x₁)^(2^k) ≠ 0`
   (`commutatorCircuit_counts`, `commutatorCircuit_polynomial`, `commutatorCircuit_ne_zero`).
2. `polySubsetComm_sum_var_pow` and `polySubsetComm_var_pow`: for both `A = (x₀ + x₁)^{D₁}` and
   `B = x₀^{D₁}`, the subset projection `polySubsetComm K · I` is independent of the subset
   `I ⊆ Fin D₁` (`#I = s - 1`), so `Â = c_A · Ξ` and `B̂ = c_B · Ξ` commute in `K[Y ⊔ Z]⟨ξ⟩`.
3. `refute_lemma_gen_proj_general`, `refute_lemma_gen_proj` (`s = 19, D₁ = 32 ≥ s - 1, D₂ = 2`),
   and `refute_lemma_gen_proj_large_factors` (`s = 27, D₁ = 64 > s, D₂ = 65 > s`): the Step-1
   structured polynomial `f̂` vanishes identically while `f ≠ 0`.
-/

public section

namespace Papers.arxiv_2411_06569

open FreeAlgebra Finset

/-! ### Part 1: Repeated-squaring `MulLayer`s and `commutatorCircuit` -/

/-- Layer-1 `Π*` subcircuit computing `(u₀^(2^k), u₁^(2^k))` from `(u₀, u₁)` using `2 * k`
multiplication gates via repeated squaring. -/
def dualPowerMulLayer (k : ℕ) : MulLayer 2 1 where
  mulCount := 2 * k
  leftChild g :=
    if h : g.1 < k then
      if h0 : g.1 = 0 then ⟨0, by omega⟩ else ⟨2 + (g.1 - 1), by omega⟩
    else
      if h0 : g.1 = k then ⟨1, by omega⟩ else ⟨2 + (g.1 - 1), by omega⟩
  rightChild g :=
    if h : g.1 < k then
      if h0 : g.1 = 0 then ⟨0, by omega⟩ else ⟨2 + (g.1 - 1), by omega⟩
    else
      if h0 : g.1 = k then ⟨1, by omega⟩ else ⟨2 + (g.1 - 1), by omega⟩
  outCount := 2
  outWire j :=
    if j.1 = 0 then
      if h : k = 0 then ⟨0, by omega⟩ else ⟨2 + (k - 1), by omega⟩
    else
      if h : k = 0 then ⟨1, by omega⟩ else ⟨2 + (2 * k - 1), by omega⟩
  outDeg := 2 ^ k
  outFactors := 2 ^ k
  outDeg_eq_mul := (Nat.mul_one _).symm
  factorCount w :=
    if w.1 < 2 then 1
    else if w.1 - 2 < k then 2 ^ (w.1 - 2 + 1)
    else 2 ^ (w.1 - 2 - k + 1)
  factorCount_input i := by simp [i.2]
  factorCount_gate g := by
    have hnot : ¬ (2 + g.1 < 2) := by omega
    simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
    by_cases hlt : g.1 < k
    · simp only [hlt, ↓reduceIte, ↓reduceDIte]
      by_cases h0 : g.1 = 0
      · simp [h0]
      · simp only [h0, ↓reduceDIte]
        have hnot2 : ¬ (2 + (g.1 - 1) < 2) := by omega
        have hlt2 : g.1 - 1 < k := by omega
        simp only [hnot2, ↓reduceIte, Nat.add_sub_cancel_left, hlt2]
        have hsub : g.1 - 1 + 1 = g.1 := by omega
        rw [hsub, pow_succ, mul_two]
    · simp only [hlt, ↓reduceIte, ↓reduceDIte]
      by_cases hk : g.1 = k
      · simp [hk]
      · simp only [hk, ↓reduceDIte]
        have hnot2 : ¬ (2 + (g.1 - 1) < 2) := by omega
        have hnot_lt : ¬ (g.1 - 1 < k) := by omega
        simp only [hnot2, ↓reduceIte, Nat.add_sub_cancel_left, hnot_lt]
        have hsub : g.1 - 1 - k + 1 = g.1 - k := by omega
        rw [hsub, pow_succ, mul_two]
  outWire_factorCount j := by
    fin_cases j <;>
    · dsimp
      by_cases hk : k = 0
      · simp [hk]
      · simp only [hk, ↓reduceDIte]
        have hnot : ¬ (2 + (k - 1) < 2) := by omega
        have hnot2 : ¬ (2 + (2 * k - 1) < 2) := by omega
        have hlt1 : k - 1 < k := by omega
        have hnot_lt2 : ¬ (2 * k - 1 < k) := by omega
        simp only [hnot, hnot2, ↓reduceIte, Nat.add_sub_cancel_left, hlt1, hnot_lt2]
        congr 1; omega

/-- Multiplication gate count of `dualPowerMulLayer k` is `2 * k`. -/
@[simp] theorem dualPowerMulLayer_mulCount (k : ℕ) : (dualPowerMulLayer k).mulCount = 2 * k := by
  rw [dualPowerMulLayer]

/-- Output count of `dualPowerMulLayer k` is `2`. -/
@[simp] theorem dualPowerMulLayer_outCount (k : ℕ) : (dualPowerMulLayer k).outCount = 2 := by
  rw [dualPowerMulLayer]

/-- Output degree of `dualPowerMulLayer k` is `2 ^ k`. -/
@[simp] theorem dualPowerMulLayer_outDeg (k : ℕ) : (dualPowerMulLayer k).outDeg = 2 ^ k := by
  rw [dualPowerMulLayer]

/-- Evaluation of `dualPowerMulLayer k` in any monoid: output `0` is `u₀^(2^k)` and output `1`
is `u₁^(2^k)`. -/
theorem dualPowerMulLayer_evalOut {A : Type*} [Monoid A] (k : ℕ) (inVals : Fin 2 → A) :
    (dualPowerMulLayer k).evalOut inVals ⟨0, by simp⟩ = inVals 0 ^ (2 ^ k) ∧
    (dualPowerMulLayer k).evalOut inVals ⟨1, by simp⟩ = inVals 1 ^ (2 ^ k) := by
  have h0 : (dualPowerMulLayer k).evalWire inVals
      ⟨0, by simp only [dualPowerMulLayer_mulCount]; omega⟩ = inVals 0 :=
    (dualPowerMulLayer k).evalWire_input inVals 0
  have h1 : (dualPowerMulLayer k).evalWire inVals
      ⟨1, by simp only [dualPowerMulLayer_mulCount]; omega⟩ = inVals 1 :=
    (dualPowerMulLayer k).evalWire_input inVals 1
  have hfirst : ∀ (t : ℕ) (ht : t < k),
      (dualPowerMulLayer k).evalWire inVals
        ⟨2 + t, by simp only [dualPowerMulLayer_mulCount]; omega⟩ =
        inVals 0 ^ (2 ^ (t + 1)) := by
    intro t
    induction t with
    | zero =>
      intro ht
      rw [(dualPowerMulLayer k).evalWire_gate inVals
        ⟨0, by simp only [dualPowerMulLayer_mulCount]; omega⟩]
      have hlc : (dualPowerMulLayer k).leftChild
          ⟨0, by simp only [dualPowerMulLayer_mulCount]; omega⟩ = ⟨0, by omega⟩ := by
        ext; simp [dualPowerMulLayer, ht]
      have hrc : (dualPowerMulLayer k).rightChild
          ⟨0, by simp only [dualPowerMulLayer_mulCount]; omega⟩ = ⟨0, by omega⟩ := by
        ext; simp [dualPowerMulLayer, ht]
      rw [hlc, hrc]; dsimp only; rw [h0, pow_one, pow_two]
    | succ t ih =>
      intro ht
      rw [(dualPowerMulLayer k).evalWire_gate inVals
        ⟨t + 1, by simp only [dualPowerMulLayer_mulCount]; omega⟩]
      have hlc : (dualPowerMulLayer k).leftChild
          ⟨t + 1, by simp only [dualPowerMulLayer_mulCount]; omega⟩ =
          ⟨2 + t, by dsimp only; omega⟩ := by
        ext; simp [dualPowerMulLayer, ht]
      have hrc : (dualPowerMulLayer k).rightChild
          ⟨t + 1, by simp only [dualPowerMulLayer_mulCount]; omega⟩ =
          ⟨2 + t, by dsimp only; omega⟩ := by
        ext; simp [dualPowerMulLayer, ht]
      rw [hlc, hrc]; dsimp only; rw [ih (by omega), ← pow_add, ← mul_two, ← pow_succ]
  have hsecond : ∀ (t : ℕ) (ht : t < k),
      (dualPowerMulLayer k).evalWire inVals
        ⟨2 + (k + t), by simp only [dualPowerMulLayer_mulCount]; omega⟩ =
        inVals 1 ^ (2 ^ (t + 1)) := by
    intro t
    induction t with
    | zero =>
      intro ht
      rw [(dualPowerMulLayer k).evalWire_gate inVals
        ⟨k + 0, by simp only [dualPowerMulLayer_mulCount]; omega⟩]
      have hlc : (dualPowerMulLayer k).leftChild
          ⟨k + 0, by simp only [dualPowerMulLayer_mulCount]; omega⟩ = ⟨1, by omega⟩ := by
        ext; simp [dualPowerMulLayer]
      have hrc : (dualPowerMulLayer k).rightChild
          ⟨k + 0, by simp only [dualPowerMulLayer_mulCount]; omega⟩ = ⟨1, by omega⟩ := by
        ext; simp [dualPowerMulLayer]
      rw [hlc, hrc]; dsimp only; rw [h1, pow_one, pow_two]
    | succ t ih =>
      intro ht
      rw [(dualPowerMulLayer k).evalWire_gate inVals
        ⟨k + (t + 1), by simp only [dualPowerMulLayer_mulCount]; omega⟩]
      have hnot : ¬ (k + (t + 1) < k) := by omega
      have hlc : (dualPowerMulLayer k).leftChild
          ⟨k + (t + 1), by simp only [dualPowerMulLayer_mulCount]; omega⟩ =
          ⟨2 + (k + t), by dsimp only; omega⟩ := by
        ext; simp [dualPowerMulLayer, hnot]
      have hrc : (dualPowerMulLayer k).rightChild
          ⟨k + (t + 1), by simp only [dualPowerMulLayer_mulCount]; omega⟩ =
          ⟨2 + (k + t), by dsimp only; omega⟩ := by
        ext; simp [dualPowerMulLayer, hnot]
      rw [hlc, hrc]; dsimp only; rw [ih (by omega), ← pow_add, ← mul_two, ← pow_succ]
  constructor
  · rw [MulLayer.evalOut_apply]
    by_cases hk : k = 0
    · subst hk
      have how : (dualPowerMulLayer 0).outWire ⟨0, by simp⟩ =
          ⟨0, by simp only [dualPowerMulLayer_mulCount]; omega⟩ := by
        ext; simp [dualPowerMulLayer]
      rw [how, h0, pow_zero, pow_one]
    · have hf := hfirst (k - 1) (by omega)
      have how : (dualPowerMulLayer k).outWire ⟨0, by simp⟩ =
          ⟨2 + (k - 1), by simp only [dualPowerMulLayer_mulCount]; omega⟩ := by
        ext; simp [dualPowerMulLayer, hk]
      rw [how, hf, show k - 1 + 1 = k by omega]
  · rw [MulLayer.evalOut_apply]
    by_cases hk : k = 0
    · subst hk
      have how : (dualPowerMulLayer 0).outWire ⟨1, by simp⟩ =
          ⟨1, by simp only [dualPowerMulLayer_mulCount]; omega⟩ := by
        ext; simp [dualPowerMulLayer]
      rw [how, h1, pow_zero, pow_one]
    · have hs := hsecond (k - 1) (by omega)
      have how : (dualPowerMulLayer k).outWire ⟨1, by simp⟩ =
          ⟨2 + (k + (k - 1)), by simp only [dualPowerMulLayer_mulCount]; omega⟩ := by
        ext; simp [dualPowerMulLayer, hk]; omega
      rw [how, hs, show k - 1 + 1 = k by omega]

/-- Layer-2 `Π*` subcircuit computing `(A · B^(2^m), B^(2^m) · A)` from `(A, B)` of common degree
`D₁`, using `m + 2` multiplication gates. -/
def commutatorMulLayer (D₁ m : ℕ) : MulLayer 2 D₁ where
  mulCount := m + 2
  leftChild g :=
    if h : g.1 < m then
      if h0 : g.1 = 0 then ⟨1, by omega⟩ else ⟨2 + (g.1 - 1), by omega⟩
    else if h1 : g.1 = m then
      ⟨0, by omega⟩
    else
      if hm : m = 0 then ⟨1, by omega⟩ else ⟨2 + (m - 1), by omega⟩
  rightChild g :=
    if h : g.1 < m then
      if h0 : g.1 = 0 then ⟨1, by omega⟩ else ⟨2 + (g.1 - 1), by omega⟩
    else if h1 : g.1 = m then
      if hm : m = 0 then ⟨1, by omega⟩ else ⟨2 + (m - 1), by omega⟩
    else
      ⟨0, by omega⟩
  outCount := 2
  outWire j := if j.1 = 0 then ⟨2 + m, by omega⟩ else ⟨2 + m + 1, by omega⟩
  outDeg := (2 ^ m + 1) * D₁
  outFactors := 2 ^ m + 1
  outDeg_eq_mul := rfl
  factorCount w :=
    if w.1 < 2 then 1
    else if w.1 - 2 < m then 2 ^ (w.1 - 2 + 1)
    else 2 ^ m + 1
  factorCount_input i := by simp [i.2]
  factorCount_gate g := by
    have hnot : ¬ (2 + g.1 < 2) := by omega
    simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
    by_cases hlt : g.1 < m
    · simp only [hlt, ↓reduceIte, ↓reduceDIte]
      by_cases h0 : g.1 = 0
      · simp [h0]
      · simp only [h0, ↓reduceDIte]
        have hnot2 : ¬ (2 + (g.1 - 1) < 2) := by omega
        have hlt2 : g.1 - 1 < m := by omega
        simp only [hnot2, ↓reduceIte, Nat.add_sub_cancel_left, hlt2]
        have hsub : g.1 - 1 + 1 = g.1 := by omega
        rw [hsub, pow_succ, mul_two]
    · simp only [hlt, ↓reduceIte, ↓reduceDIte]
      by_cases hgm : g.1 = m
      · simp only [hgm, ↓reduceDIte]
        by_cases hm : m = 0
        · simp [hm]
        · simp only [hm, ↓reduceDIte]
          have hlt2 : m - 1 < m := by omega
          have hsub : m - 1 + 1 = m := by omega
          simp [hlt2, hsub, Nat.add_comm]
      · simp only [hgm, ↓reduceDIte]
        by_cases hm : m = 0
        · simp [hm]
        · simp only [hm, ↓reduceDIte]
          have hnot2 : ¬ (2 + (m - 1) < 2) := by omega
          have hlt2 : m - 1 < m := by omega
          have hsub : m - 1 + 1 = m := by omega
          simp [hnot2, hlt2, hsub]
  outWire_factorCount j := by
    fin_cases j
    · dsimp
      have h1 : ¬ (2 + m < 2) := by omega
      simp [h1]
    · dsimp
      have h1 : ¬ (2 + m + 1 < 2) := by omega
      simp [h1]

/-- Multiplication gate count of `commutatorMulLayer D₁ m` is `m + 2`. -/
@[simp] theorem commutatorMulLayer_mulCount (D₁ m : ℕ) :
    (commutatorMulLayer D₁ m).mulCount = m + 2 := by
  rw [commutatorMulLayer]

/-- Output count of `commutatorMulLayer D₁ m` is `2`. -/
@[simp] theorem commutatorMulLayer_outCount (D₁ m : ℕ) :
    (commutatorMulLayer D₁ m).outCount = 2 := by
  rw [commutatorMulLayer]

/-- Output degree of `commutatorMulLayer D₁ m` is `(2 ^ m + 1) * D₁`. -/
@[simp] theorem commutatorMulLayer_outDeg (D₁ m : ℕ) :
    (commutatorMulLayer D₁ m).outDeg = (2 ^ m + 1) * D₁ := by
  rw [commutatorMulLayer]

/-- Evaluation of `commutatorMulLayer D₁ m`: output `0` is `A * B^(2^m)` and output `1` is
`B^(2^m) * A`. -/
theorem commutatorMulLayer_evalOut {A : Type*} [Monoid A] (D₁ m : ℕ) (inVals : Fin 2 → A) :
    (commutatorMulLayer D₁ m).evalOut inVals ⟨0, by simp⟩ = inVals 0 * inVals 1 ^ (2 ^ m) ∧
    (commutatorMulLayer D₁ m).evalOut inVals ⟨1, by simp⟩ = inVals 1 ^ (2 ^ m) * inVals 0 := by
  have h0 : (commutatorMulLayer D₁ m).evalWire inVals
      ⟨0, by simp only [commutatorMulLayer_mulCount]; omega⟩ = inVals 0 :=
    (commutatorMulLayer D₁ m).evalWire_input inVals 0
  have h1 : (commutatorMulLayer D₁ m).evalWire inVals
      ⟨1, by simp only [commutatorMulLayer_mulCount]; omega⟩ = inVals 1 :=
    (commutatorMulLayer D₁ m).evalWire_input inVals 1
  have hpow : ∀ (t : ℕ) (ht : t < m),
      (commutatorMulLayer D₁ m).evalWire inVals
        ⟨2 + t, by simp only [commutatorMulLayer_mulCount]; omega⟩ =
        inVals 1 ^ (2 ^ (t + 1)) := by
    intro t
    induction t with
    | zero =>
      intro ht
      rw [(commutatorMulLayer D₁ m).evalWire_gate inVals
        ⟨0, by simp only [commutatorMulLayer_mulCount]; omega⟩]
      have hlc : (commutatorMulLayer D₁ m).leftChild
          ⟨0, by simp only [commutatorMulLayer_mulCount]; omega⟩ = ⟨1, by omega⟩ := by
        ext; simp [commutatorMulLayer, ht]
      have hrc : (commutatorMulLayer D₁ m).rightChild
          ⟨0, by simp only [commutatorMulLayer_mulCount]; omega⟩ = ⟨1, by omega⟩ := by
        ext; simp [commutatorMulLayer, ht]
      rw [hlc, hrc]; dsimp only; rw [h1, pow_one, pow_two]
    | succ t ih =>
      intro ht
      rw [(commutatorMulLayer D₁ m).evalWire_gate inVals
        ⟨t + 1, by simp only [commutatorMulLayer_mulCount]; omega⟩]
      have hlc : (commutatorMulLayer D₁ m).leftChild
          ⟨t + 1, by simp only [commutatorMulLayer_mulCount]; omega⟩ =
          ⟨2 + t, by dsimp only; omega⟩ := by
        ext; simp [commutatorMulLayer, ht]
      have hrc : (commutatorMulLayer D₁ m).rightChild
          ⟨t + 1, by simp only [commutatorMulLayer_mulCount]; omega⟩ =
          ⟨2 + t, by dsimp only; omega⟩ := by
        ext; simp [commutatorMulLayer, ht]
      rw [hlc, hrc]; dsimp only; rw [ih (by omega), ← pow_add, ← mul_two, ← pow_succ]
  constructor
  · rw [MulLayer.evalOut_apply]
    have how : (commutatorMulLayer D₁ m).outWire ⟨0, by simp⟩ =
        ⟨2 + m, by simp only [commutatorMulLayer_mulCount]; omega⟩ := by
      ext; simp [commutatorMulLayer]
    rw [how, (commutatorMulLayer D₁ m).evalWire_gate inVals
      ⟨m, by simp only [commutatorMulLayer_mulCount]; omega⟩]
    have hlc : (commutatorMulLayer D₁ m).leftChild
        ⟨m, by simp only [commutatorMulLayer_mulCount]; omega⟩ = ⟨0, by omega⟩ := by
      ext; simp [commutatorMulLayer]
    rw [hlc]; dsimp only; rw [h0]
    by_cases hm : m = 0
    · subst hm
      have hrc : (commutatorMulLayer D₁ 0).rightChild
          ⟨0, by simp only [commutatorMulLayer_mulCount]; omega⟩ = ⟨1, by omega⟩ := by
        ext; simp [commutatorMulLayer]
      rw [hrc]; dsimp only; rw [h1, pow_zero, pow_one]
    · have hrc : (commutatorMulLayer D₁ m).rightChild
          ⟨m, by simp only [commutatorMulLayer_mulCount]; omega⟩ =
          ⟨2 + (m - 1), by dsimp only; omega⟩ := by
        ext; simp [commutatorMulLayer, hm]
      rw [hrc]; dsimp only; rw [hpow (m - 1) (by omega), show m - 1 + 1 = m by omega]
  · rw [MulLayer.evalOut_apply]
    have how : (commutatorMulLayer D₁ m).outWire ⟨1, by simp⟩ =
        ⟨2 + (m + 1), by simp only [commutatorMulLayer_mulCount]; omega⟩ := by
      ext; simp [commutatorMulLayer]; omega
    rw [how, (commutatorMulLayer D₁ m).evalWire_gate inVals
      ⟨m + 1, by simp only [commutatorMulLayer_mulCount]; omega⟩]
    have hnot : ¬ (m + 1 < m) := by omega
    have hrc : (commutatorMulLayer D₁ m).rightChild
        ⟨m + 1, by simp only [commutatorMulLayer_mulCount]; omega⟩ = ⟨0, by omega⟩ := by
      ext; simp [commutatorMulLayer, hnot]
    rw [hrc]; dsimp only; rw [h0]
    by_cases hm : m = 0
    · subst hm
      have hlc : (commutatorMulLayer D₁ 0).leftChild
          ⟨1, by simp only [commutatorMulLayer_mulCount]; omega⟩ = ⟨1, by omega⟩ := by
        ext; simp [commutatorMulLayer]
      rw [hlc]; dsimp only; rw [h1, pow_zero, pow_one]
    · have hlc : (commutatorMulLayer D₁ m).leftChild
          ⟨m + 1, by simp only [commutatorMulLayer_mulCount]; omega⟩ =
          ⟨2 + (m - 1), by dsimp only; omega⟩ := by
        ext; simp [commutatorMulLayer, hnot, hm]
      rw [hlc]; dsimp only; rw [hpow (m - 1) (by omega), show m - 1 + 1 = m by omega]

private def commutatorLayer0 (K : Type*) [Semiring K] : PlusRegularCircuit K 2 0 2 1 :=
  .base 2 fun g i => if g.1 = 0 then 1 else if i.1 = 0 then 1 else 0

private def commutatorLayer1 (K : Type*) [Semiring K] (k : ℕ) :
    PlusRegularCircuit K 2 1 2 (2 ^ k) :=
  .step (commutatorLayer0 K) (dualPowerMulLayer k) 2 fun g j => if g.1 = j.1 then 1 else 0

/-- A concrete positive depth-5 `+`-regular circuit (`s = 19, D₁ = 32 ≥ s - 1, D₂ = 2`) computing
`(x₀ + x₁)^32 · x₀^32 ≠ 0` over any commutative semiring `K`, for which BOTH `f ≠ 0` AND the
Step-1 structured part `f̂ ≠ 0` (used as an intended-domain non-vacuity witness). -/
def positiveDepth5Circuit (K : Type*) [CommSemiring K] :
    PlusRegularCircuit.Rooted K 2 2 1 (2 * 32) where
  circuit :=
    .step (commutatorLayer1 K 5) (commutatorMulLayer 32 0) 1 fun _ j => if j.1 = 0 then 1 else 0
  outputGate := 0

/-- Exact gate and node counts of `positiveDepth5Circuit K`: `plusDepth = 3`, `altDepth = 5`,
`internalGateCount = 17`, and `totalNodeCount = 19`. -/
theorem positiveDepth5Circuit_counts (K : Type*) [CommSemiring K] :
    (positiveDepth5Circuit K).circuit.plusDepth = 3 ∧
    (positiveDepth5Circuit K).circuit.altDepth = 5 ∧
    (positiveDepth5Circuit K).circuit.internalGateCount = 17 ∧
    (positiveDepth5Circuit K).circuit.totalNodeCount = 19 := by
  have hcnt0 : (commutatorLayer0 K).internalGateCount = 2 :=
    PlusRegularCircuit.internalGateCount_base _ _
  have hcnt1 : (commutatorLayer1 K 5).internalGateCount = 14 := by
    have hstep : (commutatorLayer1 K 5).internalGateCount =
        (commutatorLayer0 K).internalGateCount + (dualPowerMulLayer 5).mulCount + 2 :=
      PlusRegularCircuit.internalGateCount_step (commutatorLayer0 K) (dualPowerMulLayer 5) 2 _
    rw [hstep, hcnt0, dualPowerMulLayer_mulCount]
  have hcnt2 : (positiveDepth5Circuit K).circuit.internalGateCount = 17 := by
    have hstep : (positiveDepth5Circuit K).circuit.internalGateCount =
        (commutatorLayer1 K 5).internalGateCount + (commutatorMulLayer 32 0).mulCount + 1 :=
      PlusRegularCircuit.internalGateCount_step (commutatorLayer1 K 5) (commutatorMulLayer 32 0) 1 _
    rw [hstep, hcnt1, commutatorMulLayer_mulCount]
  refine ⟨by simp, by simp, hcnt2, ?_⟩
  rw [PlusRegularCircuit.totalNodeCount_eq, hcnt2]

/-- Exact polynomial computed by `positiveDepth5Circuit K`: `(x₀ + x₁)^32 * x₀^32`. -/
theorem positiveDepth5Circuit_polynomial {K : Type*} [CommSemiring K] :
    (positiveDepth5Circuit K).polynomial =
      (FreeAlgebra.ι K (0 : Fin 2) + FreeAlgebra.ι K 1) ^ 32 *
        FreeAlgebra.ι K (0 : Fin 2) ^ 32 := by
  have hsum2 : ∀ {m' : ℕ} (hm : m' = 2) (f : Fin m' → FreeAlgebra K (Fin 2)),
      ∑ j : Fin m', f j = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
    rintro _ rfl f; exact Fin.sum_univ_two f
  have hl0 : ∀ g : Fin 2,
      (commutatorLayer0 K).evalLayer g =
        if g.1 = 0 then FreeAlgebra.ι K (0 : Fin 2) + FreeAlgebra.ι K 1
        else FreeAlgebra.ι K (0 : Fin 2) := by
    intro g
    have hbase : (commutatorLayer0 K).evalLayer g =
        ∑ i : Fin 2, (if g.1 = 0 then (1 : K) else if i.1 = 0 then 1 else 0) •
          FreeAlgebra.ι K i :=
      PlusRegularCircuit.evalLayer_base _ _ g
    rw [hbase]
    fin_cases g <;> simp [Fin.sum_univ_two]
  have hdp := dualPowerMulLayer_evalOut 5 (commutatorLayer0 K).evalLayer
  rw [hl0 0, hl0 1] at hdp
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero] at hdp
  have hl1 : ∀ g : Fin 2,
      (commutatorLayer1 K 5).evalLayer g =
        if g.1 = 0 then (FreeAlgebra.ι K (0 : Fin 2) + FreeAlgebra.ι K 1) ^ 32
        else FreeAlgebra.ι K (0 : Fin 2) ^ 32 := by
    intro g
    have hstep : (commutatorLayer1 K 5).evalLayer g =
        ∑ j : Fin (dualPowerMulLayer 5).outCount,
          (if g.1 = j.1 then (1 : K) else 0) •
            (dualPowerMulLayer 5).evalOut (commutatorLayer0 K).evalLayer j :=
      PlusRegularCircuit.evalLayer_step (commutatorLayer0 K) (dualPowerMulLayer 5) 2 _ g
    rw [hstep, hsum2 (dualPowerMulLayer_outCount 5)]
    fin_cases g <;> simp [hdp.1, hdp.2]
  have hcm := commutatorMulLayer_evalOut 32 0 (commutatorLayer1 K 5).evalLayer
  rw [hl1 0, hl1 1] at hcm
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, pow_zero, pow_one] at hcm
  rw [PlusRegularCircuit.Rooted.polynomial_eq]
  have hstep : (positiveDepth5Circuit K).circuit.evalLayer 0 =
      ∑ j : Fin (commutatorMulLayer 32 0).outCount,
        (if j.1 = 0 then (1 : K) else 0) •
          (commutatorMulLayer 32 0).evalOut (commutatorLayer1 K 5).evalLayer j :=
    PlusRegularCircuit.evalLayer_step (commutatorLayer1 K 5) (commutatorMulLayer 32 0) 1 _ 0
  rw [show (positiveDepth5Circuit K).outputGate = 0 from rfl, hstep,
    hsum2 (commutatorMulLayer_outCount 32 0)]
  simp [hcm.1]

/-- The explicit depth-5 (`ΣΠ*ΣΠ*Σ`) `+`-regular counterexample circuit over any ring `K` in `2`
variables computing `(x₀ + x₁)^(2^k) · (x₀^(2^k))^(2^m) - (x₀^(2^k))^(2^m) · (x₀ + x₁)^(2^k)`. -/
def commutatorCircuit (K : Type*) [Ring K] (k m : ℕ) :
    PlusRegularCircuit.Rooted K 2 2 1 ((2 ^ m + 1) * 2 ^ k) where
  circuit :=
    .step (commutatorLayer1 K k) (commutatorMulLayer (2 ^ k) m) 1 fun _ j =>
      if j.1 = 0 then 1 else -1
  outputGate := 0

/-- Exact gate and node counts of `commutatorCircuit K k m`: `plusDepth = 3`, `altDepth = 5`,
`internalGateCount = 2 * k + m + 7`, and `totalNodeCount = 2 * k + m + 9`. -/
theorem commutatorCircuit_counts (K : Type*) [Ring K] (k m : ℕ) :
    (commutatorCircuit K k m).circuit.plusDepth = 3 ∧
    (commutatorCircuit K k m).circuit.altDepth = 5 ∧
    (commutatorCircuit K k m).circuit.internalGateCount = 2 * k + m + 7 ∧
    (commutatorCircuit K k m).circuit.totalNodeCount = 2 * k + m + 9 := by
  have hcnt0 : (commutatorLayer0 K).internalGateCount = 2 :=
    PlusRegularCircuit.internalGateCount_base _ _
  have hcnt1 : (commutatorLayer1 K k).internalGateCount = 2 * k + 4 := by
    have hstep : (commutatorLayer1 K k).internalGateCount =
        (commutatorLayer0 K).internalGateCount + (dualPowerMulLayer k).mulCount + 2 :=
      PlusRegularCircuit.internalGateCount_step (commutatorLayer0 K) (dualPowerMulLayer k) 2 _
    rw [hstep, hcnt0, dualPowerMulLayer_mulCount]
    omega
  have hcnt2 : (commutatorCircuit K k m).circuit.internalGateCount = 2 * k + m + 7 := by
    have hstep : (commutatorCircuit K k m).circuit.internalGateCount =
        (commutatorLayer1 K k).internalGateCount + (commutatorMulLayer (2 ^ k) m).mulCount + 1 :=
      PlusRegularCircuit.internalGateCount_step (commutatorLayer1 K k)
        (commutatorMulLayer (2 ^ k) m) 1 _
    rw [hstep, hcnt1, commutatorMulLayer_mulCount]
    omega
  refine ⟨by simp, by simp, hcnt2, ?_⟩
  rw [PlusRegularCircuit.totalNodeCount_eq, hcnt2]
  omega

/-- Exact polynomial computed by `commutatorCircuit K k m`. -/
theorem commutatorCircuit_polynomial {K : Type*} [CommRing K] (k m : ℕ) :
    (commutatorCircuit K k m).polynomial =
      (FreeAlgebra.ι K (0 : Fin 2) + FreeAlgebra.ι K 1) ^ (2 ^ k) *
        (FreeAlgebra.ι K (0 : Fin 2) ^ (2 ^ k)) ^ (2 ^ m) -
      (FreeAlgebra.ι K (0 : Fin 2) ^ (2 ^ k)) ^ (2 ^ m) *
        (FreeAlgebra.ι K (0 : Fin 2) + FreeAlgebra.ι K 1) ^ (2 ^ k) := by
  have hsum2 : ∀ {m' : ℕ} (hm : m' = 2) (f : Fin m' → FreeAlgebra K (Fin 2)),
      ∑ j : Fin m', f j = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
    rintro _ rfl f; exact Fin.sum_univ_two f
  have hl0 : ∀ g : Fin 2,
      (commutatorLayer0 K).evalLayer g =
        if g.1 = 0 then FreeAlgebra.ι K (0 : Fin 2) + FreeAlgebra.ι K 1
        else FreeAlgebra.ι K (0 : Fin 2) := by
    intro g
    have hbase : (commutatorLayer0 K).evalLayer g =
        ∑ i : Fin 2, (if g.1 = 0 then (1 : K) else if i.1 = 0 then 1 else 0) •
          FreeAlgebra.ι K i :=
      PlusRegularCircuit.evalLayer_base _ _ g
    rw [hbase]
    fin_cases g <;> simp [Fin.sum_univ_two]
  have hdp := dualPowerMulLayer_evalOut k (commutatorLayer0 K).evalLayer
  rw [hl0 0, hl0 1] at hdp
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero] at hdp
  have hl1 : ∀ g : Fin 2,
      (commutatorLayer1 K k).evalLayer g =
        if g.1 = 0 then (FreeAlgebra.ι K (0 : Fin 2) + FreeAlgebra.ι K 1) ^ (2 ^ k)
        else FreeAlgebra.ι K (0 : Fin 2) ^ (2 ^ k) := by
    intro g
    have hstep : (commutatorLayer1 K k).evalLayer g =
        ∑ j : Fin (dualPowerMulLayer k).outCount,
          (if g.1 = j.1 then (1 : K) else 0) •
            (dualPowerMulLayer k).evalOut (commutatorLayer0 K).evalLayer j :=
      PlusRegularCircuit.evalLayer_step (commutatorLayer0 K) (dualPowerMulLayer k) 2 _ g
    rw [hstep, hsum2 (dualPowerMulLayer_outCount k)]
    fin_cases g <;> simp [hdp.1, hdp.2]
  have hcm := commutatorMulLayer_evalOut (2 ^ k) m (commutatorLayer1 K k).evalLayer
  rw [hl1 0, hl1 1] at hcm
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero] at hcm
  rw [PlusRegularCircuit.Rooted.polynomial_eq]
  have hstep : (commutatorCircuit K k m).circuit.evalLayer 0 =
      ∑ j : Fin (commutatorMulLayer (2 ^ k) m).outCount,
        (if j.1 = 0 then (1 : K) else -1) •
          (commutatorMulLayer (2 ^ k) m).evalOut (commutatorLayer1 K k).evalLayer j :=
    PlusRegularCircuit.evalLayer_step (commutatorLayer1 K k) (commutatorMulLayer (2 ^ k) m) 1 _ 0
  rw [show (commutatorCircuit K k m).outputGate = 0 from rfl, hstep,
    hsum2 (commutatorMulLayer_outCount (2 ^ k) m)]
  simp only [↓reduceIte, one_smul, one_ne_zero, neg_smul, hcm.1, hcm.2, sub_eq_add_neg]

/-- Expansion of `(ι K 0 + ι K 1)^D` as the sum over all length-`D` words in `Fin 2`. -/
theorem coeff_sum_var_pow {K : Type*} [CommSemiring K] (D : ℕ) (w : FreeMonoid (Fin 2)) :
    FreeAlgebra.coeff w ((FreeAlgebra.ι K (0 : Fin 2) + FreeAlgebra.ι K 1) ^ D) =
      if w.toList.length = D then 1 else 0 := by
  classical
  induction D generalizing w with
  | zero =>
    rw [pow_zero, FreeAlgebra.coeff_one, Finsupp.single_apply]
    have hiff : (1 : FreeMonoid (Fin 2)) = w ↔ w.toList.length = 0 := by
      constructor
      · rintro rfl; simp
      · intro h0
        have hl : w.toList = [] := List.eq_nil_of_length_eq_zero h0
        rw [← FreeMonoid.ofList_toList w, hl]; rfl
    exact if_congr hiff rfl rfl
  | succ D ih =>
    rw [pow_succ', FreeAlgebra.coeff_mul]
    have hfirst : ∀ u : FreeMonoid (Fin 2),
        FreeAlgebra.coeff u (FreeAlgebra.ι K (0 : Fin 2) + FreeAlgebra.ι K 1) =
          if u.toList.length = 1 then 1 else 0 := by
      intro u
      rw [map_add, FreeAlgebra.coeff_ι, FreeAlgebra.coeff_ι, Finsupp.single_apply,
        Finsupp.single_apply]
      cases hl : u.toList with
      | nil =>
        have hu : u = 1 := by rw [← FreeMonoid.ofList_toList u, hl]; rfl
        subst hu
        have h0 : FreeMonoid.of (0 : Fin 2) ≠ 1 := fun h => by
          have := congrArg (fun z => z.toList.length) h; simp at this
        have h1 : FreeMonoid.of (1 : Fin 2) ≠ 1 := fun h => by
          have := congrArg (fun z => z.toList.length) h; simp at this
        simp [h0, h1]
      | cons a t =>
        cases t with
        | nil =>
          have hu : u = FreeMonoid.of a := by rw [← FreeMonoid.ofList_toList u, hl]; rfl
          subst hu
          have h01 : FreeMonoid.of (0 : Fin 2) ≠ FreeMonoid.of 1 := fun h => by
            have := congrArg FreeMonoid.toList h; simp at this
          fin_cases a <;> simp [h01, h01.symm]
        | cons b rest =>
          have hne : ∀ c : Fin 2, FreeMonoid.of c ≠ u := fun c h => by
            have := congrArg (fun z => z.toList.length) h; simp [hl] at this
          simp [hne 0, hne 1]
    simp_rw [hfirst, ih]
    by_cases hlen : w.toList.length = D + 1
    · simp only [hlen, ↓reduceIte]
      rw [Finset.sum_eq_single 1]
      · simp [hlen]
      · intro i hi_mem hi
        have hi_le : i ≤ D + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
        have htake : (FreeMonoid.ofList (w.toList.take i)).toList.length = min i (D + 1) := by
          simp [hlen]
        have hdrop : (FreeMonoid.ofList (w.toList.drop i)).toList.length = D + 1 - i := by
          simp [hlen]
        rw [htake, hdrop]
        have hne1 : min i (D + 1) ≠ 1 := by omega
        simp [hne1]
      · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
    · simp only [hlen, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ => ?_
      have htake : (FreeMonoid.ofList (w.toList.take i)).toList.length = min i w.toList.length := by
        simp
      have hdrop : (FreeMonoid.ofList (w.toList.drop i)).toList.length = w.toList.length - i := by
        simp
      rw [htake, hdrop]
      by_cases h1 : min i w.toList.length = 1
      · have h2 : w.toList.length - i ≠ D := by omega
        simp [h1, h2]
      · simp [h1]

/-- Coefficient of a word in `(ι K a)^D`. -/
theorem coeff_var_pow {K : Type*} [CommSemiring K] {n : ℕ} (a : Fin n) (D : ℕ)
    (w : FreeMonoid (Fin n)) [Decidable (w = (FreeMonoid.of a) ^ D)] :
    FreeAlgebra.coeff w ((FreeAlgebra.ι K a) ^ D) =
      if w = (FreeMonoid.of a) ^ D then 1 else 0 := by
  classical
  have hlift : (FreeAlgebra.ι K a) ^ D =
      (FreeMonoid.lift (FreeAlgebra.ι K) ((FreeMonoid.of a) ^ D) : FreeAlgebra K (Fin n)) := by
    rw [map_pow, FreeMonoid.lift_eval_of]
  rw [hlift, FreeAlgebra.coeff_lift_ι, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

/-- `commutatorCircuit K k m` computes a **nonzero** non-commutative polynomial over EVERY
nontrivial commutative ring `K` and EVERY `k, m : ℕ` (coefficient of `x₁^(2^k) x₀^(2^m · 2^k)`
equals `1 ≠ 0`). -/
theorem commutatorCircuit_ne_zero {K : Type*} [CommRing K] [Nontrivial K] (k m : ℕ) :
    (commutatorCircuit K k m).polynomial ≠ 0 := by
  classical
  intro h0
  rw [commutatorCircuit_polynomial] at h0
  let D₁ := 2 ^ k
  let M := 2 ^ m * D₁
  let w : FreeMonoid (Fin 2) := (FreeMonoid.of 1) ^ D₁ * (FreeMonoid.of 0) ^ M
  have hc := congrArg (FreeAlgebra.coeff w) h0
  rw [map_sub, map_zero] at hc
  have hD₁_pos : 0 < D₁ := Nat.two_pow_pos k
  have hM_pos : 0 < M := Nat.mul_pos (Nat.two_pow_pos m) hD₁_pos
  have hBpow :
      (FreeAlgebra.ι K (0 : Fin 2) ^ D₁) ^ (2 ^ m) = FreeAlgebra.ι K (0 : Fin 2) ^ M := by
    rw [← pow_mul, mul_comm]
  rw [hBpow] at hc
  have hA_hom : ((FreeAlgebra.ι K (0 : Fin 2) + FreeAlgebra.ι K 1) ^ D₁).IsHomogeneous D₁ := by
    intro u hu; rw [coeff_sum_var_pow] at hu; by_contra h; simp [h] at hu
  have hpow_len : ∀ (c : Fin 2) (t : ℕ), ((FreeMonoid.of c) ^ t).toList.length = t := by
    intro c t; induction t with | zero => simp | succ t ih =>
      rw [pow_succ', FreeMonoid.toList_mul, List.length_append, FreeMonoid.toList_of, ih]
      simp; omega
  have hterm1 : FreeAlgebra.coeff w
      ((FreeAlgebra.ι K (0 : Fin 2) + FreeAlgebra.ι K 1) ^ D₁ * FreeAlgebra.ι K (0 : Fin 2) ^ M) =
      1 := by
    rw [FreeAlgebra.coeff_mul_mul_of_isHomogeneous _ _ _ (by rw [hpow_len]; exact hA_hom),
      coeff_sum_var_pow, coeff_var_pow, hpow_len]
    simp
  have hterm2 : FreeAlgebra.coeff w
      (FreeAlgebra.ι K (0 : Fin 2) ^ M * (FreeAlgebra.ι K (0 : Fin 2) + FreeAlgebra.ι K 1) ^ D₁) =
      0 := by
    rw [FreeAlgebra.coeff_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [coeff_var_pow]
    by_cases heq : FreeMonoid.ofList (w.toList.take i) = (FreeMonoid.of (0 : Fin 2)) ^ M
    · have hlen_M : (FreeMonoid.ofList (w.toList.take i)).toList.length = M := by
        rw [heq, hpow_len]
      have hhead_eq := congrArg (fun z : FreeMonoid (Fin 2) => z.toList[0]?) heq
      have hpow_list : ∀ (c : Fin 2) (t : ℕ),
          ((FreeMonoid.of c) ^ t).toList = List.replicate t c := by
        intro c t; induction t with | zero => simp | succ t ih =>
          rw [pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_of, ih, List.replicate_succ]; rfl
      have hwi : 0 < i := by
        have : min i w.toList.length = M := by simpa using hlen_M
        omega
      have hw0 : w.toList[0]? = some 1 := by
        simp only [w, FreeMonoid.toList_mul, hpow_list]
        cases hD1 : D₁ with
        | zero => omega
        | succ d => simp [List.replicate_succ]
      have hlhs0 : (FreeMonoid.ofList (w.toList.take i)).toList[0]? = some 1 := by
        simp [hwi, hw0]
      have hrhs0 : ((FreeMonoid.of (0 : Fin 2)) ^ M).toList[0]? = some 0 := by
        rw [hpow_list]
        cases hM1 : M with
        | zero => omega
        | succ d => simp [List.replicate_succ]
      rw [hlhs0, hrhs0] at hhead_eq
      simp at hhead_eq
    · simp [heq]
  rw [hterm1, hterm2, sub_zero] at hc
  exact one_ne_zero hc

/-! ### Part 2: Refutation of Lemma `gen-proj` (`main.tex:681-687`, Appendix A) -/

/-- For `A = (x₀ + x₁)^D₁`, the subset projection `A_I = polySubsetComm K A I hcard` is
completely independent of the subset `I ⊆ Fin D₁` (`#I = s - 1`). -/
theorem polySubsetComm_sum_var_pow {K : Type*} [CommSemiring K] {s D₁ : ℕ}
    (I : Finset (Fin D₁)) (hcard : #I = s - 1) :
    polySubsetComm (s := s) (D₁ := D₁) K
      ((FreeAlgebra.ι K (0 : Fin 2) + FreeAlgebra.ι K 1) ^ D₁) I hcard =
    (∏ r : Fin (s - 1),
      (MvPolynomial.X (Sum.inr (r, (0 : Fin 2))) + MvPolynomial.X (Sum.inr (r, 1)))) *
      (MvPolynomial.X (Sum.inl (0 : Fin 2)) + MvPolynomial.X (Sum.inl 1)) ^ (D₁ - (s - 1)) := by
  classical
  let A : FreeAlgebra K (Fin 2) := (FreeAlgebra.ι K (0 : Fin 2) + FreeAlgebra.ι K 1) ^ D₁
  have hsup : wordSupport A ⊆ Finset.univ.image (fun f : Fin D₁ → Fin 2 =>
      FreeMonoid.ofList (List.ofFn f)) := by
    intro w hw
    rw [mem_wordSupport] at hw
    have hlen : w.toList.length = D₁ := by
      rw [coeff_sum_var_pow] at hw; by_contra h; simp [h] at hw
    rw [Finset.mem_image]
    refine ⟨fun t => w.toList[t.1]'(by omega), Finset.mem_univ _, ?_⟩
    have hl : List.ofFn (fun t : Fin D₁ => w.toList[t.1]'(by omega)) = w.toList :=
      List.ext_getElem (by simp [hlen]) fun _ _ _ => by simp
    rw [hl, FreeMonoid.ofList_toList]
  have hinj : Function.Injective (fun f : Fin D₁ → Fin 2 => FreeMonoid.ofList (List.ofFn f)) := by
    intro f₁ f₂ h
    have hl : List.ofFn f₁ = List.ofFn f₂ := by simpa using congrArg FreeMonoid.toList h
    funext t
    have hg := congrArg (fun l : List (Fin 2) => l[t.1]?) hl
    simpa using hg
  rw [polySubsetComm_eq, Finset.sum_subset hsup fun w _ hw => by
    rw [mem_wordSupport, not_not] at hw
    dsimp only [A] at hw
    split_ifs <;> simp [hw]]
  rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
  have hterm : ∀ f : Fin D₁ → Fin 2,
      (if hlen : (FreeMonoid.ofList (List.ofFn f)).toList.length = D₁ then
        MvPolynomial.C (FreeAlgebra.coeff (FreeMonoid.ofList (List.ofFn f)) A) *
          subsetCommMonomial (s := s) K I hcard (FreeMonoid.ofList (List.ofFn f)).toList hlen
      else 0) =
      (∏ r : Fin (s - 1),
        MvPolynomial.X (Sum.inr (r,
          f ((I.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, hcard]; exact r.2))))) *
      (∏ t ∈ Finset.univ with t ∉ I, MvPolynomial.X (Sum.inl (f t))) := by
    intro f
    have hlen : (FreeMonoid.ofList (List.ofFn f)).toList.length = D₁ := by simp
    dsimp only [A]
    simp only [hlen, ↓reduceDIte, coeff_sum_var_pow, ↓reduceIte, map_one, one_mul,
      subsetCommMonomial_eq]
    congr 1
    · refine Finset.prod_congr rfl fun r _ => ?_; simp
    · refine Finset.prod_congr rfl fun t _ => ?_; simp
  rw [Finset.sum_congr rfl fun f _ => hterm f]
  let ord : Fin (s - 1) → Fin D₁ := fun r =>
    (I.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, hcard]; exact r.2)
  have hord_inj : Function.Injective ord := by
    intro r₁ r₂ h
    exact Fin.ext ((List.Nodup.getElem_inj_iff (I.sort_nodup (· ≤ ·))).mp h)
  have hord_mem : ∀ r : Fin (s - 1), ord r ∈ I := fun r =>
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  let idxOf (t : Fin D₁) (ht : t ∈ I) : Fin (s - 1) :=
    ⟨(I.sort (· ≤ ·)).idxOf t, by
      have hmem : t ∈ I.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr ht
      have hlt := List.idxOf_lt_length_of_mem hmem
      rwa [Finset.length_sort, hcard] at hlt⟩
  have hord_idxOf : ∀ t (ht : t ∈ I), ord (idxOf t ht) = t := fun t ht =>
    List.getElem_idxOf
      (by have := List.idxOf_lt_length_of_mem ((Finset.mem_sort (· ≤ ·)).mpr ht); omega)
  have hidxOf_ord : ∀ r : Fin (s - 1), idxOf (ord r) (hord_mem r) = r := fun r =>
    Fin.ext (List.Nodup.idxOf_getElem (I.sort_nodup (· ≤ ·)) r.1
      (by rw [Finset.length_sort, hcard]; exact r.2))
  let termT (t : Fin D₁) (c : Fin 2) : StepOneCoeff K 2 s :=
    if ht : t ∈ I then MvPolynomial.X (Sum.inr (idxOf t ht, c))
    else MvPolynomial.X (Sum.inl c)
  have hprod_f : ∀ f : Fin D₁ → Fin 2,
      (∏ r : Fin (s - 1), MvPolynomial.X (Sum.inr (r, f (ord r))) : StepOneCoeff K 2 s) *
      (∏ t ∈ Finset.univ with t ∉ I, MvPolynomial.X (Sum.inl (f t))) =
      ∏ t : Fin D₁, termT t (f t) := by
    intro f
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : Fin D₁ => t ∈ I)]
    congr 1
    · have hfiltI : (Finset.univ.filter fun t : Fin D₁ => t ∈ I) = I := by ext t; simp
      rw [hfiltI]
      have hI_img : I = Finset.univ.image ord := by
        ext t; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ht => ⟨idxOf t ht, hord_idxOf t ht⟩, fun ⟨r, hr⟩ => hr ▸ hord_mem r⟩
      rw [hI_img, Finset.prod_image (fun _ _ _ _ h => hord_inj h)]
      refine Finset.prod_congr rfl fun r _ => ?_
      simp [termT, hord_mem r, hidxOf_ord r]
    · refine Finset.prod_congr rfl fun t ht => ?_
      simp [termT, (Finset.mem_filter.mp ht).2]
  rw [Finset.sum_congr rfl fun f _ => hprod_f f, ← Fintype.prod_sum termT]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : Fin D₁ => t ∈ I)]
  congr 1
  · have hfiltI : (Finset.univ.filter fun t : Fin D₁ => t ∈ I) = I := by ext t; simp
    rw [hfiltI]
    have hI_img : I = Finset.univ.image ord := by
      ext t; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ht => ⟨idxOf t ht, hord_idxOf t ht⟩, fun ⟨r, hr⟩ => hr ▸ hord_mem r⟩
    rw [hI_img, Finset.prod_image (fun _ _ _ _ h => hord_inj h)]
    refine Finset.prod_congr rfl fun r _ => ?_
    simp [Fin.sum_univ_two, termT, hord_mem r, hidxOf_ord r]
  · have hconst : ∀ t ∈ (Finset.univ.filter fun t : Fin D₁ => t ∉ I),
        ∑ c : Fin 2, termT t c =
          MvPolynomial.X (Sum.inl (0 : Fin 2)) + MvPolynomial.X (Sum.inl 1) := by
      intro t ht
      simp [Fin.sum_univ_two, termT, (Finset.mem_filter.mp ht).2]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
    congr 1
    have hcard_compl : #(Finset.univ.filter fun t : Fin D₁ => t ∉ I) = D₁ - (s - 1) := by
      have h1 : (Finset.univ.filter fun t : Fin D₁ => t ∉ I) = Iᶜ := by ext t; simp
      rw [h1, Finset.card_compl, Fintype.card_fin, hcard]
    exact hcard_compl

/-- For `B = x₀^D₁`, the subset projection `B_I = polySubsetComm K B I hcard` is also completely
independent of `I ⊆ Fin D₁` (`#I = s - 1`). -/
theorem polySubsetComm_var_pow {K : Type*} [CommSemiring K] {s D₁ : ℕ}
    (I : Finset (Fin D₁)) (hcard : #I = s - 1) :
    polySubsetComm (s := s) (D₁ := D₁) K (FreeAlgebra.ι K (0 : Fin 2) ^ D₁) I hcard =
    (∏ r : Fin (s - 1), MvPolynomial.X (Sum.inr (r, (0 : Fin 2)))) *
      (MvPolynomial.X (Sum.inl (0 : Fin 2))) ^ (D₁ - (s - 1)) := by
  classical
  let w0 : FreeMonoid (Fin 2) := (FreeMonoid.of 0) ^ D₁
  have hpow_list_gen : ∀ d : ℕ, ((FreeMonoid.of (0 : Fin 2)) ^ d).toList = List.replicate d 0 := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_of, ih, List.replicate_succ]; rfl
  have hpow_list : w0.toList = List.replicate D₁ (0 : Fin 2) := hpow_list_gen D₁
  have hlen0 : w0.toList.length = D₁ := by rw [hpow_list, List.length_replicate]
  have hsup : wordSupport (FreeAlgebra.ι K (0 : Fin 2) ^ D₁) ⊆ {w0} := by
    intro w hw
    rw [mem_wordSupport, coeff_var_pow] at hw
    rw [Finset.mem_singleton]
    dsimp only [w0]
    by_contra h; simp [h] at hw
  rw [polySubsetComm_eq, Finset.sum_subset hsup fun w _ hw => by
    rw [mem_wordSupport, not_not] at hw; split_ifs <;> simp [hw], Finset.sum_singleton]
  have hcoeff0 : FreeAlgebra.coeff w0 (FreeAlgebra.ι K (0 : Fin 2) ^ D₁) = 1 := by
    rw [coeff_var_pow]; simp [w0]
  simp only [hlen0, ↓reduceDIte, hcoeff0, map_one, one_mul, subsetCommMonomial_eq]
  congr 1
  · refine Finset.prod_congr rfl fun r _ => ?_
    have hg :
        w0.toList[((I.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, hcard]; exact r.2)).1]'(by
          omega) = (0 : Fin 2) := by
      simp [hpow_list]
    rw [hg]
  · have hconst : ∀ t ∈ (Finset.univ.filter fun t : Fin D₁ => t ∉ I),
        (MvPolynomial.X (Sum.inl (w0.toList[t.1]'(by omega))) : StepOneCoeff K 2 s) =
          MvPolynomial.X (Sum.inl (0 : Fin 2)) := fun t _ => by simp [hpow_list]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
    congr 1
    have h1 : (Finset.univ.filter fun t : Fin D₁ => t ∉ I) = Iᶜ := by ext t; simp
    rw [h1, Finset.card_compl, Fintype.card_fin, hcard]

/-- **General refutation of Lemma `gen-proj`** (`main.tex:681-687`, Appendix A
`main.tex:1122-1189`):
Over ANY field `K` (of ANY characteristic) and ANY `k, m : ℕ`, let
`C := commutatorCircuit K k m` (depth-5 `+`-regular circuit with `s = 2k + m + 9` total nodes,
`D₁ = 2^k`, `D₂ = 2^m + 1`). Then:
1. `C.polynomial ≠ 0`;
2. The Step-1 structured polynomial `f̂ = stepOneStructuredPart K _ D₁ D₂ C.polynomial` equals `0`
   identically (and hence `f̂₁ = 0` under EVERY scalar specialization of `Y ⊔ Z`). -/
theorem refute_lemma_gen_proj_general {K : Type*} [Field K] (k m : ℕ) :
    let C := commutatorCircuit K k m
    let s := C.circuit.totalNodeCount
    let D₁ := 2 ^ k
    let D₂ := 2 ^ m + 1
    C.circuit.plusDepth = 3 ∧
    C.circuit.altDepth = 5 ∧
    s = 2 * k + m + 9 ∧
    C.polynomial ≠ 0 ∧
    stepOneStructuredPart K (s := s) (by
      have := (commutatorCircuit_counts K k m).2.2.2; dsimp [s, C]; omega) D₁ D₂ C.polynomial =
        0 := by
  classical
  dsimp only
  obtain ⟨hpd, had, _, htot⟩ := commutatorCircuit_counts K k m
  have hs_ge : 2 ≤ (commutatorCircuit K k m).circuit.totalNodeCount := by omega
  refine ⟨hpd, had, htot, commutatorCircuit_ne_zero k m, ?_⟩
  set s := (commutatorCircuit K k m).circuit.totalNodeCount
  let D₁ := 2 ^ k
  let D₂ := 2 ^ m + 1
  let A : FreeAlgebra K (Fin 2) := (FreeAlgebra.ι K (0 : Fin 2) + FreeAlgebra.ι K 1) ^ D₁
  let B : FreeAlgebra K (Fin 2) := FreeAlgebra.ι K (0 : Fin 2) ^ D₁
  let Q : Fin 2 → Fin D₂ → FreeAlgebra K (Fin 2) := fun i j =>
    if i.1 = 0 then
      if j.1 = 0 then A else B
    else
      if j.1 = 2 ^ m then (-1 : K) • A else B
  have hQ_hom : ∀ i j, (Q i j).IsHomogeneous D₁ := by
    have hA : A.IsHomogeneous D₁ := fun u hu => by
      rw [coeff_sum_var_pow] at hu; by_contra h; simp [h] at hu
    have hB : B.IsHomogeneous D₁ := fun u hu => by
      rw [coeff_var_pow] at hu
      have hu_eq : u = (FreeMonoid.of 0) ^ D₁ := by by_contra h; simp [h] at hu
      subst hu_eq
      have hlen : ∀ (t : ℕ), ((FreeMonoid.of (0 : Fin 2)) ^ t).toList.length = t := by
        intro t; induction t with | zero => simp | succ t ih =>
          rw [pow_succ', FreeMonoid.toList_mul, List.length_append, FreeMonoid.toList_of, ih]
          simp; omega
      exact hlen D₁
    intro i j
    dsimp only [Q]
    split_ifs
    · exact hA
    · exact hB
    · exact hA.smul (-1 : K)
    · exact hB
  have hpoly_eq : (commutatorCircuit K k m).polynomial =
      ∑ i : Fin 2, (List.ofFn fun j : Fin D₂ => Q i j).prod := by
    rw [commutatorCircuit_polynomial, Fin.sum_univ_two]
    have hprod0 : (List.ofFn fun j : Fin D₂ => Q 0 j).prod = A * B ^ (2 ^ m) := by
      have h1 : (List.ofFn fun j : Fin D₂ => Q 0 j) = A :: List.replicate (2 ^ m) B := by
        refine List.ext_getElem (by simp [D₂]) fun idx h1 _ => ?_
        simp only [List.length_ofFn] at h1
        rw [List.getElem_ofFn]
        cases idx with
        | zero => simp [Q]
        | succ d => simp [Q]
      rw [h1, List.prod_cons, List.prod_replicate]
    have hprod1 : (List.ofFn fun j : Fin D₂ => Q 1 j).prod = -(B ^ (2 ^ m) * A) := by
      have h1 : (List.ofFn fun j : Fin D₂ => Q 1 j) =
          List.replicate (2 ^ m) B ++ [(-1 : K) • A] := by
        refine List.ext_getElem (by simp [D₂]) fun idx h1 _ => ?_
        simp only [List.length_ofFn] at h1
        rw [List.getElem_ofFn]
        by_cases hlt : idx < 2 ^ m
        · rw [List.getElem_append_left (by simp [hlt]), List.getElem_replicate]
          simp [Q, Nat.ne_of_lt hlt]
        · have heq : idx = 2 ^ m := by dsimp [D₂] at h1; omega
          subst heq
          rw [List.getElem_append_right (by simp)]
          simp [Q]
      rw [h1, List.prod_append, List.prod_replicate, List.prod_singleton, mul_smul_comm,
        neg_one_smul]
    rw [hprod0, hprod1, sub_eq_add_neg]
  rw [hpoly_eq, claim_f_hat_form hs_ge (Nat.two_pow_pos k) (Nat.succ_pos _) Q hQ_hom]
  let Ξ : StepOneAlg K 2 s :=
    ∑ I ∈ ((Finset.univ : Finset (Fin D₁)).powersetCard (s - 1)).attach,
      FreeMonoid.lift (FreeAlgebra.ι (StepOneCoeff K 2 s))
        (xiWordOfSubset I.1 (Finset.mem_powersetCard.mp I.2).2)
  let cA : StepOneCoeff K 2 s :=
    (∏ r : Fin (s - 1),
      (MvPolynomial.X (Sum.inr (r, (0 : Fin 2))) + MvPolynomial.X (Sum.inr (r, 1)))) *
      (MvPolynomial.X (Sum.inl (0 : Fin 2)) + MvPolynomial.X (Sum.inl 1)) ^ (D₁ - (s - 1))
  let cB : StepOneCoeff K 2 s :=
    (∏ r : Fin (s - 1), MvPolynomial.X (Sum.inr (r, (0 : Fin 2)))) *
      (MvPolynomial.X (Sum.inl (0 : Fin 2))) ^ (D₁ - (s - 1))
  have hhatA : stepOneFactorHat (s := s) (D₁ := D₁) K A = cA • Ξ := by
    rw [stepOneFactorHat_eq, Finset.smul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [polySubsetComm_sum_var_pow I.1 (Finset.mem_powersetCard.mp I.2).2]
  have hhatB : stepOneFactorHat (s := s) (D₁ := D₁) K B = cB • Ξ := by
    rw [stepOneFactorHat_eq, Finset.smul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [polySubsetComm_var_pow I.1 (Finset.mem_powersetCard.mp I.2).2]
  have hhatNegA : stepOneFactorHat (s := s) (D₁ := D₁) K ((-1 : K) • A) = (-cA) • Ξ := by
    rw [stepOneFactorHat_eq, Finset.smul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    have hneg_sub : polySubsetComm (s := s) (D₁ := D₁) K ((-1 : K) • A) I.1
        (Finset.mem_powersetCard.mp I.2).2 = -cA := by
      have hsup : wordSupport ((-1 : K) • A) ⊆ wordSupport A := by
        intro w hw; rw [mem_wordSupport, map_smul, smul_eq_mul] at hw
        exact mem_wordSupport.mpr (right_ne_zero_of_mul hw)
      rw [polySubsetComm_eq, Finset.sum_subset hsup fun w _ hw => by
        rw [mem_wordSupport, not_not] at hw
        split_ifs
        · rw [hw, map_zero, zero_mul]
        · rfl]
      have hterm : ∀ w ∈ wordSupport A,
          (if hlen : w.toList.length = D₁ then
            MvPolynomial.C (FreeAlgebra.coeff w ((-1 : K) • A)) *
              subsetCommMonomial K I.1 (Finset.mem_powersetCard.mp I.2).2 w.toList hlen
          else 0) =
          -(if hlen : w.toList.length = D₁ then
            MvPolynomial.C (FreeAlgebra.coeff w A) *
              subsetCommMonomial K I.1 (Finset.mem_powersetCard.mp I.2).2 w.toList hlen
          else 0) := by
        intro w _
        split_ifs with hlen
        · rw [map_smul, smul_eq_mul, neg_one_mul, map_neg, neg_mul]
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, ← polySubsetComm_eq,
        polySubsetComm_sum_var_pow I.1 (Finset.mem_powersetCard.mp I.2).2]
    rw [hneg_sub]
  rw [Fin.sum_univ_two]
  have hp0 : (List.ofFn fun j : Fin D₂ => stepOneFactorHat (s := s) (D₁ := D₁) K (Q 0 j)).prod =
      (cA * cB ^ (2 ^ m)) • Ξ ^ D₂ := by
    have h1 : (List.ofFn fun j : Fin D₂ => stepOneFactorHat (s := s) (D₁ := D₁) K (Q 0 j)) =
        (cA • Ξ) :: List.replicate (2 ^ m) (cB • Ξ) := by
      refine List.ext_getElem (by simp [D₂]) fun idx h1 _ => ?_
      simp only [List.length_ofFn] at h1
      rw [List.getElem_ofFn]
      cases idx with
      | zero => simp [Q, hhatA]
      | succ d => simp [Q, hhatB]
    rw [h1, List.prod_cons, List.prod_replicate, smul_pow, smul_mul_smul_comm, ← pow_succ']
  have hp1 : (List.ofFn fun j : Fin D₂ => stepOneFactorHat (s := s) (D₁ := D₁) K (Q 1 j)).prod =
      (-(cA * cB ^ (2 ^ m))) • Ξ ^ D₂ := by
    have h1 : (List.ofFn fun j : Fin D₂ => stepOneFactorHat (s := s) (D₁ := D₁) K (Q 1 j)) =
        List.replicate (2 ^ m) (cB • Ξ) ++ [(-cA) • Ξ] := by
      refine List.ext_getElem (by simp [D₂]) fun idx h1 _ => ?_
      simp only [List.length_ofFn] at h1
      rw [List.getElem_ofFn]
      by_cases hlt : idx < 2 ^ m
      · rw [List.getElem_append_left (by simp [hlt]), List.getElem_replicate]
        simp [Q, Nat.ne_of_lt hlt, hhatB]
      · have heq : idx = 2 ^ m := by dsimp [D₂] at h1; omega
        subst heq
        rw [List.getElem_append_right (by simp)]
        simp only [List.length_replicate, Nat.sub_self, List.getElem_cons_zero, Q, Fin.val_one,
          one_ne_zero, ↓reduceIte]
        exact hhatNegA
    rw [h1, List.prod_append, List.prod_replicate, List.prod_singleton, smul_pow,
      smul_mul_smul_comm, ← pow_succ, mul_neg, mul_comm (cB ^ (2 ^ m)) cA]
  rw [hp0, hp1, ← add_smul, add_neg_cancel, zero_smul]

/-- **Concrete refutation of Lemma `gen-proj`** (`main.tex:681-687`): over ANY field `K`,
`commutatorCircuit K 5 0` is a depth-5 `+`-regular circuit with `s = 19` total nodes,
`D₁ = 32 ≥ s - 1`, `D₂ = 2`, computing a nonzero polynomial `f ≠ 0` whose Step-1 structured
polynomial `f̂` is identically `0`. -/
theorem refute_lemma_gen_proj (K : Type*) [Field K] :
    ∃ (C : PlusRegularCircuit.Rooted K 2 2 1 (2 * 32)),
      C.circuit.plusDepth = 3 ∧
      C.circuit.altDepth = 5 ∧
      C.circuit.totalNodeCount = 19 ∧
      C.circuit.totalNodeCount - 1 ≤ 32 ∧
      C.polynomial ≠ 0 ∧
      stepOneStructuredPart K (s := 19) (by omega) 32 2 C.polynomial = 0 := by
  refine ⟨commutatorCircuit K 5 0, ?_⟩
  have h := refute_lemma_gen_proj_general (K := K) 5 0
  have htot : (commutatorCircuit K 5 0).circuit.totalNodeCount = 19 := h.2.2.1
  refine ⟨h.1, h.2.1, htot, by omega, h.2.2.2.1, ?_⟩
  have h0 := h.2.2.2.2
  have hcast : ∀ {s₁ s₂ : ℕ} (hs_eq : s₁ = s₂) (h1 : 2 ≤ s₁) (h2 : 2 ≤ s₂)
      (f : FreeAlgebra K (Fin 2)),
      stepOneStructuredPart K (s := s₁) h1 32 2 f = 0 →
      stepOneStructuredPart K (s := s₂) h2 32 2 f = 0 := by
    rintro s _ rfl _ _ _ hx; exact hx
  exact hcast htot _ _ _ h0

/-- **Stronger refutation of Lemma `gen-proj`** with BOTH `D₁ > s` and `D₂ > s`: over ANY field
`K`, `commutatorCircuit K 6 6` has `s = 27` total nodes, `D₁ = 64 > s`, `D₂ = 65 > s`, `f ≠ 0`,
yet `f̂ = 0` identically (ruling out any hypothesis strengthening requiring `D₁, D₂ > s`). -/
theorem refute_lemma_gen_proj_large_factors (K : Type*) [Field K] :
    ∃ (C : PlusRegularCircuit.Rooted K 2 2 1 (65 * 64)),
      C.circuit.plusDepth = 3 ∧
      C.circuit.altDepth = 5 ∧
      C.circuit.totalNodeCount = 27 ∧
      C.circuit.totalNodeCount < 64 ∧
      C.circuit.totalNodeCount < 65 ∧
      C.polynomial ≠ 0 ∧
      stepOneStructuredPart K (s := 27) (by omega) 64 65 C.polynomial = 0 := by
  refine ⟨commutatorCircuit K 6 6, ?_⟩
  have h := refute_lemma_gen_proj_general (K := K) 6 6
  have htot : (commutatorCircuit K 6 6).circuit.totalNodeCount = 27 := h.2.2.1
  refine ⟨h.1, h.2.1, htot, by omega, by omega, h.2.2.2.1, ?_⟩
  have h0 := h.2.2.2.2
  have hcast : ∀ {s₁ s₂ : ℕ} (hs_eq : s₁ = s₂) (h1 : 2 ≤ s₁) (h2 : 2 ≤ s₂)
      (f : FreeAlgebra K (Fin 2)),
      stepOneStructuredPart K (s := s₁) h1 64 65 f = 0 →
      stepOneStructuredPart K (s := s₂) h2 64 65 f = 0 := by
    rintro s _ rfl _ _ _ hx; exact hx
  exact hcast htot _ _ _ h0

end Papers.arxiv_2411_06569
