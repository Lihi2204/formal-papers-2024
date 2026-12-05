/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2401_14108.ResonantDecomposition

import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Spectral Resonance Benchmarks and Forced Non-Resonant Expansion

This module formalizes Remark 2.2 (`\label{Rem2}`, `\eqref{eqM2}`) and Example 1 (`\label{ex1}`,
`\eqref{eqex1}`–`\eqref{exp1}`) of `arXiv:2401.14108v1`.

## Main declarations

* `resCosSetTwo_four_eq`,
  `nonvanishing_resCosSetTwo_four_iff`: explicit cosine set $M_2$ at $p_2 = 4$
  (`\eqref{eqM2}`) and exact nonvanishing criterion `\eqref{eqRem1.3}` for $\lambda > 0$.
* `exampleLambda`, `exampleOmega`,
  `examplePhase`, `doubleResOmega`: canonical coupling,
  frequency, and phase-shift parameters `\eqref{par1}` and double-resonance frequency
  $\omega = \sqrt{37}/35$.
* `remark_two_2_simple`, `exampleSimpleResonanceOne`,
  `remark_two_2_double`: exact simple resonance $\{1, -1\}$ at `\eqref{par1}`
  (with second-harmonic multiplier $-123/25$ and cubic coefficient $-296/123$) and exact double
  resonance $\{5, -5, 7, -7\}$ of cardinality $4$ at $\omega^2 = 37/1225$.
* `exampleOneLinearA`, `exampleOneLinearB`,
  `exampleOneLinearSol`, `linOp_exampleOneLinearSol`,
  `linOp_eq_cosMode_iff_exampleOneLinearSol`, `example_one`,
  `example_one_par1`: unique linearized first-order profile, smooth local curve
  and $O(\varepsilon^2)$ Taylor expansion for `\eqref{eqex1}`, and specialization `\eqref{exp1}`
  at `\eqref{par1}`.

## Source correspondence

* `P3.tex` (`arXiv:2401.14108v1`):
  * Remark 2.2 (`\label{Rem2}`, `\eqref{eqM2}`, lines 871–891):
    `resCosSetTwo_four_eq`,
    `nonvanishing_resCosSetTwo_four_iff`,
    `remark_two_2_simple`, `remark_two_2_double`.
  * Example 1 (`\label{ex1}`, `\eqref{eqex1}`–`\eqref{exp1}`, lines 898–926):
    `exampleOneLinearA`, `exampleOneLinearB`,
    `exampleOneLinearSol`,
    `linOp_eq_cosMode_iff_exampleOneLinearSol`,
    `example_one`, `example_one_par1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2401_14108

/-! ### Remark 2.2: canonical cosine set `M₂` at `p₂ = 4`, simple resonance, and double resonance -/

section RemarkTwoPointTwo

private theorem cos_mul_pi_div_four :
    Real.cos (0 * Real.pi / 4) = 1 ∧
    Real.cos (1 * Real.pi / 4) = Real.sqrt 2 / 2 ∧
    Real.cos (2 * Real.pi / 4) = 0 ∧
    Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) ∧
    Real.cos (4 * Real.pi / 4) = -1 ∧
    Real.cos (5 * Real.pi / 4) = -(Real.sqrt 2 / 2) ∧
    Real.cos (6 * Real.pi / 4) = 0 ∧
    Real.cos (7 * Real.pi / 4) = Real.sqrt 2 / 2 := by
  refine ⟨by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 2 * Real.pi / 4 = Real.pi / 2 by ring, Real.cos_pi_div_two]
  · rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  · rw [show 4 * Real.pi / 4 = Real.pi by ring, Real.cos_pi]
  · rw [show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_four]
  · rw [show 6 * Real.pi / 4 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  · rw [show 7 * Real.pi / 4 = 2 * Real.pi - Real.pi / 4 by ring, Real.cos_two_pi_sub,
      Real.cos_pi_div_four]

/-- Explicit evaluation of `resCosSetTwo 4`:
$M_2 = \{0, \sqrt{2}/2, -\sqrt{2}/2, 1, -1\}$. -/
theorem resCosSetTwo_four_eq :
    resCosSetTwo 4 = {0, Real.sqrt 2 / 2, -(Real.sqrt 2 / 2), 1, -1} := by
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩ := cos_mul_pi_div_four
  ext x
  rw [mem_resCosSetTwo_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    interval_cases k <;> push_cast
    · exact Or.inr (Or.inr (Or.inr (Or.inl hc0)))
    · exact Or.inr (Or.inl hc1)
    · exact Or.inl hc2
    · exact Or.inr (Or.inr (Or.inl hc3))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hc4)))
    · exact Or.inr (Or.inr (Or.inl hc5))
    · exact Or.inl hc6
    · exact Or.inr (Or.inl hc7)
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨2, by omega, by push_cast; exact hc2.symm⟩
    · exact ⟨1, by omega, by push_cast; exact hc1.symm⟩
    · exact ⟨3, by omega, by push_cast; exact hc3.symm⟩
    · exact ⟨0, by omega, by push_cast; exact hc0.symm⟩
    · exact ⟨4, by omega, by push_cast; exact hc4.symm⟩

/-- For $\lambda > 0$, the nonvanishing condition $\forall x \in M_2, 2 \lambda x - 1 \ne 0$ at
$p_2 = 4$ holds if and only if $\lambda \ne 1/2$ and $\lambda \ne \sqrt{2}/2$. -/
theorem nonvanishing_resCosSetTwo_four_iff {la : ℝ} (hla : 0 < la) :
    (∀ x ∈ resCosSetTwo 4, 2 * la * x - 1 ≠ 0) ↔ la ≠ 1 / 2 ∧ la ≠ Real.sqrt 2 / 2 := by
  rw [resCosSetTwo_four_eq]
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  constructor
  · intro h
    refine ⟨fun h1 ↦ h 1 (by simp) (by linarith), fun h2 ↦ h (Real.sqrt 2 / 2) (by simp) ?_⟩
    rw [h2]; nlinarith [hsq2]
  · rintro ⟨h1, h2⟩ x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · intro hz
      apply h2
      have hmul : la * Real.sqrt 2 = 1 := by linarith
      calc la = la * Real.sqrt 2 * (Real.sqrt 2 / 2) := by nlinarith [hsq2]
        _ = Real.sqrt 2 / 2 := by rw [hmul, one_mul]
    · intro hz; nlinarith [hla, hs2]
    · intro hz; exact h1 (by linarith)
    · intro hz; linarith

/-- Canonical coupling parameter $\lambda = \frac{12}{37\sqrt{2}}$. -/
def exampleLambda : ℝ := 12 / (37 * Real.sqrt 2)

/-- Definitional equation for `exampleLambda`. -/
theorem exampleLambda_def : exampleLambda = 12 / (37 * Real.sqrt 2) := by rfl

/-- Canonical simple-resonance frequency $\omega = \frac{\sqrt{37}}{5}$. -/
def exampleOmega : ℝ := Real.sqrt 37 / 5

/-- Definitional equation for `exampleOmega`. -/
theorem exampleOmega_def : exampleOmega = Real.sqrt 37 / 5 := by rfl

/-- Canonical phase shift $p = \frac{\pi}{4}$. -/
def examplePhase : ℝ := Real.pi / 4

/-- Definitional equation for `examplePhase`. -/
theorem examplePhase_def : examplePhase = Real.pi / 4 := by rfl

/-- Canonical double-resonance frequency $\omega = \frac{\sqrt{37}}{35}$
($\omega^2 = \frac{37}{1225}$). -/
def doubleResOmega : ℝ := Real.sqrt 37 / 35

/-- Definitional equation for `doubleResOmega`. -/
theorem doubleResOmega_def : doubleResOmega = Real.sqrt 37 / 35 := by rfl

/-- Positivity of `exampleLambda`. -/
theorem exampleLambda_pos : 0 < exampleLambda := by
  rw [exampleLambda_def]; positivity

/-- Positivity of `exampleOmega`. -/
theorem exampleOmega_pos : 0 < exampleOmega := by
  rw [exampleOmega_def]; positivity

/-- Positivity of `examplePhase`. -/
theorem examplePhase_pos : 0 < examplePhase := by
  rw [examplePhase_def]; positivity

/-- Nonvanishing of `examplePhase`. -/
theorem examplePhase_ne_zero : examplePhase ≠ 0 := examplePhase_pos.ne'

/-- Positivity of `doubleResOmega`. -/
theorem doubleResOmega_pos : 0 < doubleResOmega := by
  rw [doubleResOmega_def]; positivity

@[simp] theorem exampleOmega_sq : exampleOmega ^ 2 = 37 / 25 := by
  rw [exampleOmega_def, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

@[simp] theorem doubleResOmega_sq : doubleResOmega ^ 2 = 37 / 1225 := by
  rw [doubleResOmega_def, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

private theorem twelve_mul_sqrt_two_lt_seventeen : 12 * Real.sqrt 2 < 17 := by
  have hsq : (12 * Real.sqrt 2) ^ 2 < 17 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
  nlinarith [Real.sqrt_nonneg 2]

private theorem two_mul_exampleLambda_lt : 2 * exampleLambda < 17 / 37 := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have heq : 2 * exampleLambda = 12 * Real.sqrt 2 / 37 := by
    rw [exampleLambda_def]; field_simp [hs2.ne']; nlinarith [hsq2]
  rw [heq]
  linarith [twelve_mul_sqrt_two_lt_seventeen]

/-- `exampleLambda` avoids the singular thresholds `1 / 2` and `√2 / 2`. -/
theorem exampleLambda_ne_thresholds :
    exampleLambda ≠ 1 / 2 ∧ exampleLambda ≠ Real.sqrt 2 / 2 := by
  have hlt := two_mul_exampleLambda_lt
  refine ⟨by linarith, fun h ↦ ?_⟩
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [exampleLambda_def] at h
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  field_simp [hs2] at h
  nlinarith [hsq2]

/-- At `la = exampleLambda`, the `M₂` nonvanishing condition holds for `p₂ = 4`. -/
theorem nonvanishing_resCosSetTwo_exampleLambda :
    ∀ x ∈ resCosSetTwo 4, 2 * exampleLambda * x - 1 ≠ 0 :=
  (nonvanishing_resCosSetTwo_four_iff exampleLambda_pos).mpr exampleLambda_ne_thresholds

private theorem one_sub_two_exampleLambda_cos_gt (k : ℤ) :
    20 / 37 < 1 - 2 * exampleLambda * Real.cos ((k : ℝ) * examplePhase) := by
  have hcos : Real.cos ((k : ℝ) * examplePhase) ≤ 1 := Real.cos_le_one _
  have hle : 2 * exampleLambda * Real.cos ((k : ℝ) * examplePhase) ≤ 2 * exampleLambda :=
    mul_le_of_le_one_right (by linarith [exampleLambda_pos]) hcos
  linarith [two_mul_exampleLambda_lt]

/-- Simple resonance benchmark: at `la = 12 / (37 * √2)`, `ω = √37 / 5`, and `p = π / 4`, the
resonant mode set is `{1, -1}`, both `1` and `-1` satisfy `IsSimpleResonance`, `δ₂ = -123 / 25`,
and `2 * (1 - δ₂) / δ₂ = -296 / 123`. -/
theorem remark_two_2_simple :
    resonantModes exampleLambda exampleOmega examplePhase = {1, -1} ∧
      IsSimpleResonance exampleLambda exampleOmega examplePhase 1 ∧
      IsSimpleResonance exampleLambda exampleOmega examplePhase (-1) ∧
      resMultiplier exampleLambda exampleOmega examplePhase 2 = -123 / 25 ∧
      2 * (1 - resMultiplier exampleLambda exampleOmega examplePhase 2) /
          resMultiplier exampleLambda exampleOmega examplePhase 2 = -296 / 123 := by
  have hs2 : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have h1_mem : (1 : ℤ) ∈ resonantModes exampleLambda exampleOmega examplePhase := by
    rw [mem_resonantModes_iff]
    refine ⟨one_ne_zero, ?_⟩
    rw [exampleOmega_sq, examplePhase_def, exampleLambda_def]
    simp only [Int.cast_one, one_pow, one_mul, Real.cos_pi_div_four]
    field_simp [hs2]; norm_num
  have hres_set : resonantModes exampleLambda exampleOmega examplePhase = {1, -1} := by
    ext k
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hk ↦ ?_, ?_⟩
    · rw [mem_resonantModes_iff] at hk
      rcases hk with ⟨hk0, hkeq⟩
      by_contra hne
      push Not at hne
      have habs : 2 ≤ k.natAbs := by omega
      have hksq : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by
        have hcast : (2 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast habs
        have hnat : (k.natAbs : ℝ) ^ 2 = (k : ℝ) ^ 2 := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
        nlinarith
      have hfac := one_sub_two_exampleLambda_cos_gt k
      have hprod : 80 / 37 < (k : ℝ) ^ 2 *
          (1 - 2 * exampleLambda * Real.cos ((k : ℝ) * examplePhase)) := by nlinarith
      rw [exampleOmega_sq] at hkeq
      have hden_ne : (k : ℝ) ^ 2 *
          (1 - 2 * exampleLambda * Real.cos ((k : ℝ) * examplePhase)) ≠ 0 := by linarith
      rw [eq_div_iff hden_ne] at hkeq
      nlinarith
    · rintro (rfl | rfl)
      · exact h1_mem
      · exact neg_mem_resonantModes_iff.mpr h1_mem
  have hSR1 : IsSimpleResonance exampleLambda exampleOmega examplePhase 1 := by
    rw [isSimpleResonance_def]
    refine ⟨⟨1, 4, by omega, rfl, by rw [examplePhase_def]; push_cast; ring,
      nonvanishing_resCosSetTwo_exampleLambda⟩, one_ne_zero, hres_set⟩
  have hδ2 : resMultiplier exampleLambda exampleOmega examplePhase 2 = -123 / 25 := by
    rw [resMultiplier_def, exampleOmega_sq, examplePhase_def]
    rw [show ((2 : ℤ) : ℝ) * (Real.pi / 4) = Real.pi / 2 by push_cast; ring, Real.cos_pi_div_two]
    norm_num
  exact ⟨hres_set, hSR1, hSR1.neg, hδ2, by rw [hδ2]; norm_num⟩

/-- Simple resonance witness `IsSimpleResonance exampleLambda exampleOmega examplePhase 1`. -/
theorem exampleSimpleResonanceOne :
    IsSimpleResonance exampleLambda exampleOmega examplePhase 1 :=
  remark_two_2_simple.2.1

/-- Double resonance benchmark: at `la = 12 / (37 * √2)`, `ω = √37 / 35`
(`ω ^ 2 = 37 / 1225`), and `p = π / 4`, the resonant mode set is `{5, -5, 7, -7}` of exact
cardinality `4`. -/
theorem remark_two_2_double :
    resonantModes exampleLambda doubleResOmega examplePhase = {5, -5, 7, -7} ∧
      (resonantModes exampleLambda doubleResOmega examplePhase).ncard = 4 := by
  obtain ⟨_, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩ := cos_mul_pi_div_four
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hs2 : (Real.sqrt 2 : ℝ) ≠ 0 := hs2_pos.ne'
  have h5_mem : (5 : ℤ) ∈ resonantModes exampleLambda doubleResOmega examplePhase := by
    rw [mem_resonantModes_iff]
    refine ⟨by omega, ?_⟩
    rw [doubleResOmega_sq, examplePhase_def, exampleLambda_def]
    have hcos : Real.cos (((5 : ℤ) : ℝ) * (Real.pi / 4)) = -(Real.sqrt 2 / 2) := by
      push_cast; simpa [mul_div_assoc] using hc5
    rw [hcos]; push_cast; field_simp [hs2]; norm_num
  have h7_mem : (7 : ℤ) ∈ resonantModes exampleLambda doubleResOmega examplePhase := by
    rw [mem_resonantModes_iff]
    refine ⟨by omega, ?_⟩
    rw [doubleResOmega_sq, examplePhase_def, exampleLambda_def]
    have hcos : Real.cos (((7 : ℤ) : ℝ) * (Real.pi / 4)) = Real.sqrt 2 / 2 := by
      push_cast; simpa [mul_div_assoc] using hc7
    rw [hcos]; push_cast; field_simp [hs2]; norm_num
  have hpos_iff : ∀ m : ℕ, 1 ≤ m →
      ((m : ℤ) ∈ resonantModes exampleLambda doubleResOmega examplePhase ↔ m = 5 ∨ m = 7) := by
    intro m hm
    refine ⟨fun hmem ↦ ?_, ?_⟩
    · rw [mem_resonantModes_iff] at hmem
      rcases hmem with ⟨_, hmeq⟩
      rw [doubleResOmega_sq] at hmeq
      have hfac := one_sub_two_exampleLambda_cos_gt (m : ℤ)
      rw [Int.cast_natCast] at hmeq hfac
      have hmR_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
      have hfac_pos : 0 < 1 - 2 * exampleLambda * Real.cos ((m : ℝ) * examplePhase) := by linarith
      have hden_pos : 0 < (m : ℝ) ^ 2 *
          (1 - 2 * exampleLambda * Real.cos ((m : ℝ) * examplePhase)) := mul_pos hmR_pos hfac_pos
      have hprod : (m : ℝ) ^ 2 *
          (1 - 2 * exampleLambda * Real.cos ((m : ℝ) * examplePhase)) = 1225 / 37 := by
        rw [eq_div_iff hden_pos.ne'] at hmeq; linarith
      by_cases hm8 : 8 ≤ m
      · exfalso
        have hmsq : (64 : ℝ) ≤ (m : ℝ) ^ 2 := by
          have hc : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm8
          nlinarith
        nlinarith [hfac, hprod, hmsq]
      · interval_cases m <;> push_cast at hprod
        · exfalso
          rw [examplePhase_def, exampleLambda_def] at hprod
          rw [show 1 * (Real.pi / 4) = 1 * Real.pi / 4 by ring, hc1] at hprod
          field_simp [hs2] at hprod; norm_num at hprod
        · exfalso
          rw [examplePhase_def, show 2 * (Real.pi / 4) = 2 * Real.pi / 4 by ring, hc2] at hprod
          norm_num at hprod
        · exfalso
          rw [examplePhase_def, exampleLambda_def] at hprod
          rw [show 3 * (Real.pi / 4) = 3 * Real.pi / 4 by ring, hc3] at hprod
          field_simp [hs2] at hprod; norm_num at hprod
        · exfalso
          rw [examplePhase_def, exampleLambda_def] at hprod
          rw [show 4 * (Real.pi / 4) = 4 * Real.pi / 4 by ring, hc4] at hprod
          have hlt := twelve_mul_sqrt_two_lt_seventeen
          have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
          field_simp [hs2] at hprod
          nlinarith [hsq2, hs2_pos]
        · exact Or.inl rfl
        · exfalso
          rw [examplePhase_def, show 6 * (Real.pi / 4) = 6 * Real.pi / 4 by ring, hc6] at hprod
          norm_num at hprod
        · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact h5_mem
      · exact h7_mem
  have hset : resonantModes exampleLambda doubleResOmega examplePhase = {5, -5, 7, -7} := by
    ext k
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hk ↦ ?_, ?_⟩
    · rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
      · have hnk : (-k).toNat ≥ 1 := by omega
        have hnk_eq : (((-k).toNat : ℤ)) = -k := Int.toNat_of_nonneg (by omega)
        have hm := neg_mem_resonantModes_iff.mpr hk
        rw [← hnk_eq] at hm
        rcases (hpos_iff (-k).toNat hnk).mp hm with h5 | h7 <;> omega
      · exact absurd rfl (mem_resonantModes_iff.mp hk).1
      · have hk_nat : k.toNat ≥ 1 := by omega
        have hk_eq : ((k.toNat : ℤ)) = k := Int.toNat_of_nonneg (by omega)
        rw [← hk_eq] at hk
        rcases (hpos_iff k.toNat hk_nat).mp hk with h5 | h7 <;> omega
    · rintro (rfl | rfl | rfl | rfl)
      · exact h5_mem
      · exact neg_mem_resonantModes_iff.mpr h5_mem
      · exact h7_mem
      · exact neg_mem_resonantModes_iff.mpr h7_mem
  refine ⟨hset, ?_⟩
  rw [hset]
  rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
    Set.ncard_insert_of_notMem (by simp), Set.ncard_singleton]

end RemarkTwoPointTwo

/-! ### Example 1: non-resonant forced periodic travelling wave and first-order expansion -/

section ExampleOne

/-- Cosine amplitude $A = \frac{1 + \omega^2(\sqrt{2}\lambda - 1)}{\gamma^2 \omega^2 +
(1 + \omega^2(\sqrt{2}\lambda - 1))^2}$ of the linearized first-order response at $p = \pi / 4$. -/
def exampleOneLinearA (γ la ω : ℝ) : ℝ :=
  (1 + ω ^ 2 * (Real.sqrt 2 * la - 1)) /
    (γ ^ 2 * ω ^ 2 + (1 + ω ^ 2 * (Real.sqrt 2 * la - 1)) ^ 2)

/-- Definitional equation for `exampleOneLinearA`. -/
theorem exampleOneLinearA_def (γ la ω : ℝ) :
    exampleOneLinearA γ la ω =
      (1 + ω ^ 2 * (Real.sqrt 2 * la - 1)) /
        (γ ^ 2 * ω ^ 2 + (1 + ω ^ 2 * (Real.sqrt 2 * la - 1)) ^ 2) := by rfl

/-- Sine amplitude $B = \frac{\gamma \omega}{\gamma^2 \omega^2 +
(1 + \omega^2(\sqrt{2}\lambda - 1))^2}$ of the linearized first-order response at $p = \pi / 4$. -/
def exampleOneLinearB (γ la ω : ℝ) : ℝ :=
  (γ * ω) / (γ ^ 2 * ω ^ 2 + (1 + ω ^ 2 * (Real.sqrt 2 * la - 1)) ^ 2)

/-- Definitional equation for `exampleOneLinearB`. -/
theorem exampleOneLinearB_def (γ la ω : ℝ) :
    exampleOneLinearB γ la ω =
      (γ * ω) / (γ ^ 2 * ω ^ 2 + (1 + ω ^ 2 * (Real.sqrt 2 * la - 1)) ^ 2) := by rfl

/-- Linearized first-order profile $\widetilde{U}_1(z) = A \cos z + B \sin z \in Z$ at
$p = \pi / 4$. -/
def exampleOneLinearSol (γ la ω : ℝ) : PeriodicWiener 2 :=
  exampleOneLinearA γ la ω • PeriodicWiener.cosMode 2 1 one_ne_zero +
    exampleOneLinearB γ la ω • PeriodicWiener.sinMode 2 1 one_ne_zero

/-- Definitional equation for `exampleOneLinearSol`. -/
theorem exampleOneLinearSol_def (γ la ω : ℝ) :
    exampleOneLinearSol γ la ω =
      exampleOneLinearA γ la ω • PeriodicWiener.cosMode 2 1 one_ne_zero +
        exampleOneLinearB γ la ω • PeriodicWiener.sinMode 2 1 one_ne_zero := by rfl

@[simp, grind =] theorem exampleOneLinearSol_apply (γ la ω z : ℝ) :
    exampleOneLinearSol γ la ω z =
      exampleOneLinearA γ la ω * Real.cos z + exampleOneLinearB γ la ω * Real.sin z := by
  rw [exampleOneLinearSol_def]
  simp

private theorem linSymbol_ne_zero_of_pos {γ la ω p : ℝ} (hγ : 0 < γ) (hω : 0 < ω) (k : ℤ) :
    linSymbol γ la ω p k ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_linSymbol_eq]
  refine mul_ne_zero (wienerWeight_pos 2 k).ne' ?_
  by_cases hk : k = 0
  · subst hk; simp
  · rw [linSymbolWeight_of_ne_zero _ _ _ _ hk]
    have hkR : (0 : ℝ) < (k : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hk)
    have hpos : 0 < (1 / (k : ℝ) ^ 2 + ω ^ 2 * (2 * la * Real.cos ((k : ℝ) * p) - 1)) ^ 2 +
        γ ^ 2 * ω ^ 2 / (k : ℝ) ^ 2 := by positivity
    exact (Real.sqrt_pos.mpr hpos).ne'

/-- Whenever `0 < γ` and `0 < ω`, `exampleOneLinearSol γ la ω` solves the linearized equation
`linOp γ la ω (π / 4) U₁ = cosMode 0 1 one_ne_zero`. -/
theorem linOp_exampleOneLinearSol {γ la ω : ℝ} (hγ : 0 < γ) (hω : 0 < ω) :
    linOp γ la ω (Real.pi / 4) (exampleOneLinearSol γ la ω) =
      PeriodicWiener.cosMode 0 1 one_ne_zero := by
  set α : ℝ := 1 + ω ^ 2 * (Real.sqrt 2 * la - 1)
  set β : ℝ := γ * ω
  have hD_pos : 0 < β ^ 2 + α ^ 2 := by
    have hβ : 0 < β ^ 2 := by dsimp [β]; positivity
    linarith [sq_nonneg α]
  have hsym1 : linSymbol γ la ω (Real.pi / 4) 1 = (α : ℂ) + (β : ℂ) * Complex.I := by
    have hcos : Complex.cos (((1 : ℝ) : ℂ) * ((Real.pi / 4 : ℝ) : ℂ)) =
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_cos, one_mul, Real.cos_pi_div_four]
    rw [linSymbol_def, Int.cast_one, Int.cast_one, hcos]
    dsimp [α, β]
    push_cast; ring
  have hc1 : PeriodicWiener.coeff (linOp γ la ω (Real.pi / 4) (exampleOneLinearSol γ la ω)) 1 =
      (1 / 2 : ℂ) := by
    rw [coeff_linOp, hsym1, exampleOneLinearSol_def, PeriodicWiener.coeff_add,
      PeriodicWiener.coeff_smul, PeriodicWiener.coeff_smul, PeriodicWiener.coeff_cosMode,
      PeriodicWiener.coeff_sinMode]
    simp only [↓reduceIte]
    rw [exampleOneLinearA_def, exampleOneLinearB_def]
    set D : ℝ := γ ^ 2 * ω ^ 2 + (1 + ω ^ 2 * (Real.sqrt 2 * la - 1)) ^ 2
    have hD_eq : D = β ^ 2 + α ^ 2 := by dsimp [D, α, β]; ring
    have hα_eq : 1 + ω ^ 2 * (Real.sqrt 2 * la - 1) = α := rfl
    have hβ_eq : γ * ω = β := rfl
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.div_ofNat_re,
        Complex.div_ofNat_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im]
      rw [hα_eq, hβ_eq, hD_eq]; field_simp [hD_pos.ne']; ring
    · simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.div_ofNat_re,
        Complex.div_ofNat_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im]
      rw [hα_eq, hβ_eq, hD_eq]; field_simp [hD_pos.ne']; ring
  refine PeriodicWiener.ext_coeff fun k ↦ ?_
  by_cases hk1 : k = 1
  · subst hk1; rw [hc1, PeriodicWiener.coeff_cosMode]; simp
  · by_cases hkm1 : k = -1
    · subst hkm1
      have hneg := PeriodicWiener.coeff_neg_mode
        (linOp γ la ω (Real.pi / 4) (exampleOneLinearSol γ la ω)) 1
      rw [hc1] at hneg
      rw [hneg, PeriodicWiener.coeff_cosMode]; simp
    · rw [coeff_linOp, exampleOneLinearSol_def, PeriodicWiener.coeff_add,
        PeriodicWiener.coeff_smul, PeriodicWiener.coeff_smul, PeriodicWiener.coeff_cosMode,
        PeriodicWiener.coeff_sinMode, PeriodicWiener.coeff_cosMode]
      simp [hk1, hkm1]

/-- Whenever `0 < γ` and `0 < ω`, `exampleOneLinearSol γ la ω` is the unique solution in
`PeriodicWiener 2` of `linOp γ la ω (π / 4) U₁ = cosMode 0 1 one_ne_zero`. -/
theorem linOp_eq_cosMode_iff_exampleOneLinearSol {γ la ω : ℝ} (hγ : 0 < γ) (hω : 0 < ω)
    (U₁ : PeriodicWiener 2) :
    linOp γ la ω (Real.pi / 4) U₁ = PeriodicWiener.cosMode 0 1 one_ne_zero ↔
      U₁ = exampleOneLinearSol γ la ω := by
  refine ⟨fun hU ↦ ?_, fun hU ↦ hU ▸ linOp_exampleOneLinearSol hγ hω⟩
  rw [← linOp_exampleOneLinearSol (la := la) hγ hω] at hU
  refine PeriodicWiener.ext_coeff fun k ↦ ?_
  have hk := congrArg (fun V ↦ PeriodicWiener.coeff V k) hU
  rw [coeff_linOp, coeff_linOp] at hk
  exact mul_left_cancel₀ (linSymbol_ne_zero_of_pos hγ hω k) hk

private def linOpEquiv (γ la ω p : ℝ) (hΘ : 0 < theta γ la ω p) :
    PeriodicWiener 2 ≃L[ℝ] PeriodicWiener 0 :=
  ContinuousLinearEquiv.equivOfInverse (linOp γ la ω p) (linOpInv γ la ω p hΘ)
    (linOpInv_linOp γ la ω p hΘ) (linOp_linOpInv γ la ω p hΘ)

private def exampleOneImplicitMap (γ la ω : ℝ) (q : ℝ × PeriodicWiener 2) : PeriodicWiener 0 :=
  linOp γ la ω (Real.pi / 4) q.2 -
    quadLinear γ la ω (Real.pi / 4) (PeriodicWiener.mulWeighted q.2 q.2) -
    q.1 • PeriodicWiener.cosMode 0 1 one_ne_zero

private theorem exampleOneImplicitMap_eq_zero_iff (γ la ω ε : ℝ) (V : PeriodicWiener 2) :
    exampleOneImplicitMap γ la ω (ε, V) = 0 ↔
      IsTravellingWaveSolution γ la ω (Real.pi / 4)
        (ε • PeriodicWiener.cosMode 0 1 one_ne_zero) V := by
  rw [isTravellingWaveSolution_iff_linOp_eq_nonlinOp, nonlinOp_def]
  unfold exampleOneImplicitMap
  rw [sub_sub, sub_eq_zero]

private theorem contDiff_exampleOneImplicitMap (γ la ω : ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (exampleOneImplicitMap γ la ω) := by
  unfold exampleOneImplicitMap
  exact (((linOp γ la ω (Real.pi / 4)).contDiff.comp contDiff_snd).sub
    ((PeriodicWiener.contDiff_clm_mulSelf (quadLinear γ la ω (Real.pi / 4))).comp
      contDiff_snd)).sub (contDiff_fst.smul contDiff_const)

private theorem hasFDerivAt_exampleOneImplicitMap_zero (γ la ω : ℝ) :
    HasFDerivAt (exampleOneImplicitMap γ la ω)
      ((linOp γ la ω (Real.pi / 4)).comp (ContinuousLinearMap.snd ℝ ℝ (PeriodicWiener 2)) -
        (ContinuousLinearMap.fst ℝ ℝ (PeriodicWiener 2)).smulRight
          (PeriodicWiener.cosMode 0 1 one_ne_zero))
      (0, 0) := by
  let fstL := ContinuousLinearMap.fst ℝ ℝ (PeriodicWiener 2)
  let sndL := ContinuousLinearMap.snd ℝ ℝ (PeriodicWiener 2)
  let Q : PeriodicWiener 2 → PeriodicWiener 0 :=
    fun V ↦ quadLinear γ la ω (Real.pi / 4) (PeriodicWiener.mulWeighted V V)
  have h1 := (linOp γ la ω (Real.pi / 4)).hasFDerivAt.comp ((0 : ℝ), (0 : PeriodicWiener 2))
    sndL.hasFDerivAt
  have hQ_cd : ContDiff ℝ (⊤ : WithTop ℕ∞) Q :=
    PeriodicWiener.contDiff_clm_mulSelf (quadLinear γ la ω (Real.pi / 4))
  have hQ0 : HasFDerivAt Q (0 : PeriodicWiener 2 →L[ℝ] PeriodicWiener 0) 0 := by
    have hd0 := (hQ_cd.differentiable (by simp) 0).hasFDerivAt
    have hf : fderiv ℝ Q 0 = 0 := ContinuousLinearMap.ext fun W ↦ by
      dsimp [Q]
      rw [PeriodicWiener.fderiv_clm_mulSelf_apply,
        show PeriodicWiener.mulWeighted (0 : PeriodicWiener 2) W = 0 from
          PeriodicWiener.ext_apply fun _ ↦ by simp, map_zero, smul_zero, zero_apply]
    rwa [hf] at hd0
  have h2 := hQ0.comp ((0 : ℝ), (0 : PeriodicWiener 2)) sndL.hasFDerivAt
  rw [ContinuousLinearMap.zero_comp] at h2
  have h3 : HasFDerivAt (fun q : ℝ × PeriodicWiener 2 ↦
      q.1 • PeriodicWiener.cosMode 0 1 one_ne_zero)
      (fstL.smulRight (PeriodicWiener.cosMode 0 1 one_ne_zero)) (0, 0) :=
    fstL.hasFDerivAt.smul_const (PeriodicWiener.cosMode 0 1 one_ne_zero)
  have hdiff := (h1.sub h2).sub h3
  rw [sub_zero] at hdiff
  exact hdiff

/-- Non-resonant forced travelling-wave theorem for $p = \pi / 4$ and $h(z) = \varepsilon \cos z$:
for $\gamma, \lambda, \omega > 0$ with $\lambda \ne 1/2$ and $\lambda \ne \sqrt{2}/2$, we have
$\Theta > 0$, unique small solutions in $B(\rho_{\varepsilon \cos z})$ for $|\varepsilon|$ below the
explicit contraction threshold, and a smooth curve $U : \mathbb{R} \to Z$ (`ContDiffAt ℝ ⊤ U 0`)
locally agreeing with the unique small solution and satisfying $U(0) = 0$,
$U'(0) = \widetilde{U}_1$, and $\|U(\varepsilon) - \varepsilon \widetilde{U}_1\|_2 \le
C \varepsilon^2$. -/
theorem example_one (γ la ω : ℝ) (hγ : 0 < γ) (hla : 0 < la) (hω : 0 < ω)
    (hla1 : la ≠ 1 / 2) (hla2 : la ≠ Real.sqrt 2 / 2) :
    0 < theta γ la ω (Real.pi / 4) ∧
      (∀ ε : ℝ, |ε| < theta γ la ω (Real.pi / 4) ^ 2 / (8 * ω * (2 * ω + 4 * la * ω + γ)) →
        ∃! U : PeriodicWiener 2,
          U ∈ Metric.closedBall 0
              (rhoBound γ la ω (Real.pi / 4) (ε • PeriodicWiener.cosMode 0 1 one_ne_zero)) ∧
            IsTravellingWaveSolution γ la ω (Real.pi / 4)
              (ε • PeriodicWiener.cosMode 0 1 one_ne_zero) U) ∧
      ∃ U : ℝ → PeriodicWiener 2,
        ContDiffAt ℝ (⊤ : WithTop ℕ∞) U 0 ∧ U 0 = 0 ∧ deriv U 0 = exampleOneLinearSol γ la ω ∧
        ∃ δ > 0, ∃ C > 0, ∀ ε : ℝ, |ε| < δ →
          U ε ∈ Metric.closedBall 0
              (rhoBound γ la ω (Real.pi / 4) (ε • PeriodicWiener.cosMode 0 1 one_ne_zero)) ∧
            IsTravellingWaveSolution γ la ω (Real.pi / 4)
              (ε • PeriodicWiener.cosMode 0 1 one_ne_zero) (U ε) ∧
            ‖U ε - ε • exampleOneLinearSol γ la ω‖ ≤ C * ε ^ 2 := by
  have hM₂ : ∀ x ∈ resCosSetTwo 4, 2 * la * x - 1 ≠ 0 :=
    (nonvanishing_resCosSetTwo_four_iff hla).mpr ⟨hla1, hla2⟩
  have hΘ : 0 < theta γ la ω (Real.pi / 4) :=
    (remark_one_3 γ la ω (Real.pi / 4) hγ hω (p₁ := 1) (p₂ := 4) (by omega)
      (by push_cast; ring) hM₂).2.2
  have hnorm_h : ∀ ε : ℝ, ‖ε • PeriodicWiener.cosMode 0 1 one_ne_zero‖ = |ε| := fun ε ↦ by
    rw [norm_smul, Real.norm_eq_abs, PeriodicWiener.norm_cosMode, wienerWeight_zero_order, mul_one]
  refine ⟨hΘ, fun ε hε ↦ ?_, ?_⟩
  · exact (theorem_one γ la ω (Real.pi / 4) hγ.le hla.le hω hΘ
      (ε • PeriodicWiener.cosMode 0 1 one_ne_zero) (by rwa [hnorm_h])).1
  · have hcdf : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (exampleOneImplicitMap γ la ω) (0, 0) :=
      (contDiff_exampleOneImplicitMap γ la ω).contDiffAt
    have hf0 := (hasFDerivAt_exampleOneImplicitMap_zero γ la ω).fderiv
    have hinr_eq : fderiv ℝ (exampleOneImplicitMap γ la ω) (0, 0) ∘L
        ContinuousLinearMap.inr ℝ ℝ (PeriodicWiener 2) =
        (linOpEquiv γ la ω (Real.pi / 4) hΘ : PeriodicWiener 2 →L[ℝ] PeriodicWiener 0) := by
      rw [hf0]; exact ContinuousLinearMap.ext fun V ↦ by simp [linOpEquiv]
    have hinv : (fderiv ℝ (exampleOneImplicitMap γ la ω) (0, 0) ∘L
        ContinuousLinearMap.inr ℝ ℝ (PeriodicWiener 2)).IsInvertible := by
      rw [hinr_eq]; exact ContinuousLinearMap.isInvertible_equiv
    let U : ℝ → PeriodicWiener 2 := hcdf.implicitFunction (by simp) hinv
    have hU_cd : ContDiffAt ℝ (⊤ : WithTop ℕ∞) U 0 :=
      hcdf.contDiffAt_implicitFunction (by simp) hinv
    have hU0 : U 0 = 0 := hcdf.implicitFunction_apply_self (by simp) hinv
    have hΦ0 : exampleOneImplicitMap γ la ω (0, 0) = 0 := by
      unfold exampleOneImplicitMap
      rw [show PeriodicWiener.mulWeighted (0 : PeriodicWiener 2) 0 = 0 from
        PeriodicWiener.ext_apply fun _ ↦ by simp]
      simp
    have hderivU : deriv U 0 = exampleOneLinearSol γ la ω := by
      have hs := (hcdf.hasStrictFDerivAt_implicitFunction (by simp) hinv).hasFDerivAt
      have hinl_eq : fderiv ℝ (exampleOneImplicitMap γ la ω) (0, 0) ∘L
          ContinuousLinearMap.inl ℝ ℝ (PeriodicWiener 2) =
          -(ContinuousLinearMap.id ℝ ℝ).smulRight (PeriodicWiener.cosMode 0 1 one_ne_zero) := by
        rw [hf0]; exact ContinuousLinearMap.ext fun s ↦ by simp
      rw [hinr_eq, hinl_eq, ContinuousLinearMap.inverse_equiv] at hs
      have hd := hs.hasDerivAt.deriv
      change deriv U 0 = _ at hd
      rw [hd]
      simp only [ContinuousLinearMap.comp_apply, neg_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul, map_neg,
        neg_neg, ContinuousLinearEquiv.coe_coe]
      change linOpInv γ la ω (Real.pi / 4) hΘ (PeriodicWiener.cosMode 0 1 one_ne_zero) = _
      rw [← linOp_exampleOneLinearSol (la := la) hγ hω, linOpInv_linOp]
    -- MVT quadratic remainder bound for U ε - ε • deriv U 0
    have hU_cd_inf : ContDiffAt ℝ (⊤ : WithTop ℕ∞) U 0 := hU_cd.of_le le_top
    have hdiff_ev : ∀ᶠ z : ℝ in 𝓝 0, DifferentiableAt ℝ U z :=
      ((hU_cd_inf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ⊤)).eventually (by simp)).mono fun _ hz ↦
        hz.differentiableAt one_ne_zero
    have hdf0 := (hU_cd_inf.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    let C : ℝ := ‖fderiv ℝ (fderiv ℝ U) 0‖ + 1
    have hC_pos : 0 < C := by positivity
    have hlip_ev : ∀ᶠ z : ℝ in 𝓝 0, ‖fderiv ℝ U z - fderiv ℝ U 0‖ ≤ C * ‖z‖ := by
      filter_upwards [(hasFDerivAt_iff_isLittleO_nhds_zero.mp hdf0.hasFDerivAt).bound zero_lt_one]
        with z hz
      rw [zero_add, one_mul] at hz
      have htri := norm_add_le (fderiv ℝ U z - fderiv ℝ U 0 - fderiv ℝ (fderiv ℝ U) 0 z)
        (fderiv ℝ (fderiv ℝ U) 0 z)
      rw [sub_add_cancel] at htri
      exact htri.trans ((add_le_add hz ((fderiv ℝ (fderiv ℝ U) 0).le_opNorm z)).trans_eq
        (by dsimp only [C]; ring))
    obtain ⟨r_mvt, hr_mvt_pos, hr_mvt⟩ := Metric.mem_nhds_iff.mp (hdiff_ev.and hlip_ev)
    -- Agreement of U ε with smallSolution near 0 via IFT local uniqueness
    have hev_iff := hcdf.eventually_apply_eq_iff_implicitFunction (by simp) hinv
    rw [hΦ0] at hev_iff
    obtain ⟨A_u, hA_u, B_u, hB_u, hAB_u⟩ := mem_nhds_prod_iff.mp hev_iff
    obtain ⟨r_A, hr_A_pos, hr_A_sub⟩ := Metric.mem_nhds_iff.mp hA_u
    obtain ⟨r_B, hr_B_pos, hr_B_sub⟩ := Metric.mem_nhds_iff.mp hB_u
    let ε_th := theta γ la ω (Real.pi / 4) ^ 2 / (8 * ω * (2 * ω + 4 * la * ω + γ))
    have hε_th_pos : 0 < ε_th := by dsimp [ε_th]; positivity
    have hrho_cont : Continuous (fun ε : ℝ ↦
        (theta γ la ω (Real.pi / 4) -
          Real.sqrt (theta γ la ω (Real.pi / 4) ^ 2 -
            8 * ω * (2 * ω + 4 * la * ω + γ) * |ε|)) /
          (4 * ω * (2 * ω + 4 * la * ω + γ))) := by fun_prop
    have hrho_zero : (theta γ la ω (Real.pi / 4) -
        Real.sqrt (theta γ la ω (Real.pi / 4) ^ 2 -
          8 * ω * (2 * ω + 4 * la * ω + γ) * |(0 : ℝ)|)) /
        (4 * ω * (2 * ω + 4 * la * ω + γ)) = 0 := by
      simp [Real.sqrt_sq hΘ.le]
    have hrho_ev : ∀ᶠ ε : ℝ in 𝓝 0,
        (theta γ la ω (Real.pi / 4) -
          Real.sqrt (theta γ la ω (Real.pi / 4) ^ 2 -
            8 * ω * (2 * ω + 4 * la * ω + γ) * |ε|)) /
          (4 * ω * (2 * ω + 4 * la * ω + γ)) < r_B :=
      hrho_cont.continuousAt.eventually (hrho_zero.symm ▸ Iio_mem_nhds hr_B_pos)
    obtain ⟨r_rho, hr_rho_pos, hr_rho_sub⟩ := Metric.mem_nhds_iff.mp hrho_ev
    let δ := min (min r_mvt r_A) (min ε_th r_rho)
    have hδ_pos : 0 < δ := lt_min (lt_min hr_mvt_pos hr_A_pos) (lt_min hε_th_pos hr_rho_pos)
    refine ⟨U, hU_cd, hU0, hderivU, δ, hδ_pos, C, hC_pos, fun ε hε ↦ ?_⟩
    have hε_mvt : |ε| < r_mvt := hε.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hε_A : |ε| < r_A := hε.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hε_th : |ε| < ε_th := hε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hε_rho : |ε| < r_rho := hε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hh_lt : ‖ε • PeriodicWiener.cosMode 0 1 one_ne_zero‖ < ε_th := by
      rwa [hnorm_h]
    let Us := smallSolution γ la ω (Real.pi / 4) hγ.le hla.le hω
      (ε • PeriodicWiener.cosMode 0 1 one_ne_zero) hΘ hh_lt
    have hUs_ball : Us ∈ Metric.closedBall 0
        (rhoBound γ la ω (Real.pi / 4) (ε • PeriodicWiener.cosMode 0 1 one_ne_zero)) :=
      smallSolution_mem_closedBall γ la ω (Real.pi / 4) hγ.le hla.le hω _ hΘ hh_lt
    have hUs_sol : IsTravellingWaveSolution γ la ω (Real.pi / 4)
        (ε • PeriodicWiener.cosMode 0 1 one_ne_zero) Us :=
      smallSolution_isTravellingWaveSolution γ la ω (Real.pi / 4) hγ.le hla.le hω _ hΘ hh_lt
    have hUs_B : Us ∈ B_u := by
      apply hr_B_sub
      rw [Metric.mem_ball, dist_zero_right]
      have hle : ‖Us‖ ≤ rhoBound γ la ω (Real.pi / 4)
          (ε • PeriodicWiener.cosMode 0 1 one_ne_zero) := by
        simpa [dist_zero_right] using hUs_ball
      have hrho_lt : rhoBound γ la ω (Real.pi / 4)
          (ε • PeriodicWiener.cosMode 0 1 one_ne_zero) < r_B := by
        rw [rhoBound_def, hnorm_h]
        exact hr_rho_sub (by simpa [Metric.mem_ball, Real.dist_eq] using hε_rho)
      exact hle.trans_lt hrho_lt
    have hε_in_A : ε ∈ A_u := hr_A_sub (by simpa [Metric.mem_ball, Real.dist_eq] using hε_A)
    have hU_eq_Us : U ε = Us :=
      (@hAB_u (ε, Us) ⟨hε_in_A, hUs_B⟩).mp
        ((exampleOneImplicitMap_eq_zero_iff γ la ω ε Us).mpr hUs_sol)
    refine ⟨hU_eq_Us ▸ hUs_ball, hU_eq_Us ▸ hUs_sol, ?_⟩
    -- Quadratic MVT bound
    have hsb : Metric.closedBall (0 : ℝ) |ε| ⊆ Metric.ball 0 r_mvt :=
      Metric.closedBall_subset_ball hε_mvt
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := U) (φ := fderiv ℝ U 0)
      (C := C * |ε|) (s := Metric.closedBall 0 |ε|) (x := 0) (y := ε)
      (fun z hz ↦ (hr_mvt (hsb hz)).1)
      (fun z hz ↦ ((hr_mvt (hsb hz)).2).trans (mul_le_mul_of_nonneg_left (by
        rw [Real.norm_eq_abs]
        simpa [Metric.mem_closedBall, Real.dist_eq] using hz) hC_pos.le))
      (convex_closedBall 0 |ε|) (by simp [abs_nonneg]) (by simp)
    have hφε : U ε - U 0 - fderiv ℝ U 0 (ε - 0) = U ε - ε • exampleOneLinearSol γ la ω := by
      rw [hU0, sub_zero, sub_zero, fderiv_eq_smul_deriv, hderivU]
    rw [hφε, sub_zero, Real.norm_eq_abs] at hmvt
    exact hmvt.trans_eq (by rw [mul_assoc, ← sq, sq_abs])

/-- Specialization of the non-resonant forced expansion to the simple-resonance parameters
`la = 12 / (37 * √2)` and `ω = √37 / 5` for any positive damping `0 < γ`: the cosine coefficient
vanishes (`A = 0`), `B = 5 * √37 / (37 * γ)`, and the smooth solution branch satisfies
`‖U ε - (5 * √37 / (37 * γ) * ε) • sinMode 2 1 one_ne_zero‖ ≤ C * ε ^ 2`. -/
theorem example_one_par1 (γ : ℝ) (hγ : 0 < γ) :
    exampleOneLinearA γ exampleLambda exampleOmega = 0 ∧
      exampleOneLinearB γ exampleLambda exampleOmega = 5 * Real.sqrt 37 / (37 * γ) ∧
      ∃ U : ℝ → PeriodicWiener 2,
        ContDiffAt ℝ (⊤ : WithTop ℕ∞) U 0 ∧ U 0 = 0 ∧
        deriv U 0 = (5 * Real.sqrt 37 / (37 * γ)) • PeriodicWiener.sinMode 2 1 one_ne_zero ∧
        ∃ δ > 0, ∃ C > 0, ∀ ε : ℝ, |ε| < δ →
          IsTravellingWaveSolution γ exampleLambda exampleOmega (Real.pi / 4)
              (ε • PeriodicWiener.cosMode 0 1 one_ne_zero) (U ε) ∧
            ‖U ε - (5 * Real.sqrt 37 / (37 * γ) * ε) •
              PeriodicWiener.sinMode 2 1 one_ne_zero‖ ≤ C * ε ^ 2 := by
  have hs2 : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hs37_pos : 0 < Real.sqrt 37 := Real.sqrt_pos.mpr (by norm_num)
  have hsq37 : Real.sqrt 37 ^ 2 = 37 := Real.sq_sqrt (by norm_num)
  have hterm : 1 + exampleOmega ^ 2 * (Real.sqrt 2 * exampleLambda - 1) = 0 := by
    rw [exampleOmega_sq, exampleLambda_def]; field_simp [hs2]; norm_num
  have hA : exampleOneLinearA γ exampleLambda exampleOmega = 0 := by
    rw [exampleOneLinearA_def, hterm, zero_div]
  have hB : exampleOneLinearB γ exampleLambda exampleOmega = 5 * Real.sqrt 37 / (37 * γ) := by
    rw [exampleOneLinearB_def, hterm, zero_pow two_ne_zero, add_zero, exampleOmega_def]
    field_simp [hγ.ne', hs37_pos.ne']
    nlinarith [hsq37]
  have hsol : exampleOneLinearSol γ exampleLambda exampleOmega =
      (5 * Real.sqrt 37 / (37 * γ)) • PeriodicWiener.sinMode 2 1 one_ne_zero := by
    rw [exampleOneLinearSol_def, hA, hB, zero_smul, zero_add]
  obtain ⟨_, _, U, hU_cd, hU0, hderiv, δ, hδ, C, hC, hbound⟩ :=
    example_one γ exampleLambda exampleOmega hγ exampleLambda_pos exampleOmega_pos
      exampleLambda_ne_thresholds.1 exampleLambda_ne_thresholds.2
  refine ⟨hA, hB, U, hU_cd, hU0, hsol ▸ hderiv, δ, hδ, C, hC, fun ε hε ↦ ?_⟩
  obtain ⟨_, htw, hquad⟩ := hbound ε hε
  refine ⟨htw, ?_⟩
  rw [hsol, smul_smul, mul_comm ε] at hquad
  exact hquad

end ExampleOne

end Papers.arxiv_2401_14108
