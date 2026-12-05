module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holger Nobach, "Pseudo-random generators
   using linear feedback shift registers with output extraction", arXiv:2404.12011,
   https://arxiv.org/abs/2404.12011. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_12011.LFSR16
public import Papers.arxiv_2404_12011.RunExtractor

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spectral, Correlation, and Table 5 Characterization (`arXiv:2404.12011`, §7)

This module proves the exact analytical characterization properties of Section 7
(`Characterization`, `main.tex:518–735`) and collects the complete 16-bit Table 5
(`tab:basic_stats`) theorem together with unconditional non-degenerate intended-domain witnesses.

## Main results

* `circularAutocorr_periodic`, `circularAutocorr_symm`, `circularAutocorr_zero_of_balanced`:
  periodicity, symmetry `R(P - τ % P) = R(τ)`, and normalized lag-zero value `R(0) = 1` of the
  circular autocorrelation (`main.tex:663–666`).
* `seqMean_of_balanced`, `sum_powerSpectrum_eq_mean`, `powerSpectrum_balanced_split`,
  `IsMaximalLFSR.extractors_balanced_and_spectral`: mean `1/2`, DC power `1/4`, discrete Parseval
  identity, and total non-zero-frequency noise power `1/4` (`main.tex:684–689`), applied directly
  to the valid output blocks of `sLFSR-vNe`, `eLFSR-3be`, and `sLFSR-Re`.
* `table5_basic_stats`: proves all 15 exact statistics of Table 5 (`tab:basic_stats`,
  `main.tex:548–565`) for `sLFSR16-vNe`, `eLFSR16-3be`, and `sLFSR16-Re`.
* `sLFSR16_max_run_length_16`: proves that the primary bit stream of `sLFSR16` attains run length
  `16` and admits no run of length `≥ 17` (`main.tex:731–733`).
* `main_theorems_nonvacuity`: unconditional non-degenerate intended-domain inhabitation of all
  paper-local predicates (`IsPrimitiveTaps`, `IsMaximalLFSR`, `IsCyclicRunDecomp`, and balanced
  periodic output blocks).
-/

public section

namespace Papers.arxiv_2404_12011

open Cslib

/-! ### Exact circular autocorrelation properties (`main.tex:663–666`) -/

/-- A finite binary block `b : Fin P → Bool` is balanced when exactly half its bits are `true`. -/
def IsBalancedBlock {P : ℕ} (b : Fin P → Bool) : Prop :=
  2 * (Finset.univ.filter fun j : Fin P ↦ b j = true).card = P

/-- Characterization of `IsBalancedBlock`. -/
theorem isBalancedBlock_iff {P : ℕ} {b : Fin P → Bool} :
    IsBalancedBlock b ↔ 2 * (Finset.univ.filter fun j : Fin P ↦ b j = true).card = P := by
  rfl

/-- Circular autocorrelation of a `P`-periodic sequence is `P`-periodic (`main.tex:663`). -/
theorem circularAutocorr_periodic {P : ℕ} (hP : 0 < P) (b : Fin P → Bool) :
    Function.Periodic (circularAutocorr hP b) P := by
  intro τ
  rw [circularAutocorr_eq, circularAutocorr_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmod : (j.val + (τ + P)) % P = (j.val + τ) % P := by
    rw [← Nat.add_assoc, Nat.add_mod_right]
  simp only [hmod]

/-- Circular autocorrelation is symmetric: `R(P - τ % P) = R(τ)` (`main.tex:664`). -/
theorem circularAutocorr_symm {P : ℕ} (hP : 0 < P) (b : Fin P → Bool) (τ : ℕ) :
    circularAutocorr hP b (P - τ % P) = circularAutocorr hP b τ := by
  rw [circularAutocorr_eq, circularAutocorr_eq]
  congr 1
  let rot : Fin P ≃ Fin P :=
    { toFun := fun j ↦ ⟨(j.val + τ) % P, Nat.mod_lt _ hP⟩
      invFun := fun j ↦ ⟨(j.val + (P - τ % P)) % P, Nat.mod_lt _ hP⟩
      left_inv := fun j ↦ by
        apply Fin.ext
        dsimp only
        have hlt := j.isLt
        have hτ : τ % P < P := Nat.mod_lt τ hP
        have h1 : ((j.val + τ) % P + (P - τ % P)) % P = (j.val + τ + (P - τ % P)) % P := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1]
        have h2 : (j.val + τ + (P - τ % P)) % P = (j.val + τ % P + (P - τ % P)) % P := by
          rw [Nat.add_mod (j.val + τ), Nat.add_mod j.val τ, Nat.add_mod (j.val + τ % P),
            Nat.add_mod j.val (τ % P), Nat.mod_mod]
        rw [h2, show j.val + τ % P + (P - τ % P) = j.val + P by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hlt]
      right_inv := fun j ↦ by
        apply Fin.ext
        dsimp only
        have hlt := j.isLt
        have hτ : τ % P < P := Nat.mod_lt τ hP
        have h1 : ((j.val + (P - τ % P)) % P + τ) % P = (j.val + (P - τ % P) + τ) % P := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1]
        have h2 : (j.val + (P - τ % P) + τ) % P = (j.val + (P - τ % P) + τ % P) % P := by
          rw [Nat.add_mod (j.val + (P - τ % P)) τ, Nat.add_mod (j.val + (P - τ % P)) (τ % P),
            Nat.mod_mod]
        rw [h2, show j.val + (P - τ % P) + τ % P = j.val + P by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hlt] }
  symm
  refine Fintype.sum_equiv rot _ _ fun j ↦ ?_
  have hinv : (⟨((rot j).val + (P - τ % P)) % P, Nat.mod_lt _ hP⟩ : Fin P) = j := rot.left_inv j
  rw [hinv, mul_comm]
  rfl

/-- A balanced binary sequence of length `P > 0` has arithmetic mean `1 / 2` (`main.tex:685`). -/
theorem seqMean_of_balanced {P : ℕ} (hP : 0 < P) {b : Fin P → Bool} (hb : IsBalancedBlock b) :
    seqMean b = 1 / 2 := by
  rw [isBalancedBlock_iff] at hb
  rw [seqMean_eq]
  have hsum : ∑ j : Fin P, bitVal (b j) =
      ((Finset.univ.filter fun j : Fin P ↦ b j = true).card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases b j <;> simp
  rw [hsum]
  have hPne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  have hbR : 2 * ((Finset.univ.filter fun j : Fin P ↦ b j = true).card : ℝ) = (P : ℝ) := by
    exact_mod_cast hb
  field_simp [hPne]
  linarith

/-- Normalized circular autocorrelation at lag zero is `1` for every balanced binary block
(`main.tex:666`). -/
theorem circularAutocorr_zero_of_balanced {P : ℕ} (hP : 0 < P) {b : Fin P → Bool}
    (hb : IsBalancedBlock b) :
    circularAutocorr hP b 0 = 1 := by
  rw [circularAutocorr_eq]
  have hmean : seqMean b = 1 / 2 := seqMean_of_balanced hP hb
  have hnum :
      ∑ j : Fin P, seqCentered b j * seqCentered b ⟨(j.val + 0) % P, Nat.mod_lt _ hP⟩ =
        ∑ j : Fin P, (seqCentered b j) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (⟨(j.val + 0) % P, Nat.mod_lt _ hP⟩ : Fin P) = j :=
      Fin.ext (by simp [Nat.mod_eq_of_lt j.isLt])
    rw [hj, sq]
  have hden : ∑ j : Fin P, (seqCentered b j) ^ 2 = (P : ℝ) / 4 := by
    have hterm : ∀ j : Fin P, (seqCentered b j) ^ 2 = 1 / 4 := by
      intro j
      rw [seqCentered_eq, hmean]
      cases b j <;> norm_num
    simp [hterm, div_eq_mul_inv]
  rw [hnum, hden]
  have hne : (P : ℝ) / 4 ≠ 0 := by positivity
  exact div_self hne

/-! ### Exact discrete power spectrum and Parseval identity (`main.tex:684–689`) -/

private theorem dft_orthogonality {P : ℕ} (hP : 0 < P) (j m : Fin P) :
    ∑ k : Fin P,
        Complex.exp (-2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (P : ℂ)) *
          starRingEnd ℂ
            (Complex.exp (-2 * Real.pi * Complex.I * ((m.val * k.val : ℕ) : ℂ) / (P : ℂ))) =
      if j = m then (P : ℂ) else 0 := by
  have hPne : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  set w : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (((j.val : ℤ) - (m.val : ℤ)) : ℂ) / (P : ℂ))
  have hterm : ∀ k : Fin P,
      Complex.exp (-2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (P : ℂ)) *
        starRingEnd ℂ
          (Complex.exp (-2 * Real.pi * Complex.I * ((m.val * k.val : ℕ) : ℂ) / (P : ℂ))) =
        w ^ k.val := by
    intro k
    rw [← Complex.exp_conj]
    have hconj :
        starRingEnd ℂ (-2 * Real.pi * Complex.I * ((m.val * k.val : ℕ) : ℂ) / (P : ℂ)) =
          2 * Real.pi * Complex.I * ((m.val * k.val : ℕ) : ℂ) / (P : ℂ) := by
      simp [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    rw [hconj, ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsum_eq :
      ∑ k : Fin P,
          Complex.exp (-2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (P : ℂ)) *
            starRingEnd ℂ
              (Complex.exp (-2 * Real.pi * Complex.I * ((m.val * k.val : ℕ) : ℂ) / (P : ℂ))) =
        ∑ k ∈ Finset.range P, w ^ k := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ w ^ k) P]
    exact Finset.sum_congr rfl fun k _ ↦ hterm k
  rw [hsum_eq]
  by_cases hjm : j = m
  · subst hjm
    have hw1 : w = 1 := by simp [w]
    simp [hw1]
  · rw [ite_eq_right hjm]
    have hw_ne : w ≠ 1 := by
      intro hw1
      rw [Complex.exp_eq_one_iff] at hw1
      rcases hw1 with ⟨q, hq⟩
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) hI
      have heqC : -(((j.val : ℤ) - (m.val : ℤ)) : ℂ) = (q : ℂ) * (P : ℂ) := by
        have hmul := congrArg (· * (P : ℂ)) hq
        rw [div_mul_cancel₀ _ hPne] at hmul
        have hfac : (2 * (Real.pi : ℂ) * Complex.I) * (-(((j.val : ℤ) - (m.val : ℤ)) : ℂ)) =
            (2 * (Real.pi : ℂ) * Complex.I) * ((q : ℂ) * (P : ℂ)) := by
          calc
            (2 * (Real.pi : ℂ) * Complex.I) * (-(((j.val : ℤ) - (m.val : ℤ)) : ℂ))
              = -2 * Real.pi * Complex.I * (((j.val : ℤ) - (m.val : ℤ)) : ℂ) := by ring
            _ = (q : ℂ) * (2 * Real.pi * Complex.I) * (P : ℂ) := hmul
            _ = (2 * (Real.pi : ℂ) * Complex.I) * ((q : ℂ) * (P : ℂ)) := by ring
        exact mul_left_cancel₀ h2piI hfac
      have heqZ : -((j.val : ℤ) - (m.val : ℤ)) = q * (P : ℤ) := by
        exact_mod_cast heqC
      have hjlt : (j.val : ℤ) < P := by exact_mod_cast j.isLt
      have hmlt : (m.val : ℤ) < P := by exact_mod_cast m.isLt
      have hneZ : (j.val : ℤ) ≠ (m.val : ℤ) := by
        intro h
        exact hjm (Fin.ext (by exact_mod_cast h))
      have hq0 : q = 0 := by nlinarith
      rw [hq0, zero_mul] at heqZ
      omega
    have hwP : w ^ P = 1 := by
      rw [← Complex.exp_nat_mul]
      have hexp :
          (P : ℂ) * (-2 * Real.pi * Complex.I * (((j.val : ℤ) - (m.val : ℤ)) : ℂ) / (P : ℂ)) =
            (((-(j.val : ℤ) + (m.val : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hPne]
        push_cast
        ring
      rw [hexp]
      exact Complex.exp_int_mul_two_pi_mul_I _
    rw [geom_sum_eq hw_ne, hwP, sub_self, zero_div]

/-- **Discrete Parseval identity** for binary sequences (`main.tex:685–687`): the total power
`∑ k, |B_k|^2` across all `P` frequency bins equals the mean signal power `seqMean b`. -/
theorem sum_powerSpectrum_eq_mean {P : ℕ} (hP : 0 < P) (b : Fin P → Bool) :
    ∑ k : Fin P, powerSpectrum b k = seqMean b := by
  have hPne : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  have hterm : ∀ k : Fin P,
      ((powerSpectrum b k : ℝ) : ℂ) = dftCoeff b k * starRingEnd ℂ (dftCoeff b k) := by
    intro k
    rw [powerSpectrum_eq, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [hterm]
  have hexpand : ∀ k : Fin P,
      dftCoeff b k * starRingEnd ℂ (dftCoeff b k) =
        ((P : ℂ)⁻¹ * (P : ℂ)⁻¹) *
          ∑ j : Fin P, ∑ m : Fin P,
            ((bitVal (b j) : ℂ) * (bitVal (b m) : ℂ)) *
              (Complex.exp (-2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (P : ℂ)) *
                starRingEnd ℂ (Complex.exp
                  (-2 * Real.pi * Complex.I * ((m.val * k.val : ℕ) : ℂ) / (P : ℂ)))) := by
    intro k
    rw [dftCoeff_eq, map_mul, map_inv₀, Complex.conj_natCast, map_sum]
    have hmul :
        ((P : ℂ)⁻¹ * ∑ j : Fin P,
            (bitVal (b j) : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (P : ℂ))) *
          ((P : ℂ)⁻¹ * ∑ m : Fin P,
            starRingEnd ℂ ((bitVal (b m) : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * ((m.val * k.val : ℕ) : ℂ) / (P : ℂ)))) =
          ((P : ℂ)⁻¹ * (P : ℂ)⁻¹) *
            ((∑ j : Fin P, (bitVal (b j) : ℂ) *
                Complex.exp (-2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (P : ℂ))) *
              (∑ m : Fin P, (bitVal (b m) : ℂ) *
                starRingEnd ℂ (Complex.exp
                  (-2 * Real.pi * Complex.I * ((m.val * k.val : ℕ) : ℂ) / (P : ℂ))))) := by
      have hconj_sum :
          ∑ m : Fin P,
              starRingEnd ℂ ((bitVal (b m) : ℂ) *
                Complex.exp (-2 * Real.pi * Complex.I * ((m.val * k.val : ℕ) : ℂ) / (P : ℂ))) =
            ∑ m : Fin P,
              (bitVal (b m) : ℂ) *
                starRingEnd ℂ (Complex.exp
                  (-2 * Real.pi * Complex.I * ((m.val * k.val : ℕ) : ℂ) / (P : ℂ))) := by
        refine Finset.sum_congr rfl fun m _ ↦ by rw [map_mul, Complex.conj_ofReal]
      rw [hconj_sum]
      ring
    rw [hmul]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  simp only [hexpand, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap :
      (∑ j : Fin P, ∑ k : Fin P, ∑ m : Fin P,
          ((bitVal (b j) : ℂ) * (bitVal (b m) : ℂ)) *
            (Complex.exp (-2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (P : ℂ)) *
              starRingEnd ℂ (Complex.exp
                (-2 * Real.pi * Complex.I * ((m.val * k.val : ℕ) : ℂ) / (P : ℂ))))) =
        ∑ j : Fin P, ∑ m : Fin P,
          ((bitVal (b j) : ℂ) * (bitVal (b m) : ℂ)) *
            ∑ k : Fin P,
              Complex.exp (-2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (P : ℂ)) *
                starRingEnd ℂ (Complex.exp
                  (-2 * Real.pi * Complex.I * ((m.val * k.val : ℕ) : ℂ) / (P : ℂ))) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hswap]
  have hdiag :
      ∑ j : Fin P, ∑ m : Fin P,
          ((bitVal (b j) : ℂ) * (bitVal (b m) : ℂ)) *
            ∑ k : Fin P,
              Complex.exp (-2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (P : ℂ)) *
                starRingEnd ℂ
                  (Complex.exp (-2 * Real.pi * Complex.I * ((m.val * k.val : ℕ) : ℂ) / (P : ℂ))) =
        ∑ j : Fin P, (bitVal (b j) : ℂ) * (P : ℂ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [dft_orthogonality hP j]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      have hsq : (bitVal (b j) : ℂ) * (bitVal (b j) : ℂ) = (bitVal (b j) : ℂ) := by
        cases b j <;> simp
      rw [hsq]
    · intro m _ hmj
      simp [Ne.symm hmj]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hdiag, ← Finset.sum_mul, seqMean_eq]
  push_cast
  field_simp [hPne]

/-- For every balanced binary sequence (`0 < P`), the DC power at frequency `0` is `1 / 4` and the
total noise power distributed across all non-zero frequencies is `1 / 4` (`main.tex:685–687`). -/
theorem powerSpectrum_balanced_split {P : ℕ} (hP : 0 < P) {b : Fin P → Bool}
    (hb : IsBalancedBlock b) :
    powerSpectrum b ⟨0, hP⟩ = 1 / 4 ∧
      ∑ k ∈ Finset.univ.erase ⟨0, hP⟩, powerSpectrum b k = 1 / 4 := by
  have hmean : seqMean b = 1 / 2 := seqMean_of_balanced hP hb
  have hdft0 : dftCoeff b ⟨0, hP⟩ = (1 / 2 : ℂ) := by
    rw [dftCoeff_eq]
    have hsum :
        ∑ j : Fin P,
            (bitVal (b j) : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * ((j.val * 0 : ℕ) : ℂ) / (P : ℂ)) =
          ((∑ j : Fin P, bitVal (b j) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by simp
    rw [hsum]
    have hmeanC : ((P : ℂ)⁻¹) * ((∑ j : Fin P, bitVal (b j) : ℝ) : ℂ) = ((seqMean b : ℝ) : ℂ) := by
      rw [seqMean_eq, Complex.ofReal_div, Complex.ofReal_natCast, div_eq_inv_mul]
    rw [hmeanC, hmean]
    push_cast
    rfl
  have hdc : powerSpectrum b ⟨0, hP⟩ = 1 / 4 := by
    rw [powerSpectrum_eq, hdft0]
    norm_num
  have htot := sum_powerSpectrum_eq_mean hP b
  rw [hmean, ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hP⟩), hdc] at htot
  exact ⟨hdc, by linarith⟩

private theorem finset_card_getElem_eq_count (L : List Bool) :
    (Finset.univ.filter fun j : Fin L.length ↦ L[j.val] = true).card = L.count true := by
  rw [Finset.card_filter]
  induction L with
  | nil => simp
  | cons b tl ih =>
    have hsplit := Fin.sum_univ_succ (f := fun i : Fin (tl.length + 1) ↦
      if (b :: tl)[i.val] = true then 1 else 0)
    change (∑ i : Fin (tl.length + 1), if (b :: tl)[i.val] = true then 1 else 0) = _
    rw [hsplit]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      List.count_cons]
    rw [ih]
    cases b <;> simp [Nat.add_comm]

/-- A finite list of bits whose count of `true` is half its length defines a balanced block. -/
theorem isBalancedBlock_of_list_count_eq {L : List Bool} (h : 2 * L.count true = L.length) :
    IsBalancedBlock (fun j : Fin L.length ↦ L[j.val]) := by
  rw [isBalancedBlock_iff, finset_card_getElem_eq_count]
  exact h

/-- **End-to-end spectral and autocorrelation characterization of the three extractors**
(`main.tex:543, 663–666, 684–689`): for every maximal-length `n`-bit LFSR (`n ≥ 3`), every
nonzero `s`, and every `sₑ`, the full-period valid output blocks of `sLFSR-vNe`, `eLFSR-3be`,
and `sLFSR-Re` are balanced and therefore each have mean `1 / 2`, lag-zero circular
autocorrelation `1`, DC spectral power `1 / 4`, and total non-zero-frequency power `1 / 4`. -/
theorem IsMaximalLFSR.extractors_balanced_and_spectral {n : ℕ} {taps : BitString n}
    (hmax : IsMaximalLFSR taps) {s : BitString n} (hs : s ≠ 0) (sₑ : BitString n) (hn3 : 3 ≤ n) :
    let aₛ := sLFSRStream taps s (isMaximalLFSR_iff.mp hmax).1
    let aₑ := eLFSRStream taps sₑ (isMaximalLFSR_iff.mp hmax).1
    let L_vne := vonNeumannValidList aₛ (2 ^ n - 1)
    let L_3be := threeBitValidList aₑ (2 ^ n)
    let L_re := runTripletValidList aₛ (2 ^ n - 1)
    let b_vne : Fin L_vne.length → Bool := fun j ↦ L_vne[j.val]
    let b_3be : Fin L_3be.length → Bool := fun j ↦ L_3be[j.val]
    let b_re : Fin L_re.length → Bool := fun j ↦ L_re[j.val]
    (∃ hP : 0 < L_vne.length,
      IsBalancedBlock b_vne ∧ seqMean b_vne = 1 / 2 ∧ circularAutocorr hP b_vne 0 = 1 ∧
        powerSpectrum b_vne ⟨0, hP⟩ = 1 / 4 ∧
        ∑ k ∈ Finset.univ.erase ⟨0, hP⟩, powerSpectrum b_vne k = 1 / 4) ∧
    (∃ hP : 0 < L_3be.length,
      IsBalancedBlock b_3be ∧ seqMean b_3be = 1 / 2 ∧ circularAutocorr hP b_3be 0 = 1 ∧
        powerSpectrum b_3be ⟨0, hP⟩ = 1 / 4 ∧
        ∑ k ∈ Finset.univ.erase ⟨0, hP⟩, powerSpectrum b_3be k = 1 / 4) ∧
    (∃ hP : 0 < L_re.length,
      IsBalancedBlock b_re ∧ seqMean b_re = 1 / 2 ∧ circularAutocorr hP b_re 0 = 1 ∧
        powerSpectrum b_re ⟨0, hP⟩ = 1 / 4 ∧
        ∑ k ∈ Finset.univ.erase ⟨0, hP⟩, powerSpectrum b_re k = 1 / 4) := by
  have hvne := hmax.sLFSR_vonNeumann_counts hs (by omega)
  have htbe := hmax.eLFSR_threeBit_counts sₑ hn3
  have hre := hmax.sLFSR_run_counts hs hn3
  have hpow1 : 2 * 2 ^ (n - 2) = 2 ^ (n - 1) := by
    rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
  have hpow2 : 2 * (5 * 2 ^ (n - 3)) = 5 * 2 ^ (n - 2) := by
    have h := (pow_succ' (2 : ℕ) (n - 3)).symm
    rw [show n - 3 + 1 = n - 2 by omega] at h
    calc
      2 * (5 * 2 ^ (n - 3)) = 5 * (2 * 2 ^ (n - 3)) := by ring
      _ = 5 * 2 ^ (n - 2) := by rw [h]
  refine ⟨?_, ?_, ?_⟩
  · have hpos : 0 < (vonNeumannValidList
        (sLFSRStream taps s (isMaximalLFSR_iff.mp hmax).1) (2 ^ n - 1)).length := by
      rw [hvne.1]; positivity
    have hbal : IsBalancedBlock
        (fun j : Fin (vonNeumannValidList
          (sLFSRStream taps s (isMaximalLFSR_iff.mp hmax).1) (2 ^ n - 1)).length ↦
          (vonNeumannValidList
            (sLFSRStream taps s (isMaximalLFSR_iff.mp hmax).1) (2 ^ n - 1))[j.val]) :=
      isBalancedBlock_of_list_count_eq (by rw [hvne.1, hvne.2.2, hpow1])
    have hsp := powerSpectrum_balanced_split hpos hbal
    exact ⟨hpos, hbal, seqMean_of_balanced hpos hbal, circularAutocorr_zero_of_balanced hpos hbal,
      hsp.1, hsp.2⟩
  · have hpos : 0 < (threeBitValidList
        (eLFSRStream taps sₑ (isMaximalLFSR_iff.mp hmax).1) (2 ^ n)).length := by
      rw [htbe.1]; positivity
    have hbal : IsBalancedBlock
        (fun j : Fin (threeBitValidList
          (eLFSRStream taps sₑ (isMaximalLFSR_iff.mp hmax).1) (2 ^ n)).length ↦
          (threeBitValidList
            (eLFSRStream taps sₑ (isMaximalLFSR_iff.mp hmax).1) (2 ^ n))[j.val]) :=
      isBalancedBlock_of_list_count_eq (by rw [htbe.1, htbe.2.2, hpow2])
    have hsp := powerSpectrum_balanced_split hpos hbal
    exact ⟨hpos, hbal, seqMean_of_balanced hpos hbal, circularAutocorr_zero_of_balanced hpos hbal,
      hsp.1, hsp.2⟩
  · have hpos : 0 < (runTripletValidList
        (sLFSRStream taps s (isMaximalLFSR_iff.mp hmax).1) (2 ^ n - 1)).length := by
      rw [hre.1]; positivity
    have hbal : IsBalancedBlock
        (fun j : Fin (runTripletValidList
          (sLFSRStream taps s (isMaximalLFSR_iff.mp hmax).1) (2 ^ n - 1)).length ↦
          (runTripletValidList
            (sLFSRStream taps s (isMaximalLFSR_iff.mp hmax).1) (2 ^ n - 1))[j.val]) :=
      isBalancedBlock_of_list_count_eq (by rw [hre.1, hre.2.2, hpow1])
    have hsp := powerSpectrum_balanced_split hpos hbal
    exact ⟨hpos, hbal, seqMean_of_balanced hpos hbal, circularAutocorr_zero_of_balanced hpos hbal,
      hsp.1, hsp.2⟩

/-! ### Complete Table 5 (`tab:basic_stats`) and 16-bit characterization (`main.tex:548–565`) -/

/-- **Complete Table 5 (`tab:basic_stats`, `main.tex:548–565`)**: exact output period counts
(all three-state symbols, valid bits, zeros, ones) and efficiencies for all three 16-bit example
generators `sLFSR16-vNe`, `eLFSR16-3be`, and `sLFSR16-Re`, holding uniformly for every nonzero
initial state `s` (`sLFSR16`) and every initial state `sₑ` (`eLFSR16`). -/
theorem table5_basic_stats {s : BitString 16} (hs : s ≠ 0) (sₑ : BitString 16) :
    let aₛ := sLFSRStream sLFSR16Taps s (by decide)
    let aₑ := eLFSRStream sLFSR16Taps sₑ (by decide)
    let vne := vonNeumannValidList aₛ 65535
    let tbe := threeBitValidList aₑ 65536
    let re := runTripletValidList aₛ 65535
    -- Column 1: `sLFSR16-vNe`
    (Function.Periodic (vonNeumannOutput aₛ) 65535 ∧
      vne.length = 32768 ∧ vne.count false = 16384 ∧ vne.count true = 16384 ∧
      (vne.length : ℝ) / ((2 * 65535 : ℕ) : ℝ) = (16384 : ℝ) / 65535) ∧
    -- Column 2: `eLFSR16-3be` (`65536` pairs = `131072` three-state slots)
    (Function.Periodic (threeBitOutput aₑ) 65536 ∧ 2 * 65536 = 131072 ∧
      tbe.length = 81920 ∧ tbe.count false = 40960 ∧ tbe.count true = 40960 ∧
      (tbe.length : ℝ) / ((3 * 65536 : ℕ) : ℝ) = 5 / 12) ∧
    -- Column 3: `sLFSR16-Re`
    (Function.Periodic (runTripletOutput aₛ) 65535 ∧
      re.length = 32768 ∧ re.count false = 16384 ∧ re.count true = 16384 ∧
      (re.length : ℝ) / (65535 : ℝ) = (32768 : ℝ) / 65535) := by
  have hmax := sLFSR16Taps_isMaximal
  set aₛ := sLFSRStream sLFSR16Taps s (by decide)
  set aₑ := eLFSRStream sLFSR16Taps sₑ (by decide)
  have h16m : (2 ^ 16 - 1 : ℕ) = 65535 := by norm_num
  have h16 : (2 ^ 16 : ℕ) = 65536 := by norm_num
  have hvne_eq : vonNeumannValidList aₛ (2 ^ 16 - 1) = vonNeumannValidList aₛ 65535 :=
    congrArg (vonNeumannValidList aₛ) h16m
  have htbe_eq : threeBitValidList aₑ (2 ^ 16) = threeBitValidList aₑ 65536 :=
    congrArg (threeBitValidList aₑ) h16
  have hre_eq : runTripletValidList aₛ (2 ^ 16 - 1) = runTripletValidList aₛ 65535 :=
    congrArg (runTripletValidList aₛ) h16m
  have hvne_per : Function.Periodic (vonNeumannOutput aₛ) 65535 :=
    h16m ▸ hmax.sLFSR_vonNeumann_periodic hs
  have hvne_cnt := hmax.sLFSR_vonNeumann_counts hs (by decide)
  have htbe_per : Function.Periodic (threeBitOutput aₑ) 65536 :=
    h16 ▸ hmax.eLFSR_threeBit_periodic sₑ
  have htbe_cnt := hmax.eLFSR_threeBit_counts sₑ (by decide)
  have hre_cnt := hmax.sLFSR_run_counts hs (by decide)
  have hre_per : Function.Periodic (runTripletOutput aₛ) 65535 := by
    have hper : Function.Periodic aₛ 65535 := h16m ▸ hmax.stream_periodic hs
    intro j
    simp only [runTripletOutput_eq]
    have h1 : j + 65535 + 1 = (j + 1) + 65535 := by omega
    have h2 : j + 65535 + 2 = (j + 2) + 65535 := by omega
    rw [h2, h1, hper j, hper (j + 1), hper (j + 2)]
  have hvne_len : (vonNeumannValidList aₛ 65535).length = 32768 :=
    (congrArg List.length hvne_eq).symm.trans (hvne_cnt.1.trans (by norm_num))
  have hvne_f : (vonNeumannValidList aₛ 65535).count false = 16384 :=
    (congrArg (List.count false) hvne_eq).symm.trans (hvne_cnt.2.1.trans (by norm_num))
  have hvne_t : (vonNeumannValidList aₛ 65535).count true = 16384 :=
    (congrArg (List.count true) hvne_eq).symm.trans (hvne_cnt.2.2.trans (by norm_num))
  have hvne_e : ((vonNeumannValidList aₛ 65535).length : ℝ) / ((2 * 65535 : ℕ) : ℝ) =
      (16384 : ℝ) / 65535 := by
    rw [hvne_len]; norm_num
  have htbe_len : (threeBitValidList aₑ 65536).length = 81920 :=
    (congrArg List.length htbe_eq).symm.trans (htbe_cnt.1.trans (by norm_num))
  have htbe_f : (threeBitValidList aₑ 65536).count false = 40960 :=
    (congrArg (List.count false) htbe_eq).symm.trans (htbe_cnt.2.1.trans (by norm_num))
  have htbe_t : (threeBitValidList aₑ 65536).count true = 40960 :=
    (congrArg (List.count true) htbe_eq).symm.trans (htbe_cnt.2.2.trans (by norm_num))
  have htbe_e : ((threeBitValidList aₑ 65536).length : ℝ) / ((3 * 65536 : ℕ) : ℝ) = 5 / 12 := by
    rw [htbe_len]; norm_num
  have hre_len : (runTripletValidList aₛ 65535).length = 32768 :=
    (congrArg List.length hre_eq).symm.trans (hre_cnt.1.trans (by norm_num))
  have hre_f : (runTripletValidList aₛ 65535).count false = 16384 :=
    (congrArg (List.count false) hre_eq).symm.trans (hre_cnt.2.1.trans (by norm_num))
  have hre_t : (runTripletValidList aₛ 65535).count true = 16384 :=
    (congrArg (List.count true) hre_eq).symm.trans (hre_cnt.2.2.trans (by norm_num))
  have hre_e : ((runTripletValidList aₛ 65535).length : ℝ) / (65535 : ℝ) =
      (32768 : ℝ) / 65535 := by
    rw [hre_len]; norm_num
  exact ⟨⟨hvne_per, hvne_len, hvne_f, hvne_t, hvne_e⟩,
    ⟨htbe_per, by norm_num, htbe_len, htbe_f, htbe_t, htbe_e⟩,
    ⟨hre_per, hre_len, hre_f, hre_t, hre_e⟩⟩

/-- Exact maximum run length of `sLFSR16` is `16` (`main.tex:731–733`): every nonzero initial state
exhibits a run of `1`s of exact length `16` and admits no run of length `≥ 17`. -/
theorem sLFSR16_max_run_length_16 {s : BitString 16} (hs : s ≠ 0) :
    (∃ t : ℕ, isMaximalRunAt (sLFSRStream sLFSR16Taps s (by decide)) true 16 t) ∧
      ∀ (v : Bool) (t : ℕ),
        ¬ ∀ j < 17, sLFSRStream sLFSR16Taps s (by decide) (t + j) = v :=
  ⟨sLFSR16Taps_isMaximal.exists_one_run_of_length_n hs (by decide),
    fun v t ↦ sLFSR16Taps_isMaximal.no_run_longer_than_n hs (by decide) v t⟩

/-- Unconditional non-degenerate intended-domain witness inhabiting every paper-local predicate
(`IsPrimitiveTaps`, `IsMaximalLFSR`, `IsCyclicRunDecomp`, and `IsBalancedBlock`) on genuine
non-trivial objects (`sLFSR16Taps` of degree 16, a 4-run cyclic decomposition of length 7, and a
balanced 4-bit block). -/
theorem main_theorems_nonvacuity :
    IsPrimitiveTaps sLFSR16Taps ∧
      IsMaximalLFSR sLFSR16Taps ∧
      (∃ runs : List BitRun, IsCyclicRunDecomp runs ∧ runs.length = 4) ∧
      ∃ b : Fin 4 → Bool, IsBalancedBlock b := by
  refine ⟨sLFSR16Taps_isPrimitive, sLFSR16Taps_isMaximal, ?_, ?_⟩
  · refine ⟨[⟨false, 1, by omega⟩, ⟨true, 2, by omega⟩, ⟨false, 3, by omega⟩,
      ⟨true, 1, by omega⟩], ?_, rfl⟩
    rw [isCyclicRunDecomp_iff]
    refine ⟨by decide, ?_, ?_⟩
    · intro i hi
      match i with
      | 0 | 1 | 2 => simp
      | _ + 3 => simp at hi; omega
    · intro _; simp
  · refine ⟨fun i ↦ decide (i.val < 2), ?_⟩
    rw [isBalancedBlock_iff]
    decide

end Papers.arxiv_2404_12011
