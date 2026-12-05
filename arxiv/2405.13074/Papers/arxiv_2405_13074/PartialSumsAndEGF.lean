module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gamaliel Cerda-Morales, "Introduction to
   generalized Leonardo-Alwyn hybrid numbers", arXiv:2405.13074 (v1),
   https://arxiv.org/abs/2405.13074v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13074.BinetAndCharacter
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Exp

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Partial Sums and Exponential Generating Functions for Leonardo-Alwyn Hybrid Numbers

This module formalizes the partial summation identities and exponential generating functions (EGFs)
from Section 2 of Gamaliel Cerda-Morales, *Introduction to generalized Leonardo-Alwyn hybrid
numbers* (`arXiv:2405.13074v1`), building on `Papers.arxiv_2405_13074.BinetAndCharacter`:

1. **Partial sums (`PartialSums`)**: disproof of the printed partial-sum formula
   (`erratum_partial_sum_printed_ne`), division-free `[CommRing R]` summation identity
   (`one_sub_smul_sum_laH`), sharp field repair (`sum_laH_range_succ`), and the hybrid Leonardo
   summation formula (`sum_laH_leonardo_range_succ`).
2. **Exponential generating functions (`EGF`)**: formal power-series identity
   (`laH_egf_powerSeries`), global analytic `HasSum` theorems over `ℝ` and `ℂ`
   (`laH_egf_hasSum_real`, `laH_egf_hasSum_complex`), and disproof of the repeated-root misprint
   `e^{ψ₁ t}` in the second term (`erratum_egf_printed_ne`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2405_13074

open QuaternionAlgebra

/-! ### 1. Partial summation theorem, erratum disproof, and Leonardo remark -/

section PartialSums

/-- Disproof of the printed partial-sum formula at `a = b = p = q = r = 1`, `m = 0`: the LHS is
`Laℋ_0^{(1)} = ⟨1, 1, 3, 5⟩`, whereas the printed RHS yields `⟨-5, -5, -9, -13⟩`. -/
theorem erratum_partial_sum_printed_ne :
    let ρ : ℝ := 1 - 1 - 1
    ∑ j ∈ Finset.range 1, laH (1 : ℝ) 1 1 1 1 j ≠
      ρ⁻¹ • ((1 : ℝ) • (hybridPsi : HybridNumber ℝ) *
          algebraMap ℝ (HybridNumber ℝ) ((0 : ℝ) + 2 * 1 + 1)) +
        (1 - (1 : ℝ)) • laH 1 1 1 1 1 0 + laH 1 1 1 1 1 1 -
        laH 1 1 1 1 1 1 - ((1 : ℝ) + 1) • laH 1 1 1 1 1 0 := by
  intro ρ heq
  have hre := congrArg HybridNumber.re heq
  have h0 : laH (1 : ℝ) 1 1 1 1 0 = ⟨1, 1, 3, 5⟩ := by
    rw [laH_zero_eq]; ext <;> simp <;> norm_num
  simp only [Finset.sum_range_one, h0, ρ] at hre
  simp only [HybridNumber.add_re, HybridNumber.sub_re, HybridNumber.smul_re, HybridNumber.mul_re,
    re_hybridPsi, HybridNumber.algebraMap_re, HybridNumber.algebraMap_imI,
    HybridNumber.algebraMap_imEps, HybridNumber.algebraMap_imH, smul_eq_mul] at hre
  norm_num at hre

/-- Division-free partial-sum identity over any commutative ring `R`:
`(1 - p - q) • ∑ j ∈ Finset.range (m + 1), Laℋ_j^{(r)}`. -/
theorem one_sub_smul_sum_laH {R : Type*} [CommRing R] (a b p q r : R) (m : ℕ) :
    (1 - p - q) • ∑ j ∈ Finset.range (m + 1), laH a b p q r j =
      (m : R) • (r • (hybridPsi : HybridNumber R)) + (1 - p) • laH a b p q r 0 +
        laH a b p q r 1 - laH a b p q r (m + 1) - q • laH a b p q r m := by
  induction m with
  | zero =>
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_smul, zero_add, add_sub_cancel_right]
    rw [sub_smul, sub_smul, one_smul]
  | succ m ih =>
    rw [Finset.sum_range_succ, smul_add, ih]
    have hrec := laH_add_two a b p q r m
    ext <;> simp only [HybridNumber.add_re, HybridNumber.add_imI, HybridNumber.add_imEps,
      HybridNumber.add_imH, HybridNumber.sub_re, HybridNumber.sub_imI, HybridNumber.sub_imEps,
      HybridNumber.sub_imH, HybridNumber.smul_re, HybridNumber.smul_imI, HybridNumber.smul_imEps,
      HybridNumber.smul_imH, Nat.cast_add, Nat.cast_one, smul_eq_mul]
    · have hc := congrArg HybridNumber.re hrec
      simp only [HybridNumber.add_re, HybridNumber.smul_re, smul_eq_mul] at hc
      linear_combination hc
    · have hc := congrArg HybridNumber.imI hrec
      simp only [HybridNumber.add_imI, HybridNumber.smul_imI, smul_eq_mul] at hc
      linear_combination hc
    · have hc := congrArg HybridNumber.imEps hrec
      simp only [HybridNumber.add_imEps, HybridNumber.smul_imEps, smul_eq_mul] at hc
      linear_combination hc
    · have hc := congrArg HybridNumber.imH hrec
      simp only [HybridNumber.add_imH, HybridNumber.smul_imH, smul_eq_mul] at hc
      linear_combination hc

/-- Sharp partial-sum formula over any field `K` with `1 - p - q ≠ 0`. -/
theorem sum_laH_range_succ {K : Type*} [Field K] (a b p q r : K)
    (hρ : 1 - p - q ≠ 0) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), laH a b p q r j =
      (1 - p - q)⁻¹ •
        ((m : K) • (r • (hybridPsi : HybridNumber K)) + (1 - p) • laH a b p q r 0 +
          laH a b p q r 1 - laH a b p q r (m + 1) - q • laH a b p q r m) := by
  rw [← one_sub_smul_sum_laH, smul_smul, inv_mul_cancel₀ hρ, one_smul]

/-- Summation formula for the hybrid Leonardo numbers (`a = b = p = q = r = 1`). -/
theorem sum_laH_leonardo_range_succ (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), laH (1 : ℝ) 1 1 1 1 j =
      laH 1 1 1 1 1 (n + 2) - ((n : ℝ) + 2) • (hybridPsi : HybridNumber ℝ) -
        (2 • HybridNumber.I + 4 • HybridNumber.eps + 8 • HybridNumber.H) := by
  have hs := sum_laH_range_succ (1 : ℝ) 1 1 1 1 (by norm_num) n
  have hrec := laH_add_two (1 : ℝ) 1 1 1 1 n
  have h1 : laH (1 : ℝ) 1 1 1 1 1 =
      (hybridPsi : HybridNumber ℝ) +
        (2 • HybridNumber.I + 4 • HybridNumber.eps + 8 • HybridNumber.H) := by
    rw [laH_one_eq]
    ext <;> simp [-Nat.cast_ofNat] <;> norm_num
  rw [hs]
  have hinv : (1 - (1 : ℝ) - 1)⁻¹ = -1 := by norm_num
  rw [hinv, h1]
  ext <;> simp only [HybridNumber.add_re, HybridNumber.add_imI, HybridNumber.add_imEps,
    HybridNumber.add_imH, HybridNumber.sub_re, HybridNumber.sub_imI, HybridNumber.sub_imEps,
    HybridNumber.sub_imH, HybridNumber.smul_re, HybridNumber.smul_imI, HybridNumber.smul_imEps,
    HybridNumber.smul_imH, HybridNumber.mul_re, HybridNumber.mul_imI, HybridNumber.mul_imEps,
    HybridNumber.mul_imH, HybridNumber.I_re, HybridNumber.I_imI, HybridNumber.I_imEps,
    HybridNumber.I_imH, HybridNumber.eps_re, HybridNumber.eps_imI, HybridNumber.eps_imEps,
    HybridNumber.eps_imH, HybridNumber.H_re, HybridNumber.H_imI, HybridNumber.H_imEps,
    HybridNumber.H_imH, HybridNumber.natCast_re, HybridNumber.natCast_imI,
    HybridNumber.natCast_imEps, HybridNumber.natCast_imH, re_hybridPsi, imI_hybridPsi,
    imEps_hybridPsi, imH_hybridPsi, smul_eq_mul, nsmul_eq_mul]
  · have hc := congrArg HybridNumber.re hrec
    simp only [HybridNumber.add_re, HybridNumber.smul_re, re_hybridPsi, smul_eq_mul] at hc
    linarith
  · have hc := congrArg HybridNumber.imI hrec
    simp only [HybridNumber.add_imI, HybridNumber.smul_imI, imI_hybridPsi, smul_eq_mul] at hc
    linarith
  · have hc := congrArg HybridNumber.imEps hrec
    simp only [HybridNumber.add_imEps, HybridNumber.smul_imEps, imEps_hybridPsi,
      smul_eq_mul] at hc
    linarith
  · have hc := congrArg HybridNumber.imH hrec
    simp only [HybridNumber.add_imH, HybridNumber.smul_imH, imH_hybridPsi, smul_eq_mul] at hc
    linarith

end PartialSums

/-! ### 2. Exponential generating function and erratum disproof -/

section EGF

private theorem lincomb_three_smul_eq {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {a₁ a₂ b₁ b₂ c₁ c₂ : R} {x y z : M}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    a₁ • x + (b₁ • y - c₁ • z) = a₂ • x + (b₂ • y - c₂ • z) := by
  rw [ha, hb, hc]

/-- Formal exponential generating function in `(HybridNumber ℝ)⟦X⟧` under `p^2 + 4 q > 0` and
`1 - p - q ≠ 0`. -/
theorem laH_egf_powerSeries (a b : ℝ) (p q r : ℤ)
    (hΔ : 0 < (p : ℝ) ^ 2 + 4 * (q : ℝ)) (hρ : 1 - (p : ℝ) - (q : ℝ) ≠ 0) :
    PowerSeries.mk (fun m ↦ (m.factorial : ℝ)⁻¹ • laH a b (p : ℝ) (q : ℝ) (r : ℝ) m) =
      PowerSeries.C (algebraMap ℝ (HybridNumber ℝ) (1 - (p : ℝ) - (q : ℝ))⁻¹) *
        (PowerSeries.C ((r : ℝ) • (hybridPsi : HybridNumber ℝ)) *
            PowerSeries.map (algebraMap ℝ (HybridNumber ℝ)) (PowerSeries.exp ℝ) +
          PowerSeries.C
              (algebraMap ℝ (HybridNumber ℝ)
                (psiOne (p : ℝ) (q : ℝ) - psiTwo (p : ℝ) (q : ℝ))⁻¹) *
            (PowerSeries.C
                (phiVal a b (p : ℝ) (q : ℝ) (r : ℝ) (psiOne (p : ℝ) (q : ℝ)) •
                  hybridPsiRoot (psiOne (p : ℝ) (q : ℝ))) *
                PowerSeries.map (algebraMap ℝ (HybridNumber ℝ))
                  (PowerSeries.rescale (psiOne (p : ℝ) (q : ℝ)) (PowerSeries.exp ℝ)) -
              PowerSeries.C
                (phiVal a b (p : ℝ) (q : ℝ) (r : ℝ) (psiTwo (p : ℝ) (q : ℝ)) •
                  hybridPsiRoot (psiTwo (p : ℝ) (q : ℝ))) *
                PowerSeries.map (algebraMap ℝ (HybridNumber ℝ))
                  (PowerSeries.rescale (psiTwo (p : ℝ) (q : ℝ)) (PowerSeries.exp ℝ)))) := by
  refine PowerSeries.ext fun m ↦ ?_
  simp only [PowerSeries.coeff_mk, map_add, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    HybridNumber.mul_algebraMap_eq_smul, HybridNumber.algebraMap_mul_eq_smul,
    one_div, map_inv₀, map_natCast]
  rw [laH_binet_real a b p q r hΔ hρ m]
  simp only [smul_add, smul_sub, smul_smul]
  refine lincomb_three_smul_eq ?_ ?_ ?_ <;> ring

private theorem real_hasSum_pow_div_factorial (x : ℝ) :
    HasSum (fun m : ℕ ↦ x ^ m / (m.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private theorem complex_hasSum_pow_div_factorial (z : ℂ) :
    HasSum (fun m : ℕ ↦ z ^ m / (m.factorial : ℂ)) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp z

/-- Analytic exponential generating function over `HybridNumber ℝ` for all `t : ℝ` (repairing
the `e^{ψ₁ t}` misprint in the second term to `e^{ψ₂ t}`). -/
theorem laH_egf_hasSum_real (a b : ℝ) (p q r : ℤ)
    (hΔ : 0 < (p : ℝ) ^ 2 + 4 * (q : ℝ)) (hρ : 1 - (p : ℝ) - (q : ℝ) ≠ 0) (t : ℝ) :
    HasSum
      (fun m : ℕ ↦ (t ^ m / (m.factorial : ℝ)) • laH a b (p : ℝ) (q : ℝ) (r : ℝ) m)
      ((1 - (p : ℝ) - (q : ℝ))⁻¹ •
        (((r : ℝ) * Real.exp t) • (hybridPsi : HybridNumber ℝ) +
          (psiOne (p : ℝ) (q : ℝ) - psiTwo (p : ℝ) (q : ℝ))⁻¹ •
            ((phiVal a b (p : ℝ) (q : ℝ) (r : ℝ) (psiOne (p : ℝ) (q : ℝ)) *
                Real.exp (psiOne (p : ℝ) (q : ℝ) * t)) •
                hybridPsiRoot (psiOne (p : ℝ) (q : ℝ)) -
              (phiVal a b (p : ℝ) (q : ℝ) (r : ℝ) (psiTwo (p : ℝ) (q : ℝ)) *
                Real.exp (psiTwo (p : ℝ) (q : ℝ) * t)) •
                hybridPsiRoot (psiTwo (p : ℝ) (q : ℝ))))) := by
  set ψ₁ := psiOne (p : ℝ) (q : ℝ)
  set ψ₂ := psiTwo (p : ℝ) (q : ℝ)
  set ρ := 1 - (p : ℝ) - (q : ℝ)
  set Φ₁ := phiVal a b (p : ℝ) (q : ℝ) (r : ℝ) ψ₁
  set Φ₂ := phiVal a b (p : ℝ) (q : ℝ) (r : ℝ) ψ₂
  have h0 : HasSum
      (fun m : ℕ ↦ ((t ^ m / (m.factorial : ℝ)) * (r : ℝ)) • (hybridPsi : HybridNumber ℝ))
      (((r : ℝ) * Real.exp t) • (hybridPsi : HybridNumber ℝ)) := by
    have hs := ((real_hasSum_pow_div_factorial t).mul_right (r : ℝ)).smul_const
      (hybridPsi : HybridNumber ℝ)
    rwa [mul_comm (Real.exp t) (r : ℝ)] at hs
  have h1 : HasSum
      (fun m : ℕ ↦ (((ψ₁ * t) ^ m / (m.factorial : ℝ)) * Φ₁) • hybridPsiRoot ψ₁)
      ((Φ₁ * Real.exp (ψ₁ * t)) • hybridPsiRoot ψ₁) := by
    have hs := ((real_hasSum_pow_div_factorial (ψ₁ * t)).mul_right Φ₁).smul_const
      (hybridPsiRoot ψ₁)
    rwa [mul_comm (Real.exp (ψ₁ * t)) Φ₁] at hs
  have h2 : HasSum
      (fun m : ℕ ↦ (((ψ₂ * t) ^ m / (m.factorial : ℝ)) * Φ₂) • hybridPsiRoot ψ₂)
      ((Φ₂ * Real.exp (ψ₂ * t)) • hybridPsiRoot ψ₂) := by
    have hs := ((real_hasSum_pow_div_factorial (ψ₂ * t)).mul_right Φ₂).smul_const
      (hybridPsiRoot ψ₂)
    rwa [mul_comm (Real.exp (ψ₂ * t)) Φ₂] at hs
  have hcomb := (h0.add ((h1.sub h2).const_smul (ψ₁ - ψ₂)⁻¹)).const_smul ρ⁻¹
  refine hcomb.congr_fun fun m ↦ ?_
  rw [laH_binet_real a b p q r hΔ hρ m]
  simp only [smul_add, smul_sub, smul_smul]
  refine lincomb_three_smul_eq ?_ ?_ ?_
  · ring
  · rw [mul_pow]; ring
  · rw [mul_pow]; ring

/-- Analytic exponential generating function over `HybridNumber ℂ` for all `z : ℂ` via
`HybridNumber.map Complex.ofRealHom`. -/
theorem laH_egf_hasSum_complex (a b : ℝ) (p q r : ℤ) (ψ₁ ψ₂ : ℂ)
    (hadd : ψ₁ + ψ₂ = (p : ℂ)) (hmul : ψ₁ * ψ₂ = -(q : ℂ))
    (hΔ : (p : ℂ) ^ 2 + 4 * (q : ℂ) ≠ 0) (hρ : 1 - (p : ℂ) - (q : ℂ) ≠ 0) (z : ℂ) :
    HasSum
      (fun m : ℕ ↦ (z ^ m / (m.factorial : ℂ)) •
        HybridNumber.map Complex.ofRealHom (laH a b (p : ℝ) (q : ℝ) (r : ℝ) m))
      ((1 - (p : ℂ) - (q : ℂ))⁻¹ •
        (((r : ℂ) * Complex.exp z) • (hybridPsi : HybridNumber ℂ) +
          (ψ₁ - ψ₂)⁻¹ •
            ((phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₁ * Complex.exp (ψ₁ * z)) •
                hybridPsiRoot ψ₁ -
              (phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₂ * Complex.exp (ψ₂ * z)) •
                hybridPsiRoot ψ₂))) := by
  set ρ : ℂ := 1 - (p : ℂ) - (q : ℂ)
  set Φ₁ : ℂ := phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₁
  set Φ₂ : ℂ := phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₂
  have h0 : HasSum
      (fun m : ℕ ↦ ((z ^ m / (m.factorial : ℂ)) * (r : ℂ)) • (hybridPsi : HybridNumber ℂ))
      (((r : ℂ) * Complex.exp z) • (hybridPsi : HybridNumber ℂ)) := by
    have hs := ((complex_hasSum_pow_div_factorial z).mul_right (r : ℂ)).smul_const
      (hybridPsi : HybridNumber ℂ)
    rwa [mul_comm (Complex.exp z) (r : ℂ)] at hs
  have h1 : HasSum
      (fun m : ℕ ↦ (((ψ₁ * z) ^ m / (m.factorial : ℂ)) * Φ₁) • hybridPsiRoot ψ₁)
      ((Φ₁ * Complex.exp (ψ₁ * z)) • hybridPsiRoot ψ₁) := by
    have hs := ((complex_hasSum_pow_div_factorial (ψ₁ * z)).mul_right Φ₁).smul_const
      (hybridPsiRoot ψ₁)
    rwa [mul_comm (Complex.exp (ψ₁ * z)) Φ₁] at hs
  have h2 : HasSum
      (fun m : ℕ ↦ (((ψ₂ * z) ^ m / (m.factorial : ℂ)) * Φ₂) • hybridPsiRoot ψ₂)
      ((Φ₂ * Complex.exp (ψ₂ * z)) • hybridPsiRoot ψ₂) := by
    have hs := ((complex_hasSum_pow_div_factorial (ψ₂ * z)).mul_right Φ₂).smul_const
      (hybridPsiRoot ψ₂)
    rwa [mul_comm (Complex.exp (ψ₂ * z)) Φ₂] at hs
  have hcomb := (h0.add ((h1.sub h2).const_smul (ψ₁ - ψ₂)⁻¹)).const_smul ρ⁻¹
  refine hcomb.congr_fun fun m ↦ ?_
  rw [laH_binet_complex a b p q r ψ₁ ψ₂ hadd hmul hΔ hρ m]
  simp only [smul_add, smul_sub, smul_smul]
  refine lincomb_three_smul_eq ?_ ?_ ?_
  · ring
  · rw [mul_pow]; ring
  · rw [mul_pow]; ring

/-- Disproof of the printed exponential generating function in Section 2 (which repeats `e^{ψ₁ t}`
in the second term instead of `e^{ψ₂ t}`): for `a = b = p = q = r = 1` at `t = 1`, the printed
expression does not equal the sum of the exponential generating series. -/
theorem erratum_egf_printed_ne :
    ¬ HasSum (fun m : ℕ ↦ ((1 : ℝ) ^ m / (m.factorial : ℝ)) • laH (1 : ℝ) 1 1 1 1 m)
      ((1 - (1 : ℝ) - 1)⁻¹ •
        (((1 : ℝ) * Real.exp 1) • (hybridPsi : HybridNumber ℝ) +
          (psiOne 1 1 - psiTwo 1 1)⁻¹ •
            ((phiVal (1 : ℝ) 1 1 1 1 (psiOne 1 1) * Real.exp (psiOne 1 1 * 1)) •
                hybridPsiRoot (psiOne 1 1) -
              (phiVal (1 : ℝ) 1 1 1 1 (psiTwo 1 1) * Real.exp (psiOne 1 1 * 1)) •
                hybridPsiRoot (psiTwo 1 1)))) := by
  intro hbad
  have hgood := laH_egf_hasSum_real (1 : ℝ) 1 1 1 1 (by norm_num) (by norm_num) 1
  simp only [Int.cast_one] at hgood
  have heq := hgood.unique hbad
  have hre := congrArg HybridNumber.re heq
  simp only [HybridNumber.smul_re, HybridNumber.add_re, HybridNumber.sub_re, re_hybridPsi,
    re_hybridPsiRoot, phiVal_leonardo_one, phiVal_leonardo_two, smul_eq_mul, mul_one] at hre
  have hψ₂_lt : psiTwo 1 1 < psiOne 1 1 := by
    rw [psiOne_leonardo, psiTwo_leonardo]
    have hpos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hψ₂_ne : psiTwo 1 1 ≠ 0 := by
    rw [psiTwo_leonardo]
    have hgt : (1 : ℝ) < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hexp_ne : Real.exp (psiTwo 1 1) ≠ Real.exp (psiOne 1 1) :=
    (Real.exp_lt_exp.mpr hψ₂_lt).ne
  have hdiff_ne : psiOne 1 1 - psiTwo 1 1 ≠ 0 := (sub_pos.mpr hψ₂_lt).ne'
  have hinv_ne : (1 - (1 : ℝ) - 1)⁻¹ ≠ 0 := by norm_num
  have hmul_zero : (1 - (1 : ℝ) - 1)⁻¹ * ((psiOne 1 1 - psiTwo 1 1)⁻¹ *
      (2 * psiTwo 1 1 * (Real.exp (psiTwo 1 1) - Real.exp (psiOne 1 1)))) = 0 := by
    linear_combination hre
  rcases mul_eq_zero.mp hmul_zero with h | h
  · exact hinv_ne h
  · rcases mul_eq_zero.mp h with h | h
    · exact inv_ne_zero hdiff_ne h
    · rcases mul_eq_zero.mp h with h | h
      · exact hψ₂_ne (by linarith)
      · exact hexp_ne (sub_eq_zero.mp h)

end EGF

end Papers.arxiv_2405_13074
