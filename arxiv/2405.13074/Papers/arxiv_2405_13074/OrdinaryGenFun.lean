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
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ordinary Generating Functions for Generalized Leonardo-Alwyn Hybrid Numbers

This module formalizes the ordinary generating function (OGF) results from Section 2 of
Gamaliel Cerda-Morales, *Introduction to generalized Leonardo-Alwyn hybrid numbers*
(`arXiv:2405.13074v1`), building on `Papers.arxiv_2405_13074.BinetAndCharacter`:

1. **Formal and analytic OGFs (`laH_ogf_powerSeries`, `laH_ogf_hasSum_real`,
   `laH_ogf_hasSum_complex`)**: formal power-series identity over `(HybridNumber R)⟦X⟧` and
   analytic `HasSum` theorems over `HybridNumber ℝ` and `HybridNumber ℂ`.
2. **Leonardo specialization (`laH_leonardo_ogf_powerSeries`, `laH_leonardo_ogf_hasSum`)**:
   formal power series and analytic OGF under the optimal convergence bound
   `|psiOne 1 1 * t| < 1`.
3. **Printed numerator disproof (`erratum_ogf_missing_plus_ne`)**: formal and analytic refutations
   of the juxtaposed multiplicative numerator misprint in Section 2.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2405_13074

open QuaternionAlgebra

/-! ### Ordinary generating function, Leonardo specialization, and erratum disproof -/

section OGF

private theorem coeff_zero_mul_X {R : Type*} [Semiring R] (φ : PowerSeries R) :
    PowerSeries.coeff 0 (φ * PowerSeries.X) = 0 := by
  rw [← PowerSeries.X_mul, PowerSeries.coeff_mul]
  simp [PowerSeries.coeff_X]

private theorem coeff_one_mul_X {R : Type*} [Semiring R] (φ : PowerSeries R) :
    PowerSeries.coeff 1 (φ * PowerSeries.X) = PowerSeries.coeff 0 φ :=
  PowerSeries.coeff_succ_mul_X 0 φ

private theorem coeff_zero_mul_X_sq {R : Type*} [Semiring R] (φ : PowerSeries R) :
    PowerSeries.coeff 0 (φ * PowerSeries.X ^ 2) = 0 := by
  rw [sq, ← mul_assoc, coeff_zero_mul_X]

private theorem coeff_one_mul_X_sq {R : Type*} [Semiring R] (φ : PowerSeries R) :
    PowerSeries.coeff 1 (φ * PowerSeries.X ^ 2) = 0 := by
  rw [sq, ← mul_assoc, coeff_one_mul_X, coeff_zero_mul_X]

private theorem coeff_two_mul_X_sq {R : Type*} [Semiring R] (φ : PowerSeries R) :
    PowerSeries.coeff 2 (φ * PowerSeries.X ^ 2) = PowerSeries.coeff 0 φ := by
  rw [sq, ← mul_assoc, PowerSeries.coeff_succ_mul_X, coeff_one_mul_X]

private theorem coeff_zero_mul_X_cube {R : Type*} [Semiring R] (φ : PowerSeries R) :
    PowerSeries.coeff 0 (φ * PowerSeries.X ^ 3) = 0 := by
  rw [pow_succ, ← mul_assoc, coeff_zero_mul_X]

private theorem coeff_one_mul_X_cube {R : Type*} [Semiring R] (φ : PowerSeries R) :
    PowerSeries.coeff 1 (φ * PowerSeries.X ^ 3) = 0 := by
  rw [pow_succ, ← mul_assoc, coeff_one_mul_X, coeff_zero_mul_X_sq]

private theorem coeff_two_mul_X_cube {R : Type*} [Semiring R] (φ : PowerSeries R) :
    PowerSeries.coeff 2 (φ * PowerSeries.X ^ 3) = 0 := by
  rw [pow_succ, ← mul_assoc, PowerSeries.coeff_succ_mul_X, coeff_one_mul_X_sq]

private theorem coeff_add_two_mul_X_sq {R : Type*} [Semiring R] (φ : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff (n + 2) (φ * PowerSeries.X ^ 2) = PowerSeries.coeff n φ := by
  rw [sq, ← mul_assoc, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_succ_mul_X]

private theorem coeff_add_three_mul_X_sq {R : Type*} [Semiring R] (φ : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff (n + 3) (φ * PowerSeries.X ^ 2) = PowerSeries.coeff (n + 1) φ :=
  coeff_add_two_mul_X_sq φ (n + 1)

private theorem coeff_add_three_mul_X_cube {R : Type*} [Semiring R] (φ : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff (n + 3) (φ * PowerSeries.X ^ 3) = PowerSeries.coeff n φ := by
  rw [pow_succ, ← mul_assoc, PowerSeries.coeff_succ_mul_X, coeff_add_two_mul_X_sq]

/-- Formal ordinary generating function identity in `(HybridNumber R)⟦X⟧` over any commutative
ring `R`. -/
theorem laH_ogf_powerSeries {R : Type*} [CommRing R] (a b p q r : R) :
    PowerSeries.mk (laH a b p q r) *
        (1 - PowerSeries.C (algebraMap R (HybridNumber R) (1 + p)) * PowerSeries.X -
          PowerSeries.C (algebraMap R (HybridNumber R) (q - p)) * PowerSeries.X ^ 2 +
          PowerSeries.C (algebraMap R (HybridNumber R) q) * PowerSeries.X ^ 3) =
      PowerSeries.C (laH a b p q r 0) +
        PowerSeries.C (laH a b p q r 1 - (1 + p) • laH a b p q r 0) * PowerSeries.X +
        PowerSeries.C (laH a b p q r 2 - (1 + p) • laH a b p q r 1 -
          (q - p) • laH a b p q r 0) * PowerSeries.X ^ 2 := by
  set G : PowerSeries (HybridNumber R) := PowerSeries.mk (laH a b p q r)
  set c₁ : HybridNumber R := algebraMap R (HybridNumber R) (1 + p)
  set c₂ : HybridNumber R := algebraMap R (HybridNumber R) (q - p)
  set c₃ : HybridNumber R := algebraMap R (HybridNumber R) q
  have hmul :
      G * (1 - PowerSeries.C c₁ * PowerSeries.X - PowerSeries.C c₂ * PowerSeries.X ^ 2 +
          PowerSeries.C c₃ * PowerSeries.X ^ 3) =
        G - (G * PowerSeries.C c₁) * PowerSeries.X -
          (G * PowerSeries.C c₂) * PowerSeries.X ^ 2 +
          (G * PowerSeries.C c₃) * PowerSeries.X ^ 3 := by
    simp only [mul_add, mul_sub, mul_one, mul_assoc]
  rw [hmul]
  refine PowerSeries.ext fun n ↦ ?_
  match n with
  | 0 =>
    simp only [map_add, map_sub, PowerSeries.coeff_zero_C, coeff_zero_mul_X, coeff_zero_mul_X_sq,
      coeff_zero_mul_X_cube, sub_zero, add_zero, G, PowerSeries.coeff_mk]
  | 1 =>
    simp only [map_add, map_sub, PowerSeries.coeff_succ_C, zero_add,
      PowerSeries.coeff_succ_mul_X, coeff_one_mul_X_sq, coeff_one_mul_X_cube,
      sub_zero, add_zero, PowerSeries.coeff_mul_C, PowerSeries.coeff_zero_C, G,
      PowerSeries.coeff_mk]
    simp only [c₁, HybridNumber.mul_algebraMap_eq_smul]
  | 2 =>
    simp only [map_add, map_sub, PowerSeries.coeff_succ_C, zero_add,
      PowerSeries.coeff_succ_mul_X, coeff_two_mul_X_sq, coeff_two_mul_X_cube, add_zero,
      PowerSeries.coeff_mul_C, PowerSeries.coeff_zero_C, sub_zero, G,
      PowerSeries.coeff_mk]
    simp only [c₁, c₂, HybridNumber.mul_algebraMap_eq_smul]
  | n + 3 =>
    have h3 := laH_add_three a b p q r n
    simp only [map_add, map_sub, PowerSeries.coeff_succ_C, zero_add,
      PowerSeries.coeff_succ_mul_X, coeff_add_three_mul_X_sq, coeff_add_three_mul_X_cube,
      PowerSeries.coeff_mul_C, G, PowerSeries.coeff_mk]
    simp only [c₁, c₂, c₃, HybridNumber.mul_algebraMap_eq_smul]
    rw [h3]
    abel

private theorem one_sub_ogf_denom_factor {R : Type*} [CommRing R] (p q φ ψ t : R)
    (hadd : φ + ψ = p) (hmul : φ * ψ = -q) :
    1 - (1 + p) * t - (q - p) * t ^ 2 + q * t ^ 3 =
      (1 - t) * (1 - φ * t) * (1 - ψ * t) := by
  rw [← hadd, ← neg_eq_iff_eq_neg.mpr hmul]
  ring

private theorem lincomb_three_smul {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {a₁ a₂ b₁ b₂ c₁ c₂ : R} {x y z : M}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    a₁ • x + b₁ • y - c₁ • z = a₂ • x + (b₂ • y - c₂ • z) := by
  rw [ha, hb, hc, add_sub_assoc]

private theorem hasSum_laH_ogf_of_summable {K : Type*} [NontriviallyNormedField K]
    (a b p q r t : K)
    (hs : Summable (fun m : ℕ ↦ (t ^ m) • laH a b p q r m))
    (hden : 1 - (1 + p) * t - (q - p) * t ^ 2 + q * t ^ 3 ≠ 0) :
    HasSum (fun m : ℕ ↦ (t ^ m) • laH a b p q r m)
      ((1 - (1 + p) * t - (q - p) * t ^ 2 + q * t ^ 3)⁻¹ •
        (laH a b p q r 0 + t • (laH a b p q r 1 - (1 + p) • laH a b p q r 0) +
          t ^ 2 • (laH a b p q r 2 - (1 + p) • laH a b p q r 1 -
            (q - p) • laH a b p q r 0))) := by
  set S : HybridNumber K := ∑' m : ℕ, (t ^ m) • laH a b p q r m
  have hS : HasSum (fun m : ℕ ↦ (t ^ m) • laH a b p q r m) S := hs.hasSum
  have h3 : HasSum (fun m : ℕ ↦ (t ^ (m + 3)) • laH a b p q r (m + 3))
      (S - (laH a b p q r 0 + t • laH a b p q r 1 + t ^ 2 • laH a b p q r 2)) := by
    have h := (hasSum_nat_add_iff' 3).mpr hS
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_smul,
      pow_one] at h
    exact h
  have h2 : HasSum (fun m : ℕ ↦ (-((1 + p) * t)) • ((t ^ (m + 2)) • laH a b p q r (m + 2)))
      (-((1 + p) * t) • (S - (laH a b p q r 0 + t • laH a b p q r 1))) := by
    apply HasSum.const_smul
    have h := (hasSum_nat_add_iff' 2).mpr hS
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_smul,
      pow_one] at h
    exact h
  have h1 : HasSum (fun m : ℕ ↦ (-((q - p) * t ^ 2)) • ((t ^ (m + 1)) • laH a b p q r (m + 1)))
      (-((q - p) * t ^ 2) • (S - laH a b p q r 0)) := by
    apply HasSum.const_smul
    have h := (hasSum_nat_add_iff' 1).mpr hS
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_smul] at h
    exact h
  have h0 : HasSum (fun m : ℕ ↦ (q * t ^ 3) • ((t ^ m) • laH a b p q r m))
      ((q * t ^ 3) • S) := hS.const_smul (q * t ^ 3)
  have hzero :
      (fun m : ℕ ↦
        (t ^ (m + 3)) • laH a b p q r (m + 3) +
          (-((1 + p) * t)) • ((t ^ (m + 2)) • laH a b p q r (m + 2)) +
          (-((q - p) * t ^ 2)) • ((t ^ (m + 1)) • laH a b p q r (m + 1)) +
          (q * t ^ 3) • ((t ^ m) • laH a b p q r m)) = fun _ ↦ 0 := by
    funext m
    have hrec := laH_add_three a b p q r m
    have hp1 : (-((1 + p) * t)) • ((t ^ (m + 2)) • laH a b p q r (m + 2)) =
        -(t ^ (m + 3) • ((1 + p) • laH a b p q r (m + 2))) := by
      rw [smul_smul, smul_smul, ← neg_smul]
      congr 1
      ring
    have hp2 : (-((q - p) * t ^ 2)) • ((t ^ (m + 1)) • laH a b p q r (m + 1)) =
        -(t ^ (m + 3) • ((q - p) • laH a b p q r (m + 1))) := by
      rw [smul_smul, smul_smul, ← neg_smul]
      congr 1
      ring
    have hp3 : (q * t ^ 3) • ((t ^ m) • laH a b p q r m) =
        t ^ (m + 3) • (q • laH a b p q r m) := by
      rw [smul_smul, smul_smul]
      congr 1
      ring
    rw [hp1, hp2, hp3, hrec]
    simp only [smul_sub, smul_add]
    abel
  have hcomb := ((h3.add h2).add h1).add h0
  rw [hzero] at hcomb
  have heq0 :
      S - (laH a b p q r 0 + t • laH a b p q r 1 + t ^ 2 • laH a b p q r 2) +
          -((1 + p) * t) • (S - (laH a b p q r 0 + t • laH a b p q r 1)) +
          -((q - p) * t ^ 2) • (S - laH a b p q r 0) +
          (q * t ^ 3) • S = 0 :=
    hcomb.unique hasSum_zero
  have hS_eq :
      (1 - (1 + p) * t - (q - p) * t ^ 2 + q * t ^ 3) • S =
        laH a b p q r 0 + t • (laH a b p q r 1 - (1 + p) • laH a b p q r 0) +
          t ^ 2 • (laH a b p q r 2 - (1 + p) • laH a b p q r 1 -
            (q - p) • laH a b p q r 0) := by
    ext
    · have hc := congrArg HybridNumber.re heq0
      simp only [HybridNumber.sub_re, HybridNumber.add_re, HybridNumber.smul_re,
        HybridNumber.zero_re, smul_eq_mul] at hc ⊢
      linear_combination hc
    · have hc := congrArg HybridNumber.imI heq0
      simp only [HybridNumber.sub_imI, HybridNumber.add_imI, HybridNumber.smul_imI,
        HybridNumber.zero_imI, smul_eq_mul] at hc ⊢
      linear_combination hc
    · have hc := congrArg HybridNumber.imEps heq0
      simp only [HybridNumber.sub_imEps, HybridNumber.add_imEps, HybridNumber.smul_imEps,
        HybridNumber.zero_imEps, smul_eq_mul] at hc ⊢
      linear_combination hc
    · have hc := congrArg HybridNumber.imH heq0
      simp only [HybridNumber.sub_imH, HybridNumber.add_imH, HybridNumber.smul_imH,
        HybridNumber.zero_imH, smul_eq_mul] at hc ⊢
      linear_combination hc
  have hS_val :
      S = (1 - (1 + p) * t - (q - p) * t ^ 2 + q * t ^ 3)⁻¹ •
        (laH a b p q r 0 + t • (laH a b p q r 1 - (1 + p) • laH a b p q r 0) +
          t ^ 2 • (laH a b p q r 2 - (1 + p) • laH a b p q r 1 -
            (q - p) • laH a b p q r 0)) := by
    rw [← hS_eq, smul_smul, inv_mul_cancel₀ hden, one_smul]
  rwa [← hS_val]

/-- Analytic ordinary generating function over `HybridNumber ℝ`. -/
theorem laH_ogf_hasSum_real (a b : ℝ) (p q r : ℤ)
    (hΔ : 0 < (p : ℝ) ^ 2 + 4 * (q : ℝ)) (hρ : 1 - (p : ℝ) - (q : ℝ) ≠ 0) {t : ℝ}
    (ht0 : |t| < 1) (ht1 : |psiOne (p : ℝ) (q : ℝ) * t| < 1)
    (ht2 : |psiTwo (p : ℝ) (q : ℝ) * t| < 1) :
    HasSum (fun m : ℕ ↦ (t ^ m) • laH a b (p : ℝ) (q : ℝ) (r : ℝ) m)
      ((1 - (1 + (p : ℝ)) * t - ((q : ℝ) - (p : ℝ)) * t ^ 2 + (q : ℝ) * t ^ 3)⁻¹ •
        (laH a b (p : ℝ) (q : ℝ) (r : ℝ) 0 +
          t • (laH a b (p : ℝ) (q : ℝ) (r : ℝ) 1 -
            (1 + (p : ℝ)) • laH a b (p : ℝ) (q : ℝ) (r : ℝ) 0) +
          t ^ 2 • (laH a b (p : ℝ) (q : ℝ) (r : ℝ) 2 -
            (1 + (p : ℝ)) • laH a b (p : ℝ) (q : ℝ) (r : ℝ) 1 -
            ((q : ℝ) - (p : ℝ)) • laH a b (p : ℝ) (q : ℝ) (r : ℝ) 0))) := by
  set ψ₁ := psiOne (p : ℝ) (q : ℝ)
  set ψ₂ := psiTwo (p : ℝ) (q : ℝ)
  set ρ := 1 - (p : ℝ) - (q : ℝ)
  set Φ₁ := phiVal a b (p : ℝ) (q : ℝ) (r : ℝ) ψ₁
  set Φ₂ := phiVal a b (p : ℝ) (q : ℝ) (r : ℝ) ψ₂
  have hden : 1 - (1 + (p : ℝ)) * t - ((q : ℝ) - (p : ℝ)) * t ^ 2 + (q : ℝ) * t ^ 3 ≠ 0 := by
    rw [one_sub_ogf_denom_factor (p : ℝ) (q : ℝ) ψ₁ ψ₂ t (psiOne_add_psiTwo _ _)
      (psiOne_mul_psiTwo hΔ.le)]
    have h0 : 1 - t ≠ 0 := sub_ne_zero.mpr (lt_of_le_of_lt (le_abs_self t) ht0).ne'
    have h1 : 1 - ψ₁ * t ≠ 0 :=
      sub_ne_zero.mpr (lt_of_le_of_lt (le_abs_self (ψ₁ * t)) ht1).ne'
    have h2 : 1 - ψ₂ * t ≠ 0 :=
      sub_ne_zero.mpr (lt_of_le_of_lt (le_abs_self (ψ₂ * t)) ht2).ne'
    exact mul_ne_zero (mul_ne_zero h0 h1) h2
  have hs : Summable (fun m : ℕ ↦ (t ^ m) • laH a b (p : ℝ) (q : ℝ) (r : ℝ) m) := by
    have hs0 : Summable (fun m : ℕ ↦ (t ^ m * (ρ⁻¹ * (r : ℝ))) •
        (hybridPsi : HybridNumber ℝ)) :=
      ((summable_geometric_of_abs_lt_one ht0).mul_right (ρ⁻¹ * (r : ℝ))).smul_const _
    have hs1 : Summable (fun m : ℕ ↦ ((ψ₁ * t) ^ m * (ρ⁻¹ * (ψ₁ - ψ₂)⁻¹ * Φ₁)) •
        hybridPsiRoot ψ₁) :=
      ((summable_geometric_of_abs_lt_one ht1).mul_right (ρ⁻¹ * (ψ₁ - ψ₂)⁻¹ * Φ₁)).smul_const _
    have hs2 : Summable (fun m : ℕ ↦ ((ψ₂ * t) ^ m * (ρ⁻¹ * (ψ₁ - ψ₂)⁻¹ * Φ₂)) •
        hybridPsiRoot ψ₂) :=
      ((summable_geometric_of_abs_lt_one ht2).mul_right (ρ⁻¹ * (ψ₁ - ψ₂)⁻¹ * Φ₂)).smul_const _
    have hsum := ((hs0.hasSum.add hs1.hasSum).sub hs2.hasSum).summable
    refine hsum.congr fun m ↦ ?_
    rw [laH_binet_real a b p q r hΔ hρ m]
    simp only [smul_add, smul_sub, smul_smul]
    refine lincomb_three_smul (R := ℝ) (M := HybridNumber ℝ)
      (x := (hybridPsi : HybridNumber ℝ))
      (y := hybridPsiRoot ψ₁) (z := hybridPsiRoot ψ₂) ?_ ?_ ?_
    · ring
    · rw [mul_pow]; ring
    · rw [mul_pow]; ring
  exact hasSum_laH_ogf_of_summable a b (p : ℝ) (q : ℝ) (r : ℝ) t hs hden

/-- Analytic ordinary generating function over `HybridNumber ℂ` via
`HybridNumber.map Complex.ofRealHom`. -/
theorem laH_ogf_hasSum_complex (a b : ℝ) (p q r : ℤ) (ψ₁ ψ₂ : ℂ)
    (hadd : ψ₁ + ψ₂ = (p : ℂ)) (hmul : ψ₁ * ψ₂ = -(q : ℂ))
    (hΔ : (p : ℂ) ^ 2 + 4 * (q : ℂ) ≠ 0) (hρ : 1 - (p : ℂ) - (q : ℂ) ≠ 0) {z : ℂ}
    (hz0 : ‖z‖ < 1) (hz1 : ‖ψ₁ * z‖ < 1) (hz2 : ‖ψ₂ * z‖ < 1) :
    HasSum
      (fun m : ℕ ↦
        (z ^ m) • HybridNumber.map Complex.ofRealHom (laH a b (p : ℝ) (q : ℝ) (r : ℝ) m))
      ((1 - (1 + (p : ℂ)) * z - ((q : ℂ) - (p : ℂ)) * z ^ 2 + (q : ℂ) * z ^ 3)⁻¹ •
        (HybridNumber.map Complex.ofRealHom (laH a b (p : ℝ) (q : ℝ) (r : ℝ) 0) +
          z • (HybridNumber.map Complex.ofRealHom (laH a b (p : ℝ) (q : ℝ) (r : ℝ) 1) -
            (1 + (p : ℂ)) •
              HybridNumber.map Complex.ofRealHom (laH a b (p : ℝ) (q : ℝ) (r : ℝ) 0)) +
          z ^ 2 • (HybridNumber.map Complex.ofRealHom (laH a b (p : ℝ) (q : ℝ) (r : ℝ) 2) -
            (1 + (p : ℂ)) •
              HybridNumber.map Complex.ofRealHom (laH a b (p : ℝ) (q : ℝ) (r : ℝ) 1) -
            ((q : ℂ) - (p : ℂ)) •
              HybridNumber.map Complex.ofRealHom (laH a b (p : ℝ) (q : ℝ) (r : ℝ) 0)))) := by
  have hmap : ∀ m : ℕ,
      HybridNumber.map Complex.ofRealHom (laH a b (p : ℝ) (q : ℝ) (r : ℝ) m) =
        laH (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) m := fun m ↦ by
    simpa [Complex.ofReal_intCast] using
      map_laH Complex.ofRealHom a b (p : ℝ) (q : ℝ) (r : ℝ) m
  simp_rw [hmap]
  set ρ : ℂ := 1 - (p : ℂ) - (q : ℂ)
  set Φ₁ : ℂ := phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₁
  set Φ₂ : ℂ := phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₂
  have hden : 1 - (1 + (p : ℂ)) * z - ((q : ℂ) - (p : ℂ)) * z ^ 2 + (q : ℂ) * z ^ 3 ≠ 0 := by
    rw [one_sub_ogf_denom_factor (p : ℂ) (q : ℂ) ψ₁ ψ₂ z hadd hmul]
    have h0 : 1 - z ≠ 0 := sub_ne_zero.mpr (by intro h; rw [← h, norm_one] at hz0; linarith)
    have h1 : 1 - ψ₁ * z ≠ 0 :=
      sub_ne_zero.mpr (by intro h; rw [← h, norm_one] at hz1; linarith)
    have h2 : 1 - ψ₂ * z ≠ 0 :=
      sub_ne_zero.mpr (by intro h; rw [← h, norm_one] at hz2; linarith)
    exact mul_ne_zero (mul_ne_zero h0 h1) h2
  have hs : Summable (fun m : ℕ ↦ (z ^ m) • laH (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) m) := by
    have hs0 : Summable (fun m : ℕ ↦ (z ^ m * (ρ⁻¹ * (r : ℂ))) •
        (hybridPsi : HybridNumber ℂ)) :=
      ((summable_geometric_of_norm_lt_one hz0).mul_right (ρ⁻¹ * (r : ℂ))).smul_const _
    have hs1 : Summable (fun m : ℕ ↦ ((ψ₁ * z) ^ m * (ρ⁻¹ * (ψ₁ - ψ₂)⁻¹ * Φ₁)) •
        hybridPsiRoot ψ₁) :=
      ((summable_geometric_of_norm_lt_one hz1).mul_right (ρ⁻¹ * (ψ₁ - ψ₂)⁻¹ * Φ₁)).smul_const _
    have hs2 : Summable (fun m : ℕ ↦ ((ψ₂ * z) ^ m * (ρ⁻¹ * (ψ₁ - ψ₂)⁻¹ * Φ₂)) •
        hybridPsiRoot ψ₂) :=
      ((summable_geometric_of_norm_lt_one hz2).mul_right (ρ⁻¹ * (ψ₁ - ψ₂)⁻¹ * Φ₂)).smul_const _
    have hsum := ((hs0.hasSum.add hs1.hasSum).sub hs2.hasSum).summable
    refine hsum.congr fun m ↦ ?_
    have hbin := laH_binet_complex a b p q r ψ₁ ψ₂ hadd hmul hΔ hρ m
    rw [hmap m] at hbin
    rw [hbin]
    simp only [smul_add, smul_sub, smul_smul]
    refine lincomb_three_smul (R := ℂ) (M := HybridNumber ℂ)
      (x := (hybridPsi : HybridNumber ℂ))
      (y := hybridPsiRoot ψ₁) (z := hybridPsiRoot ψ₂) ?_ ?_ ?_
    · ring
    · rw [mul_pow]; ring
    · rw [mul_pow]; ring
  exact hasSum_laH_ogf_of_summable (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) z hs hden

/-- Formal ordinary generating function for the hybrid Leonardo numbers (`a = b = p = q = r = 1`).
-/
theorem laH_leonardo_ogf_powerSeries {R : Type*} [CommRing R] :
    PowerSeries.mk (laH (1 : R) 1 1 1 1) *
        (1 - PowerSeries.C (2 : HybridNumber R) * PowerSeries.X + PowerSeries.X ^ 3) =
      PowerSeries.C ((1 : HybridNumber R) + HybridNumber.I + (3 : R) • HybridNumber.eps +
          (5 : R) • HybridNumber.H) -
        PowerSeries.C ((1 : HybridNumber R) - HybridNumber.I + HybridNumber.eps +
            HybridNumber.H) * PowerSeries.X +
        PowerSeries.C ((1 : HybridNumber R) - HybridNumber.I - HybridNumber.eps -
            (3 : R) • HybridNumber.H) * PowerSeries.X ^ 2 := by
  have h := laH_ogf_powerSeries (1 : R) 1 1 1 1
  have hd :
      (1 - PowerSeries.C (algebraMap R (HybridNumber R) (1 + 1)) * PowerSeries.X -
          PowerSeries.C (algebraMap R (HybridNumber R) (1 - 1)) * PowerSeries.X ^ 2 +
          PowerSeries.C (algebraMap R (HybridNumber R) 1) * PowerSeries.X ^ 3) =
        1 - PowerSeries.C (2 : HybridNumber R) * PowerSeries.X + PowerSeries.X ^ 3 := by
    have h2 : algebraMap R (HybridNumber R) (1 + 1) = 2 := by
      rw [map_add, map_one, one_add_one_eq_two]
    have h0 : algebraMap R (HybridNumber R) (1 - 1) = 0 := by rw [sub_self, map_zero]
    have h1 : algebraMap R (HybridNumber R) 1 = 1 := map_one _
    rw [h2, h0, h1]
    simp
  have hc0 : laH (1 : R) 1 1 1 1 0 =
      (1 : HybridNumber R) + HybridNumber.I + (3 : R) • HybridNumber.eps +
        (5 : R) • HybridNumber.H := by
    rw [laH_zero_eq]; ext <;> simp <;> norm_num
  have hc1 : laH (1 : R) 1 1 1 1 1 - (1 + (1 : R)) • laH (1 : R) 1 1 1 1 0 =
      -((1 : HybridNumber R) - HybridNumber.I + HybridNumber.eps + HybridNumber.H) := by
    rw [laH_one_eq, laH_zero_eq]; ext <;> simp <;> norm_num
  have hc2 : laH (1 : R) 1 1 1 1 2 - (1 + (1 : R)) • laH (1 : R) 1 1 1 1 1 -
      (1 - (1 : R)) • laH (1 : R) 1 1 1 1 0 =
      (1 : HybridNumber R) - HybridNumber.I - HybridNumber.eps - (3 : R) • HybridNumber.H := by
    rw [laH_add_two, laH_one_eq, laH_zero_eq]; ext <;> simp <;> norm_num
  rw [hd, hc2, hc1, hc0, map_neg, neg_mul] at h
  simpa [sub_eq_add_neg, add_assoc] using h

/-- Analytic ordinary generating function for the hybrid Leonardo numbers
(`a = b = p = q = r = 1`) under the optimal convergence bound `|psiOne 1 1 * t| < 1`. -/
theorem laH_leonardo_ogf_hasSum {t : ℝ} (ht : |psiOne 1 1 * t| < 1) :
    HasSum (fun m : ℕ ↦ (t ^ m) • laH (1 : ℝ) 1 1 1 1 m)
      ((1 - 2 * t + t ^ 3)⁻¹ •
        (((1 : HybridNumber ℝ) + HybridNumber.I + (3 : ℝ) • HybridNumber.eps +
            (5 : ℝ) • HybridNumber.H) -
          t • ((1 : HybridNumber ℝ) - HybridNumber.I + HybridNumber.eps + HybridNumber.H) +
          t ^ 2 • ((1 : HybridNumber ℝ) - HybridNumber.I - HybridNumber.eps -
            (3 : ℝ) • HybridNumber.H))) := by
  have hsqrt_gt : (1 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hψ₁ : 1 < psiOne 1 1 := by
    rw [psiOne_leonardo]; linarith
  have hψ₂_le : |psiTwo 1 1| ≤ psiOne 1 1 := by
    rw [psiOne_leonardo, psiTwo_leonardo]
    rw [abs_of_nonpos (by linarith)]
    linarith
  have ht0 : |t| < 1 := by
    by_cases ht_zero : t = 0
    · subst ht_zero; simp
    · have habs : |t| < |psiOne 1 1 * t| := by
        rw [abs_mul, abs_of_pos (zero_lt_one.trans hψ₁)]
        exact lt_mul_of_one_lt_left (abs_pos.mpr ht_zero) hψ₁
      exact habs.trans ht
  have ht2 : |psiTwo 1 1 * t| < 1 := by
    rw [abs_mul]
    calc
      |psiTwo 1 1| * |t| ≤ psiOne 1 1 * |t| := mul_le_mul_of_nonneg_right hψ₂_le (abs_nonneg t)
      _ = |psiOne 1 1 * t| := by rw [abs_mul, abs_of_pos (zero_lt_one.trans hψ₁)]
      _ < 1 := ht
  have hmain := laH_ogf_hasSum_real (1 : ℝ) 1 1 1 1 (by norm_num) (by norm_num) ht0
    (by simpa using ht) (by simpa using ht2)
  simp only [Int.cast_one] at hmain
  have hc0 : laH (1 : ℝ) 1 1 1 1 0 =
      (1 : HybridNumber ℝ) + HybridNumber.I + (3 : ℝ) • HybridNumber.eps +
        (5 : ℝ) • HybridNumber.H := by
    rw [laH_zero_eq]; ext <;> simp <;> norm_num
  have hc1 : laH (1 : ℝ) 1 1 1 1 1 - (1 + (1 : ℝ)) • laH (1 : ℝ) 1 1 1 1 0 =
      -((1 : HybridNumber ℝ) - HybridNumber.I + HybridNumber.eps + HybridNumber.H) := by
    rw [laH_one_eq, laH_zero_eq]; ext <;> simp <;> norm_num
  have hc2 : laH (1 : ℝ) 1 1 1 1 2 - (1 + (1 : ℝ)) • laH (1 : ℝ) 1 1 1 1 1 -
      ((1 : ℝ) - 1) • laH (1 : ℝ) 1 1 1 1 0 =
      (1 : HybridNumber ℝ) - HybridNumber.I - HybridNumber.eps - (3 : ℝ) • HybridNumber.H := by
    rw [laH_add_two, laH_one_eq, laH_zero_eq]; ext <;> simp <;> norm_num
  rw [hc2, hc1, hc0, smul_neg, ← sub_eq_add_neg] at hmain
  have hden_eq : (1 - (1 + (1 : ℝ)) * t - ((1 : ℝ) - 1) * t ^ 2 + 1 * t ^ 3) =
      1 - 2 * t + t ^ 3 := by ring
  rwa [hden_eq] at hmain

/-- Disproof of the juxtaposed multiplicative numerator typo in Section 2 (where a missing `+`
multiplies the linear and quadratic terms): for `a = b = p = q = r = 1`, the true polynomial
numerator has nonzero `t^1` coefficient whereas the juxtaposed expression vanishes at `t^1`, and at
`t = 1/2` the juxtaposed quotient fails to be the sum of the series. -/
theorem erratum_ogf_missing_plus_ne :
    let G : PowerSeries (HybridNumber ℝ) := PowerSeries.mk (laH 1 1 1 1 1)
    let D : PowerSeries (HybridNumber ℝ) :=
      1 - PowerSeries.C (2 : HybridNumber ℝ) * PowerSeries.X + PowerSeries.X ^ 3
    let N_juxt : PowerSeries (HybridNumber ℝ) :=
      (PowerSeries.C (laH (1 : ℝ) 1 1 1 1 0) +
          PowerSeries.C (laH (1 : ℝ) 1 1 1 1 1 - (1 + 1 : ℝ) • laH 1 1 1 1 1 0) *
            PowerSeries.X) *
        (PowerSeries.C (laH (1 : ℝ) 1 1 1 1 2 - (1 + 1 : ℝ) • laH 1 1 1 1 1 1 -
            ((1 : ℝ) - 1) • laH 1 1 1 1 1 0) * PowerSeries.X ^ 2)
    PowerSeries.coeff 1 (G * D) ≠ PowerSeries.coeff 1 N_juxt ∧
      ¬ HasSum (fun m : ℕ ↦ ((1 / 2 : ℝ) ^ m) • laH (1 : ℝ) 1 1 1 1 m)
        ((1 - (2 : ℝ) * (1 / 2) + (1 / 2 : ℝ) ^ 3)⁻¹ •
          ((laH (1 : ℝ) 1 1 1 1 0 +
              (1 / 2 : ℝ) • (laH (1 : ℝ) 1 1 1 1 1 - (1 + 1 : ℝ) • laH 1 1 1 1 1 0)) *
            (((1 / 2 : ℝ) ^ 2) • (laH (1 : ℝ) 1 1 1 1 2 - (1 + 1 : ℝ) • laH 1 1 1 1 1 1 -
              ((1 : ℝ) - 1) • laH 1 1 1 1 1 0)))) := by
  intro G D N_juxt
  constructor
  · intro heq
    have hps := laH_leonardo_ogf_powerSeries (R := ℝ)
    change G * D = _ at hps
    have h1 := congrArg (PowerSeries.coeff 1) hps
    rw [heq] at h1
    have hN : PowerSeries.coeff 1 N_juxt = 0 := by
      dsimp [N_juxt]
      rw [← mul_assoc, coeff_one_mul_X_sq]
    rw [hN] at h1
    have hre := congrArg HybridNumber.re h1
    simp only [map_add, map_sub, PowerSeries.coeff_succ_C, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_zero_C, coeff_one_mul_X_sq, add_zero, sub_zero,
      HybridNumber.zero_re, HybridNumber.add_re, HybridNumber.sub_re, HybridNumber.one_re,
      HybridNumber.I_re, HybridNumber.eps_re, HybridNumber.H_re] at hre
    norm_num at hre
  · intro hbad
    have hsqrt_lt : Real.sqrt 5 < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hht : |psiOne 1 1 * (1 / 2 : ℝ)| < 1 := by
      rw [psiOne_leonardo, abs_of_pos (by positivity)]
      linarith
    have hgood := laH_leonardo_ogf_hasSum hht
    have heq := hgood.unique hbad
    have hre := congrArg HybridNumber.re heq
    have hc0 : laH (1 : ℝ) 1 1 1 1 0 = ⟨1, 1, 3, 5⟩ := by
      rw [laH_zero_eq]; ext <;> simp <;> norm_num
    have hc1 : laH (1 : ℝ) 1 1 1 1 1 = ⟨1, 3, 5, 9⟩ := by
      rw [laH_one_eq]; ext <;> simp <;> norm_num
    have hc2 : laH (1 : ℝ) 1 1 1 1 2 = ⟨3, 5, 9, 15⟩ := by
      rw [laH_add_two, hc1, hc0]; ext <;> simp <;> norm_num
    rw [hc0, hc1, hc2] at hre
    simp only [HybridNumber.smul_re, HybridNumber.sub_re, HybridNumber.add_re,
      HybridNumber.one_re, HybridNumber.I_re, HybridNumber.eps_re, HybridNumber.H_re,
      HybridNumber.mul_re, HybridNumber.add_imI, HybridNumber.sub_imI, HybridNumber.smul_imI,
      HybridNumber.add_imEps, HybridNumber.sub_imEps, HybridNumber.smul_imEps,
      HybridNumber.add_imH, HybridNumber.sub_imH, HybridNumber.smul_imH, smul_eq_mul] at hre
    norm_num at hre

end OGF

end Papers.arxiv_2405_13074
