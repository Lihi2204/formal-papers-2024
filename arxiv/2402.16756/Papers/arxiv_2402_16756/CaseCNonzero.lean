module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Daniels, Nghiem V. Nguyen, "Exact
   Jacobi elliptic solutions of the $abcd$-system", arXiv:2402.16756,
   https://arxiv.org/abs/2402.16756. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16756.PolynomialReduction

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Exact Jacobi Elliptic Solutions for $c \ne 0$ and Semi-Trivial Solutions

This module formalizes the exact cnoidal wave solutions of the Boussinesq $abcd$-system in the
case $c \ne 0$, the semi-trivial solution family at $a = b = 0$, the reduction of the PDE system
at $\eta = -1, a = 0$ to the Benjamin–Bona–Mahony (BBM) equation, and parameter admissibility
verification for the illustrated solution families, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_16756.soln411J`, `soln411K`, `soln411Lam`, `soln411Sig`: the
  single-free-parameter cnoidal solution family for $c \ne 0$ indexed by the elliptic modulus
  $m \in (0, 1]$ and signs $\tau_1, \tau_2 \in \{1, -1\}$, together with `soln411Lam_pos`,
  `soln411Sig_ne_zero`, `soln411_isAbcdOdeSolution`, `soln411_isAbcdPdeSolution`,
  `soln411_periodic`, and the parameter checks `fig411a_valid` and `fig411b_valid`.
* `Papers.arxiv_2402_16756.soln412J`, `soln412K`: the two-branch cnoidal solution family with
  $j_1 = k_1 = 0$ parameterized by $(\lambda, m, \sigma)$ and branch sign
  $\mathrm{sgn} \in \{1, -1\}$, together with `soln412_denom_iff`, `soln412_isAbcdOdeSolution`,
  `soln412_isAbcdPdeSolution`, `soln412_periodic`, and the parameter checks `fig412a_valid` and
  `fig412b_valid`.
* `Papers.arxiv_2402_16756.soln43J`, `soln43K`: the semi-trivial solution family with
  $\eta \equiv -1$ for $a = b = 0$, together with `soln43_isAbcdOdeSolution`,
  `soln43_isAbcdPdeSolution`, `soln43_periodic`, and the BBM reduction equivalence
  `isAbcdPdeSolution_eta_neg_one_iff`.

## Source correspondence

* Section 4.1 (`\label{soln:4.1.1}`, and Figures 4.1.1–4.1.2), Section 4.3, and Section 5 (BBM
  reduction at $\eta = -1, a = 0$) of
  `abcdsystem.tex`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2402_16756

open TauCeti.Real Filter Set

private lemma abcdCoeff_two_four_eq_zero (j k : ℕ → ℝ) (a b c d lam m sig : ℝ) :
    abcdCoeff1 j k 2 a b lam m sig 4 = 0 ∧ abcdCoeff2 j k 2 c d lam m sig 4 = 0 := by
  simp [abcdCoeff1_def, abcdCoeff2_def, quadCoeff_def, thirdDerivCoeff_def,
    Finset.sum_range_succ]

/-! ### First cnoidal solution family for `c ≠ 0` -/

/-- Cnoidal coefficients `j_r` for the single-parameter solution family when `c ≠ 0`. -/
def soln411J (a b c d m tau1 tau2 : ℝ) : ℕ → ℝ
  | 0 =>
    -((a * (3 * b + 2 * d) * (21 * b - 46 * d) + 2 * c * (3 * b - 2 * d) * (b - 6 * d)) /
      (2 * c * (3 * b - 2 * d) * (b - 6 * d)))
  | 1 =>
    -(tau1 * tau2 *
      (12 * a * m * (3 * b + 2 * d) * √((2 * m ^ 2 - 1) * (3 * b + 2 * d) * (b - d)) /
        (c * (b - 6 * d) * (3 * b - 2 * d) * (2 * m ^ 2 - 1))))
  | 2 =>
    9 * a * m ^ 2 * (3 * b + 2 * d) / (c * (3 * b - 2 * d) * (2 * m ^ 2 - 1))
  | _ + 3 => 0

/-- Cnoidal coefficients `k_r` for the single-parameter solution family when `c ≠ 0`. -/
def soln411K (a b c d m tau1 tau2 : ℝ) : ℕ → ℝ
  | 0 =>
    tau1 *
      ((21 * b + 8 * c + 14 * d) * √(-2 * a * c * (b - 6 * d) * (3 * b - 2 * d)) /
        (2 * c * (b - 6 * d) * (3 * b - 2 * d)))
  | 1 =>
    tau2 *
      (6 * m *
          √(-2 * a * c * (b - 6 * d) * (3 * b - 2 * d) * (2 * m ^ 2 - 1) * (3 * b + 2 * d) *
            (b - d)) /
        (c * (2 * m ^ 2 - 1) * (b - 6 * d) * (3 * b - 2 * d)))
  | 2 =>
    -(tau1 *
      (9 * m ^ 2 * (3 * b + 2 * d) * √(-2 * a * c * (b - 6 * d) * (3 * b - 2 * d)) /
        (c * (2 * m ^ 2 - 1) * (b - 6 * d) * (3 * b - 2 * d))))
  | _ + 3 => 0

/-- Wave-number parameter `λ` for the single-parameter solution family when `c ≠ 0`. -/
def soln411Lam (b c d m : ℝ) : ℝ :=
  (1 / 2) * √(-6 * (3 * b + 2 * d) / (c * (2 * m ^ 2 - 1) * (b + 2 * d)))

/-- Wave-speed parameter `σ` for the single-parameter solution family when `c ≠ 0`. -/
def soln411Sig (a b c d tau1 : ℝ) : ℝ :=
  tau1 * (4 * √(-2 * a * c * (b - 6 * d) * (3 * b - 2 * d)) / ((b - 6 * d) * (3 * b - 2 * d)))

/-- Zeroth coefficient of `soln411J`. -/
@[simp]
theorem soln411J_zero (a b c d m tau1 tau2 : ℝ) :
    soln411J a b c d m tau1 tau2 0 =
      -((a * (3 * b + 2 * d) * (21 * b - 46 * d) + 2 * c * (3 * b - 2 * d) * (b - 6 * d)) /
        (2 * c * (3 * b - 2 * d) * (b - 6 * d))) :=
  rfl

/-- First coefficient of `soln411J`. -/
@[simp]
theorem soln411J_one (a b c d m tau1 tau2 : ℝ) :
    soln411J a b c d m tau1 tau2 1 =
      -(tau1 * tau2 *
        (12 * a * m * (3 * b + 2 * d) * √((2 * m ^ 2 - 1) * (3 * b + 2 * d) * (b - d)) /
          (c * (b - 6 * d) * (3 * b - 2 * d) * (2 * m ^ 2 - 1)))) :=
  rfl

/-- Second coefficient of `soln411J`. -/
@[simp]
theorem soln411J_two (a b c d m tau1 tau2 : ℝ) :
    soln411J a b c d m tau1 tau2 2 =
      9 * a * m ^ 2 * (3 * b + 2 * d) / (c * (3 * b - 2 * d) * (2 * m ^ 2 - 1)) :=
  rfl

/-- Higher coefficients (`r ≥ 3`) of `soln411J` vanish. -/
@[simp]
theorem soln411J_of_three_le (a b c d m tau1 tau2 : ℝ) {r : ℕ} (hr : 3 ≤ r) :
    soln411J a b c d m tau1 tau2 r = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rfl

/-- Zeroth coefficient of `soln411K`. -/
@[simp]
theorem soln411K_zero (a b c d m tau1 tau2 : ℝ) :
    soln411K a b c d m tau1 tau2 0 =
      tau1 *
        ((21 * b + 8 * c + 14 * d) * √(-2 * a * c * (b - 6 * d) * (3 * b - 2 * d)) /
          (2 * c * (b - 6 * d) * (3 * b - 2 * d))) :=
  rfl

/-- First coefficient of `soln411K`. -/
@[simp]
theorem soln411K_one (a b c d m tau1 tau2 : ℝ) :
    soln411K a b c d m tau1 tau2 1 =
      tau2 *
        (6 * m *
            √(-2 * a * c * (b - 6 * d) * (3 * b - 2 * d) * (2 * m ^ 2 - 1) * (3 * b + 2 * d) *
              (b - d)) /
          (c * (2 * m ^ 2 - 1) * (b - 6 * d) * (3 * b - 2 * d))) :=
  rfl

/-- Second coefficient of `soln411K`. -/
@[simp]
theorem soln411K_two (a b c d m tau1 tau2 : ℝ) :
    soln411K a b c d m tau1 tau2 2 =
      -(tau1 *
        (9 * m ^ 2 * (3 * b + 2 * d) * √(-2 * a * c * (b - 6 * d) * (3 * b - 2 * d)) /
          (c * (2 * m ^ 2 - 1) * (b - 6 * d) * (3 * b - 2 * d)))) :=
  rfl

/-- Higher coefficients (`r ≥ 3`) of `soln411K` vanish. -/
@[simp]
theorem soln411K_of_three_le (a b c d m tau1 tau2 : ℝ) {r : ℕ} (hr : 3 ≤ r) :
    soln411K a b c d m tau1 tau2 r = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rfl

/-- Unfolding identity for `soln411Lam`. -/
theorem soln411Lam_def (b c d m : ℝ) :
    soln411Lam b c d m =
      (1 / 2) * √(-6 * (3 * b + 2 * d) / (c * (2 * m ^ 2 - 1) * (b + 2 * d))) :=
  rfl

/-- Unfolding identity for `soln411Sig`. -/
theorem soln411Sig_def (a b c d tau1 : ℝ) :
    soln411Sig a b c d tau1 =
      tau1 * (4 * √(-2 * a * c * (b - 6 * d) * (3 * b - 2 * d)) /
        ((b - 6 * d) * (3 * b - 2 * d))) :=
  rfl

private lemma soln411_radicand_lam_pos {b c d m : ℝ}
    (h2 : c * (2 * m ^ 2 - 1) * (b + 2 * d) * (3 * b + 2 * d) < 0) :
    0 < -6 * (3 * b + 2 * d) / (c * (2 * m ^ 2 - 1) * (b + 2 * d)) := by
  set P := c * (2 * m ^ 2 - 1) * (b + 2 * d)
  have hP : P ≠ 0 := by
    intro hP0
    rw [hP0, zero_mul] at h2
    exact lt_irrefl 0 h2
  have heq : -6 * (3 * b + 2 * d) / P = (-6 * (P * (3 * b + 2 * d))) / P ^ 2 := by
    field_simp [hP]
  rw [heq]
  exact div_pos (by linarith) (sq_pos_of_ne_zero hP)

/-- Positivity of the wave-number parameter `soln411Lam` under the sign condition `h2`. -/
theorem soln411Lam_pos {b c d m : ℝ}
    (h2 : c * (2 * m ^ 2 - 1) * (b + 2 * d) * (3 * b + 2 * d) < 0) :
    0 < soln411Lam b c d m :=
  mul_pos (by norm_num) (Real.sqrt_pos.mpr (soln411_radicand_lam_pos h2))

private lemma soln411Lam_sq {b c d m : ℝ}
    (h2 : c * (2 * m ^ 2 - 1) * (b + 2 * d) * (3 * b + 2 * d) < 0) :
    soln411Lam b c d m ^ 2 =
      -3 * (3 * b + 2 * d) / (2 * c * (2 * m ^ 2 - 1) * (b + 2 * d)) := by
  have hc : c ≠ 0 := by
    intro h0
    simp [h0] at h2
  have hm2 : 2 * m ^ 2 - 1 ≠ 0 := by
    intro h0
    simp [h0] at h2
  have hb2d : b + 2 * d ≠ 0 := by
    intro h0
    simp [h0] at h2
  rw [soln411Lam_def, mul_pow, Real.sq_sqrt (soln411_radicand_lam_pos h2).le]
  field_simp [hc, hm2, hb2d]
  ring

/-- Non-vanishing of the wave-speed parameter `soln411Sig` under `h1` and `tau1 = ±1`. -/
theorem soln411Sig_ne_zero {a b c d tau1 : ℝ}
    (h1 : a * c * (b - 6 * d) * (3 * b - 2 * d) < 0)
    (ht1 : tau1 = 1 ∨ tau1 = -1) :
    soln411Sig a b c d tau1 ≠ 0 := by
  have ht1_ne : tau1 ≠ 0 := by
    rcases ht1 with rfl | rfl <;> norm_num
  have hA : 0 < -2 * a * c * (b - 6 * d) * (3 * b - 2 * d) := by linarith
  have hb6d : b - 6 * d ≠ 0 := by
    intro h0
    simp [h0] at h1
  have h3b2d : 3 * b - 2 * d ≠ 0 := by
    intro h0
    simp [h0] at h1
  rw [soln411Sig_def]
  exact mul_ne_zero ht1_ne (div_ne_zero
    (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr hA).ne')
    (mul_ne_zero hb6d h3b2d))

/-- The single-parameter cnoidal family solves the traveling-wave $abcd$-ODE system. -/
theorem soln411_isAbcdOdeSolution {a b c d m tau1 tau2 : ℝ}
    (h1 : a * c * (b - 6 * d) * (3 * b - 2 * d) < 0)
    (h2 : c * (2 * m ^ 2 - 1) * (b + 2 * d) * (3 * b + 2 * d) < 0)
    (h3 : 0 ≤ (2 * m ^ 2 - 1) * (3 * b + 2 * d) * (b - d))
    (hm : m ∈ Set.Ioc (0 : ℝ) 1)
    (ht1 : tau1 = 1 ∨ tau1 = -1)
    (ht2 : tau2 = 1 ∨ tau2 = -1) :
    IsAbcdOdeSolution a b c d (soln411Sig a b c d tau1)
      (cnoidalEval (soln411J a b c d m tau1 tau2) 2 (soln411Lam b c d m) m)
      (cnoidalEval (soln411K a b c d m tau1 tau2) 2 (soln411Lam b c d m) m) := by
  have hm_sq : m ^ 2 ≤ 1 := by nlinarith [hm.1, hm.2]
  rw [isAbcdOdeSolution_cnoidalEval_iff (soln411Lam_pos h2).ne' hm_sq]
  have hc : c ≠ 0 := by
    intro h0
    simp [h0] at h1
  have hb6d : b - 6 * d ≠ 0 := by
    intro h0
    simp [h0] at h1
  have h3b2d : 3 * b - 2 * d ≠ 0 := by
    intro h0
    simp [h0] at h1
  have hm2 : 2 * m ^ 2 - 1 ≠ 0 := by
    intro h0
    simp [h0] at h2
  have hb2d : b + 2 * d ≠ 0 := by
    intro h0
    simp [h0] at h2
  have hA_pos : 0 < -2 * a * c * (b - 6 * d) * (3 * b - 2 * d) := by linarith
  have hlam2 : soln411Lam b c d m ^ 2 =
      -3 * (3 * b + 2 * d) / (2 * c * (2 * m ^ 2 - 1) * (b + 2 * d)) :=
    soln411Lam_sq h2
  have hprod_eq :
      -2 * a * c * (b - 6 * d) * (3 * b - 2 * d) * (2 * m ^ 2 - 1) * (3 * b + 2 * d) * (b - d) =
        (-2 * a * c * (b - 6 * d) * (3 * b - 2 * d)) *
          ((2 * m ^ 2 - 1) * (3 * b + 2 * d) * (b - d)) := by
    ring
  have hsqrt_prod :
      √(-2 * a * c * (b - 6 * d) * (3 * b - 2 * d) * (2 * m ^ 2 - 1) * (3 * b + 2 * d) *
          (b - d)) =
        √(-2 * a * c * (b - 6 * d) * (3 * b - 2 * d)) *
          √((2 * m ^ 2 - 1) * (3 * b + 2 * d) * (b - d)) := by
    rw [hprod_eq, Real.sqrt_mul hA_pos.le]
  have hsA : √(-2 * a * c * (b - 6 * d) * (3 * b - 2 * d)) ^ 2 =
      -2 * a * c * (b - 6 * d) * (3 * b - 2 * d) := Real.sq_sqrt hA_pos.le
  have hsB : √((2 * m ^ 2 - 1) * (3 * b + 2 * d) * (b - d)) ^ 2 =
      (2 * m ^ 2 - 1) * (3 * b + 2 * d) * (b - d) := Real.sq_sqrt h3
  have ht1sq : tau1 ^ 2 = 1 := by
    rcases ht1 with rfl | rfl <;> norm_num
  have ht2sq : tau2 ^ 2 = 1 := by
    rcases ht2 with rfl | rfl <;> norm_num
  intro q hq
  interval_cases q
  · rw [abcdCoeff1_two_zero, abcdCoeff2_two_zero]
    simp only [soln411J_zero, soln411J_one, soln411K_zero, soln411K_one, soln411Sig_def,
      hsqrt_prod]
    generalize √(-2 * a * c * (b - 6 * d) * (3 * b - 2 * d)) = sA at hsA ⊢
    generalize √((2 * m ^ 2 - 1) * (3 * b + 2 * d) * (b - d)) = sB at hsB ⊢
    rw [hlam2]
    generalize hu : b - 6 * d = u at hb6d ⊢
    generalize hv : 3 * b - 2 * d = v at h3b2d ⊢
    have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hb6d
    have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 h3b2d
    field_simp [hc, hb6d, h3b2d, hu2, hv2, hm2, hb2d]
    rw [← hu, ← hv]
    constructor
    · ring_nf
      simp only [ht1sq]
      ring
    · ring_nf
      simp only [hsA]
      ring
  · rw [abcdCoeff1_two_one, abcdCoeff2_two_one]
    simp only [soln411J_zero, soln411J_one, soln411J_two, soln411K_zero, soln411K_one,
      soln411K_two, soln411Sig_def, hsqrt_prod]
    generalize √(-2 * a * c * (b - 6 * d) * (3 * b - 2 * d)) = sA at hsA ⊢
    generalize √((2 * m ^ 2 - 1) * (3 * b + 2 * d) * (b - d)) = sB at hsB ⊢
    rw [hlam2]
    generalize hu : b - 6 * d = u at hb6d ⊢
    generalize hv : 3 * b - 2 * d = v at h3b2d ⊢
    have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hb6d
    have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 h3b2d
    field_simp [hc, hb6d, h3b2d, hu2, hv2, hm2, hb2d]
    rw [← hu, ← hv]
    constructor
    · ring_nf
      simp only [ht2sq, hsB]
      ring
    · ring_nf
      simp only [ht1sq, ht2sq, hsA, hsB]
      ring
  · rw [abcdCoeff1_two_two, abcdCoeff2_two_two]
    simp only [soln411J_one, soln411J_two, soln411K_one, soln411K_two, soln411Sig_def,
      hsqrt_prod]
    generalize √(-2 * a * c * (b - 6 * d) * (3 * b - 2 * d)) = sA at hsA ⊢
    generalize √((2 * m ^ 2 - 1) * (3 * b + 2 * d) * (b - d)) = sB at hsB ⊢
    rw [hlam2]
    generalize hu : b - 6 * d = u at hb6d ⊢
    generalize hv : 3 * b - 2 * d = v at h3b2d ⊢
    have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hb6d
    have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 h3b2d
    field_simp [hc, hb6d, h3b2d, hu2, hv2, hm2, hb2d]
    rw [← hu, ← hv]
    constructor
    · ring_nf
      simp only [ht1sq]
      ring
    · ring_nf
      simp only [hsA]
      ring
  · rw [abcdCoeff1_two_three, abcdCoeff2_two_three]
    simp only [soln411J_two, soln411K_two, soln411Sig_def]
    generalize √(-2 * a * c * (b - 6 * d) * (3 * b - 2 * d)) = sA at hsA ⊢
    rw [hlam2]
    generalize hu : b - 6 * d = u at hb6d ⊢
    generalize hv : 3 * b - 2 * d = v at h3b2d ⊢
    have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hb6d
    have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 h3b2d
    field_simp [hc, hb6d, h3b2d, hu2, hv2, hm2, hb2d]
    rw [← hu, ← hv]
    constructor
    · ring
    · ring_nf
      simp only [ht1sq, hsA]
      ring
  · exact abcdCoeff_two_four_eq_zero _ _ _ _ _ _ _ _ _

/-- The single-parameter cnoidal traveling wave solves the Boussinesq $abcd$-PDE system. -/
theorem soln411_isAbcdPdeSolution {a b c d m tau1 tau2 : ℝ}
    (h1 : a * c * (b - 6 * d) * (3 * b - 2 * d) < 0)
    (h2 : c * (2 * m ^ 2 - 1) * (b + 2 * d) * (3 * b + 2 * d) < 0)
    (h3 : 0 ≤ (2 * m ^ 2 - 1) * (3 * b + 2 * d) * (b - d))
    (hm : m ∈ Set.Ioc (0 : ℝ) 1)
    (ht1 : tau1 = 1 ∨ tau1 = -1)
    (ht2 : tau2 = 1 ∨ tau2 = -1) :
    IsAbcdPdeSolution a b c d
      (fun x t ↦ cnoidalEval (soln411J a b c d m tau1 tau2) 2 (soln411Lam b c d m) m
        (x - soln411Sig a b c d tau1 * t))
      (fun x t ↦ cnoidalEval (soln411K a b c d m tau1 tau2) 2 (soln411Lam b c d m) m
        (x - soln411Sig a b c d tau1 * t)) :=
  isAbcdPdeSolution_of_isAbcdOdeSolution (soln411_isAbcdOdeSolution h1 h2 h3 hm ht1 ht2)

/-- Spatial periodicity of the single-parameter cnoidal profiles for `m ∈ (0, 1)`. -/
theorem soln411_periodic {a b c d m tau1 tau2 : ℝ}
    (h2 : c * (2 * m ^ 2 - 1) * (b + 2 * d) * (3 * b + 2 * d) < 0)
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) :
    Function.Periodic
        (cnoidalEval (soln411J a b c d m tau1 tau2) 2 (soln411Lam b c d m) m)
        (4 * legendreK m / soln411Lam b c d m) ∧
      Function.Periodic
        (cnoidalEval (soln411K a b c d m tau1 tau2) 2 (soln411Lam b c d m) m)
        (4 * legendreK m / soln411Lam b c d m) := by
  have hm_sq : m ^ 2 < 1 := by nlinarith [hm.1, hm.2]
  have hlam : soln411Lam b c d m ≠ 0 := (soln411Lam_pos h2).ne'
  exact ⟨cnoidalEval_periodic hm_sq hlam _ 2, cnoidalEval_periodic hm_sq hlam _ 2⟩

/-- Admissibility and hypothesis verification for the first parameter instantiation
`m = 3/4, a = -5/6, b = 1, c = -5/6, d = 1, tau1 = 1, tau2 = 1`. -/
theorem fig411a_valid :
    IsAbcdParams (-5 / 6) 1 (-5 / 6) 1 ∧
      (-5 / 6 : ℝ) * (-5 / 6) * (1 - 6 * 1) * (3 * 1 - 2 * 1) < 0 ∧
      (-5 / 6 : ℝ) * (2 * (3 / 4) ^ 2 - 1) * (1 + 2 * 1) * (3 * 1 + 2 * 1) < 0 ∧
      0 ≤ (2 * (3 / 4 : ℝ) ^ 2 - 1) * (3 * 1 + 2 * 1) * (1 - 1) ∧
      (3 / 4 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 ∧
      ((1 : ℝ) = 1 ∨ (1 : ℝ) = -1) ∧
      ((1 : ℝ) = 1 ∨ (1 : ℝ) = -1) := by
  refine ⟨⟨√(2 / 3), ⟨Real.sqrt_nonneg _, ?_⟩, ?_, ?_⟩,
    by norm_num, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inl rfl⟩
  · rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  · rw [Real.sq_sqrt (by norm_num)]
    norm_num
  · rw [Real.sq_sqrt (by norm_num)]
    norm_num

/-- Dispersion-sum and hypothesis verification for the second parameter instantiation
`m = 1/4, a = -7, b = 2, c = 4/3, d = 4, tau1 = -1, tau2 = 1`. -/
theorem fig411b_valid :
    (-7 : ℝ) + 2 + 4 / 3 + 4 = 1 / 3 ∧
      (-7 : ℝ) * (4 / 3) * (2 - 6 * 4) * (3 * 2 - 2 * 4) < 0 ∧
      (4 / 3 : ℝ) * (2 * (1 / 4) ^ 2 - 1) * (2 + 2 * 4) * (3 * 2 + 2 * 4) < 0 ∧
      0 ≤ (2 * (1 / 4 : ℝ) ^ 2 - 1) * (3 * 2 + 2 * 4) * (2 - 4) ∧
      (1 / 4 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 ∧
      ((-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) ∧
      ((1 : ℝ) = 1 ∨ (1 : ℝ) = -1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    Or.inr rfl, Or.inl rfl⟩

/-! ### Second cnoidal solution family for `c ≠ 0` (`j_1 = k_1 = 0`) -/

/-- Cnoidal coefficients `j_r` for the two-branch `j_1 = k_1 = 0` solution family when `c ≠ 0`. -/
def soln412J (a b c d lam m sig sgn : ℝ) : ℕ → ℝ
  | 0 =>
    let S := sgn * √(8 * a * c + sig ^ 2 * (b - 2 * d) ^ 2)
    (1 / (4 * c ^ 2 * (4 * a * c + sig ^ 2 * (b ^ 2 + 4 * d ^ 2) + sig * (b + 2 * d) * S))) *
      (-8 * b ^ 4 * c * lam ^ 2 * m ^ 2 * sig ^ 4 +
        16 * b ^ 3 * c * d * lam ^ 2 * m ^ 2 * sig ^ 4 -
        64 * a * b ^ 2 * c ^ 2 * lam ^ 2 * m ^ 2 * sig ^ 2 -
        32 * a * b * c ^ 2 * d * lam ^ 2 * m ^ 2 * sig ^ 2 -
        64 * a * c ^ 2 * d ^ 2 * lam ^ 2 * m ^ 2 * sig ^ 2 +
        4 * b ^ 4 * c * lam ^ 2 * sig ^ 4 -
        8 * b ^ 3 * c * d * lam ^ 2 * sig ^ 4 -
        64 * a ^ 2 * c ^ 3 * lam ^ 2 * m ^ 2 +
        32 * a * b ^ 2 * c ^ 2 * lam ^ 2 * sig ^ 2 +
        16 * a * b * c ^ 2 * d * lam ^ 2 * sig ^ 2 +
        32 * a * c ^ 2 * d ^ 2 * lam ^ 2 * sig ^ 2 +
        b ^ 4 * sig ^ 4 -
        4 * b ^ 3 * d * sig ^ 4 +
        4 * b ^ 2 * d ^ 2 * sig ^ 4 +
        32 * a ^ 2 * c ^ 3 * lam ^ 2 +
        8 * a * b ^ 2 * c * sig ^ 2 -
        8 * a * b * c * d * sig ^ 2 -
        4 * b ^ 2 * c ^ 2 * sig ^ 2 -
        16 * c ^ 2 * d ^ 2 * sig ^ 2 +
        8 * a ^ 2 * c ^ 2 -
        16 * a * c ^ 3 -
        sig * S *
          (8 * b ^ 3 * c * lam ^ 2 * m ^ 2 * sig ^ 2 +
            32 * a * b * c ^ 2 * lam ^ 2 * m ^ 2 +
            32 * a * c ^ 2 * d * lam ^ 2 * m ^ 2 -
            4 * b ^ 3 * c * lam ^ 2 * sig ^ 2 -
            16 * a * b * c ^ 2 * lam ^ 2 -
            16 * a * c ^ 2 * d * lam ^ 2 -
            b ^ 3 * sig ^ 2 +
            2 * b ^ 2 * d * sig ^ 2 -
            4 * a * b * c +
            4 * b * c ^ 2 +
            8 * c ^ 2 * d))
  | 1 => 0
  | 2 =>
    let S := sgn * √(8 * a * c + sig ^ 2 * (b - 2 * d) ^ 2)
    (3 * lam ^ 2 * m ^ 2 / (2 * c)) * (4 * a * c + b * sig ^ 2 * (b - 2 * d) + b * sig * S)
  | _ + 3 => 0

/-- Cnoidal coefficients `k_r` for the two-branch `j_1 = k_1 = 0` solution family when `c ≠ 0`. -/
def soln412K (a b c d lam m sig sgn : ℝ) : ℕ → ℝ
  | 0 =>
    let S := sgn * √(8 * a * c + sig ^ 2 * (b - 2 * d) ^ 2)
    (1 / (2 * c * (sig * (b + 2 * d) + S))) *
      (-8 * b ^ 2 * c * lam ^ 2 * m ^ 2 * sig ^ 2 -
        32 * c * d ^ 2 * lam ^ 2 * m ^ 2 * sig ^ 2 -
        32 * a * c ^ 2 * lam ^ 2 * m ^ 2 +
        4 * b ^ 2 * c * lam ^ 2 * sig ^ 2 +
        16 * c * d ^ 2 * lam ^ 2 * sig ^ 2 +
        16 * a * lam ^ 2 * c ^ 2 -
        b ^ 2 * sig ^ 2 +
        2 * b * c * sig ^ 2 +
        2 * b * d * sig ^ 2 +
        4 * c * d * sig ^ 2 -
        4 * a * c -
        sig * S *
          (8 * b * c * lam ^ 2 * m ^ 2 +
            16 * c * d * lam ^ 2 * m ^ 2 -
            4 * b * c * lam ^ 2 -
            8 * c * d * lam ^ 2 +
            b - 2 * c))
  | 1 => 0
  | 2 =>
    let S := sgn * √(8 * a * c + sig ^ 2 * (b - 2 * d) ^ 2)
    3 * lam ^ 2 * m ^ 2 * (sig * (b + 2 * d) + S)
  | _ + 3 => 0

/-- Zeroth coefficient of `soln412J`. -/
@[simp]
theorem soln412J_zero (a b c d lam m sig sgn : ℝ) :
    soln412J a b c d lam m sig sgn 0 =
      let S := sgn * √(8 * a * c + sig ^ 2 * (b - 2 * d) ^ 2)
      (1 / (4 * c ^ 2 * (4 * a * c + sig ^ 2 * (b ^ 2 + 4 * d ^ 2) + sig * (b + 2 * d) * S))) *
        (-8 * b ^ 4 * c * lam ^ 2 * m ^ 2 * sig ^ 4 +
          16 * b ^ 3 * c * d * lam ^ 2 * m ^ 2 * sig ^ 4 -
          64 * a * b ^ 2 * c ^ 2 * lam ^ 2 * m ^ 2 * sig ^ 2 -
          32 * a * b * c ^ 2 * d * lam ^ 2 * m ^ 2 * sig ^ 2 -
          64 * a * c ^ 2 * d ^ 2 * lam ^ 2 * m ^ 2 * sig ^ 2 +
          4 * b ^ 4 * c * lam ^ 2 * sig ^ 4 -
          8 * b ^ 3 * c * d * lam ^ 2 * sig ^ 4 -
          64 * a ^ 2 * c ^ 3 * lam ^ 2 * m ^ 2 +
          32 * a * b ^ 2 * c ^ 2 * lam ^ 2 * sig ^ 2 +
          16 * a * b * c ^ 2 * d * lam ^ 2 * sig ^ 2 +
          32 * a * c ^ 2 * d ^ 2 * lam ^ 2 * sig ^ 2 +
          b ^ 4 * sig ^ 4 -
          4 * b ^ 3 * d * sig ^ 4 +
          4 * b ^ 2 * d ^ 2 * sig ^ 4 +
          32 * a ^ 2 * c ^ 3 * lam ^ 2 +
          8 * a * b ^ 2 * c * sig ^ 2 -
          8 * a * b * c * d * sig ^ 2 -
          4 * b ^ 2 * c ^ 2 * sig ^ 2 -
          16 * c ^ 2 * d ^ 2 * sig ^ 2 +
          8 * a ^ 2 * c ^ 2 -
          16 * a * c ^ 3 -
          sig * S *
            (8 * b ^ 3 * c * lam ^ 2 * m ^ 2 * sig ^ 2 +
              32 * a * b * c ^ 2 * lam ^ 2 * m ^ 2 +
              32 * a * c ^ 2 * d * lam ^ 2 * m ^ 2 -
              4 * b ^ 3 * c * lam ^ 2 * sig ^ 2 -
              16 * a * b * c ^ 2 * lam ^ 2 -
              16 * a * c ^ 2 * d * lam ^ 2 -
              b ^ 3 * sig ^ 2 +
              2 * b ^ 2 * d * sig ^ 2 -
              4 * a * b * c +
              4 * b * c ^ 2 +
              8 * c ^ 2 * d)) :=
  rfl

/-- First coefficient of `soln412J`. -/
@[simp]
theorem soln412J_one (a b c d lam m sig sgn : ℝ) :
    soln412J a b c d lam m sig sgn 1 = 0 :=
  rfl

/-- Second coefficient of `soln412J`. -/
@[simp]
theorem soln412J_two (a b c d lam m sig sgn : ℝ) :
    soln412J a b c d lam m sig sgn 2 =
      let S := sgn * √(8 * a * c + sig ^ 2 * (b - 2 * d) ^ 2)
      (3 * lam ^ 2 * m ^ 2 / (2 * c)) * (4 * a * c + b * sig ^ 2 * (b - 2 * d) + b * sig * S) :=
  rfl

/-- Higher coefficients (`r ≥ 3`) of `soln412J` vanish. -/
@[simp]
theorem soln412J_of_three_le (a b c d lam m sig sgn : ℝ) {r : ℕ} (hr : 3 ≤ r) :
    soln412J a b c d lam m sig sgn r = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rfl

/-- Zeroth coefficient of `soln412K`. -/
@[simp]
theorem soln412K_zero (a b c d lam m sig sgn : ℝ) :
    soln412K a b c d lam m sig sgn 0 =
      let S := sgn * √(8 * a * c + sig ^ 2 * (b - 2 * d) ^ 2)
      (1 / (2 * c * (sig * (b + 2 * d) + S))) *
        (-8 * b ^ 2 * c * lam ^ 2 * m ^ 2 * sig ^ 2 -
          32 * c * d ^ 2 * lam ^ 2 * m ^ 2 * sig ^ 2 -
          32 * a * c ^ 2 * lam ^ 2 * m ^ 2 +
          4 * b ^ 2 * c * lam ^ 2 * sig ^ 2 +
          16 * c * d ^ 2 * lam ^ 2 * sig ^ 2 +
          16 * a * lam ^ 2 * c ^ 2 -
          b ^ 2 * sig ^ 2 +
          2 * b * c * sig ^ 2 +
          2 * b * d * sig ^ 2 +
          4 * c * d * sig ^ 2 -
          4 * a * c -
          sig * S *
            (8 * b * c * lam ^ 2 * m ^ 2 +
              16 * c * d * lam ^ 2 * m ^ 2 -
              4 * b * c * lam ^ 2 -
              8 * c * d * lam ^ 2 +
              b - 2 * c)) :=
  rfl

/-- First coefficient of `soln412K`. -/
@[simp]
theorem soln412K_one (a b c d lam m sig sgn : ℝ) :
    soln412K a b c d lam m sig sgn 1 = 0 :=
  rfl

/-- Second coefficient of `soln412K`. -/
@[simp]
theorem soln412K_two (a b c d lam m sig sgn : ℝ) :
    soln412K a b c d lam m sig sgn 2 =
      let S := sgn * √(8 * a * c + sig ^ 2 * (b - 2 * d) ^ 2)
      3 * lam ^ 2 * m ^ 2 * (sig * (b + 2 * d) + S) :=
  rfl

/-- Higher coefficients (`r ≥ 3`) of `soln412K` vanish. -/
@[simp]
theorem soln412K_of_three_le (a b c d lam m sig sgn : ℝ) {r : ℕ} (hr : 3 ≤ r) :
    soln412K a b c d lam m sig sgn r = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rfl

/-- Equivalence between the non-vanishing of the linear denominator in `k_0` and the quadratic
denominator in `j_0` for the two-branch `j_1 = k_1 = 0` solution family. -/
theorem soln412_denom_iff {a b c d sig sgn : ℝ}
    (hdisc : 0 < 8 * a * c + sig ^ 2 * (b - 2 * d) ^ 2)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    sig * (b + 2 * d) + sgn * √(8 * a * c + sig ^ 2 * (b - 2 * d) ^ 2) ≠ 0 ↔
      4 * a * c + sig ^ 2 * (b ^ 2 + 4 * d ^ 2) +
        sig * (b + 2 * d) * (sgn * √(8 * a * c + sig ^ 2 * (b - 2 * d) ^ 2)) ≠ 0 := by
  set S := sgn * √(8 * a * c + sig ^ 2 * (b - 2 * d) ^ 2)
  have hS_sq : S ^ 2 = 8 * a * c + sig ^ 2 * (b - 2 * d) ^ 2 := by
    have hsgn_sq : sgn ^ 2 = 1 := by
      rcases hsgn with rfl | rfl <;> norm_num
    dsimp [S]
    rw [mul_pow, hsgn_sq, one_mul, Real.sq_sqrt hdisc.le]
  have hid :
      (sig * (b + 2 * d) + S) ^ 2 =
        2 * (4 * a * c + sig ^ 2 * (b ^ 2 + 4 * d ^ 2) + sig * (b + 2 * d) * S) := by
    linear_combination hS_sq
  constructor
  · intro h1 h2
    have hsq0 : (sig * (b + 2 * d) + S) ^ 2 = 0 := by
      rw [hid, h2, mul_zero]
    exact h1 (sq_eq_zero_iff.mp hsq0)
  · intro h2 h1
    apply h2
    have hmul0 :
        2 * (4 * a * c + sig ^ 2 * (b ^ 2 + 4 * d ^ 2) + sig * (b + 2 * d) * S) = 0 := by
      rw [← hid, h1]
      ring
    linarith

/-- The two-branch `j_1 = k_1 = 0` cnoidal family solves the traveling-wave $abcd$-ODE system. -/
theorem soln412_isAbcdOdeSolution {a b c d lam m sig sgn : ℝ}
    (hc : c ≠ 0)
    (hdisc : 0 < 8 * a * c + sig ^ 2 * (b - 2 * d) ^ 2)
    (hden : sig * (b + 2 * d) + sgn * √(8 * a * c + sig ^ 2 * (b - 2 * d) ^ 2) ≠ 0)
    (hlam : 0 < lam)
    (hsig : sig ≠ 0)
    (hm : m ∈ Set.Ioc (0 : ℝ) 1)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    IsAbcdOdeSolution a b c d sig
      (cnoidalEval (soln412J a b c d lam m sig sgn) 2 lam m)
      (cnoidalEval (soln412K a b c d lam m sig sgn) 2 lam m) := by
  have hm_sq : m ^ 2 ≤ 1 := by nlinarith [hm.1, hm.2]
  rw [isAbcdOdeSolution_cnoidalEval_iff hlam.ne' hm_sq]
  have hS_sq0 : (sgn * √(8 * a * c + sig ^ 2 * (b - 2 * d) ^ 2)) ^ 2 =
      8 * a * c + sig ^ 2 * (b - 2 * d) ^ 2 := by
    have hsgn_sq : sgn ^ 2 = 1 := by
      rcases hsgn with rfl | rfl <;> norm_num
    rw [mul_pow, hsgn_sq, one_mul, Real.sq_sqrt hdisc.le]
  intro q hq
  interval_cases q
  · rw [abcdCoeff1_two_zero, abcdCoeff2_two_zero]
    simp only [soln412J_one, soln412K_one]
    constructor
    · apply mul_right_cancel₀ hsig
      ring
    · ring
  · rw [abcdCoeff1_two_one, abcdCoeff2_two_one]
    simp only [soln412J_zero, soln412J_one, soln412J_two, soln412K_zero, soln412K_one,
      soln412K_two]
    generalize sgn * √(8 * a * c + sig ^ 2 * (b - 2 * d) ^ 2) = S at hden hS_sq0 ⊢
    have hQ_eq :
        4 * a * c + sig ^ 2 * (b ^ 2 + 4 * d ^ 2) + sig * (b + 2 * d) * S =
          (sig * (b + 2 * d) + S) ^ 2 / 2 := by
      linear_combination -(1 / 2 : ℝ) * hS_sq0
    have hS_cube : S ^ 3 = S * (8 * a * c + sig ^ 2 * (b - 2 * d) ^ 2) := by
      linear_combination S * hS_sq0
    rw [hQ_eq]
    generalize hD_def : sig * (b + 2 * d) + S = D at hden ⊢
    set N0 :=
      -8 * b ^ 4 * c * lam ^ 2 * m ^ 2 * sig ^ 4 +
        16 * b ^ 3 * c * d * lam ^ 2 * m ^ 2 * sig ^ 4 -
        64 * a * b ^ 2 * c ^ 2 * lam ^ 2 * m ^ 2 * sig ^ 2 -
        32 * a * b * c ^ 2 * d * lam ^ 2 * m ^ 2 * sig ^ 2 -
        64 * a * c ^ 2 * d ^ 2 * lam ^ 2 * m ^ 2 * sig ^ 2 +
        4 * b ^ 4 * c * lam ^ 2 * sig ^ 4 -
        8 * b ^ 3 * c * d * lam ^ 2 * sig ^ 4 -
        64 * a ^ 2 * c ^ 3 * lam ^ 2 * m ^ 2 +
        32 * a * b ^ 2 * c ^ 2 * lam ^ 2 * sig ^ 2 +
        16 * a * b * c ^ 2 * d * lam ^ 2 * sig ^ 2 +
        32 * a * c ^ 2 * d ^ 2 * lam ^ 2 * sig ^ 2 +
        b ^ 4 * sig ^ 4 -
        4 * b ^ 3 * d * sig ^ 4 +
        4 * b ^ 2 * d ^ 2 * sig ^ 4 +
        32 * a ^ 2 * c ^ 3 * lam ^ 2 +
        8 * a * b ^ 2 * c * sig ^ 2 -
        8 * a * b * c * d * sig ^ 2 -
        4 * b ^ 2 * c ^ 2 * sig ^ 2 -
        16 * c ^ 2 * d ^ 2 * sig ^ 2 +
        8 * a ^ 2 * c ^ 2 -
        16 * a * c ^ 3 -
        sig * S *
          (8 * b ^ 3 * c * lam ^ 2 * m ^ 2 * sig ^ 2 +
            32 * a * b * c ^ 2 * lam ^ 2 * m ^ 2 +
            32 * a * c ^ 2 * d * lam ^ 2 * m ^ 2 -
            4 * b ^ 3 * c * lam ^ 2 * sig ^ 2 -
            16 * a * b * c ^ 2 * lam ^ 2 -
            16 * a * c ^ 2 * d * lam ^ 2 -
            b ^ 3 * sig ^ 2 +
            2 * b ^ 2 * d * sig ^ 2 -
            4 * a * b * c +
            4 * b * c ^ 2 +
            8 * c ^ 2 * d)
    set M0 :=
      -8 * b ^ 2 * c * lam ^ 2 * m ^ 2 * sig ^ 2 -
        32 * c * d ^ 2 * lam ^ 2 * m ^ 2 * sig ^ 2 -
        32 * a * c ^ 2 * lam ^ 2 * m ^ 2 +
        4 * b ^ 2 * c * lam ^ 2 * sig ^ 2 +
        16 * c * d ^ 2 * lam ^ 2 * sig ^ 2 +
        16 * a * lam ^ 2 * c ^ 2 -
        b ^ 2 * sig ^ 2 +
        2 * b * c * sig ^ 2 +
        2 * b * d * sig ^ 2 +
        4 * c * d * sig ^ 2 -
        4 * a * c -
        sig * S *
          (8 * b * c * lam ^ 2 * m ^ 2 +
            16 * c * d * lam ^ 2 * m ^ 2 -
            4 * b * c * lam ^ 2 -
            8 * c * d * lam ^ 2 +
            b - 2 * c)
    set J2N := 4 * a * c + b * sig ^ 2 * (b - 2 * d) + b * sig * S
    have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hden
    constructor
    · have hne : 2 * c ^ 2 * D ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hc)) hD2
      apply mul_left_cancel₀ hne
      rw [mul_zero]
      have ht1 :
          (2 * c ^ 2 * D ^ 2) * (2 * (1 / (4 * c ^ 2 * (D ^ 2 / 2)) * N0) *
            (3 * lam ^ 2 * m ^ 2 * D)) = 6 * lam ^ 2 * m ^ 2 * D * N0 := by
        field_simp [hc, hden, hD2]
        ring
      have ht2 :
          (2 * c ^ 2 * D ^ 2) * (2 * (3 * lam ^ 2 * m ^ 2 / (2 * c) * J2N) *
            (1 / (2 * c * D) * M0)) = 3 * lam ^ 2 * m ^ 2 * D * J2N * M0 := by
        field_simp [hc, hden]
      have ht3 :
          (2 * c ^ 2 * D ^ 2) * (3 * lam ^ 2 * m ^ 2 / (2 * c) * J2N) =
            3 * c * D ^ 2 * lam ^ 2 * m ^ 2 * J2N := by
        field_simp [hc]
      have hlin :
          (2 * c ^ 2 * D ^ 2) *
            (16 * b * lam ^ 2 * m ^ 2 * sig * (3 * lam ^ 2 * m ^ 2 / (2 * c) * J2N) +
              16 * a * lam ^ 2 * m ^ 2 * (3 * lam ^ 2 * m ^ 2 * D) -
              8 * b * lam ^ 2 * sig * (3 * lam ^ 2 * m ^ 2 / (2 * c) * J2N) -
              8 * a * lam ^ 2 * (3 * lam ^ 2 * m ^ 2 * D) -
              2 * sig * (3 * lam ^ 2 * m ^ 2 / (2 * c) * J2N) +
              2 * (1 / (4 * c ^ 2 * (D ^ 2 / 2)) * N0) * (3 * lam ^ 2 * m ^ 2 * D) +
              0 +
              2 * (3 * lam ^ 2 * m ^ 2 / (2 * c) * J2N) * (1 / (2 * c * D) * M0) +
              2 * (3 * lam ^ 2 * m ^ 2 * D)) =
            (16 * b * lam ^ 2 * m ^ 2 * sig - 8 * b * lam ^ 2 * sig - 2 * sig) *
                ((2 * c ^ 2 * D ^ 2) * (3 * lam ^ 2 * m ^ 2 / (2 * c) * J2N)) +
              (2 * c ^ 2 * D ^ 2) * (2 * (1 / (4 * c ^ 2 * (D ^ 2 / 2)) * N0) *
                (3 * lam ^ 2 * m ^ 2 * D)) +
              (2 * c ^ 2 * D ^ 2) * (2 * (3 * lam ^ 2 * m ^ 2 / (2 * c) * J2N) *
                (1 / (2 * c * D) * M0)) +
              (2 * c ^ 2 * D ^ 2) *
                (16 * a * lam ^ 2 * m ^ 2 * (3 * lam ^ 2 * m ^ 2 * D) -
                  8 * a * lam ^ 2 * (3 * lam ^ 2 * m ^ 2 * D) +
                  2 * (3 * lam ^ 2 * m ^ 2 * D)) := by
        ring
      rw [hlin, ht1, ht2, ht3]
      dsimp only [N0, M0, J2N]
      rw [← hD_def]
      ring_nf
      simp only [hS_sq0, hS_cube]
      ring
    · have hk0_term :
          2 * (1 / (2 * c * D) * M0) * (3 * lam ^ 2 * m ^ 2 * D) =
            3 * lam ^ 2 * m ^ 2 * M0 / c := by
        field_simp [hc, hden]
      have hlin2 :
          16 * d * lam ^ 2 * m ^ 2 * sig * (3 * lam ^ 2 * m ^ 2 * D) +
            16 * c * lam ^ 2 * m ^ 2 * (3 * lam ^ 2 * m ^ 2 / (2 * c) * J2N) -
            8 * d * lam ^ 2 * sig * (3 * lam ^ 2 * m ^ 2 * D) -
            8 * c * lam ^ 2 * (3 * lam ^ 2 * m ^ 2 / (2 * c) * J2N) -
            2 * sig * (3 * lam ^ 2 * m ^ 2 * D) +
            2 * (1 / (2 * c * D) * M0) * (3 * lam ^ 2 * m ^ 2 * D) +
            0 ^ 2 +
            2 * (3 * lam ^ 2 * m ^ 2 / (2 * c) * J2N) =
          16 * d * lam ^ 2 * m ^ 2 * sig * (3 * lam ^ 2 * m ^ 2 * D) +
            16 * c * lam ^ 2 * m ^ 2 * (3 * lam ^ 2 * m ^ 2 / (2 * c) * J2N) -
            8 * d * lam ^ 2 * sig * (3 * lam ^ 2 * m ^ 2 * D) -
            8 * c * lam ^ 2 * (3 * lam ^ 2 * m ^ 2 / (2 * c) * J2N) -
            2 * sig * (3 * lam ^ 2 * m ^ 2 * D) +
            (2 * (1 / (2 * c * D) * M0) * (3 * lam ^ 2 * m ^ 2 * D)) +
            2 * (3 * lam ^ 2 * m ^ 2 / (2 * c) * J2N) := by
        ring
      rw [hlin2, hk0_term]
      field_simp [hc]
      dsimp only [M0, J2N]
      rw [← hD_def]
      ring_nf
  · rw [abcdCoeff1_two_two, abcdCoeff2_two_two]
    simp only [soln412J_one, soln412K_one]
    constructor <;> ring
  · rw [abcdCoeff1_two_three, abcdCoeff2_two_three]
    simp only [soln412J_two, soln412K_two]
    generalize sgn * √(8 * a * c + sig ^ 2 * (b - 2 * d) ^ 2) = S at hS_sq0 ⊢
    field_simp [hc]
    constructor
    · linear_combination
        (36 * lam ^ 4 * m ^ 4 * b * sig) * hS_sq0
    · ring_nf
      rw [hS_sq0]
      ring
  · exact abcdCoeff_two_four_eq_zero _ _ _ _ _ _ _ _ _

/-- The two-branch `j_1 = k_1 = 0` cnoidal traveling wave solves the Boussinesq $abcd$-PDE
system. -/
theorem soln412_isAbcdPdeSolution {a b c d lam m sig sgn : ℝ}
    (hc : c ≠ 0)
    (hdisc : 0 < 8 * a * c + sig ^ 2 * (b - 2 * d) ^ 2)
    (hden : sig * (b + 2 * d) + sgn * √(8 * a * c + sig ^ 2 * (b - 2 * d) ^ 2) ≠ 0)
    (hlam : 0 < lam)
    (hsig : sig ≠ 0)
    (hm : m ∈ Set.Ioc (0 : ℝ) 1)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    IsAbcdPdeSolution a b c d
      (fun x t ↦ cnoidalEval (soln412J a b c d lam m sig sgn) 2 lam m (x - sig * t))
      (fun x t ↦ cnoidalEval (soln412K a b c d lam m sig sgn) 2 lam m (x - sig * t)) :=
  isAbcdPdeSolution_of_isAbcdOdeSolution
    (soln412_isAbcdOdeSolution hc hdisc hden hlam hsig hm hsgn)

/-- Spatial periodicity of the two-branch `j_1 = k_1 = 0` cnoidal profiles for `m ∈ (0, 1)`. -/
theorem soln412_periodic {a b c d lam m sig sgn : ℝ}
    (hlam : 0 < lam)
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) :
    Function.Periodic (cnoidalEval (soln412J a b c d lam m sig sgn) 2 lam m)
        (4 * legendreK m / lam) ∧
      Function.Periodic (cnoidalEval (soln412K a b c d lam m sig sgn) 2 lam m)
        (4 * legendreK m / lam) := by
  have hm_sq : m ^ 2 < 1 := by nlinarith [hm.1, hm.2]
  exact ⟨cnoidalEval_periodic hm_sq hlam.ne' _ 2, cnoidalEval_periodic hm_sq hlam.ne' _ 2⟩

/-- Dispersion-sum and hypothesis verification for the top-sign instantiation
`lam = 1, m = 1/√2, sig = 1, a = 1, b = -8/3, c = 1, d = 1, sgn = 1`. -/
theorem fig412a_valid :
    (1 : ℝ) + (-8 / 3) + 1 + 1 = 1 / 3 ∧
      (1 : ℝ) ≠ 0 ∧
      0 < 8 * (1 : ℝ) * 1 + (1 : ℝ) ^ 2 * (-8 / 3 - 2 * 1) ^ 2 ∧
      (1 : ℝ) * (-8 / 3 + 2 * 1) +
        (1 : ℝ) * √(8 * (1 : ℝ) * 1 + (1 : ℝ) ^ 2 * (-8 / 3 - 2 * 1) ^ 2) ≠ 0 ∧
      (0 : ℝ) < 1 ∧
      (1 : ℝ) ≠ 0 ∧
      (1 / √2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 ∧
      ((1 : ℝ) = 1 ∨ (1 : ℝ) = -1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, by norm_num, by norm_num, ?_, Or.inl rfl⟩
  · intro h0
    have hsqrt : √(8 * (1 : ℝ) * 1 + (1 : ℝ) ^ 2 * (-8 / 3 - 2 * 1) ^ 2) = 2 / 3 := by linarith
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hsqrt
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  · have hsqrt2_pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
    refine ⟨div_pos zero_lt_one hsqrt2_pos, ?_⟩
    rw [div_le_one hsqrt2_pos]
    calc
      (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √2 := Real.sqrt_le_sqrt (by norm_num)

/-- Dispersion-sum and hypothesis verification for the bottom-sign instantiation
`lam = 1/2, m = 1/4, sig = -1/3, a = 0, b = -1, c = -2/3, d = 2, sgn = -1`. -/
theorem fig412b_valid :
    (0 : ℝ) + (-1) + (-2 / 3) + 2 = 1 / 3 ∧
      (-2 / 3 : ℝ) ≠ 0 ∧
      0 < 8 * (0 : ℝ) * (-2 / 3) + (-1 / 3 : ℝ) ^ 2 * (-1 - 2 * 2) ^ 2 ∧
      (-1 / 3 : ℝ) * (-1 + 2 * 2) +
        (-1 : ℝ) * √(8 * (0 : ℝ) * (-2 / 3) + (-1 / 3 : ℝ) ^ 2 * (-1 - 2 * 2) ^ 2) ≠ 0 ∧
      (0 : ℝ) < 1 / 2 ∧
      (-1 / 3 : ℝ) ≠ 0 ∧
      (1 / 4 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 ∧
      ((-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, by norm_num, by norm_num,
    by norm_num, Or.inr rfl⟩
  have h25 : √(8 * (0 : ℝ) * (-2 / 3) + (-1 / 3 : ℝ) ^ 2 * (-1 - 2 * 2) ^ 2) = 5 / 3 := by
    have heq : 8 * (0 : ℝ) * (-2 / 3) + (-1 / 3 : ℝ) ^ 2 * (-1 - 2 * 2) ^ 2 = (5 / 3) ^ 2 := by
      norm_num
    rw [heq, Real.sqrt_sq (by norm_num)]
  rw [h25]
  norm_num

/-! ### Semi-trivial solutions (`a = b = 0`, `η ≡ -1`) and BBM reduction -/

/-- Cnoidal coefficients `j_r` for the semi-trivial solution family (`η ≡ -1`). -/
def soln43J : ℕ → ℝ
  | 0 => -1
  | _ + 1 => 0

/-- Cnoidal coefficients `k_r` for the semi-trivial solution family at `a = b = 0`. -/
def soln43K (d lam m sig : ℝ) : ℕ → ℝ
  | 0 => -8 * d * lam ^ 2 * m ^ 2 * sig + 4 * d * lam ^ 2 * sig + sig
  | 1 => 0
  | 2 => 12 * d * lam ^ 2 * m ^ 2 * sig
  | _ + 3 => 0

/-- Zeroth coefficient of `soln43J`. -/
@[simp]
theorem soln43J_zero : soln43J 0 = -1 :=
  rfl

/-- Positive-index coefficients of `soln43J` vanish. -/
@[simp]
theorem soln43J_succ (r : ℕ) : soln43J (r + 1) = 0 :=
  rfl

/-- Zeroth coefficient of `soln43K`. -/
@[simp]
theorem soln43K_zero (d lam m sig : ℝ) :
    soln43K d lam m sig 0 = -8 * d * lam ^ 2 * m ^ 2 * sig + 4 * d * lam ^ 2 * sig + sig :=
  rfl

/-- First coefficient of `soln43K`. -/
@[simp]
theorem soln43K_one (d lam m sig : ℝ) : soln43K d lam m sig 1 = 0 :=
  rfl

/-- Second coefficient of `soln43K`. -/
@[simp]
theorem soln43K_two (d lam m sig : ℝ) :
    soln43K d lam m sig 2 = 12 * d * lam ^ 2 * m ^ 2 * sig :=
  rfl

/-- Higher coefficients (`r ≥ 3`) of `soln43K` vanish. -/
@[simp]
theorem soln43K_of_three_le (d lam m sig : ℝ) {r : ℕ} (hr : 3 ≤ r) :
    soln43K d lam m sig r = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rfl

/-- Constant evaluation of the semi-trivial profile `cnoidalEval soln43J 2 lam m`. -/
theorem cnoidalEval_soln43J (lam m ξ : ℝ) :
    cnoidalEval soln43J 2 lam m ξ = -1 := by
  simp [cnoidalEval_def]

/-- The semi-trivial cnoidal family solves the traveling-wave $abcd$-ODE system at `a = b = 0`. -/
theorem soln43_isAbcdOdeSolution {c d lam m sig : ℝ}
    (hlam : 0 < lam)
    (hsig : sig ≠ 0)
    (hm : m ∈ Set.Ioc (0 : ℝ) 1) :
    IsAbcdOdeSolution 0 0 c d sig
      (cnoidalEval soln43J 2 lam m)
      (cnoidalEval (soln43K d lam m sig) 2 lam m) := by
  have hm_sq : m ^ 2 ≤ 1 := by nlinarith [hm.1, hm.2]
  rw [isAbcdOdeSolution_cnoidalEval_iff hlam.ne' hm_sq]
  intro q hq
  interval_cases q
  · rw [abcdCoeff1_two_zero, abcdCoeff2_two_zero]
    simp only [soln43J_succ, soln43K_one]
    constructor <;> ring
  · constructor
    · rw [abcdCoeff1_two_one]
      simp only [soln43J_zero, soln43J_succ, soln43K_zero, soln43K_one, soln43K_two]
      ring
    · have hdiv : abcdCoeff2 soln43J (soln43K d lam m sig) 2 c d lam m sig 1 / sig = 0 := by
        rw [abcdCoeff2_two_one]
        simp only [soln43J_succ, soln43K_zero, soln43K_one, soln43K_two]
        field_simp [hsig]
        ring
      exact (div_eq_zero_iff.mp hdiv).resolve_right hsig
  · rw [abcdCoeff1_two_two, abcdCoeff2_two_two]
    simp only [soln43J_succ, soln43K_one]
    constructor <;> ring
  · rw [abcdCoeff1_two_three, abcdCoeff2_two_three]
    simp only [soln43J_succ, soln43K_two]
    constructor <;> ring
  · exact abcdCoeff_two_four_eq_zero _ _ _ _ _ _ _ _ _

/-- The semi-trivial cnoidal traveling wave solves the Boussinesq $abcd$-PDE system at
`a = b = 0`. -/
theorem soln43_isAbcdPdeSolution {c d lam m sig : ℝ}
    (hlam : 0 < lam)
    (hsig : sig ≠ 0)
    (hm : m ∈ Set.Ioc (0 : ℝ) 1) :
    IsAbcdPdeSolution 0 0 c d
      (fun x t ↦ cnoidalEval soln43J 2 lam m (x - sig * t))
      (fun x t ↦ cnoidalEval (soln43K d lam m sig) 2 lam m (x - sig * t)) :=
  isAbcdPdeSolution_of_isAbcdOdeSolution (soln43_isAbcdOdeSolution hlam hsig hm)

/-- Spatial periodicity of the semi-trivial cnoidal profiles for `m ∈ (0, 1)`. -/
theorem soln43_periodic {d lam m sig : ℝ}
    (hlam : 0 < lam)
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) :
    Function.Periodic (cnoidalEval soln43J 2 lam m) (4 * legendreK m / lam) ∧
      Function.Periodic (cnoidalEval (soln43K d lam m sig) 2 lam m) (4 * legendreK m / lam) := by
  have hm_sq : m ^ 2 < 1 := by nlinarith [hm.1, hm.2]
  exact ⟨cnoidalEval_periodic hm_sq hlam.ne' _ 2, cnoidalEval_periodic hm_sq hlam.ne' _ 2⟩

/-- Evaluation of the Boussinesq $abcd$-PDE system at `a = 0` and `η ≡ -1` reduces equivalently
to the Benjamin–Bona–Mahony (BBM) equation `w_t + w * w_x - d * w_{xxt} = 0`. -/
theorem isAbcdPdeSolution_eta_neg_one_iff (b c d : ℝ) (w : ℝ → ℝ → ℝ) :
    IsAbcdPdeSolution 0 b c d (fun _ _ ↦ -1) w ↔
      ContDiff ℝ 3 (Function.uncurry w) ∧
        ∀ x t : ℝ,
          deriv (fun s ↦ w x s) t + w x t * deriv (fun y ↦ w y t) x -
            d * deriv (fun s ↦ deriv (deriv (fun y ↦ w y s)) x) t = 0 := by
  rw [isAbcdPdeSolution_def]
  have hconst_cd : ContDiff ℝ 3 (Function.uncurry (fun _ _ : ℝ ↦ (-1 : ℝ))) := contDiff_const
  constructor
  · rintro ⟨_, hw, hpde⟩
    refine ⟨hw, fun x t ↦ ?_⟩
    have h2 := (hpde x t).2
    have hηx : deriv (fun _ : ℝ ↦ (-1 : ℝ)) x = 0 := congrFun (deriv_const' (-1 : ℝ)) x
    have hηxxx : deriv (deriv (deriv (fun _ : ℝ ↦ (-1 : ℝ)))) x = 0 := by
      simp [deriv_const']
    rw [hηx, hηxxx, mul_zero, add_zero, add_zero] at h2
    exact h2
  · rintro ⟨hw, hbbm⟩
    refine ⟨hconst_cd, hw, fun x t ↦ ⟨?_, ?_⟩⟩
    · simp [deriv_const']
    · have hηx : deriv (fun _ : ℝ ↦ (-1 : ℝ)) x = 0 := congrFun (deriv_const' (-1 : ℝ)) x
      have hηxxx : deriv (deriv (deriv (fun _ : ℝ ↦ (-1 : ℝ)))) x = 0 := by
        simp [deriv_const']
      rw [hηx, hηxxx, mul_zero, add_zero, add_zero]
      exact hbbm x t

end Papers.arxiv_2402_16756

end
