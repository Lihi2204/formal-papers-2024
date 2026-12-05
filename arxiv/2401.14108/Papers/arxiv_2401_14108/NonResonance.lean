/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2401_14108.Model

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Int.GCD

/-!
# Non-Resonance Criteria, Rational Phase Shifts, and Resonant-Mode Bounds

This module formalizes Remark 1 of `arXiv:2401.14108v1`: explicit positive resolvent lower
bounds $\Theta_1$ (`2π`-integer phase shifts with $\lambda > 1/2$), $\Theta_2$ (undamped
rational phase shifts $p = (p_1 / p_2)\pi$), and $\Theta_3$ (damped rational phase shifts
with finitely many resonant modes), exact parity characterization of
$M_1 = \{\cos(kp) \mid k \in \mathbb{Z} \setminus \{0\}\}$ versus
$M_2 = \{\cos(k\pi / p_2) \mid 0 \le k < 2 p_2\}$, and the sharp upper bound
$\#\{\text{resonant modes}\} \le 2(p_2 + 1)$.

## Main declarations

* `thetaOne`, `remark_one_1`: Remark 1.1 positive lower bound
  $\Theta \ge \Theta_1 > 0$ for $p \in 2\pi\mathbb{Z}$ and $\lambda > 1/2$.
* `resCosSetOne`, `resCosSetTwo`,
  `resCosSetOne_subset_two`, `resCosSetOne_eq_two_of_odd`,
  `resCosSetOne_eq_even_ssubset_two`: exact relationship between $M_1$ and
  $M_2$ from `\eqref{eqRem1.1}` according to the parity of $p_1$.
* `thetaTwo`, `remark_one_2`: Remark 1.2 undamped resolvent
  bound $\Theta \ge \Theta_2 > 0$ under `\eqref{eqRem1.2}` and `\eqref{eqRem1.3}`.
* `resonantModes`, `resonantModes_finite`,
  `resonantModes_card_le`: finiteness and sharp cardinality bound
  $\le 2(p_2 + 1)$ for resonant modes `\eqref{eqRem1.4}`.
* `thetaThree`, `remark_one_3`: Remark 1.3 damped resolvent
  bound $\Theta \ge \Theta_3 > 0$ without non-resonance `\eqref{eqRem1.2}`.

## Source correspondence

* `P3.tex` (`\label{Rem1}`, `\eqref{eqRem1.1}`–`\eqref{eqRem1.4}`):
  * Remark 1.1: `thetaOne`, `remark_one_1`.
  * Remark 1.2 (`\eqref{eqRem1.1}`–`\eqref{eqRem1.4}`): `resCosSetOne`,
    `resCosSetTwo`, `resCosSetOne_eq_two_of_odd`,
    `resCosSetOne_eq_even_ssubset_two`, `thetaTwo`,
    `remark_one_2`, `resonantModes`,
    `resonantModes_finite`, `resonantModes_card_le`.
  * Remark 1.3: `thetaThree`, `remark_one_3`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2401_14108

/-! ### Remark 1.1: integer `2π` phase shifts -/

section RemarkOne

/-- Explicit spectral lower bound $\Theta_1 := \min\{1, \omega^2(2\lambda - 1)\}$ for integer
multiples of $2\pi$. -/
def thetaOne (la ω : ℝ) : ℝ := min 1 (ω ^ 2 * (2 * la - 1))

/-- Definitional equation for `thetaOne`. -/
theorem thetaOne_def (la ω : ℝ) : thetaOne la ω = min 1 (ω ^ 2 * (2 * la - 1)) := (rfl)

/-- If $p \in 2\pi\mathbb{Z}$ and $\lambda > 1/2$, then
$\Theta \ge \Theta_1 = \min\{1, \omega^2(2\lambda - 1)\} > 0$. -/
theorem remark_one_1 (γ la ω p : ℝ) (hla : 1 / 2 < la) (hω : 0 < ω)
    (hp : ∃ m : ℤ, p = (m : ℝ) * (2 * Real.pi)) :
    0 < thetaOne la ω ∧ thetaOne la ω ≤ theta γ la ω p ∧ 0 < theta γ la ω p := by
  obtain ⟨m, rfl⟩ := hp
  have hpos1 : 0 < thetaOne la ω :=
    lt_min zero_lt_one (mul_pos (sq_pos_of_pos hω) (by linarith))
  have hle : thetaOne la ω ≤ theta γ la ω ((m : ℝ) * (2 * Real.pi)) := by
    rw [theta_def]
    refine le_csInf (Set.range_nonempty (linSymbolWeight γ la ω ((m : ℝ) * (2 * Real.pi)))) ?_
    rintro _ ⟨k, rfl⟩
    by_cases hk : k = 0
    · subst hk
      rw [linSymbolWeight_zero_mode, thetaOne_def]
      exact min_le_left 1 (ω ^ 2 * (2 * la - 1))
    · rw [linSymbolWeight_of_ne_zero _ _ _ _ hk]
      have hcos : Real.cos ((k : ℝ) * ((m : ℝ) * (2 * Real.pi))) = 1 := by
        rw [show (k : ℝ) * ((m : ℝ) * (2 * Real.pi)) = ((k * m : ℤ) : ℝ) * (2 * Real.pi) by
          push_cast; ring]
        exact Real.cos_int_mul_two_pi (k * m)
      rw [hcos, mul_one]
      have hk2 : 0 ≤ 1 / (k : ℝ) ^ 2 := by positivity
      have hnonneg : 0 ≤ γ ^ 2 * ω ^ 2 / (k : ℝ) ^ 2 := by positivity
      have h0 : 0 ≤ ω ^ 2 * (2 * la - 1) := mul_nonneg (sq_nonneg ω) (by linarith)
      have hsq : (ω ^ 2 * (2 * la - 1)) ^ 2 ≤
          (1 / (k : ℝ) ^ 2 + ω ^ 2 * (2 * la - 1)) ^ 2 + γ ^ 2 * ω ^ 2 / (k : ℝ) ^ 2 := by
        have hsq1 : (ω ^ 2 * (2 * la - 1)) ^ 2 ≤
            (1 / (k : ℝ) ^ 2 + ω ^ 2 * (2 * la - 1)) ^ 2 :=
          pow_le_pow_left₀ h0 (le_add_of_nonneg_left hk2) 2
        linarith
      rw [thetaOne_def]
      exact (min_le_right 1 _).trans (Real.le_sqrt_of_sq_le hsq)
  exact ⟨hpos1, hle, hpos1.trans_le hle⟩

/-! ### Rational phase-shift cosine sets `M₁` and `M₂` -/

/-- The set $M_1 := \{\cos(kp) \mid k \in \mathbb{Z} \setminus \{0\}\}$ of nonzero-mode phase
cosines. -/
def resCosSetOne (p : ℝ) : Set ℝ :=
  {x : ℝ | ∃ k : ℤ, k ≠ 0 ∧ x = Real.cos ((k : ℝ) * p)}

/-- Definitional equation for `resCosSetOne`. -/
theorem resCosSetOne_def (p : ℝ) :
    resCosSetOne p = {x : ℝ | ∃ k : ℤ, k ≠ 0 ∧ x = Real.cos ((k : ℝ) * p)} := by rfl

/-- Membership characterization for `resCosSetOne p`. -/
@[simp, grind =] theorem mem_resCosSetOne_iff {p x : ℝ} :
    x ∈ resCosSetOne p ↔ ∃ k : ℤ, k ≠ 0 ∧ x = Real.cos ((k : ℝ) * p) := Iff.rfl

/-- The finite set $M_2 := \{\cos(k\pi / p_2) \mid k \in \{0, \dots, 2 p_2 - 1\}\}$ of rational
phase cosines with denominator $p_2$. -/
def resCosSetTwo (p₂ : ℕ) : Set ℝ :=
  {x : ℝ | ∃ k : ℕ, k < 2 * p₂ ∧ x = Real.cos ((k : ℝ) * Real.pi / p₂)}

/-- Definitional equation for `resCosSetTwo`. -/
theorem resCosSetTwo_def (p₂ : ℕ) :
    resCosSetTwo p₂ = {x : ℝ | ∃ k : ℕ, k < 2 * p₂ ∧ x = Real.cos ((k : ℝ) * Real.pi / p₂)} := by
  rfl

/-- Membership characterization for `resCosSetTwo p₂`. -/
@[simp, grind =] theorem mem_resCosSetTwo_iff {p₂ : ℕ} {x : ℝ} :
    x ∈ resCosSetTwo p₂ ↔ ∃ k : ℕ, k < 2 * p₂ ∧ x = Real.cos ((k : ℝ) * Real.pi / p₂) := Iff.rfl

/-- Inclusion $M_1 \subseteq M_2$ for rational multiples $p = \frac{p_1}{p_2}\pi$. -/
theorem resCosSetOne_subset_two {p : ℝ} {p₁ : ℤ} {p₂ : ℕ} (hp₂ : 0 < p₂)
    (hp : p = (p₁ : ℝ) / p₂ * Real.pi) :
    resCosSetOne p ⊆ resCosSetTwo p₂ := by
  rintro _ ⟨k, _, rfl⟩
  let m : ℤ := 2 * (p₂ : ℤ)
  have hm : 0 < m := by omega
  let r : ℤ := (k * p₁) % m
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hm.ne'
  have hrm : r < m := Int.emod_lt_of_pos _ hm
  let q : ℤ := (k * p₁) / m
  have hdiv : m * q + r = k * p₁ := Int.mul_ediv_add_emod (k * p₁) m
  have hr_cast : (r.natAbs : ℝ) = (r : ℝ) := by
    rw [← Int.cast_natCast r.natAbs, Int.natAbs_of_nonneg hr0]
  refine ⟨r.natAbs, by omega, ?_⟩
  rw [hr_cast, hp]
  have hp₂R : (p₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp₂.ne'
  have hangle : (k : ℝ) * ((p₁ : ℝ) / p₂ * Real.pi) =
      (r : ℝ) * Real.pi / p₂ + (q : ℝ) * (2 * Real.pi) := by
    have hdivR : (2 * (p₂ : ℝ)) * (q : ℝ) + (r : ℝ) = (k : ℝ) * (p₁ : ℝ) := by
      exact_mod_cast hdiv
    field_simp [hp₂R]
    linarith [hdivR]
  rw [hangle, Real.cos_add_int_mul_two_pi]

/-- When $p_1$ is odd and $\gcd(p_1, p_2) = 1$, $M_1 = M_2$. -/
theorem resCosSetOne_eq_two_of_odd {p : ℝ} {p₁ : ℤ} {p₂ : ℕ} (hp₂ : 0 < p₂)
    (hp : p = (p₁ : ℝ) / p₂ * Real.pi) (hcop : Int.gcd p₁ (p₂ : ℤ) = 1) (hodd : Odd p₁) :
    resCosSetOne p = resCosSetTwo p₂ := by
  refine subset_antisymm (resCosSetOne_subset_two hp₂ hp) ?_
  rintro _ ⟨j, _, rfl⟩
  have hcop2 : Int.gcd p₁ (2 * (p₂ : ℤ)) = 1 := by
    have h1 : Nat.Coprime p₁.natAbs p₂ := hcop
    have h2 : Nat.Coprime p₁.natAbs 2 := by
      rcases hodd with ⟨t, rfl⟩
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
    have hmul : Nat.Coprime p₁.natAbs (2 * p₂) := h2.mul_right h1
    change p₁.natAbs.gcd (2 * (p₂ : ℤ)).natAbs = 1
    rw [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl, Int.natAbs_natCast]
    exact hmul
  have hbez := Int.gcd_eq_gcd_ab p₁ (2 * (p₂ : ℤ))
  rw [hcop2, Int.ofNat_one] at hbez
  set a := Int.gcdA p₁ (2 * (p₂ : ℤ))
  set b := Int.gcdB p₁ (2 * (p₂ : ℤ))
  let k₀ : ℤ := if (j : ℤ) * a = 0 then 2 * (p₂ : ℤ) else (j : ℤ) * a
  have hk₀ : k₀ ≠ 0 := by
    dsimp [k₀]; split_ifs with hz
    · omega
    · exact hz
  have hmod : ∃ l : ℤ, k₀ * p₁ = j + l * (2 * (p₂ : ℤ)) := by
    dsimp [k₀]; split_ifs with hz
    · have hjmul : (j : ℤ) = p₁ * ((j : ℤ) * a) + (2 * (p₂ : ℤ)) * ((j : ℤ) * b) := by
        nlinarith [hbez]
      rw [hz, mul_zero, zero_add] at hjmul
      refine ⟨p₁ - (j : ℤ) * b, ?_⟩
      linarith
    · refine ⟨-((j : ℤ) * b), ?_⟩
      nlinarith [hbez]
  rcases hmod with ⟨l, hl⟩
  refine ⟨k₀, hk₀, ?_⟩
  rw [hp]
  have hp₂R : (p₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp₂.ne'
  have hangle : (k₀ : ℝ) * ((p₁ : ℝ) / p₂ * Real.pi) =
      (j : ℝ) * Real.pi / p₂ + (l : ℝ) * (2 * Real.pi) := by
    have hlR : (k₀ : ℝ) * (p₁ : ℝ) = (j : ℝ) + (l : ℝ) * (2 * (p₂ : ℝ)) := by exact_mod_cast hl
    field_simp [hp₂R]
    linarith [hlR]
  rw [hangle, Real.cos_add_int_mul_two_pi]

/-- When $p_1$ is even and $\gcd(p_1, p_2) = 1$,
$M_1 = \{\cos(2 k \pi / p_2) \mid k \in \{0, \dots, p_2 - 1\}\} \subsetneq M_2$. -/
theorem resCosSetOne_eq_even_ssubset_two {p : ℝ} {p₁ : ℤ} {p₂ : ℕ} (hp₂ : 0 < p₂)
    (hp : p = (p₁ : ℝ) / p₂ * Real.pi) (hcop : Int.gcd p₁ (p₂ : ℤ) = 1) (heven : Even p₁) :
    resCosSetOne p = {x : ℝ | ∃ k : ℕ, k < p₂ ∧ x = Real.cos (2 * (k : ℝ) * Real.pi / p₂)} ∧
      resCosSetOne p ⊂ resCosSetTwo p₂ := by
  rcases heven with ⟨q₁, rfl⟩
  have hcop' : Int.gcd q₁ (p₂ : ℤ) = 1 := by
    have hnat : Nat.Coprime (q₁ + q₁).natAbs p₂ := hcop
    rw [show (q₁ + q₁).natAbs = 2 * q₁.natAbs by omega] at hnat
    exact hnat.coprime_dvd_left (dvd_mul_left q₁.natAbs 2)
  have hp₂R : (p₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp₂.ne'
  have hM1 : resCosSetOne p =
      {x : ℝ | ∃ k : ℕ, k < p₂ ∧ x = Real.cos (2 * (k : ℝ) * Real.pi / p₂)} := by
    ext x
    constructor
    · rintro ⟨k, _, rfl⟩
      let r : ℤ := (k * q₁) % (p₂ : ℤ)
      have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
      have hrp : r < (p₂ : ℤ) := Int.emod_lt_of_pos _ (by omega)
      have hdiv : (p₂ : ℤ) * ((k * q₁) / (p₂ : ℤ)) + r = k * q₁ :=
        Int.mul_ediv_add_emod (k * q₁) (p₂ : ℤ)
      have hr_cast : (r.natAbs : ℝ) = (r : ℝ) := by
        rw [← Int.cast_natCast r.natAbs, Int.natAbs_of_nonneg hr0]
      refine ⟨r.natAbs, by omega, ?_⟩
      rw [hr_cast, hp]
      have hdivR : (p₂ : ℝ) * (((k * q₁) / (p₂ : ℤ) : ℤ) : ℝ) + (r : ℝ) = (k : ℝ) * (q₁ : ℝ) := by
        exact_mod_cast hdiv
      have hangle : (k : ℝ) * (((q₁ + q₁ : ℤ) : ℝ) / p₂ * Real.pi) =
          2 * (r : ℝ) * Real.pi / p₂ + (((k * q₁) / (p₂ : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast
        field_simp [hp₂R]
        linarith [hdivR]
      rw [hangle, Real.cos_add_int_mul_two_pi]
    · rintro ⟨j, _, rfl⟩
      have hbez := Int.gcd_eq_gcd_ab q₁ (p₂ : ℤ)
      rw [hcop', Int.ofNat_one] at hbez
      set a := Int.gcdA q₁ (p₂ : ℤ)
      set b := Int.gcdB q₁ (p₂ : ℤ)
      let k₀ : ℤ := if (j : ℤ) * a = 0 then (p₂ : ℤ) else (j : ℤ) * a
      have hk₀ : k₀ ≠ 0 := by
        dsimp [k₀]; split_ifs with hz
        · omega
        · exact hz
      have hmod : ∃ l : ℤ, k₀ * q₁ = j + l * (p₂ : ℤ) := by
        dsimp [k₀]; split_ifs with hz
        · have hjmul : (j : ℤ) = q₁ * ((j : ℤ) * a) + (p₂ : ℤ) * ((j : ℤ) * b) := by
            nlinarith [hbez]
          rw [hz, mul_zero, zero_add] at hjmul
          refine ⟨q₁ - (j : ℤ) * b, ?_⟩
          linarith
        · refine ⟨-((j : ℤ) * b), ?_⟩
          nlinarith [hbez]
      rcases hmod with ⟨l, hl⟩
      refine ⟨k₀, hk₀, ?_⟩
      rw [hp]
      have hlR : (k₀ : ℝ) * (q₁ : ℝ) = (j : ℝ) + (l : ℝ) * (p₂ : ℝ) := by exact_mod_cast hl
      have hangle : (k₀ : ℝ) * (((q₁ + q₁ : ℤ) : ℝ) / p₂ * Real.pi) =
          2 * (j : ℝ) * Real.pi / p₂ + (l : ℝ) * (2 * Real.pi) := by
        push_cast
        field_simp [hp₂R]
        linarith [hlR]
      rw [hangle, Real.cos_add_int_mul_two_pi]
  refine ⟨hM1, ssubset_iff_subset_ne.mpr ⟨resCosSetOne_subset_two hp₂ hp, fun heq ↦ ?_⟩⟩
  have hmem2 : Real.cos ((1 : ℕ) * Real.pi / p₂) ∈ resCosSetTwo p₂ := ⟨1, by omega, rfl⟩
  rw [← heq, hM1] at hmem2
  rcases hmem2 with ⟨k, _, hcos⟩
  rw [Real.cos_eq_cos_iff] at hcos
  rcases hcos with ⟨l, hcase | hcase⟩
  · have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hmul : 2 * (k : ℝ) = 2 * (l : ℝ) * (p₂ : ℝ) + (1 : ℕ) := by
      have hmul' : (2 * (k : ℝ) * Real.pi / p₂) * p₂ / Real.pi =
          (2 * (l : ℝ) * Real.pi + (1 : ℕ) * Real.pi / p₂) * p₂ / Real.pi := by
        rw [hcase]
      field_simp [hp₂R, hpi.ne'] at hmul'
      linarith [hmul']
    have hint : 2 * (k : ℤ) = 2 * l * (p₂ : ℤ) + 1 := by exact_mod_cast hmul
    have hdvd : (2 : ℤ) ∣ 1 := ⟨(k : ℤ) - l * (p₂ : ℤ), by linarith⟩
    norm_num at hdvd
  · have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hmul : 2 * (k : ℝ) = 2 * (l : ℝ) * (p₂ : ℝ) - (1 : ℕ) := by
      have hmul' : (2 * (k : ℝ) * Real.pi / p₂) * p₂ / Real.pi =
          (2 * (l : ℝ) * Real.pi - (1 : ℕ) * Real.pi / p₂) * p₂ / Real.pi := by
        rw [hcase]
      field_simp [hp₂R, hpi.ne'] at hmul'
      linarith [hmul']
    have hint : 2 * (k : ℤ) = 2 * l * (p₂ : ℤ) - 1 := by exact_mod_cast hmul
    have hdvd : (2 : ℤ) ∣ 1 := ⟨l * (p₂ : ℤ) - (k : ℤ), by linarith⟩
    norm_num at hdvd

/-! ### Remarks 1.2–1.3: undamped/damped rational criteria and resonant modes -/

/-- Explicit undamped spectral lower bound $\Theta_2$ for rational phase shifts. -/
def thetaTwo (la ω p : ℝ) : ℝ :=
  min 1 (sInf ((fun k : ℤ ↦ ω ^ 2 * |1 / (ω ^ 2 * (k : ℝ) ^ 2) +
    2 * la * Real.cos ((k : ℝ) * p) - 1|) '' {k : ℤ | k ≠ 0}))

/-- Definitional equation for `thetaTwo`. -/
theorem thetaTwo_def (la ω p : ℝ) :
    thetaTwo la ω p =
      min 1 (sInf ((fun k : ℤ ↦ ω ^ 2 * |1 / (ω ^ 2 * (k : ℝ) ^ 2) +
        2 * la * Real.cos ((k : ℝ) * p) - 1|) '' {k : ℤ | k ≠ 0})) := (rfl)

private theorem min_abs_M2_pos {la : ℝ} {p₂ : ℕ} (hp₂ : 0 < p₂)
    (hM₂ : ∀ x ∈ resCosSetTwo p₂, 2 * la * x - 1 ≠ 0) :
    ∃ δ₀ > 0, ∀ j : ℕ, j < 2 * p₂ → δ₀ ≤ |2 * la * Real.cos ((j : ℝ) * Real.pi / p₂) - 1| := by
  let S := Finset.range (2 * p₂)
  have hS : S.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  let g : ℕ → ℝ := fun j ↦ |2 * la * Real.cos ((j : ℝ) * Real.pi / p₂) - 1|
  refine ⟨S.inf' hS g, ?_, fun j hj ↦ Finset.inf'_le g (Finset.mem_range.mpr hj)⟩
  rw [gt_iff_lt, Finset.lt_inf'_iff]
  intro j hj
  rw [abs_pos]
  exact hM₂ _ ⟨j, Finset.mem_range.mp hj, rfl⟩

private theorem inf_nonres_pos_aux {la ω p : ℝ} {p₁ : ℤ} {p₂ : ℕ} (hω : 0 < ω)
    (hp₂ : 0 < p₂) (hp : p = (p₁ : ℝ) / p₂ * Real.pi)
    (hM₂ : ∀ x ∈ resCosSetTwo p₂, 2 * la * x - 1 ≠ 0)
    (S : Set ℤ) (hS_ne : S.Nonempty) (hS_sub : S ⊆ {k : ℤ | k ≠ 0})
    (hres : ∀ k ∈ S, ω ^ 2 ≠ 1 / ((k : ℝ) ^ 2 * (1 - 2 * la * Real.cos ((k : ℝ) * p)))) :
    0 < sInf ((fun k : ℤ ↦ ω ^ 2 * |1 / (ω ^ 2 * (k : ℝ) ^ 2) +
      2 * la * Real.cos ((k : ℝ) * p) - 1|) '' S) := by
  classical
  obtain ⟨δ₀, _, hδ₀⟩ := min_abs_M2_pos hp₂ hM₂
  have hcos_lb : ∀ k : ℤ, k ≠ 0 → δ₀ ≤ |2 * la * Real.cos ((k : ℝ) * p) - 1| := by
    intro k hk
    obtain ⟨j, hj, hj_eq⟩ := resCosSetOne_subset_two hp₂ hp ⟨k, hk, rfl⟩
    rw [hj_eq]
    exact hδ₀ j hj
  let N : ℕ := Nat.ceil (Real.sqrt (2 / (ω ^ 2 * δ₀))) + 1
  let F : Finset ℤ := (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun k ↦ k ∈ S
  have hterm_pos : ∀ k ∈ S,
      0 < ω ^ 2 * |1 / (ω ^ 2 * (k : ℝ) ^ 2) + 2 * la * Real.cos ((k : ℝ) * p) - 1| := by
    intro k hkS
    have hk : k ≠ 0 := hS_sub hkS
    have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hcos_ne : 1 - 2 * la * Real.cos ((k : ℝ) * p) ≠ 0 := by
      have hne := hM₂ _ (resCosSetOne_subset_two hp₂ hp ⟨k, hk, rfl⟩)
      exact fun h0 ↦ hne (by linarith)
    have hneq := hres k hkS
    refine mul_pos (sq_pos_of_pos hω) (abs_pos.mpr fun hz ↦ hneq ?_)
    have h1 : 1 / (ω ^ 2 * (k : ℝ) ^ 2) = 1 - 2 * la * Real.cos ((k : ℝ) * p) := by linarith
    field_simp [hkR, hω.ne', hcos_ne] at h1 ⊢
    linarith [h1]
  let c : ℝ := if hF : F.Nonempty then
      min (ω ^ 2 * (δ₀ / 2)) (F.inf' hF fun k ↦ ω ^ 2 * |1 / (ω ^ 2 * (k : ℝ) ^ 2) +
        2 * la * Real.cos ((k : ℝ) * p) - 1|)
    else ω ^ 2 * (δ₀ / 2)
  have hc_pos : 0 < c := by
    dsimp [c]
    split_ifs with hF
    · refine lt_min (by positivity) ?_
      rw [Finset.lt_inf'_iff]
      intro k hkF
      exact hterm_pos k (Finset.mem_filter.mp hkF).2
    · positivity
  refine hc_pos.trans_le (le_csInf (hS_ne.image _) ?_)
  rintro _ ⟨k, hkS, rfl⟩
  have hk : k ≠ 0 := hS_sub hkS
  by_cases hkn : k.natAbs ≤ N
  · have hkF : k ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), hkS⟩
    have hFne : F.Nonempty := ⟨k, hkF⟩
    have hc_eq : c = min (ω ^ 2 * (δ₀ / 2))
        (F.inf' hFne fun k ↦ ω ^ 2 * |1 / (ω ^ 2 * (k : ℝ) ^ 2) +
          2 * la * Real.cos ((k : ℝ) * p) - 1|) := by
      simp [c, hFne]
    rw [hc_eq]
    exact (min_le_right _ _).trans (Finset.inf'_le _ hkF)
  · have hN_gt : Real.sqrt (2 / (ω ^ 2 * δ₀)) < (N : ℝ) := by
      have hceil := Nat.le_ceil (Real.sqrt (2 / (ω ^ 2 * δ₀)))
      have h1 : (Nat.ceil (Real.sqrt (2 / (ω ^ 2 * δ₀))) : ℝ) < (N : ℝ) := by
        dsimp [N]; norm_num
      linarith
    have hk_gt : (N : ℝ) < |(k : ℝ)| := by
      have hlt : (N : ℝ) < (k.natAbs : ℝ) := by exact_mod_cast Nat.lt_of_not_ge hkn
      have hcast : (k.natAbs : ℝ) = |(k : ℝ)| := by
        rw [← Int.cast_natCast k.natAbs, Int.natCast_natAbs, Int.cast_abs]
      rwa [hcast] at hlt
    have hk_sq : 2 / (ω ^ 2 * δ₀) < (k : ℝ) ^ 2 := by
      have hsq : Real.sqrt (2 / (ω ^ 2 * δ₀)) ^ 2 < |(k : ℝ)| ^ 2 :=
        pow_lt_pow_left₀ (hN_gt.trans hk_gt) (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity), sq_abs] at hsq
    have hsmall : 1 / (ω ^ 2 * (k : ℝ) ^ 2) < δ₀ / 2 := by
      rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
      rw [div_lt_iff₀ (by positivity)] at hk_sq
      linarith
    have htri : δ₀ / 2 ≤ |1 / (ω ^ 2 * (k : ℝ) ^ 2) + 2 * la * Real.cos ((k : ℝ) * p) - 1| := by
      have hcos := hcos_lb k hk
      have hsub := abs_sub_abs_le_abs_add (2 * la * Real.cos ((k : ℝ) * p) - 1)
        (1 / (ω ^ 2 * (k : ℝ) ^ 2))
      have heq : 2 * la * Real.cos ((k : ℝ) * p) - 1 + 1 / (ω ^ 2 * (k : ℝ) ^ 2) =
          1 / (ω ^ 2 * (k : ℝ) ^ 2) + 2 * la * Real.cos ((k : ℝ) * p) - 1 := by ring
      have hpos_term : 0 ≤ 1 / (ω ^ 2 * (k : ℝ) ^ 2) :=
        div_nonneg zero_le_one (mul_nonneg (sq_nonneg ω) (sq_nonneg _))
      rw [heq, abs_of_nonneg hpos_term] at hsub
      linarith
    have hc_le : c ≤ ω ^ 2 * (δ₀ / 2) := by
      dsimp [c]; split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    exact hc_le.trans (mul_le_mul_of_nonneg_left htri (sq_nonneg ω))

private theorem linSymbolWeight_zero_damping_eq {la ω p : ℝ} (hω : 0 < ω) {k : ℤ} (hk : k ≠ 0) :
    linSymbolWeight 0 la ω p k =
      ω ^ 2 * |1 / (ω ^ 2 * (k : ℝ) ^ 2) + 2 * la * Real.cos ((k : ℝ) * p) - 1| := by
  rw [linSymbolWeight_of_ne_zero _ _ _ _ hk]
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  rw [show (0 : ℝ) ^ 2 * ω ^ 2 / (k : ℝ) ^ 2 = 0 by simp, add_zero, Real.sqrt_sq_eq_abs]
  calc
    |1 / (k : ℝ) ^ 2 + ω ^ 2 * (2 * la * Real.cos ((k : ℝ) * p) - 1)|
        = |ω ^ 2 * (1 / (ω ^ 2 * (k : ℝ) ^ 2) + 2 * la * Real.cos ((k : ℝ) * p) - 1)| := by
          congr 1; field_simp [hkR, hω.ne']; ring
    _ = ω ^ 2 * |1 / (ω ^ 2 * (k : ℝ) ^ 2) + 2 * la * Real.cos ((k : ℝ) * p) - 1| := by
          rw [abs_mul, abs_of_pos (sq_pos_of_pos hω)]

/-- Under $\gamma = 0$, $p = \frac{p_1}{p_2}\pi$, non-vanishing of $2\lambda M_2 - 1$, and
non-resonance of $\omega^2$, the spectral bound satisfies $\Theta \ge \Theta_2 > 0$. -/
theorem remark_one_2 (la ω p : ℝ) (hω : 0 < ω) {p₁ : ℤ} {p₂ : ℕ} (hp₂ : 0 < p₂)
    (hp : p = (p₁ : ℝ) / p₂ * Real.pi) (hM₂ : ∀ x ∈ resCosSetTwo p₂, 2 * la * x - 1 ≠ 0)
    (hres : ∀ k : ℤ, k ≠ 0 → ω ^ 2 ≠ 1 / ((k : ℝ) ^ 2 * (1 - 2 * la * Real.cos ((k : ℝ) * p)))) :
    0 < thetaTwo la ω p ∧ thetaTwo la ω p ≤ theta 0 la ω p ∧ 0 < theta 0 la ω p := by
  have hinf_pos := inf_nonres_pos_aux hω hp₂ hp hM₂ {k : ℤ | k ≠ 0} ⟨1, one_ne_zero⟩
    Subset.rfl hres
  have hpos2 : 0 < thetaTwo la ω p := lt_min zero_lt_one hinf_pos
  have heq : theta 0 la ω p = thetaTwo la ω p := by
    rw [theta_eq_min_one_sInf_ne_zero, thetaTwo_def]
    congr 2
    ext x
    constructor <;> rintro ⟨k, hk, rfl⟩ <;> refine ⟨k, hk, ?_⟩
    · exact (linSymbolWeight_zero_damping_eq hω hk).symm
    · exact linSymbolWeight_zero_damping_eq hω hk
  exact ⟨hpos2, heq.ge, heq ▸ hpos2⟩

/-- Set of resonant modes $k_0 \in \mathbb{Z} \setminus \{0\}$ satisfying
$\omega^2 = \frac{1}{k_0^2(1 - 2\lambda \cos(k_0 p))}$. -/
def resonantModes (la ω p : ℝ) : Set ℤ :=
  {k : ℤ | k ≠ 0 ∧ ω ^ 2 = 1 / ((k : ℝ) ^ 2 * (1 - 2 * la * Real.cos ((k : ℝ) * p)))}

theorem mem_resonantModes_iff {la ω p : ℝ} {k : ℤ} :
    k ∈ resonantModes la ω p ↔
      k ≠ 0 ∧ ω ^ 2 = 1 / ((k : ℝ) ^ 2 * (1 - 2 * la * Real.cos ((k : ℝ) * p))) := Iff.rfl

@[simp] theorem neg_mem_resonantModes_iff {la ω p : ℝ} {k : ℤ} :
    -k ∈ resonantModes la ω p ↔ k ∈ resonantModes la ω p := by
  simp [resonantModes]

theorem resonantModes_eq_linSymbol_zero {la ω p : ℝ} (hω : ω ≠ 0) :
    resonantModes la ω p = {k : ℤ | k ≠ 0 ∧ linSymbol 0 la ω p k = 0} := by
  ext k
  simp only [mem_resonantModes_iff, Set.mem_ofPred_eq, and_congr_right_iff]
  intro _
  have hcos : linSymbol 0 la ω p k =
      ((1 - ω ^ 2 * (k : ℝ) ^ 2 * (1 - 2 * la * Real.cos ((k : ℝ) * p)) : ℝ) : ℂ) := by
    have hc : Complex.cos (((k : ℝ) : ℂ) * (p : ℂ)) = ((Real.cos ((k : ℝ) * p) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_cos]
    rw [linSymbol_def, hc]
    push_cast; ring
  rw [hcos, Complex.ofReal_eq_zero]
  constructor
  · intro heq
    have hden : (k : ℝ) ^ 2 * (1 - 2 * la * Real.cos ((k : ℝ) * p)) ≠ 0 := by
      intro hz; rw [hz, div_zero] at heq; exact (sq_pos_of_ne_zero hω).ne' heq
    rw [eq_div_iff hden] at heq
    linarith [heq]
  · intro heq
    have hprod : ω ^ 2 * ((k : ℝ) ^ 2 * (1 - 2 * la * Real.cos ((k : ℝ) * p))) = 1 := by linarith
    have hden : (k : ℝ) ^ 2 * (1 - 2 * la * Real.cos ((k : ℝ) * p)) ≠ 0 := by
      intro hz; rw [hz, mul_zero] at hprod; norm_num at hprod
    rwa [eq_div_iff hden]

private theorem resonant_factor_pos {la ω p : ℝ} (hω : 0 < ω) {k : ℤ}
    (hk : k ∈ resonantModes la ω p) :
    ω ^ 2 * ((k : ℝ) ^ 2 * (1 - 2 * la * Real.cos ((k : ℝ) * p))) = 1 ∧
      0 < 1 - 2 * la * Real.cos ((k : ℝ) * p) := by
  rcases hk with ⟨hk0, hk⟩
  have hden : (k : ℝ) ^ 2 * (1 - 2 * la * Real.cos ((k : ℝ) * p)) ≠ 0 := by
    intro hz; rw [hz, div_zero] at hk; exact (sq_pos_of_pos hω).ne' hk
  have hprod : ω ^ 2 * ((k : ℝ) ^ 2 * (1 - 2 * la * Real.cos ((k : ℝ) * p))) = 1 :=
    (eq_div_iff hden).mp hk
  have hk2 : 0 < ω ^ 2 * (k : ℝ) ^ 2 :=
    mul_pos (sq_pos_of_pos hω) (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hk0))
  exact ⟨hprod, pos_of_mul_pos_right (show 0 < (ω ^ 2 * (k : ℝ) ^ 2) *
    (1 - 2 * la * Real.cos ((k : ℝ) * p)) by linarith) hk2.le⟩

/-- Finiteness of `resonantModes la ω p` for rational multiples $p = (p_1 / p_2)\pi$ when
$0 \notin 2\lambda M_2 - 1$ and $\omega \ne 0$. -/
theorem resonantModes_finite (la ω p : ℝ) (hω : 0 < ω) {p₁ : ℤ} {p₂ : ℕ} (hp₂ : 0 < p₂)
    (hp : p = (p₁ : ℝ) / p₂ * Real.pi) :
    (resonantModes la ω p).Finite := by
  let S : Finset ℕ := (Finset.range (2 * p₂)).filter
    fun j ↦ 0 < 1 - 2 * la * Real.cos ((j : ℝ) * Real.pi / p₂)
  by_cases hS : S.Nonempty
  · let δ := S.inf' hS fun j ↦ 1 - 2 * la * Real.cos ((j : ℝ) * Real.pi / p₂)
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      intro j hj
      exact (Finset.mem_filter.mp hj).2
    let N : ℤ := Nat.ceil (1 / (ω * Real.sqrt δ))
    refine (Set.finite_Icc (-N) N).subset fun k hkM ↦ ?_
    obtain ⟨hk_prod, hfac_pos⟩ := resonant_factor_pos hω hkM
    obtain ⟨j, hj, hj_eq⟩ := resCosSetOne_subset_two hp₂ hp ⟨k, hkM.1, rfl⟩
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hj_eq ▸ hfac_pos⟩
    have hδ_le : δ ≤ 1 - 2 * la * Real.cos ((k : ℝ) * p) := by
      rw [hj_eq]; exact Finset.inf'_le _ hjS
    have hk_sq : (k : ℝ) ^ 2 ≤ 1 / (ω ^ 2 * δ) := by
      rw [le_div_iff₀ (by positivity)]
      calc
        (k : ℝ) ^ 2 * (ω ^ 2 * δ) = ω ^ 2 * (k : ℝ) ^ 2 * δ := by ring
        _ ≤ ω ^ 2 * (k : ℝ) ^ 2 * (1 - 2 * la * Real.cos ((k : ℝ) * p)) :=
            mul_le_mul_of_nonneg_left hδ_le (by positivity)
        _ = 1 := by linarith
    have hk_abs : |(k : ℝ)| ≤ 1 / (ω * Real.sqrt δ) := by
      rw [← Real.sqrt_sq_eq_abs]
      refine (Real.sqrt_le_sqrt hk_sq).trans_eq ?_
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (sq_nonneg ω), Real.sqrt_sq hω.le]
    have hkN : |(k : ℝ)| ≤ (N : ℝ) := hk_abs.trans (Nat.le_ceil _)
    have hk_int : |k| ≤ N := by exact_mod_cast hkN
    exact abs_le.mp hk_int
  · have h_empty : resonantModes la ω p = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro k hkM
      obtain ⟨_, hfac_pos⟩ := resonant_factor_pos hω hkM
      obtain ⟨j, hj, hj_eq⟩ := resCosSetOne_subset_two hp₂ hp ⟨k, hkM.1, rfl⟩
      exact hS ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hj_eq ▸ hfac_pos⟩⟩
    rw [h_empty]
    exact Set.finite_empty

/-- Upper bound `(resonantModes la ω p).ncard ≤ 2 * (p₂ + 1)` on the number of resonant modes for
$p = (p_1 / p_2)\pi$. -/
theorem resonantModes_card_le (la ω p : ℝ) (hω : 0 < ω) {p₁ : ℤ} {p₂ : ℕ} (hp₂ : 0 < p₂)
    (hp : p = (p₁ : ℝ) / p₂ * Real.pi) :
    (resonantModes la ω p).ncard ≤ 2 * (p₂ + 1) := by
  have hfin := resonantModes_finite la ω p hω hp₂ hp
  let R := hfin.toFinset
  let Rpos := R.filter fun k : ℤ ↦ 0 < k
  have hcover : R ⊆ Rpos ∪ Rpos.image Neg.neg := by
    intro k hk
    have hkR : k ∈ resonantModes la ω p := hfin.mem_toFinset.mp hk
    rw [Finset.mem_union]
    rcases lt_or_gt_of_ne hkR.1 with _ | hpos
    · right
      exact Finset.mem_image.mpr ⟨-k,
        Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr (neg_mem_resonantModes_iff.mpr hkR),
          by omega⟩, neg_neg k⟩
    · left
      exact Finset.mem_filter.mpr ⟨hk, hpos⟩
  have hcard1 : R.card ≤ 2 * Rpos.card := by
    calc
      R.card ≤ (Rpos ∪ Rpos.image Neg.neg).card := Finset.card_le_card hcover
      _ ≤ Rpos.card + (Rpos.image Neg.neg).card := Finset.card_union_le _ _
      _ ≤ Rpos.card + Rpos.card := add_le_add le_rfl Finset.card_image_le
      _ = 2 * Rpos.card := by ring
  let T : Finset ℝ := (Finset.Icc 0 p₂).image fun m : ℕ ↦ Real.cos ((m : ℝ) * Real.pi / p₂)
  have himage : Rpos.image (fun k : ℤ ↦ Real.cos ((k : ℝ) * p)) ⊆ T := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    have hkR := hfin.mem_toFinset.mp (Finset.mem_filter.mp hk).1
    obtain ⟨j, hj, hj_eq⟩ := resCosSetOne_subset_two hp₂ hp ⟨k, hkR.1, rfl⟩
    rw [hj_eq]
    by_cases hle : j ≤ p₂
    · exact Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨Nat.zero_le j, hle⟩, rfl⟩
    · have hj_gt : p₂ < j := lt_of_not_ge hle
      refine Finset.mem_image.mpr ⟨2 * p₂ - j, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, ?_⟩
      have hp₂R : (p₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp₂.ne'
      have hcast : ((2 * p₂ - j : ℕ) : ℝ) = 2 * (p₂ : ℝ) - (j : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
      have hangle : ((2 * p₂ - j : ℕ) : ℝ) * Real.pi / p₂ =
          2 * Real.pi - (j : ℝ) * Real.pi / p₂ := by
        rw [hcast]; field_simp [hp₂R]
      rw [hangle, Real.cos_two_pi_sub]
  have hinj : Set.InjOn (fun k : ℤ ↦ Real.cos ((k : ℝ) * p)) (Rpos : Set ℤ) := by
    intro k₁ hk₁ k₂ hk₂ hcos
    dsimp only at hcos
    have hk₁pos : 0 < k₁ := (Finset.mem_filter.mp hk₁).2
    have hk₂pos : 0 < k₂ := (Finset.mem_filter.mp hk₂).2
    obtain ⟨hprod₁, hfac_pos⟩ :=
      resonant_factor_pos hω (hfin.mem_toFinset.mp (Finset.mem_filter.mp hk₁).1)
    obtain ⟨hprod₂, _⟩ :=
      resonant_factor_pos hω (hfin.mem_toFinset.mp (Finset.mem_filter.mp hk₂).1)
    rw [← hcos] at hprod₂
    have hksq : (k₁ : ℝ) ^ 2 = (k₂ : ℝ) ^ 2 :=
      mul_right_cancel₀ hfac_pos.ne' (mul_left_cancel₀ (sq_pos_of_pos hω).ne' (by linarith))
    have hkR : (k₁ : ℝ) = (k₂ : ℝ) := by
      nlinarith [show (0 : ℝ) < k₁ by exact_mod_cast hk₁pos,
        show (0 : ℝ) < k₂ by exact_mod_cast hk₂pos]
    exact Int.cast_injective hkR
  have hcard2 : Rpos.card ≤ p₂ + 1 := by
    calc
      Rpos.card = (Rpos.image (fun k : ℤ ↦ Real.cos ((k : ℝ) * p))).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ T.card := Finset.card_le_card himage
      _ ≤ (Finset.Icc 0 p₂).card := Finset.card_image_le
      _ = p₂ + 1 := by simp [Nat.card_Icc]
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact hcard1.trans (by omega)

/-- Under $p = \frac{p_1}{p_2}\pi$, non-vanishing of $2\lambda M_2 - 1$, and $\omega \ne 0$, the
zero-damping symbol weight `linSymbolWeight 0 la ω p k` has a uniform positive lower bound over all
non-resonant modes $k \notin \mathrm{resonantModes}$. -/
theorem exists_pos_le_linSymbolWeight_of_not_mem_resonantModes {la ω p : ℝ} (hω : ω ≠ 0)
    {p₁ : ℤ} {p₂ : ℕ} (hp₂ : 0 < p₂) (hp : p = (p₁ : ℝ) / p₂ * Real.pi)
    (hM₂ : ∀ x ∈ resCosSetTwo p₂, 2 * la * x - 1 ≠ 0) :
    ∃ θ > 0, θ ≤ 1 ∧ ∀ k : ℤ, k ∉ resonantModes la ω p →
      θ ≤ linSymbolWeight 0 la ω p k := by
  have hω_abs : 0 < |ω| := abs_pos.mpr hω
  have hsq : |ω| ^ 2 = ω ^ 2 := sq_abs ω
  have hM_eq : resonantModes la |ω| p = resonantModes la ω p := by
    ext k; simp [resonantModes, hsq]
  let M := resonantModes la |ω| p
  have hfin := resonantModes_finite la |ω| p hω_abs hp₂ hp
  let S : Set ℤ := {k : ℤ | k ≠ 0 ∧ k ∉ M}
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hinf : (Set.univ : Set ℤ) ⊆ insert 0 M := fun k _ ↦ by
      by_cases hk : k = 0
      · exact Or.inl hk
      · by_contra hnot
        exact Set.eq_empty_iff_forall_notMem.mp h k ⟨hk, fun hm ↦ hnot (Or.inr hm)⟩
    exact Set.infinite_univ ((hfin.insert 0).subset hinf)
  have hnonres_pos := inf_nonres_pos_aux hω_abs hp₂ hp hM₂ S hS_ne
    (fun _ hk ↦ hk.1) (fun _ hk hres ↦ hk.2 ⟨hk.1, hres⟩)
  let infNonRes := sInf ((fun k : ℤ ↦ |ω| ^ 2 * |1 / (|ω| ^ 2 * (k : ℝ) ^ 2) +
    2 * la * Real.cos ((k : ℝ) * p) - 1|) '' S)
  refine ⟨min 1 infNonRes, lt_min zero_lt_one hnonres_pos, min_le_left _ _, fun k hk ↦ ?_⟩
  by_cases hk0 : k = 0
  · subst hk0
    rw [linSymbolWeight_zero_mode]
    exact min_le_left _ _
  · have hkM : k ∉ M := by dsimp only [M]; rwa [hM_eq]
    have hlw : linSymbolWeight 0 la ω p k = linSymbolWeight 0 la |ω| p k := by
      rw [linSymbolWeight_of_ne_zero _ _ _ _ hk0, linSymbolWeight_of_ne_zero _ _ _ _ hk0, hsq]
    rw [hlw, linSymbolWeight_zero_damping_eq hω_abs hk0]
    have hbdd : BddBelow ((fun j : ℤ ↦ |ω| ^ 2 * |1 / (|ω| ^ 2 * (j : ℝ) ^ 2) +
        2 * la * Real.cos ((j : ℝ) * p) - 1|) '' S) :=
      ⟨0, fun _ ⟨j, _, hj⟩ ↦ hj ▸ mul_nonneg (sq_nonneg _) (abs_nonneg _)⟩
    exact (min_le_right _ _).trans (csInf_le hbdd ⟨k, ⟨hk0, hkM⟩, rfl⟩)

/-- Explicit damped spectral lower bound $\Theta_3$ combining resonant damping terms and
non-resonant dispersion bounds. -/
def thetaThree (γ la ω p : ℝ) : ℝ :=
  let M := resonantModes la ω p
  let infNonRes := sInf ((fun k : ℤ ↦ ω ^ 2 * |1 / (ω ^ 2 * (k : ℝ) ^ 2) +
    2 * la * Real.cos ((k : ℝ) * p) - 1|) '' {k : ℤ | k ≠ 0 ∧ k ∉ M})
  min 1 (min (sInf (insert (1 : ℝ) ((fun k : ℤ ↦ γ * ω / |(k : ℝ)|) '' M))) infNonRes)

/-- Piecewise representation of `thetaThree` according to whether `resonantModes` is nonempty or
empty. -/
theorem thetaThree_eq_ite (γ la ω p : ℝ) (hγ : 0 ≤ γ) (hω : 0 ≤ ω)
    [Decidable (resonantModes la ω p).Nonempty] :
    let M := resonantModes la ω p
    let infNonRes := sInf ((fun k : ℤ ↦ ω ^ 2 * |1 / (ω ^ 2 * (k : ℝ) ^ 2) +
      2 * la * Real.cos ((k : ℝ) * p) - 1|) '' {k : ℤ | k ≠ 0 ∧ k ∉ M})
    thetaThree γ la ω p =
      if M.Nonempty then min 1 (min (sInf ((fun k : ℤ ↦ γ * ω / |(k : ℝ)|) '' M)) infNonRes)
      else min 1 infNonRes := by
  dsimp only [thetaThree]
  split_ifs with hM
  · have hbdd : BddBelow ((fun k : ℤ ↦ γ * ω / |(k : ℝ)|) '' resonantModes la ω p) :=
      ⟨0, fun _ ⟨j, _, hj⟩ ↦ hj ▸ div_nonneg (mul_nonneg hγ hω) (abs_nonneg _)⟩
    rw [csInf_insert hbdd (hM.image _), min_assoc, ← min_assoc 1 1, min_self]
  · simp [Set.not_nonempty_iff_eq_empty.mp hM]

/-- When $\gamma > 0$, $\omega > 0$, $p = \frac{p_1}{p_2}\pi$, and $0 \notin 2\lambda M_2 - 1$,
the spectral infimum is positive without any non-resonance restriction:
$\Theta \ge \Theta_3 > 0$. -/
theorem remark_one_3 (γ la ω p : ℝ) (hγ : 0 < γ) (hω : 0 < ω) {p₁ : ℤ} {p₂ : ℕ} (hp₂ : 0 < p₂)
    (hp : p = (p₁ : ℝ) / p₂ * Real.pi) (hM₂ : ∀ x ∈ resCosSetTwo p₂, 2 * la * x - 1 ≠ 0) :
    0 < thetaThree γ la ω p ∧ thetaThree γ la ω p ≤ theta γ la ω p ∧ 0 < theta γ la ω p := by
  let M := resonantModes la ω p
  have hfin := resonantModes_finite la ω p hω hp₂ hp
  have hS_ne : {k : ℤ | k ≠ 0 ∧ k ∉ M}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hinf : (Set.univ : Set ℤ) ⊆ insert 0 M := fun k _ ↦ by
      by_cases hk : k = 0
      · exact Or.inl hk
      · by_contra hnot
        exact Set.eq_empty_iff_forall_notMem.mp h k ⟨hk, fun hm ↦ hnot (Or.inr hm)⟩
    exact Set.infinite_univ ((hfin.insert 0).subset hinf)
  have hnonres_pos := inf_nonres_pos_aux hω hp₂ hp hM₂ {k : ℤ | k ≠ 0 ∧ k ∉ M} hS_ne
    (fun _ hk ↦ hk.1) (fun _ hk hres ↦ hk.2 ⟨hk.1, hres⟩)
  have hres_pos : 0 < sInf (insert (1 : ℝ) ((fun k : ℤ ↦ γ * ω / |(k : ℝ)|) '' M)) := by
    let S := hfin.toFinset
    by_cases hS : S.Nonempty
    · have hmin_pos : 0 < S.inf' hS fun k : ℤ ↦ γ * ω / |(k : ℝ)| := by
        rw [Finset.lt_inf'_iff]
        intro k hk
        exact div_pos (mul_pos hγ hω)
          (abs_pos.mpr (Int.cast_ne_zero.mpr (hfin.mem_toFinset.mp hk).1))
      refine (lt_min zero_lt_one hmin_pos).trans_le (le_csInf (Set.insert_nonempty _ _) ?_)
      rintro x (rfl | ⟨k, hk, rfl⟩)
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (Finset.inf'_le _ (hfin.mem_toFinset.mpr hk))
    · have hM_empty : M = ∅ := by
        rw [Finset.not_nonempty_iff_eq_empty] at hS
        ext k
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hkM
        have hkS : k ∈ S := hfin.mem_toFinset.mpr hkM
        rw [hS] at hkS
        exact Finset.notMem_empty k hkS
      rw [hM_empty, Set.image_empty]
      simp
  have hpos3 : 0 < thetaThree γ la ω p :=
    lt_min zero_lt_one (lt_min hres_pos hnonres_pos)
  have hle : thetaThree γ la ω p ≤ theta γ la ω p := by
    rw [theta_def]
    refine le_csInf (Set.range_nonempty (linSymbolWeight γ la ω p)) ?_
    rintro _ ⟨k, rfl⟩
    by_cases hk : k = 0
    · subst hk
      rw [linSymbolWeight_zero_mode]
      exact min_le_left _ _
    · rw [linSymbolWeight_of_ne_zero _ _ _ _ hk]
      have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      by_cases hkM : k ∈ M
      · have hzero : 1 / (k : ℝ) ^ 2 + ω ^ 2 * (2 * la * Real.cos ((k : ℝ) * p) - 1) = 0 := by
          have hr := (resonant_factor_pos hω hkM).1
          field_simp [hkR]
          linarith [hr]
        have hval : Real.sqrt ((1 / (k : ℝ) ^ 2 +
            ω ^ 2 * (2 * la * Real.cos ((k : ℝ) * p) - 1)) ^ 2 +
            γ ^ 2 * ω ^ 2 / (k : ℝ) ^ 2) = γ * ω / |(k : ℝ)| := by
          rw [hzero, zero_pow two_ne_zero, zero_add]
          rw [show γ ^ 2 * ω ^ 2 / (k : ℝ) ^ 2 = (γ * ω / |(k : ℝ)|) ^ 2 by
            rw [div_pow, mul_pow, sq_abs], Real.sqrt_sq (by positivity)]
        rw [hval]
        have hbdd : BddBelow (insert (1 : ℝ) ((fun j : ℤ ↦ γ * ω / |(j : ℝ)|) '' M)) := by
          refine ⟨0, ?_⟩
          rintro _ (rfl | ⟨j, _, hj⟩)
          · exact zero_le_one
          · exact hj ▸ div_nonneg (mul_nonneg hγ.le hω.le) (abs_nonneg _)
        have hinf_le := csInf_le hbdd (Or.inr ⟨k, hkM, rfl⟩)
        exact (min_le_right _ _).trans ((min_le_left _ _).trans hinf_le)
      · have hsqrt_ge : ω ^ 2 * |1 / (ω ^ 2 * (k : ℝ) ^ 2) +
            2 * la * Real.cos ((k : ℝ) * p) - 1| ≤
            Real.sqrt ((1 / (k : ℝ) ^ 2 +
              ω ^ 2 * (2 * la * Real.cos ((k : ℝ) * p) - 1)) ^ 2 +
              γ ^ 2 * ω ^ 2 / (k : ℝ) ^ 2) := by
          have heq : ω ^ 2 * |1 / (ω ^ 2 * (k : ℝ) ^ 2) + 2 * la * Real.cos ((k : ℝ) * p) - 1| =
              |1 / (k : ℝ) ^ 2 + ω ^ 2 * (2 * la * Real.cos ((k : ℝ) * p) - 1)| := by
            rw [show ω ^ 2 * |1 / (ω ^ 2 * (k : ℝ) ^ 2) + 2 * la * Real.cos ((k : ℝ) * p) - 1| =
                |ω ^ 2| * |1 / (ω ^ 2 * (k : ℝ) ^ 2) + 2 * la * Real.cos ((k : ℝ) * p) - 1| by
              rw [abs_of_pos (sq_pos_of_pos hω)], ← abs_mul]
            congr 1; field_simp [hkR, hω.ne']; ring
          rw [heq]
          exact Real.le_sqrt_of_sq_le (by
            rw [sq_abs]; linarith [show 0 ≤ γ ^ 2 * ω ^ 2 / (k : ℝ) ^ 2 by positivity])
        have hbdd' : BddBelow ((fun j : ℤ ↦ ω ^ 2 * |1 / (ω ^ 2 * (j : ℝ) ^ 2) +
            2 * la * Real.cos ((j : ℝ) * p) - 1|) '' {j : ℤ | j ≠ 0 ∧ j ∉ M}) :=
          ⟨0, fun _ ⟨j, _, hj⟩ ↦ hj ▸ mul_nonneg (sq_nonneg ω) (abs_nonneg _)⟩
        have hinf_le := csInf_le hbdd' ⟨k, ⟨hk, hkM⟩, rfl⟩
        exact ((min_le_right _ _).trans ((min_le_right _ _).trans hinf_le)).trans hsqrt_ge
  exact ⟨hpos3, hle, hpos3.trans_le hle⟩

end RemarkOne

end Papers.arxiv_2401_14108
