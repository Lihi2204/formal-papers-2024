module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Lorraine, "Scalable Nested
   Optimization for Deep Learning", arXiv:2407.01526 (v1), https://arxiv.org/abs/2407.01526.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_01526.ComplexMomentumSpectrum

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Complex Momentum Convergence on Nonsingular and General Bilinear Zero-Sum Games

Formalizes the analytic perturbation proof of complex-momentum convergence for all non-real momentum
phases (`sin(arg β) ≠ 0`, including almost-positive `π / 16` and almost-negative `π - π / 16`),
rank-free convergence to global saddle points / Nash equilibria on arbitrary rectangular or singular
bilinear zero-sum games, and the Dirac-GAN separation witness from Chapter 4 of Jonathan Lorraine,
*Scalable Nested Optimization for Deep Learning* (`arXiv:2407.01526v1`), under standard Lean axioms.

## Main declarations

- Non-real phase contraction (`cm_sec:thm2`):
  `exists_complex_momentum_contractive_of_skewSymmetric`.
- Nonsingular bilinear convergence (`cm_thm:theorem_existence`):
  `exists_complex_momentum_convergent_bilinear_nonsingular`,
  `complex_momentum_almost_positive_pi_div_16`, `complex_momentum_almost_negative_pi_sub_pi_div_16`,
  `complex_momentum_almost_positive_of_mem_Ioo`, `complex_momentum_almost_negative_of_mem_Ioo`.
- Rank-free bilinear convergence & Dirac-GAN witness:
  `exists_complex_momentum_convergent_bilinear_general`, `diracGanMatrix`,
  `dirac_gan_complex_vs_real_witness`.

## Source correspondence & errata

Anchored to `latex/complexMomentum/{main.tex,appendix.tex}`
(`arXiv:2407.01526v1`), `main.tex` lines 782–798 and `appendix.tex` lines 514–583. Errata: None.
-/

@[expose] public section

namespace Papers.arxiv_2407_01526

open Filter
open scoped Topology InnerProductSpace RealInnerProductSpace Matrix

/-! ### 1. Core Cubic Perturbation Theorem for All Non-Real Momentum Phases -/

section NonRealPhasePerturbation

private lemma le_of_sq_le_sq_nonneg {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  have habs := sq_le_sq.mp h; rw [abs_of_nonneg hy] at habs; exact (le_abs_self x).trans habs

private lemma eq_of_sq_eq_sq_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) :
    x = y := le_antisymm (le_of_sq_le_sq_nonneg hy h.le) (le_of_sq_le_sq_nonneg hx h.ge)

private lemma le_of_pos_mul_le {d x y : ℝ} (hd : 0 < d) (h : d * x ≤ d * y) : x ≤ y := by
  by_contra! hgt; linarith [mul_lt_mul_of_pos_left hgt hd]

private lemma cubic_root_norm_le_two {a r t : ℝ} {β μ : ℂ} (hr_lt : r < 1) (ha_abs : |a| ≤ r)
    (ht_pos : 0 < t) (ht_16 : t ≤ 1 / 16) (hβ_norm : ‖β‖ = r)
    (hcubic : (μ - 1) * (μ - β) * (μ - star β) = Complex.I * (t : ℂ) * μ * ((a : ℂ) - μ)) :
    ‖μ‖ ≤ 2 := by
  by_contra! hgt
  have h1 : 1 ≤ ‖μ - 1‖ := by have := norm_sub_norm_le μ 1; simp only [norm_one] at this; linarith
  have h2 : ‖μ‖ / 2 ≤ ‖μ - β‖ := by have := norm_sub_norm_le μ β; rw [hβ_norm] at this; linarith
  have h3 : ‖μ‖ / 2 ≤ ‖μ - star β‖ := by
    have := norm_sub_norm_le μ (star β); rw [norm_star, hβ_norm] at this; linarith
  have hprod : ‖μ‖ ^ 2 / 4 ≤ ‖μ - β‖ * ‖μ - star β‖ :=
    (le_of_eq (by ring)).trans (mul_le_mul h2 h3 (by positivity) (norm_nonneg _))
  have hlhs : ‖μ‖ ^ 2 / 4 ≤ ‖(μ - 1) * (μ - β) * (μ - star β)‖ := by
    rw [norm_mul, norm_mul, mul_assoc]
    exact (one_mul _).symm.le.trans (mul_le_mul h1 hprod (by positivity) (norm_nonneg _))
  have ha_μ : ‖(a : ℂ) - μ‖ ≤ 2 * ‖μ‖ := by
    have := norm_sub_le (a : ℂ) μ; rw [Complex.norm_real, Real.norm_eq_abs] at this; linarith
  have hrhs : ‖Complex.I * (t : ℂ) * μ * ((a : ℂ) - μ)‖ ≤ 2 * t * ‖μ‖ ^ 2 := by
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht_pos]
    exact (mul_le_mul_of_nonneg_left ha_μ (mul_nonneg ht_pos.le (norm_nonneg μ))).trans
      (le_of_eq (by ring))
  rw [hcubic] at hlhs
  have hcomb : ‖μ‖ ^ 2 / 4 ≤ 2 * (1 / 16) * ‖μ‖ ^ 2 :=
    (hlhs.trans hrhs).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖μ‖))
  linarith [sq_pos_of_pos (by linarith : 0 < ‖μ‖)]

private lemma cubic_near_one_approx {a b Dm γ s₂ C₁ C₂ C₃ t : ℝ} {w : ℂ}
    (hDm_pos : 0 < Dm) (hDm_eq : Dm = (1 - a) ^ 2 + b ^ 2) (h1a_le2 : |1 - a| ≤ 2)
    (h2a_le3 : |2 - a| ≤ 3) (ht_pos : 0 < t) (ht_le1 : t ≤ 1) (hC₁_pos : 0 < C₁)
    (hγ_pos : 0 < γ) (hγ_eq : γ * Dm = 1 - a)
    (hs₂_eq : s₂ * Dm ^ 3 = (1 - a) * (a * (1 - a) ^ 2 - (2 - a) * b ^ 2))
    (hC₂_eq : C₂ * Dm = 5 * C₁ ^ 2 + 3 * C₁ + C₁ ^ 3)
    (hC₃_eq : C₃ * Dm = 4 * (C₁ + γ) * C₂ + 3 * C₂ + C₁ ^ 3 + C₁ ^ 2) (hw_C₁ : ‖w‖ ≤ C₁ * t)
    (hw_eq : (Dm : ℂ) * w = -Complex.I * (t : ℂ) * ((1 - a : ℝ) : ℂ) -
      2 * ((1 - a : ℝ) : ℂ) * w ^ 2 - Complex.I * (t : ℂ) * ((2 - a : ℝ) : ℂ) * w -
      w ^ 3 - Complex.I * (t : ℂ) * w ^ 2) :
    ‖w - (-Complex.I * ((γ * t : ℝ) : ℂ)) - ((s₂ * t ^ 2 : ℝ) : ℂ)‖ ≤ C₃ * t ^ 3 := by
  let w₁ : ℂ := -Complex.I * ((γ * t : ℝ) : ℂ)
  let w₂ : ℂ := ((s₂ * t ^ 2 : ℝ) : ℂ)
  have hw₁_eq : (Dm : ℂ) * w₁ = -Complex.I * (t : ℂ) * ((1 - a : ℝ) : ℂ) := by
    dsimp only [w₁]
    have hγC : (γ : ℂ) * (Dm : ℂ) = ((1 - a : ℝ) : ℂ) := by exact_mod_cast hγ_eq
    push_cast at hγC ⊢; linear_combination -Complex.I * (t : ℂ) * hγC
  have hw_sub₁ : (Dm : ℂ) * (w - w₁) = -2 * ((1 - a : ℝ) : ℂ) * w ^ 2 -
      Complex.I * (t : ℂ) * ((2 - a : ℝ) : ℂ) * w - w ^ 3 - Complex.I * (t : ℂ) * w ^ 2 := by
    linear_combination hw_eq - hw₁_eq
  have hw2 : ‖w‖ ^ 2 ≤ C₁ ^ 2 * t ^ 2 := (le_of_eq (by ring)).trans
    ((mul_self_le_mul_self (norm_nonneg w) hw_C₁).trans (le_of_eq (by ring)))
  have hw3 : ‖w‖ ^ 3 ≤ C₁ ^ 3 * t ^ 3 :=
    (pow_le_pow_left₀ (norm_nonneg w) hw_C₁ 3).trans (le_of_eq (by ring))
  have ht32 : t ^ 3 ≤ t ^ 2 := by
    simpa [pow_succ, pow_two] using mul_le_mul_of_nonneg_left ht_le1 (sq_nonneg t)
  have hw_C₂ : ‖w - w₁‖ ≤ C₂ * t ^ 2 := by
    have t1 : ‖-2 * ((1 - a : ℝ) : ℂ) * w ^ 2‖ ≤ 4 * C₁ ^ 2 * t ^ 2 := by
      simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        norm_pow]
      exact (mul_le_mul (by linarith : 2 * |1 - a| ≤ 4) hw2 (sq_nonneg _) (by norm_num)).trans
        (le_of_eq (by ring))
    have t2 : ‖Complex.I * (t : ℂ) * ((2 - a : ℝ) : ℂ) * w‖ ≤ 3 * C₁ * t ^ 2 := by
      simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht_pos]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left h2a_le3 ht_pos.le) hw_C₁ (norm_nonneg w)
        (by positivity)).trans (le_of_eq (by ring))
    have t3 : ‖w ^ 3‖ ≤ C₁ ^ 3 * t ^ 2 := by
      rw [norm_pow]; exact hw3.trans (mul_le_mul_of_nonneg_left ht32 (by positivity))
    have t4 : ‖Complex.I * (t : ℂ) * w ^ 2‖ ≤ C₁ ^ 2 * t ^ 2 := by
      simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht_pos, norm_pow]
      exact (mul_le_mul_of_nonneg_left hw2 ht_pos.le).trans
        ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left ht32 (sq_nonneg C₁)))
    apply le_of_pos_mul_le hDm_pos
    have hDm_norm : Dm * ‖w - w₁‖ = ‖(Dm : ℂ) * (w - w₁)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hDm_pos]
    rw [hDm_norm, hw_sub₁]
    have hsum_eq : Dm * (C₂ * t ^ 2) = (5 * C₁ ^ 2 + 3 * C₁ + C₁ ^ 3) * t ^ 2 := by
      linear_combination t ^ 2 * hC₂_eq
    calc ‖-2 * ((1 - a : ℝ) : ℂ) * w ^ 2 - Complex.I * (t : ℂ) * ((2 - a : ℝ) : ℂ) * w -
            w ^ 3 - Complex.I * (t : ℂ) * w ^ 2‖
        ≤ ‖-2 * ((1 - a : ℝ) : ℂ) * w ^ 2 - Complex.I * (t : ℂ) * ((2 - a : ℝ) : ℂ) * w -
            w ^ 3‖ + ‖Complex.I * (t : ℂ) * w ^ 2‖ := norm_sub_le _ _
      _ ≤ (‖-2 * ((1 - a : ℝ) : ℂ) * w ^ 2 - Complex.I * (t : ℂ) * ((2 - a : ℝ) : ℂ) * w‖ +
            ‖w ^ 3‖) + ‖Complex.I * (t : ℂ) * w ^ 2‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ((‖-2 * ((1 - a : ℝ) : ℂ) * w ^ 2‖ +
            ‖Complex.I * (t : ℂ) * ((2 - a : ℝ) : ℂ) * w‖) + ‖w ^ 3‖) +
            ‖Complex.I * (t : ℂ) * w ^ 2‖ := add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
      _ ≤ Dm * (C₂ * t ^ 2) := by linarith
  have hw₂_eq : (Dm : ℂ) * w₂ =
      -2 * ((1 - a : ℝ) : ℂ) * w₁ ^ 2 - Complex.I * (t : ℂ) * ((2 - a : ℝ) : ℂ) * w₁ := by
    have h_real : Dm * s₂ = 2 * (1 - a) * γ ^ 2 - (2 - a) * γ :=
      mul_right_cancel₀ (pow_ne_zero 2 hDm_pos.ne') <| by
        calc (Dm * s₂) * Dm ^ 2 = s₂ * Dm ^ 3 := by ring
          _ = (1 - a) * (a * (1 - a) ^ 2 - (2 - a) * b ^ 2) := hs₂_eq
          _ = 2 * (1 - a) * (1 - a) ^ 2 - (2 - a) * (1 - a) * ((1 - a) ^ 2 + b ^ 2) := by ring
          _ = 2 * (1 - a) * (γ * Dm) ^ 2 - (2 - a) * (γ * Dm) * Dm := by rw [hγ_eq, ← hDm_eq]
          _ = (2 * (1 - a) * γ ^ 2 - (2 - a) * γ) * Dm ^ 2 := by ring
    dsimp only [w₁, w₂]
    have hC : (Dm : ℂ) * (s₂ : ℂ) = 2 * ((1 - a : ℝ) : ℂ) * (γ : ℂ) ^ 2 -
        ((2 - a : ℝ) : ℂ) * (γ : ℂ) := by exact_mod_cast h_real
    push_cast at hC ⊢
    linear_combination (t : ℂ) ^ 2 * hC + (2 * (1 - (a : ℂ)) * (γ : ℂ) ^ 2 * (t : ℂ) ^ 2 -
      (2 - (a : ℂ)) * (γ : ℂ) * (t : ℂ) ^ 2) * Complex.I_sq
  have hw_sub₂ : (Dm : ℂ) * (w - w₁ - w₂) = -2 * ((1 - a : ℝ) : ℂ) * (w + w₁) * (w - w₁) -
      Complex.I * (t : ℂ) * ((2 - a : ℝ) : ℂ) * (w - w₁) - w ^ 3 - Complex.I * (t : ℂ) * w ^ 2 := by
    linear_combination hw_sub₁ - hw₂_eq
  have hw₁_norm : ‖w₁‖ = γ * t := by
    dsimp only [w₁]; simp [abs_of_pos hγ_pos, abs_of_pos ht_pos]
  have hww₁ : ‖w + w₁‖ ≤ (C₁ + γ) * t := by have := norm_add_le w w₁; linarith
  have u1 : ‖-2 * ((1 - a : ℝ) : ℂ) * (w + w₁) * (w - w₁)‖ ≤ 4 * (C₁ + γ) * C₂ * t ^ 3 := by
    simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      mul_assoc]
    have hp1 : ‖w + w₁‖ * ‖w - w₁‖ ≤ (C₁ + γ) * C₂ * t ^ 3 :=
      (mul_le_mul hww₁ hw_C₂ (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))
    exact (mul_le_mul_of_nonneg_left (mul_le_mul h1a_le2 hp1 (by positivity) (by norm_num))
      (by norm_num)).trans (le_of_eq (by ring))
  have u2 : ‖Complex.I * (t : ℂ) * ((2 - a : ℝ) : ℂ) * (w - w₁)‖ ≤ 3 * C₂ * t ^ 3 := by
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht_pos]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h2a_le3 ht_pos.le) hw_C₂ (norm_nonneg _)
      (by positivity)).trans (le_of_eq (by ring))
  have u3 : ‖w ^ 3‖ ≤ C₁ ^ 3 * t ^ 3 := by rw [norm_pow]; exact hw3
  have u4 : ‖Complex.I * (t : ℂ) * w ^ 2‖ ≤ C₁ ^ 2 * t ^ 3 := by
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht_pos, norm_pow]
    exact (mul_le_mul_of_nonneg_left hw2 ht_pos.le).trans (le_of_eq (by ring))
  apply le_of_pos_mul_le hDm_pos
  have hDm_norm : Dm * ‖w - w₁ - w₂‖ = ‖(Dm : ℂ) * (w - w₁ - w₂)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hDm_pos]
  rw [hDm_norm, hw_sub₂]
  have hsum_eq : Dm * (C₃ * t ^ 3) = (4 * (C₁ + γ) * C₂ + 3 * C₂ + C₁ ^ 3 + C₁ ^ 2) * t ^ 3 := by
    linear_combination t ^ 3 * hC₃_eq
  calc ‖-2 * ((1 - a : ℝ) : ℂ) * (w + w₁) * (w - w₁) -
          Complex.I * (t : ℂ) * ((2 - a : ℝ) : ℂ) * (w - w₁) - w ^ 3 -
          Complex.I * (t : ℂ) * w ^ 2‖
      ≤ ‖-2 * ((1 - a : ℝ) : ℂ) * (w + w₁) * (w - w₁) -
          Complex.I * (t : ℂ) * ((2 - a : ℝ) : ℂ) * (w - w₁) - w ^ 3‖ +
          ‖Complex.I * (t : ℂ) * w ^ 2‖ := norm_sub_le _ _
    _ ≤ (‖-2 * ((1 - a : ℝ) : ℂ) * (w + w₁) * (w - w₁) -
          Complex.I * (t : ℂ) * ((2 - a : ℝ) : ℂ) * (w - w₁)‖ + ‖w ^ 3‖) +
          ‖Complex.I * (t : ℂ) * w ^ 2‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ ((‖-2 * ((1 - a : ℝ) : ℂ) * (w + w₁) * (w - w₁)‖ +
          ‖Complex.I * (t : ℂ) * ((2 - a : ℝ) : ℂ) * (w - w₁)‖) + ‖w ^ 3‖) +
          ‖Complex.I * (t : ℂ) * w ^ 2‖ := add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
    _ ≤ Dm * (C₃ * t ^ 3) := by linarith

private lemma cubic_root_norm_lt_one {a b r : ℝ} (hr_pos : 0 < r) (hr_lt : r < 1)
    (hab : a ^ 2 + b ^ 2 = r ^ 2) (hφ : (1 + a) * (1 - a) ^ 2 - (3 - a) * b ^ 2 < 0) :
    ∃ tMax : ℝ, 0 < tMax ∧ ∀ t ∈ Set.Ioc (0 : ℝ) tMax, ∀ μ : ℂ,
      Module.End.HasEigenvalue
        (Matrix.toLin' (augEigenBlock 1 ⟨a, b⟩ (Complex.I * (t : ℂ)))) μ → ‖μ‖ < 1 := by
  have ha_abs : |a| ≤ r := by
    have := sq_le_sq.mp (by linarith [sq_nonneg b] : a ^ 2 ≤ r ^ 2)
    rwa [abs_of_pos hr_pos] at this
  have h1a_pos : 0 < 1 - a := by linarith [(abs_le.mp ha_abs).2]
  have h1a_le2 : |1 - a| ≤ 2 := by rw [abs_of_pos h1a_pos]; linarith [(abs_le.mp ha_abs).1]
  have h2a_le3 : |2 - a| ≤ 3 := by
    rw [abs_of_pos (by linarith [(abs_le.mp ha_abs).2])]; linarith [(abs_le.mp ha_abs).1]
  obtain ⟨Dm, hDm_pos, hDm_eq⟩ : ∃ Dm > 0, Dm = (1 - a) ^ 2 + b ^ 2 :=
    ⟨_, add_pos_of_pos_of_nonneg (sq_pos_of_pos h1a_pos) (sq_nonneg b), rfl⟩
  obtain ⟨d₀, hd₀_pos, hd₀_eq⟩ : ∃ d₀ > 0, d₀ = (1 - r) / 2 := ⟨_, by linarith, rfl⟩
  obtain ⟨C₁, hC₁_pos, hC₁_eq⟩ : ∃ C₁ > 0, C₁ * d₀ ^ 2 = 6 :=
    ⟨6 / d₀ ^ 2, div_pos (by norm_num) (sq_pos_of_pos hd₀_pos),
      div_mul_cancel₀ 6 (pow_ne_zero 2 hd₀_pos.ne')⟩
  obtain ⟨C₂, hC₂_pos, hC₂_eq⟩ : ∃ C₂ > 0, C₂ * Dm = 5 * C₁ ^ 2 + 3 * C₁ + C₁ ^ 3 :=
    ⟨(5 * C₁ ^ 2 + 3 * C₁ + C₁ ^ 3) / Dm, div_pos (by positivity) hDm_pos,
      div_mul_cancel₀ _ hDm_pos.ne'⟩
  obtain ⟨γ, hγ_pos, hγ_eq⟩ : ∃ γ > 0, γ * Dm = 1 - a :=
    ⟨(1 - a) / Dm, div_pos h1a_pos hDm_pos, div_mul_cancel₀ _ hDm_pos.ne'⟩
  obtain ⟨C₃, hC₃_pos, hC₃_eq⟩ : ∃ C₃ > 0,
      C₃ * Dm = 4 * (C₁ + γ) * C₂ + 3 * C₂ + C₁ ^ 3 + C₁ ^ 2 :=
    ⟨(4 * (C₁ + γ) * C₂ + 3 * C₂ + C₁ ^ 3 + C₁ ^ 2) / Dm, div_pos (by positivity) hDm_pos,
      div_mul_cancel₀ _ hDm_pos.ne'⟩
  obtain ⟨s₂, hs₂_eq⟩ : ∃ s₂ : ℝ, s₂ * Dm ^ 3 = (1 - a) * (a * (1 - a) ^ 2 - (2 - a) * b ^ 2) :=
    ⟨((1 - a) * (a * (1 - a) ^ 2 - (2 - a) * b ^ 2)) / Dm ^ 3,
      div_mul_cancel₀ _ (pow_ne_zero 3 hDm_pos.ne')⟩
  have h2s_γ : (2 * s₂ + γ ^ 2) * Dm ^ 3 = (1 - a) * ((1 + a) * (1 - a) ^ 2 - (3 - a) * b ^ 2) := by
    calc (2 * s₂ + γ ^ 2) * Dm ^ 3 = 2 * (s₂ * Dm ^ 3) + (γ * Dm) ^ 2 * Dm := by ring
      _ = 2 * ((1 - a) * (a * (1 - a) ^ 2 - (2 - a) * b ^ 2)) +
            (1 - a) ^ 2 * ((1 - a) ^ 2 + b ^ 2) := by rw [hs₂_eq, hγ_eq, hDm_eq]
      _ = (1 - a) * ((1 + a) * (1 - a) ^ 2 - (3 - a) * b ^ 2) := by ring
  have h2s_neg : 2 * s₂ + γ ^ 2 < 0 := by
    have hprod_neg : (2 * s₂ + γ ^ 2) * Dm ^ 3 < 0 := h2s_γ ▸ mul_neg_of_pos_of_neg h1a_pos hφ
    by_contra! hnn; linarith [mul_nonneg hnn (pow_pos hDm_pos 3).le]
  obtain ⟨η, hη_pos, hη_eq⟩ : ∃ η > 0, 2 * s₂ + γ ^ 2 = -4 * η :=
    ⟨-(2 * s₂ + γ ^ 2) / 4, by linarith, by ring⟩
  obtain ⟨tMax, htMax_pos, ht1, ht3, ht4, ht5⟩ : ∃ tMax > 0, tMax ≤ 1 / 16 ∧ tMax * (η + 1) ≤ 1 ∧
      tMax * (s₂ ^ 2 + η ^ 2 + 1) ≤ η ∧ tMax * (2 * C₃) ≤ η := by
    let m := min (1 / 16) (min (1 / (η + 1)) (min (η / (s₂ ^ 2 + η ^ 2 + 1)) (η / (2 * C₃))))
    refine ⟨m, by dsimp [m]; positivity, min_le_left _ _,
      (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _)),
      (le_div_iff₀ (by positivity)).mp
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      (le_div_iff₀ (by positivity)).mp
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  refine ⟨tMax, htMax_pos, fun t ⟨ht_pos, ht_le⟩ μ hμ ↦ ?_⟩
  let β : ℂ := ⟨a, b⟩
  have hβ_eq : β = (a : ℂ) + (b : ℂ) * Complex.I := by apply Complex.ext <;> simp [β]
  have hβ_norm : ‖β‖ = r := eq_of_sq_eq_sq_nonneg (norm_nonneg β) hr_pos.le <| by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [β]; linarith
  rw [hasEigenvalue_augEigenBlock_iff] at hμ
  have hcubic : (μ - 1) * (μ - β) * (μ - star β) = Complex.I * (t : ℂ) * μ * ((a : ℂ) - μ) := by
    have hp := augEigenDetPoly_imag_realLr 1 β t μ
    rw [Complex.ofReal_one] at hp; dsimp [β] at hp; rw [hp] at hμ
    have hprod_β : (μ - β) * (μ - star β) = (μ - (a : ℂ)) ^ 2 + (b : ℂ) ^ 2 := by
      rw [hβ_eq]; simp only [map_add, map_mul, Complex.star_def, Complex.conj_ofReal,
        Complex.conj_I]; linear_combination -(b : ℂ) ^ 2 * Complex.I_sq
    rw [mul_assoc, hprod_β]; linear_combination -hμ
  have ht_16 : t ≤ 1 / 16 := ht_le.trans ht1
  have ht_le_one : t ≤ 1 := by linarith
  have hμ_le_two : ‖μ‖ ≤ 2 := cubic_root_norm_le_two hr_lt ha_abs ht_pos ht_16 hβ_norm hcubic
  have hrhs_6t : ‖(μ - 1) * (μ - β) * (μ - star β)‖ ≤ 6 * t := by
    have ha_μ : ‖(a : ℂ) - μ‖ ≤ 3 := by
      have := norm_sub_le (a : ℂ) μ; rw [Complex.norm_real, Real.norm_eq_abs] at this; linarith
    rw [hcubic]; simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht_pos]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hμ_le_two ht_pos.le) ha_μ (norm_nonneg _)
      (by positivity)).trans (le_of_eq (by ring))
  by_cases hb1 : ‖μ - β‖ < d₀
  · have := norm_add_le β (μ - β); rw [add_sub_cancel, hβ_norm] at this; linarith
  · by_cases hb2 : ‖μ - star β‖ < d₀
    · have := norm_add_le (star β) (μ - star β)
      rw [add_sub_cancel, norm_star, hβ_norm] at this; linarith
    · push Not at hb1 hb2
      obtain ⟨w, hw_def⟩ : ∃ w : ℂ, μ = 1 + w := ⟨μ - 1, by ring⟩
      have hw_sub : μ - 1 = w := by rw [hw_def]; ring
      have hw_C₁ : ‖w‖ ≤ C₁ * t := by
        apply le_of_pos_mul_le (sq_pos_of_pos hd₀_pos)
        have hd2 : d₀ ^ 2 * ‖w‖ ≤ ‖w‖ * ‖μ - β‖ * ‖μ - star β‖ := by
          rw [mul_assoc, mul_comm (d₀ ^ 2)]
          exact mul_le_mul_of_nonneg_left ((le_of_eq (by ring)).trans
            (mul_le_mul hb1 hb2 hd₀_pos.le (norm_nonneg _))) (norm_nonneg w)
        have h6 : d₀ ^ 2 * (C₁ * t) = 6 * t := by linear_combination t * hC₁_eq
        rw [h6]; exact hd2.trans (by simpa only [hw_sub, norm_mul] using hrhs_6t)
      have hw_eq : (Dm : ℂ) * w = -Complex.I * (t : ℂ) * ((1 - a : ℝ) : ℂ) -
          2 * ((1 - a : ℝ) : ℂ) * w ^ 2 - Complex.I * (t : ℂ) * ((2 - a : ℝ) : ℂ) * w -
          w ^ 3 - Complex.I * (t : ℂ) * w ^ 2 := by
        have hprod_w : (1 + w - β) * (1 + w - star β) =
            (Dm : ℂ) + 2 * ((1 - a : ℝ) : ℂ) * w + w ^ 2 := by
          rw [hβ_eq, hDm_eq]; simp only [map_add, map_mul, Complex.star_def, Complex.conj_ofReal,
            Complex.conj_I]; push_cast; linear_combination -(b : ℂ) ^ 2 * Complex.I_sq
        rw [hw_def] at hcubic; simp only [add_sub_cancel_left] at hcubic
        rw [mul_assoc, hprod_w] at hcubic; push_cast at hcubic ⊢; linear_combination hcubic
      have hw_C₃ := cubic_near_one_approx hDm_pos hDm_eq h1a_le2 h2a_le3 ht_pos ht_le_one
        hC₁_pos hγ_pos hγ_eq hs₂_eq hC₂_eq hC₃_eq hw_C₁ hw_eq
      let w₁ : ℂ := -Complex.I * ((γ * t : ℝ) : ℂ)
      let w₂ : ℂ := ((s₂ * t ^ 2 : ℝ) : ℂ)
      have hmain_sq : ‖(1 : ℂ) + w₁ + w₂‖ ^ 2 = 1 - 4 * η * t ^ 2 + s₂ ^ 2 * t ^ 4 := by
        have h12 : (1 : ℂ) + w₁ + w₂ =
            ((1 + s₂ * t ^ 2 : ℝ) : ℂ) - ((γ * t : ℝ) : ℂ) * Complex.I := by
          dsimp [w₁, w₂]; push_cast; ring
        rw [← Complex.normSq_eq_norm_sq, h12, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
          sub_zero, add_zero]; linear_combination t ^ 2 * hη_eq
      have ht_η1 : t * (η + 1) ≤ 1 := (mul_le_mul_of_nonneg_right ht_le (by positivity)).trans ht3
      have ht_s₂ : t * (s₂ ^ 2 + η ^ 2 + 1) ≤ η :=
        (mul_le_mul_of_nonneg_right ht_le (by positivity)).trans ht4
      have ht_C₃ : t * (2 * C₃) ≤ η := (mul_le_mul_of_nonneg_right ht_le (by positivity)).trans ht5
      have ht2_le_t : t ^ 2 ≤ t := by
        simpa [pow_two] using mul_le_mul_of_nonneg_left ht_le_one ht_pos.le
      have h1_nn : 0 ≤ 1 - η * t ^ 2 := by
        have := (mul_le_mul_of_nonneg_left ht2_le_t hη_pos.le).trans
          (by linarith : η * t ≤ t * (η + 1))
        linarith
      have hmain_le : ‖(1 : ℂ) + w₁ + w₂‖ ≤ 1 - η * t ^ 2 := le_of_sq_le_sq_nonneg h1_nn <| by
        rw [hmain_sq]
        have hs_t2 : (s₂ ^ 2 + η ^ 2) * t ^ 2 ≤ η :=
          (mul_le_mul_of_nonneg_left ht2_le_t (by positivity)).trans
            ((by linarith : (s₂ ^ 2 + η ^ 2) * t ≤ t * (s₂ ^ 2 + η ^ 2 + 1)).trans ht_s₂)
        have hdiff : (1 - η * t ^ 2) ^ 2 - (1 - 4 * η * t ^ 2 + s₂ ^ 2 * t ^ 4) =
            t ^ 2 * (2 * η - (s₂ ^ 2 - η ^ 2) * t ^ 2) := by ring
        have h2η : (s₂ ^ 2 - η ^ 2) * t ^ 2 ≤ 2 * η :=
          (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg η]) (sq_nonneg t)).trans
            (hs_t2.trans (by linarith))
        linarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr h2η)]
      have hμ_split : μ = (1 + w₁ + w₂) + (w - w₁ - w₂) := by rw [hw_def]; ring
      have hrem_pos : 0 < t ^ 2 * (η - C₃ * t) := mul_pos (sq_pos_of_pos ht_pos) (by linarith)
      calc ‖μ‖ = ‖(1 + w₁ + w₂) + (w - w₁ - w₂)‖ := by rw [hμ_split]
        _ ≤ ‖(1 : ℂ) + w₁ + w₂‖ + ‖w - w₁ - w₂‖ := norm_add_le _ _
        _ ≤ (1 - η * t ^ 2) + C₃ * t ^ 3 := add_le_add hmain_le hw_C₃
        _ = 1 - t ^ 2 * (η - C₃ * t) := by ring
        _ < 1 := by linarith

/-- **Contractive Complex Momentum for Nonsingular Skew-Symmetric Operators**: for ANY finite index
type `ι`, ANY skew-symmetric real matrix `H : Matrix ι ι ℝ` (`Hᵀ = -H`) with no zero complex
eigenvalue, and ANY phase `θ ∈ (-π, π]` with `Real.sin θ ≠ 0`, there exist `α > 0` and `β : ℂ` with
`0 < ‖β‖ < 1` and `β.arg = θ` such that
`Dynamics.realMatrixSpectralRadius (augDynamicsMatrix H (α : ℂ) β) < 1`. -/
theorem exists_complex_momentum_contractive_of_skewSymmetric {ι : Type*} [Fintype ι]
    [DecidableEq ι] {H : Matrix ι ι ℝ} (hH : Hᵀ = -H)
    (h_no_zero : ∀ lam : ℂ,
      Module.End.HasEigenvalue (Matrix.toLin' (H.map Complex.ofReal)) lam → lam ≠ 0)
    {θ : ℝ} (hθ_mem : θ ∈ Set.Ioc (-Real.pi) Real.pi) (hsin : Real.sin θ ≠ 0) :
    ∃ α : ℝ, 0 < α ∧ ∃ β : ℂ, 0 < ‖β‖ ∧ ‖β‖ < 1 ∧ β.arg = θ ∧
      Dynamics.realMatrixSpectralRadius (augDynamicsMatrix H (α : ℂ) β) < 1 := by
  let φ : ℝ → ℝ := fun r ↦
    (1 + r * Real.cos θ) * (1 - r * Real.cos θ) ^ 2 - (3 - r * Real.cos θ) * (r * Real.sin θ) ^ 2
  have hφ1 : φ 1 = -2 * Real.sin θ ^ 2 := by
    dsimp [φ]; linear_combination -(1 - Real.cos θ) * Real.sin_sq_add_cos_sq θ
  have hφ1_neg : φ 1 < 0 := by rw [hφ1]; nlinarith [sq_pos_of_ne_zero hsin]
  have hφ_cont : Continuous φ := by dsimp [φ]; fun_prop
  obtain ⟨δr, hδr_pos, hδr⟩ :=
    Metric.continuousAt_iff.mp hφ_cont.continuousAt (-φ 1 / 2) (by linarith)
  obtain ⟨r, hr_pos, hr_lt, hφr⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ φ r < 0 := by
    let r₀ := max (1 / 2) (1 - δr / 2)
    have hr0_lt : r₀ < 1 := max_lt (by norm_num) (by linarith)
    have hdist : dist r₀ 1 < δr := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [le_max_right (1 / 2) (1 - δr / 2)]
    have hd := hδr hdist; rw [Real.dist_eq] at hd
    exact ⟨r₀, lt_of_lt_of_le (by norm_num) (le_max_left _ _), hr0_lt,
      by linarith [(abs_lt.mp hd).2]⟩
  have hab : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
  obtain ⟨tMax, htMax_pos, hcubic_lt⟩ := cubic_root_norm_lt_one hr_pos hr_lt hab hφr
  let β : ℂ := (r : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)
  have hβ_mk : β = ⟨r * Real.cos θ, r * Real.sin θ⟩ := by
    apply Complex.ext <;> simp only [β, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
  have hβ_norm : ‖β‖ = r := eq_of_sq_eq_sq_nonneg (norm_nonneg β) hr_pos.le <| by
    rw [← Complex.normSq_eq_norm_sq, hβ_mk, Complex.normSq_apply]; linarith
  have hβ_arg : β.arg = θ := by
    simpa [β, Complex.ofReal_cos, Complex.ofReal_sin] using
      Complex.arg_mul_cos_add_sin_mul_I hr_pos hθ_mem
  let Mρ : ℝ := Dynamics.realMatrixSpectralRadius H + 1
  have hMρ_pos : 0 < Mρ := by linarith [Dynamics.realMatrixSpectralRadius_nonneg H]
  let α : ℝ := tMax / Mρ
  have hα_pos : 0 < α := div_pos htMax_pos hMρ_pos
  refine ⟨α, hα_pos, β, hβ_norm.symm ▸ hr_pos, hβ_norm.symm ▸ hr_lt, hβ_arg, ?_⟩
  rw [realMatrixSpectralRadius_augDynamicsMatrix_lt_iff H (α : ℂ) β one_pos]
  intro lam hlam μ hμ
  have hre0 := skewSymmetric_eigenvalue_re_eq_zero hH hlam
  have hlam_eq : lam = Complex.I * (lam.im : ℂ) := by
    conv_lhs => rw [← Complex.re_add_im lam, hre0]
    simp [mul_comm]
  have him_ne : lam.im ≠ 0 := fun h0 ↦ h_no_zero lam hlam (by rw [hlam_eq, h0]; simp)
  have him_le : |lam.im| < Mρ := by
    have h1 := Complex.abs_im_le_norm lam
    have h2 := Dynamics.norm_eigenvalue_le_realMatrixSpectralRadius hlam
    dsimp [Mρ]; linarith
  have ht_mem : α * |lam.im| ∈ Set.Ioc (0 : ℝ) tMax := by
    refine ⟨mul_pos hα_pos (abs_pos.mpr him_ne), ?_⟩
    dsimp [α]; rw [div_mul_eq_mul_div, div_le_iff₀ hMρ_pos]
    exact mul_le_mul_of_nonneg_left him_le.le htMax_pos.le
  rcases lt_or_gt_of_ne him_ne with him_neg | him_pos
  · have hneg_eq : lam = -Complex.I * ((-lam.im : ℝ) : ℂ) := by
      conv_lhs => rw [hlam_eq]
      push_cast; ring
    rw [hneg_eq, hasEigenvalue_augEigenBlock_neg_imag_iff,
      hasEigenvalue_augEigenBlock_scale_imag hα_pos.ne'] at hμ
    rw [abs_of_neg him_neg] at ht_mem
    simpa [norm_star] using hcubic_lt (α * -lam.im) ht_mem (star μ) (hβ_mk ▸ hμ)
  · rw [hlam_eq, hasEigenvalue_augEigenBlock_scale_imag hα_pos.ne'] at hμ
    rw [abs_of_pos him_pos] at ht_mem
    exact hcubic_lt (α * lam.im) ht_mem μ (hβ_mk ▸ hμ)

end NonRealPhasePerturbation

/-! ### 2. Nonsingular Bilinear Zero-Sum Convergence & Almost-Positive / Almost-Negative Phases -/

section NonsingularBilinear

private lemma tendsto_simComplexMomIter_of_augFixedPointOp {ι : Type*} [Fintype ι]
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {α β : ℂ} {μ₀ : ι → ℂ} {ω₀ : EuclideanSpace ℝ ι}
    (hlim : Tendsto (fun j ↦ (augFixedPointOp g α β)^[j] (augStatePack μ₀ ω₀)) atTop (𝓝 0)) :
    (∀ j : ℕ, ‖(simComplexMomIter g α β μ₀ ω₀ j).2‖ ≤
      ‖(augFixedPointOp g α β)^[j] (augStatePack μ₀ ω₀)‖) ∧
    Tendsto (fun j ↦ (simComplexMomIter g α β μ₀ ω₀ j).2) atTop (𝓝 0) ∧
    Tendsto (fun j ↦ (simComplexMomIter g α β μ₀ ω₀ j).1) atTop (𝓝 0) := by
  have h_le : ∀ j : ℕ, ‖(simComplexMomIter g α β μ₀ ω₀ j).2‖ ≤
        ‖(augFixedPointOp g α β)^[j] (augStatePack μ₀ ω₀)‖ ∧
      ∀ k : ι, ‖(simComplexMomIter g α β μ₀ ω₀ j).1 k‖ ≤
        ‖(augFixedPointOp g α β)^[j] (augStatePack μ₀ ω₀)‖ := fun j ↦ by
    rw [augFixedPointOp_iter_pack]; set s := simComplexMomIter g α β μ₀ ω₀ j
    have hnn : 0 ≤ ∑ r : ι, ((s.1 r).re ^ 2 + (s.1 r).im ^ 2) :=
      Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
    refine ⟨le_of_sq_le_sq_nonneg (norm_nonneg _) (by rw [norm_augStatePack_sq]; linarith),
      fun k ↦ le_of_sq_le_sq_nonneg (norm_nonneg _) ?_⟩
    have hreim : ‖s.1 k‖ ^ 2 = (s.1 k).re ^ 2 + (s.1 k).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [norm_augStatePack_sq]
    exact (hreim ▸ Finset.single_le_sum (f := fun r ↦ (s.1 r).re ^ 2 + (s.1 r).im ^ 2)
      (fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ k)).trans
      (le_add_of_nonneg_right (sq_nonneg _))
  have hlim_norm : Tendsto (fun j ↦ ‖(augFixedPointOp g α β)^[j] (augStatePack μ₀ ω₀)‖)
      atTop (𝓝 0) := by simpa using hlim.norm
  exact ⟨fun j ↦ (h_le j).1,
    tendsto_iff_norm_sub_tendsto_zero.mpr (by
      simpa using squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ (h_le j).1) hlim_norm),
    tendsto_pi_nhds.mpr fun k ↦ tendsto_iff_norm_sub_tendsto_zero.mpr (by
      simpa using squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ (h_le j).2 k) hlim_norm)⟩

/-- **Convergence of Complex Momentum on Nonsingular Bilinear Zero-Sum Games**: for any nonsingular
`bilinearGameHessian M` (`IsUnit (bilinearGameHessian M).det`) and any non-real phase `θ ∈ (-π, π]`
(`Real.sin θ ≠ 0`), there exist `α > 0` and `β : ℂ` (`0 < ‖β‖ < 1`, `β.arg = θ`) such that
`Dynamics.realMatrixSpectralRadius (augDynamicsMatrix (bilinearGameHessian M) (α : ℂ) β) < 1`, and
`simComplexMomIter` converges globally and linearly to `(0, 0)` from every initial `(μ₀, ω₀)`. -/
theorem exists_complex_momentum_convergent_bilinear_nonsingular {ιA ιB : Type*} [Fintype ιA]
    [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] {M : Matrix ιA ιB ℝ}
    (hdet : IsUnit (bilinearGameHessian M).det) {θ : ℝ} (hθ_mem : θ ∈ Set.Ioc (-Real.pi) Real.pi)
    (hsin : Real.sin θ ≠ 0) :
    ∃ α : ℝ, 0 < α ∧ ∃ β : ℂ, 0 < ‖β‖ ∧ ‖β‖ < 1 ∧ β.arg = θ ∧
      Dynamics.realMatrixSpectralRadius
        (augDynamicsMatrix (bilinearGameHessian M) (α : ℂ) β) < 1 ∧
      ∀ ε > 0, ∃ C ≥ 1, ∀ (μ₀ : ιA ⊕ ιB → ℂ) (ω₀ : EuclideanSpace ℝ (ιA ⊕ ιB)),
        (∀ j : ℕ,
          ‖(simComplexMomIter (bilinearGameHessian M).toEuclideanLin (α : ℂ) β μ₀ ω₀ j).2‖ ≤
            C * (Dynamics.realMatrixSpectralRadius
              (augDynamicsMatrix (bilinearGameHessian M) (α : ℂ) β) + ε) ^ j *
              ‖augStatePack μ₀ ω₀‖) ∧
        Tendsto (fun j ↦
          (simComplexMomIter (bilinearGameHessian M).toEuclideanLin (α : ℂ) β μ₀ ω₀ j).2)
          atTop (𝓝 0) ∧
        Tendsto (fun j ↦
          (simComplexMomIter (bilinearGameHessian M).toEuclideanLin (α : ℂ) β μ₀ ω₀ j).1)
          atTop (𝓝 0) := by
  let H := bilinearGameHessian M
  have h_no_zero : ∀ lam : ℂ,
      Module.End.HasEigenvalue (Matrix.toLin' (H.map Complex.ofReal)) lam → lam ≠ 0 := by
    rintro lam hlam rfl
    obtain ⟨v, hv_eig, hv_ne⟩ := hlam.exists_hasEigenvector
    have hv : H.map Complex.ofReal *ᵥ v = 0 := by
      simpa using Module.End.mem_eigenspace_iff.mp hv_eig
    have hmap : Complex.ofRealHom.mapMatrix H = H.map Complex.ofReal := by ext i j; rfl
    have hdetC : (H.map Complex.ofReal).det ≠ 0 := by
      rw [← hmap, ← RingHom.map_det]; exact Complex.ofReal_ne_zero.mpr hdet.ne_zero
    exact hdetC (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hv⟩)
  obtain ⟨α, hα, β, hβ_pos, hβ_lt, hβ_arg, hρ⟩ :=
    exists_complex_momentum_contractive_of_skewSymmetric (transpose_bilinearGameHessian M)
      h_no_zero hθ_mem hsin
  refine ⟨α, hα, β, hβ_pos, hβ_lt, hβ_arg, hρ, fun ε hε ↦ ?_⟩
  obtain ⟨C, hC, hquad⟩ := complex_momentum_quadratic_global_linear_convergence (H := H) 0 hρ hε
  refine ⟨C, hC, fun μ₀ ω₀ ↦ ?_⟩
  have hpack0 : augStatePack (0 : ιA ⊕ ιB → ℂ) (0 : EuclideanSpace ℝ (ιA ⊕ ιB)) = 0 := by
    ext ⟨i, k⟩; fin_cases i <;> rfl
  have hg_eq : (fun ω ↦ H.toEuclideanLin (ω - 0)) = H.toEuclideanLin := by ext ω; simp
  obtain ⟨hrate, hlim⟩ := hquad (augStatePack μ₀ ω₀)
  rw [hpack0, hg_eq] at hrate hlim
  obtain ⟨hle, hω, hμ⟩ := tendsto_simComplexMomIter_of_augFixedPointOp hlim
  exact ⟨fun j ↦ (hle j).trans (by simpa [sub_zero] using hrate j), hω, hμ⟩

/-- **Almost-Positive Phase Convergence**: for every `ε ∈ (0, π)`, phase `β.arg = ε` admits `(α, β)`
with contractive `augDynamicsMatrix` on any nonsingular bilinear zero-sum game. -/
theorem complex_momentum_almost_positive_of_mem_Ioo {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] {M : Matrix ιA ιB ℝ}
    (hdet : IsUnit (bilinearGameHessian M).det) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) Real.pi) :
    ∃ α : ℝ, 0 < α ∧ ∃ β : ℂ, 0 < ‖β‖ ∧ ‖β‖ < 1 ∧ β.arg = ε ∧
      Dynamics.realMatrixSpectralRadius
        (augDynamicsMatrix (bilinearGameHessian M) (α : ℂ) β) < 1 := by
  obtain ⟨α, hα, β, h1, h2, h3, h4, _⟩ := exists_complex_momentum_convergent_bilinear_nonsingular
    hdet ⟨by linarith [Real.pi_pos, hε.1], hε.2.le⟩ (Real.sin_pos_of_pos_of_lt_pi hε.1 hε.2).ne'
  exact ⟨α, hα, β, h1, h2, h3, h4⟩

/-- **Almost-Negative Phase Convergence**: for every `ε ∈ (0, π)`, phase `β.arg = π - ε` admits
`(α, β)` with contractive `augDynamicsMatrix` on any nonsingular bilinear zero-sum game. -/
theorem complex_momentum_almost_negative_of_mem_Ioo {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] {M : Matrix ιA ιB ℝ}
    (hdet : IsUnit (bilinearGameHessian M).det) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) Real.pi) :
    ∃ α : ℝ, 0 < α ∧ ∃ β : ℂ, 0 < ‖β‖ ∧ ‖β‖ < 1 ∧ β.arg = Real.pi - ε ∧
      Dynamics.realMatrixSpectralRadius
        (augDynamicsMatrix (bilinearGameHessian M) (α : ℂ) β) < 1 :=
  complex_momentum_almost_positive_of_mem_Ioo hdet ⟨by linarith [hε.2], by linarith [hε.1]⟩

/-- Explicit `ε = π / 16` almost-positive complex-momentum convergence on nonsingular bilinear
zero-sum games. -/
theorem complex_momentum_almost_positive_pi_div_16 {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] {M : Matrix ιA ιB ℝ}
    (hdet : IsUnit (bilinearGameHessian M).det) :
    ∃ α : ℝ, 0 < α ∧ ∃ β : ℂ, 0 < ‖β‖ ∧ ‖β‖ < 1 ∧ β.arg = Real.pi / 16 ∧
      Dynamics.realMatrixSpectralRadius
        (augDynamicsMatrix (bilinearGameHessian M) (α : ℂ) β) < 1 :=
  complex_momentum_almost_positive_of_mem_Ioo hdet
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- Explicit `π - π / 16` almost-negative complex-momentum convergence on nonsingular bilinear
zero-sum games. -/
theorem complex_momentum_almost_negative_pi_sub_pi_div_16 {ιA ιB : Type*} [Fintype ιA]
    [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] {M : Matrix ιA ιB ℝ}
    (hdet : IsUnit (bilinearGameHessian M).det) :
    ∃ α : ℝ, 0 < α ∧ ∃ β : ℂ, 0 < ‖β‖ ∧ ‖β‖ < 1 ∧ β.arg = Real.pi - Real.pi / 16 ∧
      Dynamics.realMatrixSpectralRadius
        (augDynamicsMatrix (bilinearGameHessian M) (α : ℂ) β) < 1 :=
  complex_momentum_almost_negative_of_mem_Ioo hdet
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

end NonsingularBilinear

/-! ### 3. General Rank-Free Bilinear Zero-Sum Convergence to Saddle Points / Nash Equilibria -/

section GeneralBilinear

private def mapComplexBuf {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℝ) (μ : κ → ℂ) : ι → ℂ :=
  fun m ↦ ∑ n : κ, (A m n : ℂ) * μ n

private lemma simComplexMomIter_intertwine {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    {g₁ : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ} {g₂ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (A : Matrix ι κ ℝ)
    (hA : ∀ x : EuclideanSpace ℝ κ, g₂ (A.toEuclideanLin x) = A.toEuclideanLin (g₁ x))
    (α β : ℂ) (μ₀ : κ → ℂ) (ω₀ : EuclideanSpace ℝ κ) (j : ℕ) :
    simComplexMomIter g₂ α β (mapComplexBuf A μ₀) (A.toEuclideanLin ω₀) j =
      (mapComplexBuf A (simComplexMomIter g₁ α β μ₀ ω₀ j).1,
        A.toEuclideanLin (simComplexMomIter g₁ α β μ₀ ω₀ j).2) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [simComplexMomIter_succ, ih, simComplexMomIter_succ]
    set s := simComplexMomIter g₁ α β μ₀ ω₀ j
    have hbuf : (simComplexMomStep g₂ α β (mapComplexBuf A s.1, A.toEuclideanLin s.2)).1 =
        mapComplexBuf A (simComplexMomStep g₁ α β s).1 := by
      ext m
      have hg_m : ((g₂ (A.toEuclideanLin s.2)).ofLp m : ℂ) =
          ∑ n : κ, (A m n : ℂ) * ((g₁ s.2).ofLp n : ℂ) := by
        rw [hA s.2]; change ((A *ᵥ (g₁ s.2).ofLp) m : ℂ) = _; simp [Matrix.mulVec, dotProduct]
      simp only [simComplexMomStep_fst, mapComplexBuf, hg_m, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    refine Prod.ext hbuf ?_
    ext m
    have h_lhs : ((simComplexMomStep g₂ α β (mapComplexBuf A s.1, A.toEuclideanLin s.2)).2).ofLp m =
        (A *ᵥ s.2.ofLp) m + (α * mapComplexBuf A (simComplexMomStep g₁ α β s).1 m).re := by
      have hf := congrFun hbuf m; rw [simComplexMomStep_fst] at hf
      rw [simComplexMomStep_snd_ofLp, hf]; rfl
    rw [h_lhs]
    change (A *ᵥ s.2.ofLp) m + (α * mapComplexBuf A (simComplexMomStep g₁ α β s).1 m).re =
      (A *ᵥ (simComplexMomStep g₁ α β s).2.ofLp) m
    simp only [mapComplexBuf, Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.re_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [simComplexMomStep_snd_ofLp]
    have hre : (α * ((A m n : ℂ) * (simComplexMomStep g₁ α β s).1 n)).re =
        A m n * (α * (β * s.1 n - ((g₁ s.2).ofLp n : ℂ))).re := by
      rw [simComplexMomStep_fst, mul_left_comm α (A m n : ℂ)]; simp [Complex.mul_re]
    rw [hre]; ring

private lemma simComplexMomIter_add_linear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (α β : ℂ) (μ₁ μ₂ : ι → ℂ) (ω₁ ω₂ : EuclideanSpace ℝ ι) (j : ℕ) :
    simComplexMomIter H.toEuclideanLin α β (μ₁ + μ₂) (ω₁ + ω₂) j =
      ((simComplexMomIter H.toEuclideanLin α β μ₁ ω₁ j).1 +
        (simComplexMomIter H.toEuclideanLin α β μ₂ ω₂ j).1,
      (simComplexMomIter H.toEuclideanLin α β μ₁ ω₁ j).2 +
        (simComplexMomIter H.toEuclideanLin α β μ₂ ω₂ j).2) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [simComplexMomIter_succ, ih, simComplexMomIter_succ, simComplexMomIter_succ]
    set s₁ := simComplexMomIter H.toEuclideanLin α β μ₁ ω₁ j
    set s₂ := simComplexMomIter H.toEuclideanLin α β μ₂ ω₂ j
    refine Prod.ext (by ext k; simp only [simComplexMomStep_fst, Pi.add_apply, map_add,
      WithLp.ofLp_add, Complex.ofReal_add]; ring) ?_
    ext k
    simp only [WithLp.ofLp_add, Pi.add_apply, simComplexMomStep_snd_ofLp, map_add,
      Complex.ofReal_add]
    have hsplit : α * (β * (s₁.1 k + s₂.1 k) -
          (((H.toEuclideanLin s₁.2).ofLp k : ℂ) + ((H.toEuclideanLin s₂.2).ofLp k : ℂ))) =
        α * (β * s₁.1 k - ((H.toEuclideanLin s₁.2).ofLp k : ℂ)) +
          α * (β * s₂.1 k - ((H.toEuclideanLin s₂.2).ofLp k : ℂ)) := by ring
    rw [hsplit, Complex.add_re]; ring

private lemma simComplexMomIter_zero_grad_tendsto {κ : Type*} [Fintype κ] [DecidableEq κ]
    (α : ℂ) {β : ℂ} (hβ : ‖β‖ < 1) (μ₀ : κ → ℂ) (ω₀ : EuclideanSpace ℝ κ) :
    ∃ ωLim : EuclideanSpace ℝ κ,
      Tendsto (fun j ↦ (simComplexMomIter (0 : Matrix κ κ ℝ).toEuclideanLin α β μ₀ ω₀ j).1)
        atTop (𝓝 0) ∧
      Tendsto (fun j ↦ (simComplexMomIter (0 : Matrix κ κ ℝ).toEuclideanLin α β μ₀ ω₀ j).2)
        atTop (𝓝 ωLim) := by
  have h1β : 1 - β ≠ 0 := fun h0 ↦
    lt_irrefl (1 : ℝ) (by rwa [(sub_eq_zero.mp h0).symm, norm_one] at hβ)
  have h0_lin : (0 : Matrix κ κ ℝ).toEuclideanLin = 0 := by
    ext x k; change ((0 : Matrix κ κ ℝ) *ᵥ x.ofLp) k = 0; simp
  have hclosed : ∀ j : ℕ, simComplexMomIter (0 : Matrix κ κ ℝ).toEuclideanLin α β μ₀ ω₀ j =
      (fun k ↦ β ^ j * μ₀ k,
        WithLp.toLp 2 fun k ↦ ω₀.ofLp k + (α * β * (1 - β ^ j) / (1 - β) * μ₀ k).re) := by
    intro j; induction j with
    | zero => ext k <;> simp
    | succ j ih =>
      rw [simComplexMomIter_succ, ih]
      refine Prod.ext (by ext k; simp [h0_lin, simComplexMomStep_fst, pow_succ', mul_assoc]) ?_
      ext k
      simp only [h0_lin, simComplexMomStep_snd_ofLp, LinearMap.zero_apply, WithLp.ofLp_zero,
        Pi.zero_apply, Complex.ofReal_zero, sub_zero]
      have hre := congrArg Complex.re (show α * β * (1 - β ^ j) / (1 - β) * μ₀ k +
          α * (β * (β ^ j * μ₀ k)) = α * β * (1 - β ^ (j + 1)) / (1 - β) * μ₀ k by
        field_simp [h1β]; ring)
      rw [Complex.add_re] at hre; linarith
  have hpow := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hβ
  refine ⟨WithLp.toLp 2 fun k ↦ ω₀.ofLp k + (α * β / (1 - β) * μ₀ k).re, ?_, ?_⟩
  · simp only [hclosed]; exact tendsto_pi_nhds.mpr fun k ↦ by simpa using hpow.mul_const (μ₀ k)
  · simp only [hclosed]
    refine (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp (tendsto_pi_nhds.mpr fun k ↦ ?_)
    refine tendsto_const_nhds.add (Complex.continuous_re.continuousAt.tendsto.comp ?_)
    simpa using (((tendsto_const_nhds (x := (1 : ℂ)).sub hpow).const_mul (α * β)).div_const
      (1 - β)).mul_const (μ₀ k)

private noncomputable def subspaceSynthesis {ι : Type*} [Fintype ι]
    (S : Submodule ℝ (EuclideanSpace ℝ ι)) : Matrix ι (Fin (Module.finrank ℝ S)) ℝ :=
  Matrix.of fun m i ↦ (stdOrthonormalBasis ℝ S i : EuclideanSpace ℝ ι).ofLp m

private lemma subspaceSynthesis_eq_sum {ι : Type*} [Fintype ι]
    (S : Submodule ℝ (EuclideanSpace ℝ ι))
    (x : EuclideanSpace ℝ (Fin (Module.finrank ℝ S))) :
    (subspaceSynthesis S).toEuclideanLin x =
      ∑ i, x.ofLp i • (stdOrthonormalBasis ℝ S i : EuclideanSpace ℝ ι) := by
  ext m; change (subspaceSynthesis S *ᵥ x.ofLp) m = _
  simp [subspaceSynthesis, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

private lemma subspaceSynthesis_mem {ι : Type*} [Fintype ι]
    (S : Submodule ℝ (EuclideanSpace ℝ ι))
    (x : EuclideanSpace ℝ (Fin (Module.finrank ℝ S))) :
    (subspaceSynthesis S).toEuclideanLin x ∈ S := by
  rw [subspaceSynthesis_eq_sum]
  exact Submodule.sum_mem S fun i _ ↦ S.smul_mem _ (stdOrthonormalBasis ℝ S i).2

private lemma subspaceSynthesis_mul_transpose_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Submodule ℝ (EuclideanSpace ℝ ι)) {z : EuclideanSpace ℝ ι} (hz : z ∈ S) :
    (subspaceSynthesis S).toEuclideanLin ((subspaceSynthesis S)ᵀ.toEuclideanLin z) = z := by
  let b := stdOrthonormalBasis ℝ S; let z' : S := ⟨z, hz⟩
  have hcoeff : ∀ i, ((subspaceSynthesis S)ᵀ.toEuclideanLin z).ofLp i = ⟪b i, z'⟫_ℝ := fun i ↦ by
    change ((subspaceSynthesis S)ᵀ *ᵥ z.ofLp) i = ⟪(b i : EuclideanSpace ℝ ι), z⟫_ℝ
    simp [subspaceSynthesis, b, Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm]
  rw [subspaceSynthesis_eq_sum]
  simpa [b, hcoeff] using congrArg Subtype.val (b.sum_repr' z')

private lemma subspaceSynthesis_transpose_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Submodule ℝ (EuclideanSpace ℝ ι))
    (x : EuclideanSpace ℝ (Fin (Module.finrank ℝ S))) :
    (subspaceSynthesis S)ᵀ.toEuclideanLin ((subspaceSynthesis S).toEuclideanLin x) = x := by
  ext i
  change ((subspaceSynthesis S)ᵀ *ᵥ ((subspaceSynthesis S).toEuclideanLin x).ofLp) i = x.ofLp i
  have h_inner : ((subspaceSynthesis S)ᵀ *ᵥ ((subspaceSynthesis S).toEuclideanLin x).ofLp) i =
      ⟪(stdOrthonormalBasis ℝ S i : EuclideanSpace ℝ ι),
        (subspaceSynthesis S).toEuclideanLin x⟫_ℝ := by
    simp [subspaceSynthesis, Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm]
  rw [h_inner, subspaceSynthesis_eq_sum, inner_sum]
  have hon : ∀ j, ⟪(stdOrthonormalBasis ℝ S i : EuclideanSpace ℝ ι),
      x.ofLp j • (stdOrthonormalBasis ℝ S j : EuclideanSpace ℝ ι)⟫_ℝ =
      if i = j then x.ofLp j else 0 := fun j ↦ by
    rw [inner_smul_right, ← Submodule.coe_inner,
      orthonormal_iff_ite.mp (stdOrthonormalBasis ℝ S).orthonormal i j]
    split_ifs <;> ring
  simp [hon]

/-- **General Rank-Free Bilinear Zero-Sum Convergence**: for ANY matrix `M : Matrix ιA ιB ℝ`
(rectangular, singular, zero, or nonsingular) and ANY non-real phase `θ ∈ (-π, π]`
(`Real.sin θ ≠ 0`), there exist `α > 0` and `β : ℂ` (`0 < ‖β‖ < 1`, `β.arg = θ`) such that from
every initial state `(μ₀, ω₀)`, `simComplexMomIter` converges to
`(0, bilinearJointParam θAStar θBStar)` where `(θAStar, θBStar)` is a global saddle point and
two-player zero-sum Nash equilibrium of `θAᵀ M θB`. -/
theorem exists_complex_momentum_convergent_bilinear_general.{u} {ιA ιB : Type u} [Fintype ιA]
    [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] (M : Matrix ιA ιB ℝ) {θ : ℝ}
    (hθ_mem : θ ∈ Set.Ioc (-Real.pi) Real.pi) (hsin : Real.sin θ ≠ 0) :
    ∃ α : ℝ, 0 < α ∧ ∃ β : ℂ, 0 < ‖β‖ ∧ ‖β‖ < 1 ∧ β.arg = θ ∧
      ∀ (μ₀ : ιA ⊕ ιB → ℂ) (ω₀ : EuclideanSpace ℝ (ιA ⊕ ιB)),
        ∃ (θAStar : EuclideanSpace ℝ ιA) (θBStar : EuclideanSpace ℝ ιB),
          (bilinearGameHessian M).toEuclideanLin (bilinearJointParam θAStar θBStar) = 0 ∧
          IsSaddlePointOn Set.univ Set.univ
            (fun (a : EuclideanSpace ℝ ιA) (b : EuclideanSpace ℝ ιB) ↦
              a.ofLp ⬝ᵥ (M *ᵥ b.ofLp)) θAStar θBStar ∧
          GameTheory.IsNashEquilibrium
            (GameTheory.zeroSumPayoff
              (fun (a : EuclideanSpace ℝ ιA) (b : EuclideanSpace ℝ ιB) ↦
                a.ofLp ⬝ᵥ (M *ᵥ b.ofLp)))
            (GameTheory.twoPlayerProfile θAStar θBStar) ∧
          Tendsto (fun j ↦
            (simComplexMomIter (bilinearGameHessian M).toEuclideanLin (α : ℂ) β μ₀ ω₀ j).2)
            atTop (𝓝 (bilinearJointParam θAStar θBStar)) ∧
          Tendsto (fun j ↦
            (simComplexMomIter (bilinearGameHessian M).toEuclideanLin (α : ℂ) β μ₀ ω₀ j).1)
            atTop (𝓝 0) := by
  let H := bilinearGameHessian M
  have hH : Hᵀ = -H := transpose_bilinearGameHessian M
  let K : Submodule ℝ (EuclideanSpace ℝ (ιA ⊕ ιB)) := LinearMap.ker H.toEuclideanLin
  have h_skew_inner : ∀ u v : EuclideanSpace ℝ (ιA ⊕ ιB),
      ⟪u, H.toEuclideanLin v⟫_ℝ = -⟪H.toEuclideanLin u, v⟫_ℝ := fun u v ↦ by
    have hH_entry : ∀ m n, H m n = -H n m := fun m n ↦ by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hH n) m
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    change ∑ m, (H *ᵥ v.ofLp) m * u.ofLp m = -∑ n, v.ofLp n * (H *ᵥ u.ofLp) n
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [hH_entry m n]; ring
  have hK_orth_inv : ∀ y ∈ Kᗮ, H.toEuclideanLin y ∈ Kᗮ := fun y _ ↦ by
    rw [Submodule.mem_orthogonal]
    intro z hz; rw [h_skew_inner, LinearMap.mem_ker.mp hz, inner_zero_left, neg_zero]
  let AK := subspaceSynthesis K; let AP := subspaceSynthesis Kᗮ
  let HP : Matrix (Fin (Module.finrank ℝ ↥Kᗮ)) (Fin (Module.finrank ℝ ↥Kᗮ)) ℝ := APᵀ * H * AP
  have hHP_skew : HPᵀ = -HP := by simp [HP, Matrix.transpose_mul, hH, Matrix.mul_assoc]
  have hAK_inter : ∀ x, H.toEuclideanLin (AK.toEuclideanLin x) =
      AK.toEuclideanLin ((0 : Matrix _ _ ℝ).toEuclideanLin x) := fun x ↦ by
    rw [LinearMap.mem_ker.mp (subspaceSynthesis_mem K x)]
    ext m; change 0 = (AK *ᵥ ((0 : Matrix _ _ ℝ) *ᵥ x.ofLp)) m; simp
  have hAP_inter : ∀ y, H.toEuclideanLin (AP.toEuclideanLin y) =
      AP.toEuclideanLin (HP.toEuclideanLin y) := fun y ↦ by
    have hz := hK_orth_inv _ (subspaceSynthesis_mem Kᗮ y)
    have hmul : HP.toEuclideanLin y =
        APᵀ.toEuclideanLin (H.toEuclideanLin (AP.toEuclideanLin y)) := by
      ext i; change ((APᵀ * H * AP) *ᵥ y.ofLp) i = (APᵀ *ᵥ (H *ᵥ (AP *ᵥ y.ofLp))) i
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [hmul, subspaceSynthesis_mul_transpose_of_mem Kᗮ hz]
  have hHP_no_zero : ∀ lam : ℂ,
      Module.End.HasEigenvalue (Matrix.toLin' (HP.map Complex.ofReal)) lam → lam ≠ 0 := by
    rintro lam hlam rfl
    obtain ⟨v, hv_eig, hv_ne⟩ := hlam.exists_hasEigenvector
    have hv : HP.map Complex.ofReal *ᵥ v = 0 := by
      simpa using Module.End.mem_eigenspace_iff.mp hv_eig
    have hre_ker : HP *ᵥ (fun i ↦ (v i).re) = 0 := by
      ext i; simpa [Matrix.mulVec, dotProduct] using congrArg Complex.re (congrFun hv i)
    have him_ker : HP *ᵥ (fun i ↦ (v i).im) = 0 := by
      ext i; simpa [Matrix.mulVec, dotProduct] using congrArg Complex.im (congrFun hv i)
    have hkill : ∀ w : EuclideanSpace ℝ (Fin (Module.finrank ℝ ↥Kᗮ)),
        HP.toEuclideanLin w = 0 → w = 0 := fun w hw ↦ by
      have h_bot : AP.toEuclideanLin w ∈ K ⊓ Kᗮ :=
        ⟨by change H.toEuclideanLin (AP.toEuclideanLin w) = 0; rw [hAP_inter, hw, map_zero],
          subspaceSynthesis_mem Kᗮ w⟩
      rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at h_bot
      have := congrArg APᵀ.toEuclideanLin h_bot
      rwa [subspaceSynthesis_transpose_mul, map_zero] at this
    have hre0 := hkill (WithLp.toLp 2 fun i ↦ (v i).re) (WithLp.ofLp_injective _ hre_ker)
    have him0 := hkill (WithLp.toLp 2 fun i ↦ (v i).im) (WithLp.ofLp_injective _ him_ker)
    exact hv_ne (funext fun i ↦ Complex.ext
      (congrFun (congrArg WithLp.ofLp hre0) i) (congrFun (congrArg WithLp.ofLp him0) i))
  obtain ⟨α, hα, β, hβ_pos, hβ_lt, hβ_arg, hρP⟩ :=
    exists_complex_momentum_contractive_of_skewSymmetric hHP_skew hHP_no_zero hθ_mem hsin
  refine ⟨α, hα, β, hβ_pos, hβ_lt, hβ_arg, fun μ₀ ω₀ ↦ ?_⟩
  have hdecomp : ∀ z : EuclideanSpace ℝ (ιA ⊕ ιB), ∃ xK xP,
      z = AK.toEuclideanLin xK + AP.toEuclideanLin xP := fun z ↦ by
    let zK := K.starProjection z
    refine ⟨AKᵀ.toEuclideanLin zK, APᵀ.toEuclideanLin (z - zK), ?_⟩
    rw [subspaceSynthesis_mul_transpose_of_mem K (K.starProjection_apply_mem z),
      subspaceSynthesis_mul_transpose_of_mem Kᗮ (Submodule.sub_starProjection_mem_orthogonal z)]
    exact (add_sub_cancel zK z).symm
  obtain ⟨ωK, ωP, hω₀⟩ := hdecomp ω₀
  obtain ⟨μKre, μPre, hμre⟩ := hdecomp (WithLp.toLp 2 fun m ↦ (μ₀ m).re)
  obtain ⟨μKim, μPim, hμim⟩ := hdecomp (WithLp.toLp 2 fun m ↦ (μ₀ m).im)
  let μK : Fin (Module.finrank ℝ K) → ℂ := fun i ↦ ⟨μKre.ofLp i, μKim.ofLp i⟩
  let μP : Fin (Module.finrank ℝ ↥Kᗮ) → ℂ := fun i ↦ ⟨μPre.ofLp i, μPim.ofLp i⟩
  have hμ₀ : μ₀ = mapComplexBuf AK μK + mapComplexBuf AP μP := by
    ext m : 1; apply Complex.ext
    · simpa [mapComplexBuf, μK, μP, Matrix.mulVec, dotProduct] using
        congrFun (congrArg WithLp.ofLp hμre) m
    · simpa [mapComplexBuf, μK, μP, Matrix.mulVec, dotProduct] using
        congrFun (congrArg WithLp.ofLp hμim) m
  obtain ⟨ωKLim, hμK_lim, hωK_lim⟩ := simComplexMomIter_zero_grad_tendsto (α : ℂ) hβ_lt μK ωK
  obtain ⟨_, _, hquadP⟩ := complex_momentum_quadratic_global_linear_convergence (H := HP) 0 hρP
    one_pos
  have hpack0 : augStatePack (0 : Fin (Module.finrank ℝ ↥Kᗮ) → ℂ) (0 : EuclideanSpace ℝ _) = 0 := by
    ext ⟨i, k⟩; fin_cases i <;> rfl
  have hgP : (fun ω ↦ HP.toEuclideanLin (ω - 0)) = HP.toEuclideanLin := by ext ω; simp
  obtain ⟨_, hlimP_aug⟩ := hquadP (augStatePack μP ωP)
  rw [hpack0, hgP] at hlimP_aug
  obtain ⟨_, hωP_lim, hμP_lim⟩ := tendsto_simComplexMomIter_of_augFixedPointOp hlimP_aug
  let ωStar : EuclideanSpace ℝ (ιA ⊕ ιB) := AK.toEuclideanLin ωKLim
  let θAStar : EuclideanSpace ℝ ιA := WithLp.toLp 2 fun i ↦ ωStar.ofLp (Sum.inl i)
  let θBStar : EuclideanSpace ℝ ιB := WithLp.toLp 2 fun j ↦ ωStar.ofLp (Sum.inr j)
  have hωStar_eq : bilinearJointParam θAStar θBStar = ωStar := by ext x; cases x <;> rfl
  have hker_star : H.toEuclideanLin (bilinearJointParam θAStar θBStar) = 0 := by
    rw [hωStar_eq]; exact LinearMap.mem_ker.mp (subspaceSynthesis_mem K ωKLim)
  have hsad := (bilinearGameHessian_ker_iff_isSaddlePointOn M θAStar θBStar).mp hker_star
  refine ⟨θAStar, θBStar, hker_star, hsad,
    GameTheory.isNashEquilibrium_zeroSumPayoff_iff.mpr hsad, ?_, ?_⟩
  · have heq : ∀ j, (simComplexMomIter H.toEuclideanLin (α : ℂ) β μ₀ ω₀ j).2 =
        AK.toEuclideanLin
          (simComplexMomIter (0 : Matrix _ _ ℝ).toEuclideanLin (α : ℂ) β μK ωK j).2 +
          AP.toEuclideanLin (simComplexMomIter HP.toEuclideanLin (α : ℂ) β μP ωP j).2 := fun j ↦ by
      rw [hμ₀, hω₀, simComplexMomIter_add_linear, simComplexMomIter_intertwine AK hAK_inter,
        simComplexMomIter_intertwine AP hAP_inter]
    rw [hωStar_eq]
    refine Tendsto.congr (fun j ↦ (heq j).symm) ?_
    have h1 := (AK.toEuclideanLin.toContinuousLinearMap.continuous.tendsto ωKLim).comp hωK_lim
    have h2 := (AP.toEuclideanLin.toContinuousLinearMap.continuous.tendsto 0).comp hωP_lim
    simpa [ωStar] using h1.add h2
  · have heq : ∀ j, (simComplexMomIter H.toEuclideanLin (α : ℂ) β μ₀ ω₀ j).1 =
        mapComplexBuf AK
          (simComplexMomIter (0 : Matrix _ _ ℝ).toEuclideanLin (α : ℂ) β μK ωK j).1 +
          mapComplexBuf AP (simComplexMomIter HP.toEuclideanLin (α : ℂ) β μP ωP j).1 := fun j ↦ by
      rw [hμ₀, hω₀, simComplexMomIter_add_linear, simComplexMomIter_intertwine AK hAK_inter,
        simComplexMomIter_intertwine AP hAP_inter]
    refine Tendsto.congr (fun j ↦ (heq j).symm) ?_
    have hmap0 : ∀ {n : ℕ} (A : Matrix (ιA ⊕ ιB) (Fin n) ℝ) {f : ℕ → Fin n → ℂ},
        Tendsto f atTop (𝓝 0) → Tendsto (fun j ↦ mapComplexBuf A (f j)) atTop (𝓝 0) := by
      intro n A f hf
      have hcont : Continuous (mapComplexBuf A) := by unfold mapComplexBuf; fun_prop
      have h0 : mapComplexBuf A 0 = 0 := by ext m; simp [mapComplexBuf]
      rw [← h0]; exact (hcont.tendsto 0).comp hf
    have hsum0 := (hmap0 AK hμK_lim).add (hmap0 AP hμP_lim)
    rwa [add_zero] at hsum0

end GeneralBilinear

/-! ### 4. Concrete Dirac-GAN Scalar Bilinear Game Separation Witness -/

section DiracGANWitness

/-- Scalar Dirac-GAN bilinear game matrix `M = [[1]]` (`min_{θ_A} max_{θ_B} θ_A θ_B`). -/
def diracGanMatrix : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)]]

theorem diracGanMatrix_def : diracGanMatrix = Matrix.of ![![(1 : ℝ)]] := rfl

@[simp, grind =] theorem diracGanMatrix_apply (i j : Fin 1) : diracGanMatrix i j = 1 := by
  fin_cases i; fin_cases j; rfl

/-- **Dirac-GAN Separation Witness (`arXiv:2407.01526v1`)**: on `diracGanMatrix = [[1]]`,
(1) `diracGanMatrix ≠ 0` and `(bilinearGameHessian diracGanMatrix).det = 1`, (2) every real `(α, β)`
fails to contract (`1 ≤ ρ(J(α, β))`), while (3) complex momentum achieves `ρ(J(α, β)) < 1` and
global linear convergence to `(0, 0)` at phases `π / 16` and `15 * π / 16`. -/
theorem dirac_gan_complex_vs_real_witness :
    diracGanMatrix ≠ 0 ∧
    (bilinearGameHessian diracGanMatrix).det = 1 ∧
    (∀ α β : ℝ, 1 ≤ Dynamics.realMatrixSpectralRadius
      (augDynamicsMatrix (bilinearGameHessian diracGanMatrix) (α : ℂ) (β : ℂ))) ∧
    (∃ α : ℝ, 0 < α ∧ ∃ β : ℂ, 0 < ‖β‖ ∧ ‖β‖ < 1 ∧ β.arg = Real.pi / 16 ∧
      Dynamics.realMatrixSpectralRadius
        (augDynamicsMatrix (bilinearGameHessian diracGanMatrix) (α : ℂ) β) < 1 ∧
      ∀ μ₀ ω₀, Tendsto
        (fun j ↦ (simComplexMomIter (bilinearGameHessian diracGanMatrix).toEuclideanLin
          (α : ℂ) β μ₀ ω₀ j).2) atTop (𝓝 0)) ∧
    (∃ α : ℝ, 0 < α ∧ ∃ β : ℂ, 0 < ‖β‖ ∧ ‖β‖ < 1 ∧ β.arg = 15 * Real.pi / 16 ∧
      Dynamics.realMatrixSpectralRadius
        (augDynamicsMatrix (bilinearGameHessian diracGanMatrix) (α : ℂ) β) < 1 ∧
      ∀ μ₀ ω₀, Tendsto
        (fun j ↦ (simComplexMomIter (bilinearGameHessian diracGanMatrix).toEuclideanLin
          (α : ℂ) β μ₀ ω₀ j).2) atTop (𝓝 0)) := by
  have hne : diracGanMatrix ≠ 0 := fun h0 ↦ by
    have : (1 : ℝ) = 0 := by simpa using congrFun (congrFun h0 0) 0
    norm_num at this
  have hdet : (bilinearGameHessian diracGanMatrix).det = 1 := by
    let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 :=
      ⟨Sum.elim (fun _ ↦ 0) (fun _ ↦ 1), ![Sum.inl 0, Sum.inr 0],
        fun x ↦ by rcases x with i | i <;> fin_cases i <;> rfl, fun k ↦ by fin_cases k <;> rfl⟩
    rw [← Matrix.det_reindex_self e (bilinearGameHessian diracGanMatrix), Matrix.det_fin_two]
    simp [e]
  have hunit : IsUnit (bilinearGameHessian diracGanMatrix).det := hdet.symm ▸ isUnit_one
  refine ⟨hne, hdet, real_momentum_bilinear_not_contractive hne, ?_, ?_⟩
  · obtain ⟨α, hα, β, h1, h2, h3, h4, hconv⟩ :=
      exists_complex_momentum_convergent_bilinear_nonsingular hunit
        (θ := Real.pi / 16) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).ne'
    obtain ⟨_, _, hlim⟩ := hconv 1 one_pos
    exact ⟨α, hα, β, h1, h2, h3, h4, fun μ₀ ω₀ ↦ (hlim μ₀ ω₀).2.1⟩
  · obtain ⟨α, hα, β, h1, h2, h3, h4, hconv⟩ :=
      exists_complex_momentum_convergent_bilinear_nonsingular hunit
        (θ := 15 * Real.pi / 16) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).ne'
    obtain ⟨_, _, hlim⟩ := hconv 1 one_pos
    exact ⟨α, hα, β, h1, h2, h3, h4, fun μ₀ ω₀ ↦ (hlim μ₀ ω₀).2.1⟩

end DiracGANWitness

end Papers.arxiv_2407_01526
