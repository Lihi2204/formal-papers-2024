/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. E. Bonavia, S. Chockalingam, T. Cohen,
   "On the Nonlinear Eshelby Inclusion Problem and its Isomorphic Growth Limit",
   arXiv:2411.04948 (v1), https://arxiv.org/abs/2411.04948. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04948.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytical Spheroidal Inclusion Solution and Free Energy

Formalizes Section 3.6 (Eqs. (38a)–(38d)) and Appendix A (Eqs. (A.1a)–(A.5)) of
`arXiv:2411.04948v1`.
-/

public section

namespace Papers.arxiv_2411_04948

noncomputable section

open MeasureTheory Filter Set Real Matrix
open scoped Topology Interval

/-! ### 1. Spheroid Aspect Ratio, Cubic-Root ODE Solution & Far-Field Scaling -/

/-- Piecewise spheroidal aspect ratio `Φ̂(Λ)` (Eq. (38a)). -/
def spheroidPhi (Φ₀ Φinf Λ : ℝ) : ℝ := if Λ < 1 then Φ₀ else generalizedAspect Φ₀ Φinf Λ

theorem spheroidPhi_def (Φ₀ Φinf Λ : ℝ) :
    spheroidPhi Φ₀ Φinf Λ = if Λ < 1 then Φ₀ else generalizedAspect Φ₀ Φinf Λ := by rfl

theorem spheroidPhi_of_one_le {Φ₀ Φinf Λ : ℝ} (hΛ : 1 ≤ Λ) :
    spheroidPhi Φ₀ Φinf Λ = generalizedAspect Φ₀ Φinf Λ :=
  spheroidPhi_def Φ₀ Φinf Λ ▸ ite_eq_right_iff.mpr fun h ↦ absurd h hΛ.not_gt

theorem generalizedAspect_eq_sub_add (Φ₀ Φinf Λ : ℝ) :
    generalizedAspect Φ₀ Φinf Λ = Real.sqrt ((Φ₀ ^ 2 - Φinf ^ 2) + Φinf ^ 2 * Λ ^ 2) / Λ := by
  rw [generalizedAspect_def]; congr 2; ring

private lemma quad_pos {Φ₀ Φinf Λ : ℝ} (hΦ₀ : 0 < Φ₀) (hΛ : 1 ≤ Λ) :
    0 < Φ₀ ^ 2 + Φinf ^ 2 * (Λ ^ 2 - 1) := by
  have : 0 ≤ Φinf ^ 2 * (Λ ^ 2 - 1) := mul_nonneg (sq_nonneg _) (by nlinarith)
  linarith [sq_pos_of_pos hΦ₀]

private lemma generalizedAspect_pos_of_one_le {Φ₀ : ℝ} (hΦ₀ : 0 < Φ₀) (Φinf : ℝ)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) : 0 < generalizedAspect Φ₀ Φinf Λ :=
  generalizedAspect_def Φ₀ Φinf Λ ▸
    div_pos (Real.sqrt_pos.mpr (quad_pos hΦ₀ hΛ)) (lt_of_lt_of_le zero_lt_one hΛ)

private lemma hasDerivAt_generalizedAspect_local {Φ₀ Φinf Λ : ℝ} (hΛ : Λ ≠ 0)
    (hq : 0 < Φ₀ ^ 2 + Φinf ^ 2 * (Λ ^ 2 - 1)) :
    HasDerivAt (generalizedAspect Φ₀ Φinf)
      ((Φinf ^ 2 - Φ₀ ^ 2) / (Λ ^ 2 * Real.sqrt (Φ₀ ^ 2 + Φinf ^ 2 * (Λ ^ 2 - 1)))) Λ := by
  have hqd : HasDerivAt (fun t ↦ Φ₀ ^ 2 + Φinf ^ 2 * (t ^ 2 - 1)) (2 * Φinf ^ 2 * Λ) Λ := by
    convert (((hasDerivAt_pow 2 Λ).sub_const 1).const_mul (Φinf ^ 2)).const_add (Φ₀ ^ 2)
      using 1; ring
  have hs := (hqd.sqrt hq.ne').fun_div (hasDerivAt_id Λ) hΛ
  rw [show (fun t ↦ Real.sqrt (Φ₀ ^ 2 + Φinf ^ 2 * (t ^ 2 - 1)) / id t) =
    generalizedAspect Φ₀ Φinf from funext fun t ↦ (generalizedAspect_def Φ₀ Φinf t).symm] at hs
  refine hs.congr_deriv ?_; dsimp only [id_eq]
  have hsne : Real.sqrt (Φ₀ ^ 2 + Φinf ^ 2 * (Λ ^ 2 - 1)) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  field_simp; rw [Real.sq_sqrt hq.le]; ring

/-- Depressed cubic polynomial `R³ - δ R + Φ_∞² Δ` over `ℂ` (Eq. (38b)). -/
def spheroidCubicPoly (δ Φinf Δ : ℝ) : Polynomial ℂ :=
  Polynomial.X ^ 3 - Polynomial.C (δ : ℂ) * Polynomial.X + Polynomial.C ((Φinf ^ 2 * Δ : ℝ) : ℂ)

theorem spheroidCubicPoly_def (δ Φinf Δ : ℝ) : spheroidCubicPoly δ Φinf Δ =
    Polynomial.X ^ 3 - Polynomial.C (δ : ℂ) * Polynomial.X +
      Polynomial.C ((Φinf ^ 2 * Δ : ℝ) : ℂ) := by rfl

private lemma deg_tail_lt_three (δ Φinf Δ : ℝ) :
    (Polynomial.C ((Φinf ^ 2 * Δ : ℝ) : ℂ) - Polynomial.C (δ : ℂ) * Polynomial.X).degree <
      (Polynomial.X ^ 3 : Polynomial ℂ).degree := by
  have h1 : (Polynomial.C ((Φinf ^ 2 * Δ : ℝ) : ℂ) -
      Polynomial.C (δ : ℂ) * Polynomial.X).degree ≤ 1 := le_trans (Polynomial.degree_sub_le _ _)
    (max_le (Polynomial.degree_C_le.trans (by norm_num))
      ((Polynomial.degree_C_mul_X_le _).trans (by norm_num)))
  rw [Polynomial.degree_X_pow]; exact lt_of_le_of_lt h1 (by norm_num)

private lemma spheroidCubicPoly_split (δ Φinf Δ : ℝ) : spheroidCubicPoly δ Φinf Δ =
    Polynomial.X ^ 3 + (Polynomial.C ((Φinf ^ 2 * Δ : ℝ) : ℂ) -
      Polynomial.C (δ : ℂ) * Polynomial.X) := by rw [spheroidCubicPoly_def]; ring

theorem spheroidCubicPoly_monic (δ Φinf Δ : ℝ) : (spheroidCubicPoly δ Φinf Δ).Monic :=
  (spheroidCubicPoly_split δ Φinf Δ) ▸
    (Polynomial.monic_X_pow 3).add_of_left (deg_tail_lt_three δ Φinf Δ)

theorem spheroidCubicPoly_natDegree (δ Φinf Δ : ℝ) :
    (spheroidCubicPoly δ Φinf Δ).natDegree = 3 := by
  rw [spheroidCubicPoly_split,
    Polynomial.natDegree_add_eq_left_of_degree_lt (deg_tail_lt_three δ Φinf Δ),
    Polynomial.natDegree_X_pow]

theorem spheroidCubicPoly_ne_zero (δ Φinf Δ : ℝ) : spheroidCubicPoly δ Φinf Δ ≠ 0 :=
  (spheroidCubicPoly_monic δ Φinf Δ).ne_zero

@[simp] theorem spheroidCubicPoly_eval (δ Φinf Δ : ℝ) (z : ℂ) :
    (spheroidCubicPoly δ Φinf Δ).eval z = z ^ 3 - (δ : ℂ) * z + ((Φinf ^ 2 * Δ : ℝ) : ℂ) := by
  rw [spheroidCubicPoly_def]; simp

private lemma cubic_vieta_of_eq {R₁ R₂ R₃ d e : ℂ}
    (h : (Polynomial.X - Polynomial.C R₁) * (Polynomial.X - Polynomial.C R₂) *
      (Polynomial.X - Polynomial.C R₃) =
      Polynomial.X ^ 3 - Polynomial.C d * Polynomial.X + Polynomial.C e) :
    R₁ + R₂ + R₃ = 0 ∧ R₁ * R₂ + R₁ * R₃ + R₂ * R₃ = -d ∧ R₁ * R₂ * R₃ = -e := by
  have hexp : (Polynomial.X - Polynomial.C R₁) * (Polynomial.X - Polynomial.C R₂) *
      (Polynomial.X - Polynomial.C R₃) = Polynomial.X ^ 3 + Polynomial.C (-(R₁ + R₂ + R₃)) *
        Polynomial.X ^ 2 + Polynomial.C (R₁ * R₂ + R₁ * R₃ + R₂ * R₃) * Polynomial.X +
        Polynomial.C (-(R₁ * R₂ * R₃)) := by simp only [map_neg, map_add, map_mul]; ring
  rw [hexp] at h; have hc (k : ℕ) := congrArg (fun p : Polynomial ℂ ↦ p.coeff k) h
  have h2 := hc 2; have h1 := hc 1; have h0 := hc 0
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at h2 h1 h0
  norm_num at h2 h1 h0
  exact ⟨by linear_combination -h2, by linear_combination h1, by linear_combination -h0⟩

private lemma spheroidCubicPoly_three_roots {δ Φinf Δ : ℝ}
    (hdisc : 4 * δ ^ 3 ≠ 27 * Φinf ^ 4 * Δ ^ 2) :
    ∃ R₁ R₂ R₃ : ℂ, (spheroidCubicPoly δ Φinf Δ).roots = {R₁, R₂, R₃} ∧
      R₁ ≠ R₂ ∧ R₁ ≠ R₃ ∧ R₂ ≠ R₃ ∧
      (Polynomial.X - Polynomial.C R₁) * (Polynomial.X - Polynomial.C R₂) *
        (Polynomial.X - Polynomial.C R₃) = Polynomial.X ^ 3 -
          Polynomial.C (δ : ℂ) * Polynomial.X + Polynomial.C ((Φinf ^ 2 * Δ : ℝ) : ℂ) := by
  have hcard : (spheroidCubicPoly δ Φinf Δ).roots.card = 3 := by
    rw [← spheroidCubicPoly_natDegree δ Φinf Δ]
    exact (IsAlgClosed.splits (spheroidCubicPoly δ Φinf Δ)).natDegree_eq_card_roots.symm
  obtain ⟨l, hl⟩ := Quot.exists_rep (spheroidCubicPoly δ Φinf Δ).roots
  have hlen : l.length = 3 := by simpa [← hl] using hcard
  have ⟨R₁, R₂, R₃, hl3⟩ : ∃ R₁ R₂ R₃, l = [R₁, R₂, R₃] := by
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | d⟩⟩⟩ <;>
      first | exact ⟨a, b, c, rfl⟩ | (simp only [List.length_cons, List.length_nil] at hlen; omega)
  have hroots : (spheroidCubicPoly δ Φinf Δ).roots = {R₁, R₂, R₃} := by
    rw [hl3] at hl; exact hl.symm
  have hmul : (Polynomial.X - Polynomial.C R₁) * (Polynomial.X - Polynomial.C R₂) *
      (Polynomial.X - Polynomial.C R₃) = Polynomial.X ^ 3 -
        Polynomial.C (δ : ℂ) * Polynomial.X + Polynomial.C ((Φinf ^ 2 * Δ : ℝ) : ℂ) := by
    have hs := (IsAlgClosed.splits (spheroidCubicPoly δ Φinf Δ)).eq_prod_roots_of_monic
      (spheroidCubicPoly_monic δ Φinf Δ)
    rw [hroots] at hs
    simpa [spheroidCubicPoly_def, Multiset.insert_eq_cons, mul_assoc] using hs.symm
  have hder_eq : (spheroidCubicPoly δ Φinf Δ).derivative =
      (3 : Polynomial ℂ) * Polynomial.X ^ 2 - Polynomial.C (δ : ℂ) := by
    rw [spheroidCubicPoly_def]
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Nat.cast_ofNat, Polynomial.derivative_C_mul_X, Polynomial.derivative_C, add_zero, map_ofNat]
  have hder_prod : (spheroidCubicPoly δ Φinf Δ).derivative =
      (Polynomial.X - Polynomial.C R₂) * (Polynomial.X - Polynomial.C R₃) +
      (Polynomial.X - Polynomial.C R₁) * (Polynomial.X - Polynomial.C R₃) +
      (Polynomial.X - Polynomial.C R₁) * (Polynomial.X - Polynomial.C R₂) := by
    rw [spheroidCubicPoly_def, ← hmul]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, mul_one]; ring
  have hnodup (R : ℂ) (hR : R ∈ ({R₁, R₂, R₃} : Multiset ℂ))
      (hd0 : (spheroidCubicPoly δ Φinf Δ).derivative.eval R = 0) : False := by
    have hP := (Polynomial.mem_roots (spheroidCubicPoly_ne_zero δ Φinf Δ)).mp (hroots ▸ hR)
    rw [Polynomial.IsRoot, spheroidCubicPoly_eval] at hP; rw [hder_eq] at hd0
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hd0
    have h1 : (δ : ℂ) = 3 * R ^ 2 := (sub_eq_zero.mp hd0).symm
    have h2 : (Φinf : ℂ) ^ 2 * (Δ : ℂ) = 2 * R ^ 3 := by
      push_cast at hP; rw [h1] at hP; linear_combination hP
    exact hdisc (Complex.ofReal_injective (by
      push_cast; calc 4 * (δ : ℂ) ^ 3 = 4 * (3 * R ^ 2) ^ 3 := by rw [h1]
        _ = 27 * (2 * R ^ 3) ^ 2 := by ring
        _ = 27 * ((Φinf : ℂ) ^ 2 * (Δ : ℂ)) ^ 2 := by rw [h2]
        _ = 27 * (Φinf : ℂ) ^ 4 * (Δ : ℂ) ^ 2 := by ring))
  exact ⟨R₁, R₂, R₃, hroots, fun h ↦ hnodup R₁ (by simp) (by rw [hder_prod, h]; simp),
    fun h ↦ hnodup R₁ (by simp) (by rw [hder_prod, h]; simp),
    fun h ↦ hnodup R₂ (by simp) (by rw [hder_prod, h]; simp), hmul⟩

theorem spheroidCubicPoly_roots_nodup {δ Φinf Δ : ℝ}
    (hdisc : 4 * δ ^ 3 ≠ 27 * Φinf ^ 4 * Δ ^ 2) : (spheroidCubicPoly δ Φinf Δ).roots.Nodup := by
  obtain ⟨R₁, R₂, R₃, hR, h12, h13, h23, _⟩ := spheroidCubicPoly_three_roots hdisc
  rw [hR]; simp [Multiset.insert_eq_cons, h12, h13, h23]

private lemma partial_fraction_factors {R₁ R₂ R₃ d e : ℂ}
    (h : (Polynomial.X - Polynomial.C R₁) * (Polynomial.X - Polynomial.C R₂) *
      (Polynomial.X - Polynomial.C R₃) =
      Polynomial.X ^ 3 - Polynomial.C d * Polynomial.X + Polynomial.C e) :
    3 * R₁ ^ 2 - d = (R₁ - R₂) * (R₁ - R₃) ∧ 3 * R₂ ^ 2 - d = (R₂ - R₁) * (R₂ - R₃) ∧
      3 * R₃ ^ 2 - d = (R₃ - R₁) * (R₃ - R₂) := by
  obtain ⟨hs, h2, _⟩ := cubic_vieta_of_eq h
  exact ⟨by linear_combination 2 * R₁ * hs - h2,
    by linear_combination 2 * R₂ * hs - h2, by linear_combination 2 * R₃ * hs - h2⟩

/-- Partial fraction weight sum `∑ i, R_i² / (3 R_i² - δ) = 1` (Eq. (38b)). -/
theorem partial_fraction_sum_weights {R₁ R₂ R₃ d e : ℂ} (h12 : R₁ ≠ R₂) (h13 : R₁ ≠ R₃)
    (h23 : R₂ ≠ R₃) (h : (Polynomial.X - Polynomial.C R₁) * (Polynomial.X - Polynomial.C R₂) *
      (Polynomial.X - Polynomial.C R₃) =
      Polynomial.X ^ 3 - Polynomial.C d * Polynomial.X + Polynomial.C e) :
    3 * R₁ ^ 2 - d ≠ 0 ∧ 3 * R₂ ^ 2 - d ≠ 0 ∧ 3 * R₃ ^ 2 - d ≠ 0 ∧
      R₁ ^ 2 / (3 * R₁ ^ 2 - d) + R₂ ^ 2 / (3 * R₂ ^ 2 - d) + R₃ ^ 2 / (3 * R₃ ^ 2 - d) = 1 := by
  obtain ⟨hf1, hf2, hf3⟩ := partial_fraction_factors h
  refine ⟨hf1 ▸ mul_ne_zero (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h13),
    hf2 ▸ mul_ne_zero (sub_ne_zero.mpr h12.symm) (sub_ne_zero.mpr h23),
    hf3 ▸ mul_ne_zero (sub_ne_zero.mpr h13.symm) (sub_ne_zero.mpr h23.symm), ?_⟩
  rw [hf1, hf2, hf3]; field_simp [sub_ne_zero.mpr h12, sub_ne_zero.mpr h13, sub_ne_zero.mpr h23,
    sub_ne_zero.mpr h12.symm, sub_ne_zero.mpr h13.symm, sub_ne_zero.mpr h23.symm]; ring

/-- Algebraic partial fraction identity `∑ i, w_i / (s - R_i) = s² / (s³ - δ s + Φ_∞² Δ)`. -/
theorem partial_fraction_cubic_eval {R₁ R₂ R₃ d e s : ℂ} (h12 : R₁ ≠ R₂) (h13 : R₁ ≠ R₃)
    (h23 : R₂ ≠ R₃) (hs1 : s ≠ R₁) (hs2 : s ≠ R₂) (hs3 : s ≠ R₃)
    (h : (Polynomial.X - Polynomial.C R₁) * (Polynomial.X - Polynomial.C R₂) *
      (Polynomial.X - Polynomial.C R₃) =
      Polynomial.X ^ 3 - Polynomial.C d * Polynomial.X + Polynomial.C e) :
    (R₁ ^ 2 / (3 * R₁ ^ 2 - d)) / (s - R₁) + (R₂ ^ 2 / (3 * R₂ ^ 2 - d)) / (s - R₂) +
      (R₃ ^ 2 / (3 * R₃ ^ 2 - d)) / (s - R₃) = s ^ 2 / (s ^ 3 - d * s + e) := by
  obtain ⟨hs, h2, h0⟩ := cubic_vieta_of_eq h; obtain ⟨hf1, hf2, hf3⟩ := partial_fraction_factors h
  have hfac : s ^ 3 - d * s + e = (s - R₁) * (s - R₂) * (s - R₃) := by
    linear_combination s ^ 2 * hs - s * h2 + h0
  rw [hf1, hf2, hf3, hfac]; field_simp [sub_ne_zero.mpr h12, sub_ne_zero.mpr h13,
    sub_ne_zero.mpr h23, sub_ne_zero.mpr h12.symm, sub_ne_zero.mpr h13.symm,
    sub_ne_zero.mpr h23.symm, sub_ne_zero.mpr hs1, sub_ne_zero.mpr hs2, sub_ne_zero.mpr hs3]; ring

/-- Complex cubic-root product representation of `α(Λ)` (Eq. (38b)). -/
def spheroidAlphaComplex (Φ₀ Φinf Δ Λ : ℝ) : ℂ :=
  let δ := Φ₀ ^ 2 - Φinf ^ 2
  let s : ℂ := ((Real.sqrt (Φ₀ ^ 2 + Φinf ^ 2 * (Λ ^ 2 - 1)) : ℝ) : ℂ)
  ((1 / Φinf : ℝ) : ℂ) * (((spheroidCubicPoly δ Φinf Δ).roots.map
    fun R ↦ (s - R) ^ (R ^ 2 / (3 * R ^ 2 - (δ : ℂ)))).prod)

theorem spheroidAlphaComplex_def (Φ₀ Φinf Δ Λ : ℝ) : spheroidAlphaComplex Φ₀ Φinf Δ Λ =
    let δ := Φ₀ ^ 2 - Φinf ^ 2
    let s : ℂ := ((Real.sqrt (Φ₀ ^ 2 + Φinf ^ 2 * (Λ ^ 2 - 1)) : ℝ) : ℂ)
    ((1 / Φinf : ℝ) : ℂ) * (((spheroidCubicPoly δ Φinf Δ).roots.map
      fun R ↦ (s - R) ^ (R ^ 2 / (3 * R ^ 2 - (δ : ℂ)))).prod) := by rfl

/-- Real-valued matrix radial stretch parameter `α(Λ)` (Eq. (38b)). -/
def spheroidAlpha (Φ₀ Φinf Δ Λ : ℝ) : ℝ := (spheroidAlphaComplex Φ₀ Φinf Δ Λ).re

theorem spheroidAlpha_def (Φ₀ Φinf Δ Λ : ℝ) :
    spheroidAlpha Φ₀ Φinf Δ Λ = (spheroidAlphaComplex Φ₀ Φinf Δ Λ).re := by rfl

private def sphS (Φ₀ Φinf Λ : ℝ) : ℝ := Real.sqrt (Φ₀ ^ 2 + Φinf ^ 2 * (Λ ^ 2 - 1))
private def sphExp (δ : ℝ) (R : ℂ) : ℂ := R ^ 2 / (3 * R ^ 2 - (δ : ℂ))

private lemma spheroidAlphaComplex_eq {Φ₀ Φinf Δ : ℝ} {R₁ R₂ R₃ : ℂ}
    (hR : (spheroidCubicPoly (Φ₀ ^ 2 - Φinf ^ 2) Φinf Δ).roots = {R₁, R₂, R₃}) (Λ : ℝ) :
    spheroidAlphaComplex Φ₀ Φinf Δ Λ = ((1 / Φinf : ℝ) : ℂ) *
      ((((sphS Φ₀ Φinf Λ : ℝ) : ℂ) - R₁) ^ sphExp (Φ₀ ^ 2 - Φinf ^ 2) R₁ *
       (((sphS Φ₀ Φinf Λ : ℝ) : ℂ) - R₂) ^ sphExp (Φ₀ ^ 2 - Φinf ^ 2) R₂ *
       (((sphS Φ₀ Φinf Λ : ℝ) : ℂ) - R₃) ^ sphExp (Φ₀ ^ 2 - Φinf ^ 2) R₃) := by
  rw [spheroidAlphaComplex_def]; dsimp only; rw [hR]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton, sphS, sphExp]; ring

private lemma real_root_lt_sqrt_of_one_le {Φ₀ Φinf Δ Λ r : ℝ} (hΦ₀ : 0 < Φ₀) (hΦinf : 0 < Φinf)
    (hΔ : -Φ₀ < Δ) (hΛ : 1 ≤ Λ)
    (hr : r ^ 3 - (Φ₀ ^ 2 - Φinf ^ 2) * r + Φinf ^ 2 * Δ = 0) : r < sphS Φ₀ Φinf Λ := by
  have hΛ2 : 0 ≤ Λ ^ 2 - 1 := by nlinarith
  have hs_ge : Φ₀ ≤ sphS Φ₀ Φinf Λ := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg Φinf, hΛ2])
  by_contra hle; push Not at hle
  have h1 : 0 ≤ r * (r ^ 2 - Φ₀ ^ 2) :=
    mul_nonneg (lt_of_lt_of_le hΦ₀ (hs_ge.trans hle)).le (by nlinarith [hs_ge.trans hle])
  have h2 : 0 < Φinf ^ 2 * (r + Δ) := mul_pos (sq_pos_of_pos hΦinf) (by linarith [hs_ge.trans hle])
  linarith [show r ^ 3 - (Φ₀ ^ 2 - Φinf ^ 2) * r + Φinf ^ 2 * Δ =
    r * (r ^ 2 - Φ₀ ^ 2) + Φinf ^ 2 * (r + Δ) by ring]

private lemma root_sub_mem_slitPlane {Φ₀ Φinf Δ Λ : ℝ} (hΦ₀ : 0 < Φ₀) (hΦinf : 0 < Φinf)
    (hΔ : -Φ₀ < Δ) (hΛ : 1 ≤ Λ) {R : ℂ}
    (hR : R ∈ (spheroidCubicPoly (Φ₀ ^ 2 - Φinf ^ 2) Φinf Δ).roots) :
    ((sphS Φ₀ Φinf Λ : ℝ) : ℂ) - R ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; by_cases him : R.im = 0
  · left; have hP := (Polynomial.mem_roots
      (spheroidCubicPoly_ne_zero (Φ₀ ^ 2 - Φinf ^ 2) Φinf Δ)).mp hR
    rw [Polynomial.IsRoot, spheroidCubicPoly_eval] at hP
    have hRc : R = (R.re : ℂ) := Complex.ext rfl him
    have hr : R.re ^ 3 - (Φ₀ ^ 2 - Φinf ^ 2) * R.re + Φinf ^ 2 * Δ = 0 :=
      Complex.ofReal_injective (by push_cast at hP ⊢; rwa [← hRc])
    simpa [sub_pos] using real_root_lt_sqrt_of_one_le hΦ₀ hΦinf hΔ hΛ hr
  · right; simp [him]

private lemma ofReal_sub_cpow_eq {s δ r : ℝ} (hr : r < s) :
    ((s - r : ℝ) : ℂ) ^ ((r : ℂ) ^ 2 / (3 * (r : ℂ) ^ 2 - (δ : ℂ))) =
      (((s - r) ^ (r ^ 2 / (3 * r ^ 2 - δ)) : ℝ) : ℂ) := by
  have he : (r : ℂ) ^ 2 / (3 * (r : ℂ) ^ 2 - (δ : ℂ)) = ((r ^ 2 / (3 * r ^ 2 - δ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [he, Complex.ofReal_cpow (sub_pos.mpr hr).le]

private lemma spheroidAlphaComplex_real_and_pos_of_real_conj_pair {Φinf s δ r : ℝ}
    (hΦinf : 0 < Φinf) (hrs : r < s) {z : ℂ} (hz : z.im ≠ 0) :
    let expfn : ℂ → ℂ := fun R ↦ R ^ 2 / (3 * R ^ 2 - (δ : ℂ))
    let prod : ℂ := ((1 / Φinf : ℝ) : ℂ) * (((s - r : ℝ) : ℂ) ^ expfn (r : ℂ) *
      (((s : ℂ) - z) ^ expfn z * ((s : ℂ) - starRingEnd ℂ z) ^ expfn (starRingEnd ℂ z)))
    prod.im = 0 ∧ 0 < prod.re := by
  intro expfn prod
  have hslit : ((s : ℂ) - z) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hz]))
  have hpair : ((s : ℂ) - z) ^ expfn z * ((s : ℂ) - starRingEnd ℂ z) ^ expfn (starRingEnd ℂ z) =
      ((‖((s : ℂ) - z) ^ expfn z‖ ^ 2 : ℝ) : ℂ) := by
    have hb : (s : ℂ) - starRingEnd ℂ z = starRingEnd ℂ ((s : ℂ) - z) := by
      simp [Complex.conj_ofReal]
    have he : expfn (starRingEnd ℂ z) = starRingEnd ℂ (expfn z) := by
      dsimp [expfn]; simp [Complex.conj_ofReal, map_ofNat]
    rw [hb, he, Complex.conj_cpow _ _ (Complex.slitPlane_arg_ne_pi hslit), Complex.conj_conj,
      Complex.mul_conj']; norm_cast
  have hpow_ne : ((s : ℂ) - z) ^ expfn z ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hslit)]; exact Complex.exp_ne_zero _
  have hprod_eq : prod = (((1 / Φinf) * ((s - r) ^ (r ^ 2 / (3 * r ^ 2 - δ))) *
      (‖((s : ℂ) - z) ^ expfn z‖ ^ 2) : ℝ) : ℂ) := by
    dsimp [prod]; rw [hpair, ofReal_sub_cpow_eq hrs]; push_cast; ring
  rw [hprod_eq, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, mul_pos (mul_pos (div_pos one_pos hΦinf)
    (Real.rpow_pos_of_pos (sub_pos.mpr hrs) _)) (sq_pos_of_pos (norm_pos_iff.mpr hpow_ne))⟩

private lemma spheroidAlphaComplex_real_and_pos_of_three_real {Φinf s δ r₁ r₂ r₃ : ℝ}
    (hΦinf : 0 < Φinf) (h1 : r₁ < s) (h2 : r₂ < s) (h3 : r₃ < s) :
    let expfn : ℂ → ℂ := fun R ↦ R ^ 2 / (3 * R ^ 2 - (δ : ℂ))
    let prod : ℂ := ((1 / Φinf : ℝ) : ℂ) *
      (((s - r₁ : ℝ) : ℂ) ^ expfn (r₁ : ℂ) * ((s - r₂ : ℝ) : ℂ) ^ expfn (r₂ : ℂ) *
        ((s - r₃ : ℝ) : ℂ) ^ expfn (r₃ : ℂ))
    prod.im = 0 ∧ 0 < prod.re := by
  intro expfn prod
  have hprod_eq : prod = (((1 / Φinf) * ((s - r₁) ^ (r₁ ^ 2 / (3 * r₁ ^ 2 - δ))) *
      ((s - r₂) ^ (r₂ ^ 2 / (3 * r₂ ^ 2 - δ))) *
      ((s - r₃) ^ (r₃ ^ 2 / (3 * r₃ ^ 2 - δ))) : ℝ) : ℂ) := by
    dsimp [prod]; rw [ofReal_sub_cpow_eq h1, ofReal_sub_cpow_eq h2, ofReal_sub_cpow_eq h3]
    push_cast; ring
  rw [hprod_eq, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, mul_pos (mul_pos (mul_pos (div_pos one_pos hΦinf)
    (Real.rpow_pos_of_pos (sub_pos.mpr h1) _))
    (Real.rpow_pos_of_pos (sub_pos.mpr h2) _)) (Real.rpow_pos_of_pos (sub_pos.mpr h3) _)⟩

private lemma spheroidAlphaComplex_real_pos {Φ₀ Φinf Δ Λ : ℝ} (hΦ₀ : 0 < Φ₀) (hΦinf : 0 < Φinf)
    (hΔ : -Φ₀ < Δ) (hdisc : 4 * (Φ₀ ^ 2 - Φinf ^ 2) ^ 3 ≠ 27 * Φinf ^ 4 * Δ ^ 2)
    (hΛ : 1 ≤ Λ) :
    (spheroidAlphaComplex Φ₀ Φinf Δ Λ).im = 0 ∧ 0 < (spheroidAlphaComplex Φ₀ Φinf Δ Λ).re := by
  let δ := Φ₀ ^ 2 - Φinf ^ 2
  obtain ⟨R₁, R₂, R₃, hR, _, _, _, hmul⟩ := spheroidCubicPoly_three_roots hdisc
  have hsum := (cubic_vieta_of_eq hmul).1
  have hconj : (spheroidCubicPoly δ Φinf Δ).roots.map (starRingEnd ℂ) =
      (spheroidCubicPoly δ Φinf Δ).roots := by
    have hmap : (spheroidCubicPoly δ Φinf Δ).map (starRingEnd ℂ) = spheroidCubicPoly δ Φinf Δ := by
      rw [spheroidCubicPoly_def]; simp [Complex.conj_ofReal]
    rw [← (IsAlgClosed.splits (spheroidCubicPoly δ Φinf Δ)).roots_map_of_injective
      (RingHom.injective (starRingEnd ℂ)), hmap]
  have hlt (R : ℂ) (hmem : R ∈ ({R₁, R₂, R₃} : Multiset ℂ)) (him : R.im = 0) :
      R.re < sphS Φ₀ Φinf Λ := by
    have hP := (Polynomial.mem_roots (spheroidCubicPoly_ne_zero δ Φinf Δ)).mp (hR ▸ hmem)
    rw [Polynomial.IsRoot, spheroidCubicPoly_eval] at hP; dsimp [δ] at hP
    have hRc : R = (R.re : ℂ) := Complex.ext rfl him
    exact real_root_lt_sqrt_of_one_le hΦ₀ hΦinf hΔ hΛ
      (Complex.ofReal_injective (by push_cast at hP ⊢; rwa [← hRc]))
  have hpair (r₀ z₁ : ℂ) (hr0 : r₀.im = 0) (hz1 : z₁.im ≠ 0)
      (hperm : ({R₁, R₂, R₃} : Multiset ℂ) = {r₀, z₁, starRingEnd ℂ z₁}) :
      (spheroidAlphaComplex Φ₀ Φinf Δ Λ).im = 0 ∧ 0 < (spheroidAlphaComplex Φ₀ Φinf Δ Λ).re := by
    have hlt0 := hlt r₀ (hperm ▸ by simp) hr0
    have hrc : r₀ = (r₀.re : ℂ) := Complex.ext rfl hr0
    rw [spheroidAlphaComplex_def]; dsimp only; rw [hR.trans hperm, hrc]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton]
    rw [show ((Real.sqrt (Φ₀ ^ 2 + Φinf ^ 2 * (Λ ^ 2 - 1)) : ℝ) : ℂ) = (sphS Φ₀ Φinf Λ : ℂ)
      from rfl, ← Complex.ofReal_sub]
    exact spheroidAlphaComplex_real_and_pos_of_real_conj_pair (δ := δ) hΦinf hlt0 hz1
  have hcmem {R : ℂ} (hm : R ∈ ({R₁, R₂, R₃} : Multiset ℂ)) :
      starRingEnd ℂ R ∈ ({R₁, R₂, R₃} : Multiset ℂ) := by
    rw [← hR, ← hconj]; exact Multiset.mem_map_of_mem _ (hR ▸ hm)
  by_cases him1 : R₁.im = 0
  · by_cases him2 : R₂.im = 0
    · have him3 : R₃.im = 0 := by
        have h := congrArg Complex.im hsum; simp [him1, him2] at h; linarith
      rw [spheroidAlphaComplex_eq hR, (Complex.ext rfl him1 : R₁ = (R₁.re : ℂ)),
        (Complex.ext rfl him2 : R₂ = (R₂.re : ℂ)), (Complex.ext rfl him3 : R₃ = (R₃.re : ℂ))]
      simpa only [Complex.ofReal_sub, sphExp, δ] using
        spheroidAlphaComplex_real_and_pos_of_three_real (δ := δ) hΦinf
          (hlt R₁ (by simp) him1) (hlt R₂ (by simp) him2) (hlt R₃ (by simp) him3)
    · have hc := hcmem (by simp : R₂ ∈ ({R₁, R₂, R₃} : Multiset ℂ))
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hc
      have h23c : R₃ = starRingEnd ℂ R₂ := by
        rcases hc with h | h | h
        · exfalso; apply him2; have := congrArg Complex.im h; simp [him1] at this; linarith
        · exfalso; apply him2; have := congrArg Complex.im h; simp at this; linarith
        · exact h.symm
      exact hpair R₁ R₂ him1 him2 (by rw [h23c])
  · have hc := hcmem (by simp : R₁ ∈ ({R₁, R₂, R₃} : Multiset ℂ))
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hc
    rcases hc with h | h | h
    · exfalso; apply him1; have := congrArg Complex.im h; simp at this; linarith
    · have him3 : R₃.im = 0 := by
        have hm := congrArg Complex.im hsum; rw [← h] at hm
        simp only [Complex.add_im, Complex.conj_im, Complex.zero_im] at hm; linarith
      exact hpair R₃ R₁ him3 him1 (Multiset.ext.mpr fun z ↦ by
        rw [← h]; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
        ring)
    · have him2 : R₂.im = 0 := by
        have hm := congrArg Complex.im hsum; rw [← h] at hm
        simp only [Complex.add_im, Complex.conj_im, Complex.zero_im] at hm; linarith
      exact hpair R₂ R₁ him2 him1 (Multiset.ext.mpr fun z ↦ by
        rw [← h]; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
        ring)

theorem spheroidAlphaComplex_im_eq_zero {Φ₀ Φinf Δ Λ : ℝ} (hΦ₀ : 0 < Φ₀) (hΦinf : 0 < Φinf)
    (hΔ : -Φ₀ < Δ) (hdisc : 4 * (Φ₀ ^ 2 - Φinf ^ 2) ^ 3 ≠ 27 * Φinf ^ 4 * Δ ^ 2)
    (hΛ : 1 ≤ Λ) : (spheroidAlphaComplex Φ₀ Φinf Δ Λ).im = 0 :=
  (spheroidAlphaComplex_real_pos hΦ₀ hΦinf hΔ hdisc hΛ).1

theorem spheroidAlpha_pos {Φ₀ Φinf Δ Λ : ℝ} (hΦ₀ : 0 < Φ₀) (hΦinf : 0 < Φinf)
    (hΔ : -Φ₀ < Δ) (hdisc : 4 * (Φ₀ ^ 2 - Φinf ^ 2) ^ 3 ≠ 27 * Φinf ^ 4 * Δ ^ 2)
    (hΛ : 1 ≤ Λ) : 0 < spheroidAlpha Φ₀ Φinf Δ Λ :=
  (spheroidAlphaComplex_real_pos hΦ₀ hΦinf hΔ hdisc hΛ).2

/-- Exact matrix ODE verification `d/dΛ (log α(Λ)) = Φ(Λ) Λ² / (Δ + Φ(Λ) Λ³)`
(Eq. (38b)). -/
theorem hasDerivAt_log_spheroidAlpha {Φ₀ Φinf Δ Λ : ℝ} (hΦ₀ : 0 < Φ₀) (hΦinf : 0 < Φinf)
    (hΔ : -Φ₀ < Δ) (hdisc : 4 * (Φ₀ ^ 2 - Φinf ^ 2) ^ 3 ≠ 27 * Φinf ^ 4 * Δ ^ 2)
    (hΛ : 1 ≤ Λ) :
    HasDerivAt (fun t ↦ Real.log (spheroidAlpha Φ₀ Φinf Δ t))
      (generalizedAspect Φ₀ Φinf Λ * Λ ^ 2 / (Δ + generalizedAspect Φ₀ Φinf Λ * Λ ^ 3)) Λ := by
  let δ := Φ₀ ^ 2 - Φinf ^ 2
  obtain ⟨R₁, R₂, R₃, hR, h12, h13, h23, hmul⟩ := spheroidCubicPoly_three_roots hdisc
  have hq : 0 < Φ₀ ^ 2 + Φinf ^ 2 * (Λ ^ 2 - 1) := quad_pos hΦ₀ hΛ
  have hs_pos : 0 < sphS Φ₀ Φinf Λ := Real.sqrt_pos.mpr hq
  have hs_deriv : HasDerivAt (sphS Φ₀ Φinf) (Φinf ^ 2 * Λ / sphS Φ₀ Φinf Λ) Λ := by
    have hqd : HasDerivAt (fun t : ℝ ↦ Φ₀ ^ 2 + Φinf ^ 2 * (t ^ 2 - 1)) (2 * Φinf ^ 2 * Λ) Λ := by
      convert (((hasDerivAt_pow 2 Λ).sub_const 1).const_mul (Φinf ^ 2)).const_add (Φ₀ ^ 2)
        using 1; ring
    exact (hqd.sqrt hq.ne').congr_deriv (by show _ = _; dsimp [sphS]; ring)
  have hsC_deriv := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt Λ hs_deriv
  let fac : ℂ → ℝ → ℂ := fun R t ↦ ((sphS Φ₀ Φinf t : ℂ) - R) ^ sphExp δ R
  have hfac_deriv (R : ℂ) (hmem : R ∈ ({R₁, R₂, R₃} : Multiset ℂ)) :
      HasDerivAt (fac R) (fac R Λ * (sphExp δ R / ((sphS Φ₀ Φinf Λ : ℂ) - R)) *
        ((Φinf ^ 2 * Λ / sphS Φ₀ Φinf Λ : ℝ) : ℂ)) Λ := by
    have hslit := root_sub_mem_slitPlane hΦ₀ hΦinf hΔ hΛ (hR ▸ hmem)
    refine ((Complex.hasStrictDerivAt_cpow_const (c := sphExp δ R) hslit).hasDerivAt.comp Λ
      (hsC_deriv.sub_const R)).congr_deriv ?_
    dsimp [fac]
    rw [Complex.cpow_sub (sphExp δ R) 1 (Complex.slitPlane_ne_zero hslit), Complex.cpow_one]; ring
  have hC_deriv : HasDerivAt (spheroidAlphaComplex Φ₀ Φinf Δ)
      (spheroidAlphaComplex Φ₀ Φinf Δ Λ * ((generalizedAspect Φ₀ Φinf Λ * Λ ^ 2 /
        (Δ + generalizedAspect Φ₀ Φinf Λ * Λ ^ 3) : ℝ) : ℂ)) Λ := by
    rw [show spheroidAlphaComplex Φ₀ Φinf Δ =
      fun t ↦ ((1 / Φinf : ℝ) : ℂ) * (fac R₁ t * fac R₂ t * fac R₃ t) from
        funext fun t ↦ spheroidAlphaComplex_eq hR t]
    refine ((((hfac_deriv R₁ (by simp)).mul (hfac_deriv R₂ (by simp))).mul
      (hfac_deriv R₃ (by simp))).const_mul ((1 / Φinf : ℝ) : ℂ)).congr_deriv ?_
    have hsne (R : ℂ) (hm : R ∈ ({R₁, R₂, R₃} : Multiset ℂ)) : (sphS Φ₀ Φinf Λ : ℂ) ≠ R :=
      sub_ne_zero.mp (Complex.slitPlane_ne_zero (root_sub_mem_slitPlane hΦ₀ hΦinf hΔ hΛ (hR ▸ hm)))
    have hpf := partial_fraction_cubic_eval h12 h13 h23
      (hsne R₁ (by simp)) (hsne R₂ (by simp)) (hsne R₃ (by simp)) hmul
    have hs_eq : generalizedAspect Φ₀ Φinf Λ * Λ = sphS Φ₀ Φinf Λ := by
      rw [generalizedAspect_def, div_mul_cancel₀ _ (lt_of_lt_of_le zero_lt_one hΛ).ne', sphS]
    have hΛ2 : 1 ≤ Λ ^ 2 := by nlinarith
    have hΦ_ge : Φ₀ ≤ sphS Φ₀ Φinf Λ := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg Φinf, hΛ2])
    have hden_pos : 0 < Δ + generalizedAspect Φ₀ Φinf Λ * Λ ^ 3 := by
      have h1 : Φ₀ ≤ sphS Φ₀ Φinf Λ * Λ ^ 2 := by nlinarith
      rw [show Λ ^ 3 = Λ * Λ ^ 2 by ring, ← mul_assoc, hs_eq]; linarith
    have hcubR : sphS Φ₀ Φinf Λ ^ 3 - δ * sphS Φ₀ Φinf Λ + Φinf ^ 2 * Δ =
        Φinf ^ 2 * (Δ + generalizedAspect Φ₀ Φinf Λ * Λ ^ 3) := by
      calc sphS Φ₀ Φinf Λ ^ 3 - δ * sphS Φ₀ Φinf Λ + Φinf ^ 2 * Δ
          = sphS Φ₀ Φinf Λ * (sphS Φ₀ Φinf Λ ^ 2 - δ) + Φinf ^ 2 * Δ := by ring
        _ = sphS Φ₀ Φinf Λ * (Φinf ^ 2 * Λ ^ 2) + Φinf ^ 2 * Δ := by
            rw [sphS, Real.sq_sqrt hq.le]; dsimp [δ]; ring
        _ = Φinf ^ 2 * (Δ + generalizedAspect Φ₀ Φinf Λ * Λ ^ 3) := by
            rw [show generalizedAspect Φ₀ Φinf Λ * Λ ^ 3 =
              (generalizedAspect Φ₀ Φinf Λ * Λ) * Λ ^ 2 by ring, hs_eq]; ring
    have hcub : (sphS Φ₀ Φinf Λ : ℂ) ^ 3 - (δ : ℂ) * (sphS Φ₀ Φinf Λ : ℂ) +
        ((Φinf ^ 2 * Δ : ℝ) : ℂ) =
        ((Φinf ^ 2 * (Δ + generalizedAspect Φ₀ Φinf Λ * Λ ^ 3) : ℝ) : ℂ) := by
      exact_mod_cast hcubR
    have hre_calc : (sphS Φ₀ Φinf Λ ^ 2 /
        (Φinf ^ 2 * (Δ + generalizedAspect Φ₀ Φinf Λ * Λ ^ 3))) *
        (Φinf ^ 2 * Λ / sphS Φ₀ Φinf Λ) =
        generalizedAspect Φ₀ Φinf Λ * Λ ^ 2 / (Δ + generalizedAspect Φ₀ Φinf Λ * Λ ^ 3) := by
      rw [← hs_eq]
      field_simp [hΦinf.ne', hs_pos.ne', hden_pos.ne', (lt_of_lt_of_le zero_lt_one hΛ).ne']
    have hcalc : (sphExp δ R₁ / ((sphS Φ₀ Φinf Λ : ℂ) - R₁) +
        sphExp δ R₂ / ((sphS Φ₀ Φinf Λ : ℂ) - R₂) +
        sphExp δ R₃ / ((sphS Φ₀ Φinf Λ : ℂ) - R₃)) *
        ((Φinf ^ 2 * Λ / sphS Φ₀ Φinf Λ : ℝ) : ℂ) =
        ((generalizedAspect Φ₀ Φinf Λ * Λ ^ 2 /
          (Δ + generalizedAspect Φ₀ Φinf Λ * Λ ^ 3) : ℝ) : ℂ) := by
      dsimp [sphExp]; rw [hpf, hcub]; push_cast; exact_mod_cast hre_calc
    rw [← hcalc]; dsimp only [Pi.mul_apply]; ring
  have hre_deriv : HasDerivAt (spheroidAlpha Φ₀ Φinf Δ) (spheroidAlpha Φ₀ Φinf Δ Λ *
      (generalizedAspect Φ₀ Φinf Λ * Λ ^ 2 / (Δ + generalizedAspect Φ₀ Φinf Λ * Λ ^ 3))) Λ := by
    rw [show spheroidAlpha Φ₀ Φinf Δ = Complex.reCLM ∘ spheroidAlphaComplex Φ₀ Φinf Δ from rfl]
    refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt Λ hC_deriv).congr_deriv ?_
    rw [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]; rfl
  have hα_pos := spheroidAlpha_pos hΦ₀ hΦinf hΔ hdisc hΛ
  exact (hre_deriv.log hα_pos.ne').congr_deriv (by rw [mul_div_cancel_left₀ _ hα_pos.ne'])

/-- Far-field asymptotic scaling `α(Λ) / Λ → 1` as `Λ → ∞` (Eq. (38b)). -/
theorem tendsto_spheroidAlpha_div_self {Φ₀ Φinf Δ : ℝ} (hΦinf : 0 < Φinf)
    (hdisc : 4 * (Φ₀ ^ 2 - Φinf ^ 2) ^ 3 ≠ 27 * Φinf ^ 4 * Δ ^ 2) :
    Tendsto (fun Λ ↦ spheroidAlpha Φ₀ Φinf Δ Λ / Λ) atTop (𝓝 1) := by
  let δ := Φ₀ ^ 2 - Φinf ^ 2
  obtain ⟨R₁, R₂, R₃, hR, h12, h13, h23, hmul⟩ := spheroidCubicPoly_three_roots hdisc
  have hsum_w := (partial_fraction_sum_weights h12 h13 h23 hmul).2.2.2
  have hs_atTop : Tendsto (sphS Φ₀ Φinf) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left atTop δ
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (sq_pos_of_pos hΦinf)))).congr
      fun Λ ↦ by dsimp [sphS, δ]; congr 1; ring
  have hs_div : Tendsto (fun Λ : ℝ ↦ sphS Φ₀ Φinf Λ / (Φinf * Λ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun Λ : ℝ ↦ Φinf ^ 2 + δ * (Λ ^ 2)⁻¹) atTop (𝓝 (Φinf ^ 2)) := by
      simpa using ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).inv_tendsto_atTop.const_mul
        δ).const_add (Φinf ^ 2)
    have h2 := (Real.continuous_sqrt.continuousAt.tendsto.comp h1).div_const Φinf
    rw [Real.sqrt_sq hΦinf.le, div_self hΦinf.ne'] at h2
    refine h2.congr' ?_; filter_upwards [Ioi_mem_atTop (0 : ℝ)] with Λ (hΛ : 0 < Λ)
    have : sphS Φ₀ Φinf Λ / Λ = Real.sqrt (Φinf ^ 2 + δ * (Λ ^ 2)⁻¹) := by
      dsimp [sphS, δ]; conv_lhs => rhs; rw [← Real.sqrt_sq hΛ.le]
      rw [← Real.sqrt_div' _ (sq_nonneg Λ)]; congr 1; field_simp; ring
    dsimp only [Function.comp_apply]; rw [div_mul_eq_div_div_swap, this]
  have hfac_lim (R : ℂ) :
      Tendsto (fun Λ : ℝ ↦ (1 - R / (sphS Φ₀ Φinf Λ : ℂ)) ^ sphExp δ R) atTop (𝓝 1) := by
    have hinv : Tendsto (fun Λ : ℝ ↦ 1 - R * ((sphS Φ₀ Φinf Λ : ℂ))⁻¹) atTop (𝓝 1) := by
      simpa using ((Complex.continuous_ofReal.continuousAt.tendsto.comp
        hs_atTop.inv_tendsto_atTop).const_mul R).const_sub (1 : ℂ)
    have hcp : Tendsto (fun z : ℂ ↦ z ^ sphExp δ R) (𝓝 1) (𝓝 1) := by
      simpa using (Complex.hasStrictDerivAt_cpow_const (c := sphExp δ R)
        Complex.one_mem_slitPlane).hasDerivAt.continuousAt.tendsto
    exact (hcp.comp hinv).congr fun Λ ↦ by simp [div_eq_mul_inv]
  have hprodC : Tendsto (fun Λ : ℝ ↦ spheroidAlphaComplex Φ₀ Φinf Δ Λ / (Λ : ℂ)) atTop (𝓝 1) := by
    have hlim := ((Complex.continuous_ofReal.continuousAt.tendsto.comp hs_div).mul
      (((hfac_lim R₁).mul (hfac_lim R₂)).mul (hfac_lim R₃)))
    rw [mul_one, mul_one, mul_one] at hlim; refine hlim.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ),
      hs_atTop.eventually (Ioi_mem_atTop (1 + ‖R₁‖ + ‖R₂‖ + ‖R₃‖))] with Λ hΛ hsM
    have hs0 : 0 < sphS Φ₀ Φinf Λ := by linarith [norm_nonneg R₁, norm_nonneg R₂, norm_nonneg R₃]
    have hslit : (sphS Φ₀ Φinf Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
    have hsub (R : ℂ) (hRlt : ‖R‖ < sphS Φ₀ Φinf Λ) : ((sphS Φ₀ Φinf Λ : ℂ) - R) ^ sphExp δ R =
        (sphS Φ₀ Φinf Λ : ℂ) ^ sphExp δ R * (1 - R / (sphS Φ₀ Φinf Λ : ℂ)) ^ sphExp δ R := by
      have hw : 1 - R / (sphS Φ₀ Φinf Λ : ℂ) ≠ 0 := fun h0 ↦ by
        have hn := congrArg norm (sub_eq_zero.mp h0).symm
        rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hs0.le,
          div_eq_one_iff_eq hs0.ne'] at hn; linarith
      have harg : (sphS Φ₀ Φinf Λ : ℂ).arg + (1 - R / (sphS Φ₀ Φinf Λ : ℂ)).arg ∈ Ioc (-π) π := by
        rw [Complex.arg_ofReal_of_nonneg hs0.le, zero_add]; exact Complex.arg_mem_Ioc _
      rw [show (sphS Φ₀ Φinf Λ : ℂ) - R = (sphS Φ₀ Φinf Λ : ℂ) *
          (1 - R / (sphS Φ₀ Φinf Λ : ℂ)) by rw [mul_sub, mul_one, mul_div_cancel₀ _ hslit],
        Complex.cpow_def_of_ne_zero (mul_ne_zero hslit hw), Complex.cpow_def_of_ne_zero hslit,
        Complex.cpow_def_of_ne_zero hw, Complex.log_mul hslit hw harg, add_mul, Complex.exp_add]
    have hspow : (sphS Φ₀ Φinf Λ : ℂ) ^ sphExp δ R₁ * (sphS Φ₀ Φinf Λ : ℂ) ^ sphExp δ R₂ *
        (sphS Φ₀ Φinf Λ : ℂ) ^ sphExp δ R₃ = (sphS Φ₀ Φinf Λ : ℂ) := by
      rw [← Complex.cpow_add _ _ hslit, ← Complex.cpow_add _ _ hslit]
      dsimp only [sphExp, δ]; rw [hsum_w, Complex.cpow_one]
    rw [spheroidAlphaComplex_eq hR,
      hsub R₁ (by linarith [norm_nonneg R₂, norm_nonneg R₃]),
      hsub R₂ (by linarith [norm_nonneg R₁, norm_nonneg R₃]),
      hsub R₃ (by linarith [norm_nonneg R₁, norm_nonneg R₂])]
    set s := (sphS Φ₀ Φinf Λ : ℂ)
    set w1 := (1 - R₁ / s) ^ sphExp δ R₁; set w2 := (1 - R₂ / s) ^ sphExp δ R₂
    set w3 := (1 - R₃ / s) ^ sphExp δ R₃
    rw [show (s ^ sphExp δ R₁ * w1) * (s ^ sphExp δ R₂ * w2) * (s ^ sphExp δ R₃ * w3) =
      (s ^ sphExp δ R₁ * s ^ sphExp δ R₂ * s ^ sphExp δ R₃) * (w1 * w2 * w3) by ring, hspow]
    dsimp only [Function.comp_apply]; push_cast; ring
  exact (Complex.continuous_re.continuousAt.tendsto.comp hprodC).congr
    (fun Λ ↦ by simp [spheroidAlpha_def, Complex.div_ofReal_re])

/-- Interface volume-ratio relation `J*_I = (λ*)³ = φ₀ α₀³ / Φ₀` (Eq. (38c)). -/
theorem spheroid_JStar_eq {lamStar Φ₀ φ₀ α₀ : ℝ} (hlam : 0 < lamStar) (hΦ₀ : 0 < Φ₀)
    (hφ₀ : 0 < φ₀) (hα₀ : 0 < α₀) :
    α₀ = lamStar * (Φ₀ / φ₀) ^ (1 / 3 : ℝ) ↔ lamStar ^ 3 = φ₀ * α₀ ^ 3 / Φ₀ := by
  have hr : 0 < lamStar * (Φ₀ / φ₀) ^ (1 / 3 : ℝ) := by positivity
  have hcube : (lamStar * (Φ₀ / φ₀) ^ (1 / 3 : ℝ)) ^ 3 = lamStar ^ 3 * (Φ₀ / φ₀) := by
    rw [mul_pow, ← Real.rpow_natCast ((Φ₀ / φ₀) ^ (1 / 3 : ℝ)) 3,
      ← Real.rpow_mul (by positivity)]; norm_num
  exact ⟨fun h ↦ by rw [h, hcube]; field_simp, fun h ↦
    (pow_left_inj₀ hα₀.le hr.le (by norm_num : (3 : ℕ) ≠ 0)).mp (by rw [hcube, h]; field_simp)⟩

/-! ### 2. Spheroidal Coordinates & Volume Integral (Eqs. (A.1a)–(A.2)) -/

/-- Reference spheroidal coordinate map (Eq. (A.1a)). -/
def spheroidRefCoord (A₁ : ℝ) (Φ : ℝ → ℝ) (Λ u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![A₁ * Λ * sin v * cos u, A₁ * Λ * sin v * sin u, A₁ * Λ * Φ Λ * cos v]

theorem spheroidRefCoord_def (A₁ : ℝ) (Φ : ℝ → ℝ) (Λ u v : ℝ) : spheroidRefCoord A₁ Φ Λ u v =
    WithLp.toLp 2 ![A₁ * Λ * sin v * cos u, A₁ * Λ * sin v * sin u,
      A₁ * Λ * Φ Λ * cos v] := by rfl

private lemma sphRef_0 (A₁ : ℝ) (Φ : ℝ → ℝ) (Λ u v : ℝ) :
    spheroidRefCoord A₁ Φ Λ u v 0 = A₁ * Λ * sin v * cos u := by rfl
private lemma sphRef_1 (A₁ : ℝ) (Φ : ℝ → ℝ) (Λ u v : ℝ) :
    spheroidRefCoord A₁ Φ Λ u v 1 = A₁ * Λ * sin v * sin u := by rfl
private lemma sphRef_2 (A₁ : ℝ) (Φ : ℝ → ℝ) (Λ u v : ℝ) :
    spheroidRefCoord A₁ Φ Λ u v 2 = A₁ * Λ * Φ Λ * cos v := by rfl

/-- Deformed spheroidal coordinate map (Eq. (A.1b)). -/
def spheroidDefCoord (A₁ : ℝ) (α φ : ℝ → ℝ) (Λ u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![A₁ * α Λ * sin v * cos u, A₁ * α Λ * sin v * sin u, A₁ * α Λ * φ Λ * cos v]

theorem spheroidDefCoord_def (A₁ : ℝ) (α φ : ℝ → ℝ) (Λ u v : ℝ) : spheroidDefCoord A₁ α φ Λ u v =
    WithLp.toLp 2 ![A₁ * α Λ * sin v * cos u, A₁ * α Λ * sin v * sin u,
      A₁ * α Λ * φ Λ * cos v] := by rfl

/-- Parameter box `(1, ∞) × (0, 2π) × (0, π)` for the spheroidal matrix domain. -/
def spheroidMatrixBox₃ : Set (EuclideanSpace ℝ (Fin 3)) :=
  {w | w 0 ∈ Ioi 1 ∧ w 1 ∈ Ioo 0 (2 * π) ∧ w 2 ∈ Ioo 0 π}

@[simp] theorem mem_spheroidMatrixBox₃_iff {w : EuclideanSpace ℝ (Fin 3)} :
    w ∈ spheroidMatrixBox₃ ↔ w 0 ∈ Ioi 1 ∧ w 1 ∈ Ioo 0 (2 * π) ∧ w 2 ∈ Ioo 0 π := by
  exact Iff.rfl

private lemma measurableSet_spheroidMatrixBox₃ : MeasurableSet spheroidMatrixBox₃ :=
  (measurableSet_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable).inter
    ((measurableSet_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.measurable).inter
      (measurableSet_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.measurable))

private def unitSph (u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![sin v * cos u, sin v * sin u, cos v]

private lemma unitSph_0 (u v : ℝ) : unitSph u v 0 = sin v * cos u := by rfl
private lemma unitSph_1 (u v : ℝ) : unitSph u v 1 = sin v * sin u := by rfl
private lemma unitSph_2 (u v : ℝ) : unitSph u v 2 = cos v := by rfl

private lemma unitSph_injOn {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : u₁ ∈ Ioo 0 (2 * π)) (hv₁ : v₁ ∈ Ioo 0 π)
    (hu₂ : u₂ ∈ Ioo 0 (2 * π)) (hv₂ : v₂ ∈ Ioo 0 π) (h : unitSph u₁ v₁ = unitSph u₂ v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have hv : v₁ = v₂ := Real.injOn_cos (Ioo_subset_Icc_self hv₁) (Ioo_subset_Icc_self hv₂)
    (by simpa [unitSph_2] using congrArg (· 2) h)
  subst hv; have hsinv : 0 < sin v₁ := Real.sin_pos_of_pos_of_lt_pi hv₁.1 hv₁.2
  have hcos : cos u₁ = cos u₂ := mul_left_cancel₀ hsinv.ne'
    (by simpa [unitSph_0] using congrArg (· 0) h)
  have hsin : sin u₁ = sin u₂ := mul_left_cancel₀ hsinv.ne'
    (by simpa [unitSph_1] using congrArg (· 1) h)
  rcases le_or_gt 0 (sin u₁) with hs | hs
  · have hle {u : ℝ} (hu : u ∈ Ioo 0 (2 * π)) (hsu : 0 ≤ sin u) : u ≤ π := by
      by_contra hlt; push Not at hlt
      have hp : 0 < sin (u - π) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hu.2])
      rw [Real.sin_sub_pi] at hp; linarith
    exact ⟨Real.injOn_cos ⟨hu₁.1.le, hle hu₁ hs⟩ ⟨hu₂.1.le, hle hu₂ (hsin ▸ hs)⟩ hcos, rfl⟩
  · have hgt {u : ℝ} (hu : u ∈ Ioo 0 (2 * π)) (hsu : sin u < 0) : π < u := by
      by_contra hle
      exact hsu.not_ge (Real.sin_nonneg_of_nonneg_of_le_pi hu.1.le (le_of_not_gt hle))
    have hu₁' := hgt hu₁ hs; have hu₂' := hgt hu₂ (hsin ▸ hs)
    have hcos' : cos (2 * π - u₁) = cos (2 * π - u₂) := by simp [Real.cos_two_pi_sub, hcos]
    have heq := Real.injOn_cos ⟨by linarith [hu₁.2], by linarith [Real.pi_pos]⟩
      ⟨by linarith [hu₂.2], by linarith [Real.pi_pos]⟩ hcos'
    exact ⟨by linarith, rfl⟩

private lemma unitSph_surj {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ = 1) (hy1 : y 1 ≠ 0) :
    ∃ u ∈ Ioo 0 (2 * π), ∃ v ∈ Ioo 0 π, unitSph u v = y := by
  have hy2 : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
    have h1 : ‖y‖ ^ 2 = 1 := by rw [hy, one_pow]
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h1
  have hr2_pos : 0 < y 0 ^ 2 + y 1 ^ 2 := by positivity
  let v := Real.arccos (y 2)
  have hv : v ∈ Ioo 0 π :=
    ⟨Real.arccos_pos.mpr (by nlinarith), Real.arccos_lt_pi.mpr (by nlinarith)⟩
  have hcosv : cos v = y 2 := Real.cos_arccos (by nlinarith) (by nlinarith)
  let r₂ := Real.sqrt (y 0 ^ 2 + y 1 ^ 2); have hr₂ : 0 < r₂ := Real.sqrt_pos.mpr hr2_pos
  have hsinv : sin v = r₂ := by dsimp [v, r₂]; rw [Real.sin_arccos]; congr 1; linarith
  have hratio : |y 0 / r₂| < 1 := by
    rw [abs_div, abs_of_pos hr₂, div_lt_one hr₂, ← sq_lt_sq₀ (abs_nonneg _) hr₂.le,
      sq_abs, Real.sq_sqrt hr2_pos.le]; linarith [sq_pos_of_ne_zero hy1]
  obtain ⟨hr_gt, hr_lt⟩ := abs_lt.mp hratio; let θ := Real.arccos (y 0 / r₂)
  have hθ : θ ∈ Ioo 0 π := ⟨Real.arccos_pos.mpr hr_lt, Real.arccos_lt_pi.mpr hr_gt⟩
  have hcosθ : cos θ = y 0 / r₂ := Real.cos_arccos hr_gt.le hr_lt.le
  have hsinθ : sin θ = |y 1| / r₂ := by
    rw [show sin θ = Real.sqrt (1 - (y 0 / r₂) ^ 2) from Real.sin_arccos _,
      ← Real.sqrt_sq (div_nonneg (abs_nonneg _) hr₂.le)]; congr 1
    rw [div_pow, div_pow, sq_abs, Real.sq_sqrt hr2_pos.le]; field_simp; ring
  rcases lt_or_gt_of_ne hy1 with hy1n | hy1p
  · refine ⟨2 * π - θ, ⟨by linarith [hθ.2, Real.pi_pos], by linarith [hθ.1]⟩, v, hv, ?_⟩
    ext j; fin_cases j <;> simp [unitSph, hsinv, Real.cos_two_pi_sub, Real.sin_two_pi_sub,
      hcosθ, hsinθ, abs_of_neg hy1n, hcosv, mul_div_cancel₀ _ hr₂.ne']
  · refine ⟨θ, ⟨hθ.1, hθ.2.trans (by linarith [Real.pi_pos])⟩, v, hv, ?_⟩
    ext j; fin_cases j <;> simp [unitSph, hsinv, hcosθ, hsinθ, abs_of_pos hy1p, hcosv,
      mul_div_cancel₀ _ hr₂.ne']

/-- Exact Fréchet derivative of `w ↦ spheroidRefCoord A₁ Φ (w 0) (w 1) (w 2)`. -/
theorem hasFDerivAt_spheroidRefCoord (A₁ : ℝ) {Φ : ℝ → ℝ} {w : EuclideanSpace ℝ (Fin 3)}
    (hΦ_diff : DifferentiableAt ℝ Φ (w 0)) :
    let Λ := w 0; let u := w 1; let v := w 2
    let p0 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
    let p1 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1
    let p2 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2
    let df0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      (A₁ * sin v * cos u) • p0 + (-(A₁ * Λ * sin v * sin u)) • p1 +
        (A₁ * Λ * cos v * cos u) • p2
    let df1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      (A₁ * sin v * sin u) • p0 + (A₁ * Λ * sin v * cos u) • p1 +
        (A₁ * Λ * cos v * sin u) • p2
    let df2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      (A₁ * (Φ Λ + Λ * deriv Φ Λ) * cos v) • p0 + (-(A₁ * Λ * Φ Λ * sin v)) • p2
    HasFDerivAt (fun z ↦ spheroidRefCoord A₁ Φ (z 0) (z 1) (z 2))
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![df0, df1, df2])) w := by
  intro Λ u v p0 p1 p2 df0 df1 df2
  have hp0 := p0.hasFDerivAt (x := w); have hp1 := p1.hasFDerivAt (x := w)
  have hp2 := p2.hasFDerivAt (x := w)
  have hΦw := hΦ_diff.hasDerivAt.comp_hasFDerivAt w hp0
  have h0 : HasFDerivAt (fun z ↦ A₁ * z 0 * sin (z 2) * cos (z 1)) df0 w :=
    (((hp0.const_mul A₁).mul hp2.sin).mul hp1.cos).congr_fderiv
      (ContinuousLinearMap.ext fun z ↦ by simp [df0, Λ, u, v, p0, p1, p2]; ring)
  have h1 : HasFDerivAt (fun z ↦ A₁ * z 0 * sin (z 2) * sin (z 1)) df1 w :=
    (((hp0.const_mul A₁).mul hp2.sin).mul hp1.sin).congr_fderiv
      (ContinuousLinearMap.ext fun z ↦ by simp [df1, Λ, u, v, p0, p1, p2]; ring)
  have h2 : HasFDerivAt (fun z ↦ A₁ * z 0 * Φ (z 0) * cos (z 2)) df2 w :=
    (((hp0.const_mul A₁).mul hΦw).mul hp2.cos).congr_fderiv
      (ContinuousLinearMap.ext fun z ↦ by simp [df2, Λ, v, p0, p2]; ring)
  have hpi : HasFDerivAt (fun z (j : Fin 3) ↦ spheroidRefCoord A₁ Φ (z 0) (z 1) (z 2) j)
      (ContinuousLinearMap.pi ![df0, df1, df2]) w := hasFDerivAt_pi.mpr fun j ↦ by
    fin_cases j
    · simpa [sphRef_0] using h0
    · simpa [sphRef_1] using h1
    · simpa [sphRef_2] using h2
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp w hpi

/-- Exact Jacobian determinant of `spheroidRefCoord` (Eq. (A.2)). -/
theorem abs_det_fderiv_spheroidRefCoord {A₁ Φ₀ Φinf : ℝ} (hA₁ : 0 < A₁) (hΦ₀ : 0 < Φ₀)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ spheroidMatrixBox₃) :
    |(fderiv ℝ (fun z ↦ spheroidRefCoord A₁ (generalizedAspect Φ₀ Φinf) (z 0) (z 1) (z 2))
      w).det| = A₁ ^ 3 * generalizedAspect Φ₀ Φinf (w 0) * w 0 ^ 2 * sin (w 2) *
        (1 + gammaFormula (generalizedAspect Φ₀ Φinf (w 0)) Φinf * cos (w 2) ^ 2) := by
  let Φ := generalizedAspect Φ₀ Φinf; let γ := gammaFormula (Φ (w 0)) Φinf
  have hΛ : 0 < w 0 := lt_trans one_pos hw.1
  have hq : 0 < Φ₀ ^ 2 + Φinf ^ 2 * (w 0 ^ 2 - 1) := quad_pos hΦ₀ hw.1.le
  have hd := hasFDerivAt_spheroidRefCoord A₁
    (hasDerivAt_generalizedAspect_local hΛ.ne' hq).differentiableAt
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (fderiv ℝ (fun z ↦ spheroidRefCoord A₁ Φ (z 0) (z 1) (z 2)) w : _ →ₗ[ℝ] _),
    Matrix.det_fin_three, hd.fderiv]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply, add_apply, smul_apply,
    EuclideanSpace.coe_proj, smul_eq_mul, EuclideanSpace.basisFun_apply, EuclideanSpace.single,
    PiLp.single_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, ite_true, ite_false, Fin.reduceEq, mul_one, mul_zero,
    add_zero, zero_add]
  have hΦ_pos : 0 < Φ (w 0) := generalizedAspect_pos_of_one_le hΦ₀ Φinf hw.1.le
  have hγ_eq : Φ (w 0) + w 0 * deriv Φ (w 0) = Φ (w 0) * (1 + γ) := by
    have hlog : aspectLogDeriv Φ (w 0) = γ := by
      rw [aspectLogDeriv_def]; dsimp only [Φ, γ]
      rw [(hasDerivAt_generalizedAspect_local hΛ.ne' hq).deriv, gammaFormula_def,
        generalizedAspect_def]
      have hsne : Real.sqrt (Φ₀ ^ 2 + Φinf ^ 2 * (w 0 ^ 2 - 1)) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
      field_simp; rw [Real.sq_sqrt hq.le]; ring
    rw [← hlog, aspectLogDeriv_def]; field_simp [hΦ_pos.ne']
  have hΓ_eq : sin (w 2) ^ 2 + (1 + γ) * cos (w 2) ^ 2 = 1 + γ * cos (w 2) ^ 2 := by
    linear_combination sin_sq_add_cos_sq (w 2)
  have h1γ : 0 ≤ 1 + γ := by
    rw [show 1 + γ = Φinf ^ 2 / Φ (w 0) ^ 2 by dsimp [γ]; rw [gammaFormula_def]; ring]; positivity
  have hΓ_nonneg : 0 ≤ 1 + γ * cos (w 2) ^ 2 := by rw [← hΓ_eq]; positivity
  have hsinv : 0 < sin (w 2) := Real.sin_pos_of_pos_of_lt_pi hw.2.2.1 hw.2.2.2
  trans |-(A₁ ^ 3 * Φ (w 0) * w 0 ^ 2 * sin (w 2) * (1 + γ * cos (w 2) ^ 2))|
  · congr 1
    calc _ = -(A₁ ^ 3 * w 0 ^ 2 * sin (w 2) * (cos (w 1) ^ 2 + sin (w 1) ^ 2) *
          (Φ (w 0) * sin (w 2) ^ 2 + (Φ (w 0) + w 0 * deriv Φ (w 0)) * cos (w 2) ^ 2)) := by ring
      _ = -(A₁ ^ 3 * Φ (w 0) * w 0 ^ 2 * sin (w 2) * (1 + γ * cos (w 2) ^ 2)) := by
          rw [cos_sq_add_sin_sq, mul_one, hγ_eq, ← hΓ_eq]; ring
  · rw [abs_neg, abs_of_nonneg (by positivity)]

private def sphQuad (A₁ Φ₀ Φinf : ℝ) (X : EuclideanSpace ℝ (Fin 3)) (Λ : ℝ) : ℝ :=
  (X 0 ^ 2 + X 1 ^ 2) / (A₁ ^ 2 * Λ ^ 2) +
    X 2 ^ 2 / (A₁ ^ 2 * (Φ₀ ^ 2 + Φinf ^ 2 * (Λ ^ 2 - 1)))

private lemma sphQuad_at_coord {A₁ Φ₀ Φinf Λ u v : ℝ} (hA₁ : 0 < A₁) (hΦ₀ : 0 < Φ₀)
    (hΛ : 1 ≤ Λ) :
    sphQuad A₁ Φ₀ Φinf (spheroidRefCoord A₁ (generalizedAspect Φ₀ Φinf) Λ u v) Λ = 1 := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
  have hq : 0 < Φ₀ ^ 2 + Φinf ^ 2 * (Λ ^ 2 - 1) := quad_pos hΦ₀ hΛ
  have hm : (Λ * generalizedAspect Φ₀ Φinf Λ) ^ 2 = Φ₀ ^ 2 + Φinf ^ 2 * (Λ ^ 2 - 1) := by
    rw [generalizedAspect_def, mul_div_cancel₀ _ hΛ0.ne', Real.sq_sqrt hq.le]
  rw [sphQuad, sphRef_0, sphRef_1, sphRef_2]
  calc ((A₁ * Λ * sin v * cos u) ^ 2 + (A₁ * Λ * sin v * sin u) ^ 2) / (A₁ ^ 2 * Λ ^ 2) +
        (A₁ * Λ * generalizedAspect Φ₀ Φinf Λ * cos v) ^ 2 /
          (A₁ ^ 2 * (Φ₀ ^ 2 + Φinf ^ 2 * (Λ ^ 2 - 1)))
      = sin v ^ 2 * (cos u ^ 2 + sin u ^ 2) +
          ((Λ * generalizedAspect Φ₀ Φinf Λ) ^ 2 / (Φ₀ ^ 2 + Φinf ^ 2 * (Λ ^ 2 - 1))) *
            cos v ^ 2 := by field_simp [hA₁.ne', hΛ0.ne', hq.ne']
    _ = 1 := by rw [cos_sq_add_sin_sq, mul_one, hm, div_self hq.ne', one_mul, sin_sq_add_cos_sq]

private lemma sphQuad_strictAnti {A₁ Φ₀ Φinf : ℝ} (hA₁ : 0 < A₁) (hΦ₀ : 0 < Φ₀) (hΦinf : 0 < Φinf)
    {X : EuclideanSpace ℝ (Fin 3)} (hX : X ≠ 0) : StrictAntiOn (sphQuad A₁ Φ₀ Φinf X) (Ici 1) := by
  intro l₁ hl₁ l₂ _ h12; have hq1 := quad_pos (Φinf := Φinf) hΦ₀ hl₁
  have hl1_pos : 0 < l₁ := lt_of_lt_of_le one_pos hl₁
  have hd1 : A₁ ^ 2 * l₁ ^ 2 < A₁ ^ 2 * l₂ ^ 2 :=
    mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith) h12) (sq_pos_of_pos hA₁)
  have hd2 : A₁ ^ 2 * (Φ₀ ^ 2 + Φinf ^ 2 * (l₁ ^ 2 - 1)) <
      A₁ ^ 2 * (Φ₀ ^ 2 + Φinf ^ 2 * (l₂ ^ 2 - 1)) := mul_lt_mul_of_pos_left
    (by nlinarith [sq_lt_sq' (by linarith) h12, sq_pos_of_pos hΦinf]) (sq_pos_of_pos hA₁)
  have hnz : 0 < X 0 ^ 2 + X 1 ^ 2 ∨ 0 < X 2 ^ 2 := by
    by_contra hnot; push Not at hnot
    have h01 : X 0 ^ 2 + X 1 ^ 2 = 0 := le_antisymm hnot.1 (by positivity)
    have h2 : X 2 = 0 := sq_eq_zero_iff.mp (le_antisymm hnot.2 (sq_nonneg _))
    apply hX; ext j; fin_cases j <;> simp [h2] <;> nlinarith [sq_nonneg (X 0), sq_nonneg (X 1)]
  dsimp [sphQuad]; rcases hnz with h01 | h2
  · exact add_lt_add_of_lt_of_le (div_lt_div_of_pos_left h01 (by positivity) hd1)
      (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hd2.le)
  · exact add_lt_add_of_le_of_lt (div_le_div_of_nonneg_left (by positivity) (by positivity) hd1.le)
      (div_lt_div_of_pos_left h2 (by positivity) hd2)

private lemma injOn_spheroidRefCoord {A₁ Φ₀ Φinf : ℝ} (hA₁ : 0 < A₁) (hΦ₀ : 0 < Φ₀)
    (hΦinf : 0 < Φinf) : InjOn (fun w : EuclideanSpace ℝ (Fin 3) ↦
      spheroidRefCoord A₁ (generalizedAspect Φ₀ Φinf) (w 0) (w 1) (w 2)) spheroidMatrixBox₃ := by
  intro w₁ hw₁ w₂ hw₂ heq
  let Φ := generalizedAspect Φ₀ Φinf; let X := spheroidRefCoord A₁ Φ (w₁ 0) (w₁ 1) (w₁ 2)
  have hXne : X ≠ 0 := fun h0 ↦ by
    have hq := sphQuad_at_coord hA₁ hΦ₀ hw₁.1.le (Φinf := Φinf) (u := w₁ 1) (v := w₁ 2)
    change sphQuad A₁ Φ₀ Φinf X (w₁ 0) = 1 at hq; rw [h0, sphQuad] at hq; norm_num at hq
  have h1 := sphQuad_at_coord hA₁ hΦ₀ hw₁.1.le (Φinf := Φinf) (u := w₁ 1) (v := w₁ 2)
  have h2 : sphQuad A₁ Φ₀ Φinf X (w₂ 0) = 1 := by
    dsimp [X]; rw [show spheroidRefCoord A₁ Φ (w₁ 0) (w₁ 1) (w₁ 2) =
      spheroidRefCoord A₁ Φ (w₂ 0) (w₂ 1) (w₂ 2) from heq]
    exact sphQuad_at_coord hA₁ hΦ₀ hw₂.1.le
  have hΛ : w₁ 0 = w₂ 0 :=
    (sphQuad_strictAnti hA₁ hΦ₀ hΦinf hXne).injOn hw₁.1.le hw₂.1.le (h1.trans h2.symm)
  have hΛp : 0 < w₁ 0 := lt_trans one_pos hw₁.1
  have hΦp : 0 < Φ (w₁ 0) := generalizedAspect_pos_of_one_le hΦ₀ Φinf hw₁.1.le
  have hu_eq : unitSph (w₁ 1) (w₁ 2) = unitSph (w₂ 1) (w₂ 2) := by
    have h0 := congrArg (· 0) heq; have h1 := congrArg (· 1) heq; have h2 := congrArg (· 2) heq
    dsimp only at h0 h1 h2; rw [← hΛ, sphRef_0, sphRef_0] at h0
    rw [← hΛ, sphRef_1, sphRef_1] at h1; rw [← hΛ, sphRef_2, sphRef_2] at h2
    ext j; fin_cases j
    · simpa [unitSph_0] using mul_left_cancel₀ (mul_pos hA₁ hΛp).ne' (by linear_combination h0)
    · simpa [unitSph_1] using mul_left_cancel₀ (mul_pos hA₁ hΛp).ne' (by linear_combination h1)
    · simpa [unitSph_2] using
        mul_left_cancel₀ (mul_pos (mul_pos hA₁ hΛp) hΦp).ne' (by linear_combination h2)
  have huv := unitSph_injOn hw₁.2.1 hw₁.2.2 hw₂.2.1 hw₂.2.2 hu_eq
  ext j; fin_cases j <;> simp [hΛ, huv.1, huv.2]

private lemma spheroidRefCoord_image_ae_eq_matrixRegion {A₁ Φ₀ Φinf : ℝ} (hA₁ : 0 < A₁)
    (hΦ₀ : 0 < Φ₀) (hΦinf : 0 < Φinf) :
    ((fun w : EuclideanSpace ℝ (Fin 3) ↦
      spheroidRefCoord A₁ (generalizedAspect Φ₀ Φinf) (w 0) (w 1) (w 2)) ''
        spheroidMatrixBox₃ : Set (EuclideanSpace ℝ (Fin 3))) =ᵐ[volume]
      matrixRegion A₁ 1 Φ₀ := by
  let Φ := generalizedAspect Φ₀ Φinf
  let f := fun w : EuclideanSpace ℝ (Fin 3) ↦ spheroidRefCoord A₁ Φ (w 0) (w 1) (w 2)
  have hsub : f '' spheroidMatrixBox₃ ⊆ matrixRegion A₁ 1 Φ₀ := by
    rintro X ⟨w, hw, rfl⟩; rw [mem_matrixRegion_iff, ellipsoidQuad_def]
    have hXne : f w ≠ 0 := fun h0 ↦ by
      have hq := sphQuad_at_coord hA₁ hΦ₀ hw.1.le (Φinf := Φinf) (u := w 1) (v := w 2)
      change sphQuad A₁ Φ₀ Φinf (f w) (w 0) = 1 at hq; rw [h0, sphQuad] at hq; norm_num at hq
    have hlt := (sphQuad_strictAnti hA₁ hΦ₀ hΦinf hXne) (le_refl 1) hw.1.le hw.1
    rw [sphQuad_at_coord hA₁ hΦ₀ hw.1.le] at hlt; dsimp [sphQuad] at hlt
    have h1 : (f w 0 / A₁) ^ 2 + (f w 1 / (A₁ * 1)) ^ 2 + (f w 2 / (A₁ * Φ₀)) ^ 2 =
        (f w 0 ^ 2 + f w 1 ^ 2) / (A₁ ^ 2 * 1 ^ 2) +
          f w 2 ^ 2 / (A₁ ^ 2 * (Φ₀ ^ 2 + Φinf ^ 2 * (1 ^ 2 - 1))) := by
      field_simp [hA₁.ne', hΦ₀.ne']; ring
    linarith
  let diagL : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun y ↦ WithLp.toLp 2 ![A₁ * y 0, A₁ * y 1, A₁ * Φ₀ * y 2]
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp <;> ring }
  have hdiff_sub : matrixRegion A₁ 1 Φ₀ \ (f '' spheroidMatrixBox₃) ⊆
      (diagL '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∪
        {X : EuclideanSpace ℝ (Fin 3) | X 1 = 0} := by
    intro X ⟨hX, hnot⟩
    by_cases hX1 : X 1 = 0
    · exact Or.inr hX1
    · have hq1 : 1 ≤ sphQuad A₁ Φ₀ Φinf X 1 := by
        rw [mem_matrixRegion_iff, ellipsoidQuad_def] at hX
        dsimp [sphQuad]; convert hX using 1; field_simp [hA₁.ne', hΦ₀.ne']; ring
      rcases eq_or_lt_of_le hq1 with h1eq | h1gt
      · left; refine ⟨WithLp.toLp 2 ![X 0 / A₁, X 1 / A₁, X 2 / (A₁ * Φ₀)], ?_, ?_⟩
        · rw [Metric.mem_sphere, dist_zero_right]
          have hsq : ‖WithLp.toLp 2 ![X 0 / A₁, X 1 / A₁, X 2 / (A₁ * Φ₀)]‖ ^ 2 = 1 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
            dsimp [sphQuad] at h1eq; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
            rw [h1eq]; field_simp [hA₁.ne', hΦ₀.ne']; ring
          nlinarith [norm_nonneg (WithLp.toLp 2 ![X 0 / A₁, X 1 / A₁, X 2 / (A₁ * Φ₀)])]
        · ext j; fin_cases j <;> simp [diagL, mul_div_cancel₀ _ hA₁.ne',
            mul_div_cancel₀ _ (mul_pos hA₁ hΦ₀).ne']
      · exfalso
        have hlim : Tendsto (sphQuad A₁ Φ₀ Φinf X) atTop (𝓝 0) := by
          have hA : Tendsto (fun Λ : ℝ ↦ (X 0 ^ 2 + X 1 ^ 2) / (A₁ ^ 2 * Λ ^ 2)) atTop (𝓝 0) := by
            simpa [div_eq_mul_inv] using Tendsto.const_mul _ (Tendsto.inv_tendsto_atTop
              (Tendsto.const_mul_atTop (sq_pos_of_pos hA₁)
                (tendsto_pow_atTop (by norm_num : 2 ≠ 0))))
          have hd : Tendsto (fun Λ : ℝ ↦ A₁ ^ 2 * (Φ₀ ^ 2 - Φinf ^ 2) +
              (A₁ ^ 2 * Φinf ^ 2) * Λ ^ 2) atTop atTop :=
            tendsto_atTop_add_const_left atTop _ ((tendsto_pow_atTop
              (by norm_num : 2 ≠ 0)).const_mul_atTop (mul_pos (sq_pos_of_pos hA₁)
              (sq_pos_of_pos hΦinf)))
          have hd' : Tendsto (fun Λ : ℝ ↦ A₁ ^ 2 * (Φ₀ ^ 2 + Φinf ^ 2 * (Λ ^ 2 - 1)))
              atTop atTop := hd.congr fun Λ ↦ by ring
          simpa using (hA.add (Tendsto.const_mul (X 2 ^ 2) hd'.inv_tendsto_atTop)).congr
            fun Λ ↦ by simp [sphQuad, div_eq_mul_inv]
        obtain ⟨M, hM1, hMlt⟩ : ∃ M > 1, sphQuad A₁ Φ₀ Φinf X M < 1 := by
          obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds one_pos))
          exact ⟨max M₀ 2, by linarith [le_max_right M₀ 2], hM₀ _ (le_max_left M₀ 2)⟩
        have hcont : ContinuousOn (sphQuad A₁ Φ₀ Φinf X) (Icc 1 M) :=
          ContinuousOn.add (continuousOn_const.div (continuousOn_const.mul (continuousOn_pow 2))
            fun Λ hΛ ↦ mul_ne_zero (pow_ne_zero 2 hA₁.ne') (pow_ne_zero 2 (by linarith [hΛ.1])))
            (continuousOn_const.div (continuousOn_const.mul (continuousOn_const.add
              (continuousOn_const.mul ((continuousOn_pow 2).sub continuousOn_const))))
              fun Λ hΛ ↦ mul_ne_zero (pow_ne_zero 2 hA₁.ne') (quad_pos hΦ₀ hΛ.1).ne')
        obtain ⟨Λ, ⟨hΛ1, _⟩, hΛeq⟩ := intermediate_value_Icc' hM1.le hcont ⟨hMlt.le, h1gt.le⟩
        have hΛ_gt : 1 < Λ := lt_of_le_of_ne hΛ1 fun h1 ↦ by rw [← h1] at hΛeq; linarith
        have hΛpos : 0 < Λ := lt_trans one_pos hΛ_gt
        have hΦpos : 0 < Φ Λ := generalizedAspect_pos_of_one_le hΦ₀ Φinf hΛ1
        let y := WithLp.toLp 2 ![X 0 / (A₁ * Λ), X 1 / (A₁ * Λ), X 2 / (A₁ * Λ * Φ Λ)]
        have hy_norm : ‖y‖ = 1 := by
          have hm : (Λ * Φ Λ) ^ 2 = Φ₀ ^ 2 + Φinf ^ 2 * (Λ ^ 2 - 1) := by
            dsimp only [Φ]; rw [generalizedAspect_def, mul_div_cancel₀ _ hΛpos.ne',
              Real.sq_sqrt (quad_pos hΦ₀ hΛ1).le]
          have hsq : ‖y‖ ^ 2 = 1 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
            simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons]
            rw [← hΛeq]; dsimp [sphQuad]; rw [← hm]; field_simp [hA₁.ne', hΛpos.ne', hΦpos.ne']
          nlinarith [norm_nonneg y]
        obtain ⟨u, hu, v, hv, huv⟩ := unitSph_surj hy_norm
          (div_ne_zero hX1 (mul_pos hA₁ hΛpos).ne')
        have h0 : sin v * cos u = X 0 / (A₁ * Λ) := congrArg (· 0) huv
        have h1 : sin v * sin u = X 1 / (A₁ * Λ) := congrArg (· 1) huv
        have h2 : cos v = X 2 / (A₁ * Λ * Φ Λ) := congrArg (· 2) huv
        have hx0 : A₁ * Λ * sin v * cos u = X 0 := by
          rw [mul_assoc (A₁ * Λ), h0, mul_div_cancel₀ _ (mul_pos hA₁ hΛpos).ne']
        have hx1 : A₁ * Λ * sin v * sin u = X 1 := by
          rw [mul_assoc (A₁ * Λ), h1, mul_div_cancel₀ _ (mul_pos hA₁ hΛpos).ne']
        have hx2 : A₁ * Λ * Φ Λ * cos v = X 2 := by
          rw [h2, mul_div_cancel₀ _ (mul_pos (mul_pos hA₁ hΛpos) hΦpos).ne']
        apply hnot; refine ⟨WithLp.toLp 2 ![Λ, u, v], ⟨hΛ_gt, hu, hv⟩, ?_⟩
        ext j; dsimp only [f]; fin_cases j
        · simpa [sphRef_0] using hx0
        · simpa [sphRef_1] using hx1
        · simpa [sphRef_2] using hx2
  have hnull_sph := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    diagL.toContinuousLinearMap.differentiable.differentiableOn (Measure.addHaar_sphere volume 0 1)
  have hnull_hyp : volume {X : EuclideanSpace ℝ (Fin 3) | X 1 = 0} = 0 := by
    rw [show {X : EuclideanSpace ℝ (Fin 3) | X 1 = 0} =
        WithLp.ofLp ⁻¹' {x : Fin 3 → ℝ | x 1 = 0} from rfl,
      (PiLp.volume_preserving_ofLp (ι := Fin 3)).measure_preimage
        (measurableSet_eq_fun (measurable_pi_apply 1) measurable_const).nullMeasurableSet]
    exact Measure.pi_hyperplane (fun _ : Fin 3 ↦ (volume : Measure ℝ)) 1 0
  exact ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty],
    measure_mono_null hdiff_sub (measure_union_null hnull_sph hnull_hyp)⟩

private def e3ProdEquiv : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × (ℝ × ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow)

private lemma volume_preserving_e3 :
    MeasurePreserving (fun w : EuclideanSpace ℝ (Fin 3) ↦ (w 0, (w 1, w 2)))
      volume (volume.prod (volume.prod volume)) := by
  rw [show (fun w : EuclideanSpace ℝ (Fin 3) ↦ (w 0, (w 1, w 2))) = e3ProdEquiv by ext w <;> rfl]
  exact ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)).comp
    ((volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) 0).comp (PiLp.volume_preserving_ofLp (Fin 3)))

private lemma e3_measurableEmbedding :
    MeasurableEmbedding (fun w : EuclideanSpace ℝ (Fin 3) ↦ (w 0, (w 1, w 2))) := by
  rw [show (fun w : EuclideanSpace ℝ (Fin 3) ↦ (w 0, (w 1, w 2))) = e3ProdEquiv by ext w <;> rfl]
  exact e3ProdEquiv.measurableEmbedding

/-- Exact 3D volume change-of-variables over `matrixRegion A₁ 1 Φ₀` (Eq. (A.2)). -/
theorem volumeIntegral_spheroidMatrix_eq {A₁ Φ₀ Φinf : ℝ} (hA₁ : 0 < A₁) (hΦ₀ : 0 < Φ₀)
    (hΦinf : 0 < Φinf) (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hg : IntegrableOn (fun w : EuclideanSpace ℝ (Fin 3) ↦
      A₁ ^ 3 * generalizedAspect Φ₀ Φinf (w 0) * w 0 ^ 2 * sin (w 2) *
        (1 + gammaFormula (generalizedAspect Φ₀ Φinf (w 0)) Φinf * cos (w 2) ^ 2) *
        g (spheroidRefCoord A₁ (generalizedAspect Φ₀ Φinf) (w 0) (w 1) (w 2)))
      spheroidMatrixBox₃) :
    ∫ X in matrixRegion A₁ 1 Φ₀, g X =
      A₁ ^ 3 * ∫ Λ in Ioi (1 : ℝ), ∫ v in (0 : ℝ)..π, ∫ u in (0 : ℝ)..(2 * π),
        generalizedAspect Φ₀ Φinf Λ * Λ ^ 2 * sin v *
          (1 + gammaFormula (generalizedAspect Φ₀ Φinf Λ) Φinf * cos v ^ 2) *
          g (spheroidRefCoord A₁ (generalizedAspect Φ₀ Φinf) Λ u v) := by
  let Φ := generalizedAspect Φ₀ Φinf
  let f := fun w : EuclideanSpace ℝ (Fin 3) ↦ spheroidRefCoord A₁ Φ (w 0) (w 1) (w 2)
  have hjac := integral_image_eq_integral_abs_det_fderiv_smul volume
    measurableSet_spheroidMatrixBox₃
    (fun w hw ↦ ((hasFDerivAt_spheroidRefCoord A₁ (hasDerivAt_generalizedAspect_local
      (lt_trans one_pos hw.1).ne'
      (quad_pos hΦ₀ hw.1.le)).differentiableAt).differentiableAt.hasFDerivAt).hasFDerivWithinAt)
    (injOn_spheroidRefCoord hA₁ hΦ₀ hΦinf) g
  rw [setIntegral_congr_set (spheroidRefCoord_image_ae_eq_matrixRegion hA₁ hΦ₀ hΦinf).symm, hjac]
  have hcongr : ∫ w in spheroidMatrixBox₃, |(fderiv ℝ f w).det| • g (f w) =
      ∫ w in spheroidMatrixBox₃, A₁ ^ 3 * (Φ (w 0) * w 0 ^ 2 * sin (w 2) *
        (1 + gammaFormula (Φ (w 0)) Φinf * cos (w 2) ^ 2) * g (f w)) :=
    setIntegral_congr_fun measurableSet_spheroidMatrixBox₃ fun w hw ↦ by
      rw [smul_eq_mul, abs_det_fderiv_spheroidRefCoord hA₁ hΦ₀ hw]; ring
  rw [hcongr]
  let h3 : ℝ × ℝ × ℝ → ℝ := fun z ↦ Φ z.1 * z.1 ^ 2 * sin z.2.2 *
    (1 + gammaFormula (Φ z.1) Φinf * cos z.2.2 ^ 2) * g (spheroidRefCoord A₁ Φ z.1 z.2.1 z.2.2)
  have hpre : spheroidMatrixBox₃ = (fun w : EuclideanSpace ℝ (Fin 3) ↦ (w 0, (w 1, w 2))) ⁻¹'
      (Ioi 1 ×ˢ (Ioo 0 (2 * π) ×ˢ Ioo 0 π)) := by ext w; simp [spheroidMatrixBox₃, mem_prod]
  have hi3 : IntegrableOn h3 (Ioi 1 ×ˢ (Ioo 0 (2 * π) ×ˢ Ioo 0 π))
      (volume.prod (volume.prod volume)) := by
    have hA : IntegrableOn (fun z : ℝ × ℝ × ℝ ↦ A₁ ^ 3 * h3 z)
        (Ioi 1 ×ˢ (Ioo 0 (2 * π) ×ˢ Ioo 0 π)) (volume.prod (volume.prod volume)) := by
      rw [← volume_preserving_e3.integrableOn_comp_preimage e3_measurableEmbedding, ← hpre]
      exact hg.congr_fun (fun w _ ↦ by dsimp only [Function.comp_apply, h3, Φ]; ring)
        measurableSet_spheroidMatrixBox₃
    exact IntegrableOn.congr_fun (hA.const_mul (A₁ ^ 3)⁻¹)
      (fun z _ ↦ by field_simp [hA₁.ne'])
      (measurableSet_Ioi.prod (measurableSet_Ioo.prod measurableSet_Ioo))
  have hae : ∀ᵐ Λ ∂(volume.restrict (Ioi 1)),
      IntegrableOn (fun p : ℝ × ℝ ↦ h3 (Λ, p)) (Ioo 0 (2 * π) ×ˢ Ioo 0 π) (volume.prod volume) :=
    (show Integrable h3 ((volume.restrict (Ioi 1)).prod
      ((volume.restrict (Ioo 0 (2 * π) ×ˢ Ioo 0 π)))) by rwa [Measure.prod_restrict]).prod_right_ae
  let e3 : EuclideanSpace ℝ (Fin 3) → ℝ × (ℝ × ℝ) := fun w ↦ (w 0, (w 1, w 2))
  let S₃ := Ioi (1 : ℝ) ×ˢ (Ioo (0 : ℝ) (2 * π) ×ˢ Ioo (0 : ℝ) π)
  have hpre_eq : ∫ w in e3 ⁻¹' S₃, A₁ ^ 3 * (Φ (w 0) * w 0 ^ 2 * sin (w 2) *
      (1 + gammaFormula (Φ (w 0)) Φinf * cos (w 2) ^ 2) * g (f w)) =
      ∫ w in e3 ⁻¹' S₃, (fun z ↦ A₁ ^ 3 * h3 z) (e3 w) := rfl
  rw [hpre, hpre_eq, volume_preserving_e3.setIntegral_preimage_emb e3_measurableEmbedding
      (fun z ↦ A₁ ^ 3 * h3 z) _, integral_const_mul, setIntegral_prod _ hi3]
  congr 1; refine integral_congr_ae (hae.mono fun Λ hInt ↦ ?_)
  dsimp only; rw [IntegrableOn, ← Measure.prod_restrict] at hInt
  rw [← Measure.prod_restrict, integral_prod_symm _ hInt]
  simp_rw [intervalIntegral.integral_of_le pi_pos.le,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π),
    ← integral_Ioc_eq_integral_Ioo]; dsimp only [h3, Φ]

/-- Reference volume of the spheroidal inclusion `𝒟⁰_I` equals `(4π / 3) A₁³ Φ₀`. -/
theorem volume_spheroidInclusionRegion {A₁ Φ₀ : ℝ} (hA₁ : 0 < A₁) (hΦ₀ : 0 < Φ₀) :
    volume.real (inclusionRegion A₁ 1 Φ₀) = inclusionVolume A₁ 1 Φ₀ := by
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun X ↦ WithLp.toLp 2 ![A₁ * X 0, A₁ * X 1, A₁ * Φ₀ * X 2]
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp <;> ring }
  have him : inclusionRegion A₁ 1 Φ₀ = L '' Metric.closedBall 0 1 := by
    ext X; simp only [mem_inclusionRegion_iff, ellipsoidQuad_def, mem_image,
      Metric.mem_closedBall, dist_zero_right]
    refine ⟨fun hX ↦ ⟨WithLp.toLp 2 ![X 0 / A₁, X 1 / (A₁ * 1), X 2 / (A₁ * Φ₀)], ?_, ?_⟩, ?_⟩
    · rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
      simpa [Fin.sum_univ_three] using hX
    · ext i; fin_cases i <;> simp [L, mul_div_cancel₀ _ hA₁.ne',
        mul_div_cancel₀ _ (mul_pos hA₁ hΦ₀).ne']
    · rintro ⟨Y, hY, rfl⟩
      rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_three] at hY
      simpa [L, mul_div_cancel_left₀ _ hA₁.ne',
        mul_div_cancel_left₀ _ (mul_pos hA₁ hΦ₀).ne'] using hY
  have hdet : LinearMap.det L = A₁ ^ 3 * Φ₀ := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, L, EuclideanSpace.basisFun_apply]; ring
  rw [him, measureReal_def, Measure.addHaar_image_linearMap, hdet,
    EuclideanSpace.volume_closedBall_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
    ← ENNReal.ofReal_mul (abs_nonneg _), ENNReal.toReal_ofReal (by positivity),
    abs_of_pos (by positivity), inclusionVolume_def]; ring

/-! ### 3. Elastic First Invariants (Eqs. (A.4a)–(A.4b)) -/

/-- Uniform elastic deformation gradient `F^e` inside the spheroidal inclusion (Eq. (24)). -/
def spheroidInclusionFe (Φ₀ φ₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![(Φ₀ / φ₀) ^ (1 / 3 : ℝ), (Φ₀ / φ₀) ^ (1 / 3 : ℝ), (φ₀ / Φ₀) ^ (2 / 3 : ℝ)]

theorem spheroidInclusionFe_def (Φ₀ φ₀ : ℝ) : spheroidInclusionFe Φ₀ φ₀ = Matrix.diagonal
    ![(Φ₀ / φ₀) ^ (1 / 3 : ℝ), (Φ₀ / φ₀) ^ (1 / 3 : ℝ), (φ₀ / Φ₀) ^ (2 / 3 : ℝ)] := by rfl

theorem det_spheroidInclusionFe {Φ₀ φ₀ : ℝ} (hΦ₀ : 0 < Φ₀) (hφ₀ : 0 < φ₀) :
    (spheroidInclusionFe Φ₀ φ₀).det = 1 := by
  rw [spheroidInclusionFe_def, Matrix.det_diagonal, Fin.prod_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [show φ₀ / Φ₀ = (Φ₀ / φ₀)⁻¹ by field_simp, Real.inv_rpow (by positivity),
    ← Real.rpow_neg (by positivity), ← Real.rpow_add (by positivity),
    ← Real.rpow_add (by positivity)]; norm_num

/-- First invariant `I₁ = 2 (Φ₀ / φ₀)^(2/3) + (φ₀ / Φ₀)^(4/3)` inside the inclusion
(Eq. (A.4a)). -/
theorem firstInvariant_spheroidInclusion {Φ₀ φ₀ : ℝ} (hΦ₀ : 0 < Φ₀) (hφ₀ : 0 < φ₀) :
    Elasticity.tensorInvariant1 (leftCauchyGreen (spheroidInclusionFe Φ₀ φ₀)) =
      2 * (Φ₀ / φ₀) ^ (2 / 3 : ℝ) + (φ₀ / Φ₀) ^ (4 / 3 : ℝ) := by
  rw [tensorInvariant1_leftCauchyGreen, spheroidInclusionFe_def]
  simp only [Fin.sum_univ_three, Matrix.diagonal_apply, Fin.isValue, ite_true, Fin.reduceEq,
    ite_false, zero_pow (by norm_num : 2 ≠ 0), add_zero, zero_add, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [← Real.rpow_natCast ((Φ₀ / φ₀) ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast ((φ₀ / Φ₀) ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul (by positivity)]
  norm_num; ring

/-- Matrix elastic deformation gradient `F^e_{jk}` in spheroidal coordinates from Eq. (26). -/
def spheroidMatrixFe (A₁ Φ φ γ lamBar lam Λ u v : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let X := spheroidRefCoord A₁ (fun _ ↦ Φ) Λ u v
  let Γ := gammaCapital 0 γ 1 Φ A₁ Λ X
  Matrix.of fun j k ↦ (aspectVec 1 φ j / aspectVec 1 Φ j) *
    (lamBar * (if j = k then 1 else 0) +
      ((lam - lamBar) * (1 + ![0, 0, γ] j)) / (A₁ ^ 2 * Λ ^ 2 * Γ) *
        (X j * X k / aspectVec 1 Φ k ^ 2))

theorem spheroidMatrixFe_def (A₁ Φ φ γ lamBar lam Λ u v : ℝ) :
    spheroidMatrixFe A₁ Φ φ γ lamBar lam Λ u v =
      let X := spheroidRefCoord A₁ (fun _ ↦ Φ) Λ u v
      let Γ := gammaCapital 0 γ 1 Φ A₁ Λ X
      Matrix.of fun j k ↦ (aspectVec 1 φ j / aspectVec 1 Φ j) *
        (lamBar * (if j = k then 1 else 0) +
          ((lam - lamBar) * (1 + ![0, 0, γ] j)) / (A₁ ^ 2 * Λ ^ 2 * Γ) *
            (X j * X k / aspectVec 1 Φ k ^ 2)) := by rfl

/-- First invariant `I₁` inside the spheroid matrix (Eq. (A.4b) from Eq. (26)). -/
theorem firstInvariant_spheroidMatrix {A₁ Φ Φinf φ lamBar lam Λ u v : ℝ} (hA₁ : A₁ ≠ 0)
    (hΛ : Λ ≠ 0) (hΦ : Φ ≠ 0) (hlbar : lamBar ≠ 0) (hlam : lam ≠ 0)
    (hφ : φ / Φ = 1 / (lam * lamBar ^ 2)) (hΓ : 1 + gammaFormula Φ Φinf * cos v ^ 2 ≠ 0) :
    let γ := gammaFormula Φ Φinf; let Γ := 1 + γ * cos v ^ 2
    Elasticity.tensorInvariant1
        (leftCauchyGreen (spheroidMatrixFe A₁ Φ φ γ lamBar lam Λ u v)) =
      ((Φinf ^ 2 - 1) / Φ ^ 2) * (Φinf ^ 2 / (lam ^ 2 * lamBar ^ 4) - 1) * (lam - lamBar) ^ 2 *
          (sin v ^ 2 * cos v ^ 2 / Γ ^ 2) +
        (lam ^ 2 - lamBar ^ 2) * (1 - 1 / (lam ^ 2 * lamBar ^ 4)) * (sin v ^ 2 / Γ) +
        (2 * lamBar ^ 2 + 1 / lamBar ^ 4) := by
  intro γ Γ
  have hΓ_eq : gammaCapital 0 γ 1 Φ A₁ Λ (spheroidRefCoord A₁ (fun _ ↦ Φ) Λ u v) = Γ := by
    rw [gammaCapital_def, sphRef_1, sphRef_2]; dsimp [Γ]
    simp only [zero_mul, add_zero]; field_simp [hA₁, hΛ, hΦ]
  have hΓne : Γ ≠ 0 := hΓ
  have hΦinf2 : Φinf ^ 2 = Φ ^ 2 * (1 + γ) := by
    dsimp [γ]; rw [gammaFormula_def]; field_simp [hΦ]; ring
  have hcu : cos u ^ 2 = 1 - sin u ^ 2 := by linear_combination sin_sq_add_cos_sq u
  have hsv : sin v ^ 2 = 1 - cos v ^ 2 := by linear_combination sin_sq_add_cos_sq v
  have hsv4 : sin v ^ 4 = (1 - cos v ^ 2) ^ 2 := by
    rw [show sin v ^ 4 = (sin v ^ 2) ^ 2 by ring, hsv]
  rw [tensorInvariant1_leftCauchyGreen, spheroidMatrixFe_def]; dsimp only; rw [hΓ_eq]
  simp only [Fin.sum_univ_three, Matrix.of_apply, sphRef_0, sphRef_1, sphRef_2, Fin.isValue,
    aspectVec_zero, aspectVec_one, aspectVec_two, div_one, one_mul, one_pow, ite_true, ite_false,
    Fin.reduceEq, mul_one, mul_zero, add_zero, zero_add, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [hφ]; field_simp [hA₁, hΛ, hΦ, hlbar, hlam, hΓne]
  dsimp [Γ]; rw [hsv4, hcu, hsv, hΦinf2]; ring

/-! ### 4. Exact `(u, v)` Energy Integration Across All Three Regimes (Eq. (38d)) -/

/-- Exact normalized `v`-integral kernel `(3 / 2) ∫_0^π (sin³ v cos² v) / (1 + γ cos² v) dv`
across `γ < 0`, `γ > 0`, and `γ = 0`. -/
def spheroidGammaKernel (γ : ℝ) : ℝ :=
  if γ < 0 then
    (2 * γ ^ 2 + 3 * γ + 3 * (1 + γ) * Real.sqrt (-γ) * Real.artanh (Real.sqrt (-γ))) / γ ^ 3
  else if 0 < γ then
    (2 * γ ^ 2 + 3 * γ - 3 * (1 + γ) * Real.sqrt γ * Real.arctan (Real.sqrt γ)) / γ ^ 3
  else 2 / 5

theorem spheroidGammaKernel_def (γ : ℝ) : spheroidGammaKernel γ = if γ < 0 then
    (2 * γ ^ 2 + 3 * γ + 3 * (1 + γ) * Real.sqrt (-γ) * Real.artanh (Real.sqrt (-γ))) / γ ^ 3
  else if 0 < γ then
    (2 * γ ^ 2 + 3 * γ - 3 * (1 + γ) * Real.sqrt γ * Real.arctan (Real.sqrt γ)) / γ ^ 3
  else 2 / 5 := by rfl

theorem spheroidGammaKernel_of_neg {γ : ℝ} (hγ : γ < 0) : spheroidGammaKernel γ =
    (2 * γ ^ 2 + 3 * γ + 3 * (1 + γ) * Real.sqrt (-γ) * Real.artanh (Real.sqrt (-γ))) /
      γ ^ 3 := by rw [spheroidGammaKernel_def, ite_eq_left_iff]; exact fun h ↦ absurd hγ h

theorem spheroidGammaKernel_log_of_neg {γ : ℝ} (hγ1 : -1 < γ) (hγ0 : γ < 0) :
    spheroidGammaKernel γ = (2 * γ ^ 2 + 3 * γ + (3 / 2 : ℝ) * (1 + γ) * Real.sqrt (-γ) *
      Real.log ((1 + Real.sqrt (-γ)) / (1 - Real.sqrt (-γ)))) / γ ^ 3 := by
  have ha : Real.sqrt (-γ) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [Real.sqrt_nonneg (-γ)],
    by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)⟩
  rw [spheroidGammaKernel_of_neg hγ0, Real.artanh_eq_half_log ha]; ring

theorem spheroidGammaKernel_of_pos {γ : ℝ} (hγ : 0 < γ) : spheroidGammaKernel γ =
    (2 * γ ^ 2 + 3 * γ - 3 * (1 + γ) * Real.sqrt γ * Real.arctan (Real.sqrt γ)) / γ ^ 3 := by
  rw [spheroidGammaKernel_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hγ.not_gt),
    ite_eq_left_iff.mpr (fun h ↦ absurd hγ h)]

@[simp] theorem spheroidGammaKernel_zero : spheroidGammaKernel 0 = 2 / 5 := by
  rw [spheroidGammaKernel_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl 0)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl 0))]

private lemma one_add_gamma_mul_sq_pos {γ t : ℝ} (hγ : -1 < γ) (ht : t ∈ Icc (-1 : ℝ) 1) :
    0 < 1 + γ * t ^ 2 := by
  have : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  rcases le_or_gt 0 γ with h0 | h0 <;> nlinarith

/-- Exact `v`-integral `(3 / 2) ∫_0^π sin³ v cos² v / (1 + γ cos² v) dv = spheroidGammaKernel γ`
for all `γ > -1`. -/
theorem integral_sin_cube_cos_sq_div_gamma {γ : ℝ} (hγ : -1 < γ) :
    (3 / 2 : ℝ) * ∫ v in (0 : ℝ)..π, sin v ^ 3 * cos v ^ 2 / (1 + γ * cos v ^ 2) =
      spheroidGammaKernel γ := by
  let g : ℝ → ℝ := fun t ↦ (1 - t ^ 2) * t ^ 2 / (1 + γ * t ^ 2)
  have hcont : ContinuousOn g (Icc (-1 : ℝ) 1) :=
    ((continuousOn_const.sub (continuousOn_pow 2)).mul (continuousOn_pow 2)).div
      (continuousOn_const.add (continuousOn_const.mul (continuousOn_pow 2)))
      (fun t ht ↦ (one_add_gamma_mul_sq_pos hγ ht).ne')
  have hsub : ∫ v in (0 : ℝ)..π, sin v ^ 3 * cos v ^ 2 / (1 + γ * cos v ^ 2) =
      ∫ t in (-1 : ℝ)..1, g t := by
    have h1 := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := π) (f := cos)
      (f' := fun v ↦ -sin v) (g := g) (fun v _ ↦ Real.hasDerivAt_cos v)
      (continuous_neg.comp continuous_sin).continuousOn
      (hcont.mono (by rintro _ ⟨v, _, rfl⟩; exact ⟨Real.neg_one_le_cos v, Real.cos_le_one v⟩))
    simp only [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1) 1,
      Function.comp_apply] at h1
    rw [show (fun v : ℝ ↦ sin v ^ 3 * cos v ^ 2 / (1 + γ * cos v ^ 2)) =
        fun v ↦ -(g (cos v) * (-sin v)) by ext v; dsimp [g]; rw [show sin v ^ 3 =
          (1 - cos v ^ 2) * sin v by linear_combination sin v * (sin_sq_add_cos_sq v)]; ring,
      intervalIntegral.integral_neg, h1, neg_neg]
  rw [hsub]
  rcases lt_trichotomy γ 0 with hneg | rfl | hpos
  · have hlog := spheroidGammaKernel_log_of_neg hγ hneg; set a := Real.sqrt (-γ)
    have ha0 : 0 < a := Real.sqrt_pos.mpr (neg_pos.mpr hneg)
    have ha1 : a < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
    have hasq : a ^ 2 = -γ := Real.sq_sqrt (neg_pos.mpr hneg).le
    have hga : γ = -a ^ 2 := by linarith [hasq]
    let F : ℝ → ℝ := fun t ↦ t ^ 3 / (3 * a ^ 2) - ((a ^ 2 - 1) / a ^ 4) * t +
      ((a ^ 2 - 1) / (2 * a ^ 5)) * Real.log ((1 + a * t) / (1 - a * t))
    have hF : ∀ t ∈ uIcc (-1 : ℝ) 1, HasDerivAt F (g t) t := fun t ht ↦ by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      have hp1 : 0 < 1 + a * t := by nlinarith [ht.1, ht.2, ha0, ha1]
      have hp2 : 0 < 1 - a * t := by nlinarith [ht.1, ht.2, ha0, ha1]
      have hd1 : HasDerivAt (fun x ↦ x ^ 3 / (3 * a ^ 2)) (t ^ 2 / a ^ 2) t :=
        ((hasDerivAt_pow 3 t).div_const (3 * a ^ 2)).congr_deriv (by field_simp [ha0.ne']; ring)
      have hd2 : HasDerivAt (fun x ↦ ((a ^ 2 - 1) / a ^ 4) * x) ((a ^ 2 - 1) / a ^ 4) t := by
        simpa using (hasDerivAt_id t).const_mul ((a ^ 2 - 1) / a ^ 4)
      have h1p : HasDerivAt (fun x : ℝ ↦ 1 + a * x) a t := by
        simpa using ((hasDerivAt_id t).const_mul a).const_add 1
      have h1m : HasDerivAt (fun x : ℝ ↦ 1 - a * x) (-a) t := by
        simpa using ((hasDerivAt_id t).const_mul a).const_sub (1 : ℝ)
      have hratio : HasDerivAt (fun x ↦ (1 + a * x) / (1 - a * x)) (2 * a / (1 - a * t) ^ 2) t :=
        (h1p.div h1m hp2.ne').congr_deriv (by field_simp [hp2.ne']; ring)
      refine ((hd1.sub hd2).add ((hratio.log (div_pos hp1 hp2).ne').const_mul
        ((a ^ 2 - 1) / (2 * a ^ 5)))).congr_deriv ?_
      dsimp [g]; rw [hga]
      have hden2 : 1 - t ^ 2 * a ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2, ha0, ha1]
      have hfrac : 2 * a / (1 - a * t) ^ 2 / ((1 + a * t) / (1 - a * t)) =
          2 * a / (1 - t ^ 2 * a ^ 2) := by
        rw [div_div, show (1 - a * t) ^ 2 * ((1 + a * t) / (1 - a * t)) = 1 - t ^ 2 * a ^ 2 by
          field_simp [hp2.ne']; ring]
      rw [hfrac, show 1 + -a ^ 2 * t ^ 2 = 1 - t ^ 2 * a ^ 2 by ring]
      field_simp [ha0.ne', hden2]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (hcont.intervalIntegrable_of_Icc (by norm_num : (-1 : ℝ) ≤ 1)), hlog, hga]
    have hlog_inv : Real.log ((1 + a * (-1)) / (1 - a * (-1))) =
        -Real.log ((1 + a) / (1 - a)) := by
      rw [show (1 + a * (-1)) / (1 - a * (-1)) = ((1 + a) / (1 - a))⁻¹ by
        field_simp [show 1 + a ≠ 0 by linarith, show 1 - a ≠ 0 by linarith]; ring, Real.log_inv]
    dsimp [F]; rw [hlog_inv]; field_simp [ha0.ne']; ring
  · rw [show (fun t : ℝ ↦ g t) = fun t ↦ t ^ 2 - t ^ 4 by ext t; dsimp [g]; ring,
      intervalIntegral.integral_sub ((continuous_pow 2).intervalIntegrable _ _)
        ((continuous_pow 4).intervalIntegrable _ _), integral_pow, integral_pow,
      spheroidGammaKernel_zero]; norm_num
  · set b := Real.sqrt γ; have hb0 : 0 < b := Real.sqrt_pos.mpr hpos
    have hbsq : b ^ 2 = γ := Real.sq_sqrt hpos.le
    let F : ℝ → ℝ := fun t ↦ -(t ^ 3 / (3 * b ^ 2)) + ((b ^ 2 + 1) / b ^ 4) * t -
      ((b ^ 2 + 1) / b ^ 5) * Real.arctan (b * t)
    have hF : ∀ t ∈ uIcc (-1 : ℝ) 1, HasDerivAt F (g t) t := fun t ht ↦ by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      have hd1 : HasDerivAt (fun x ↦ -(x ^ 3 / (3 * b ^ 2))) (-(t ^ 2 / b ^ 2)) t :=
        (((hasDerivAt_pow 3 t).div_const (3 * b ^ 2)).neg).congr_deriv
          (by field_simp [hb0.ne']; ring)
      have hd2 : HasDerivAt (fun x ↦ ((b ^ 2 + 1) / b ^ 4) * x) ((b ^ 2 + 1) / b ^ 4) t := by
        simpa using (hasDerivAt_id t).const_mul ((b ^ 2 + 1) / b ^ 4)
      have hd3 := ((Real.hasDerivAt_arctan (b * t)).comp t
        (by simpa using (hasDerivAt_id t).const_mul b)).const_mul ((b ^ 2 + 1) / b ^ 5)
      refine ((hd1.add hd2).sub hd3).congr_deriv ?_
      have hden0 : 1 + γ * t ^ 2 ≠ 0 := (one_add_gamma_mul_sq_pos hγ ht).ne'
      dsimp [g]; rw [← hbsq] at hden0 ⊢; field_simp [hb0.ne', hden0]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (hcont.intervalIntegrable_of_Icc (by norm_num : (-1 : ℝ) ≤ 1)),
      spheroidGammaKernel_of_pos hpos, ← hbsq, Real.sqrt_sq hb0.le]
    dsimp [F]; rw [show b * (-1) = -b by ring, Real.arctan_neg]; field_simp [hb0.ne']; ring

/-- Removable limit `spheroidGammaKernel γ → 2 / 5` as `γ → 0`. -/
theorem tendsto_spheroidGammaKernel_zero : Tendsto spheroidGammaKernel (𝓝 0) (𝓝 (2 / 5 : ℝ)) := by
  rw [Metric.tendsto_nhds_nhds]; intro ε hε
  refine ⟨min (1 / 2) (ε / 12), lt_min (by norm_num) (by positivity), fun {γ} hγ ↦ ?_⟩
  have hγ_half : |γ| < 1 / 2 := by simpa [Real.dist_eq] using hγ.trans_le (min_le_left _ _)
  have hγ_eps : |γ| < ε / 12 := by simpa [Real.dist_eq] using hγ.trans_le (min_le_right _ _)
  have hγ1 : -1 < γ := by linarith [(abs_lt.mp hγ_half).1]
  have hker := integral_sin_cube_cos_sq_div_gamma hγ1
  have h0 : (3 / 2 : ℝ) * ∫ v in (0 : ℝ)..π, sin v ^ 3 * cos v ^ 2 = 2 / 5 := by
    simpa using integral_sin_cube_cos_sq_div_gamma (by norm_num : (-1 : ℝ) < 0)
  have hcont_g : Continuous (fun v : ℝ ↦ sin v ^ 3 * cos v ^ 2 / (1 + γ * cos v ^ 2)) :=
    ((continuous_sin.pow 3).mul (continuous_cos.pow 2)).div
      (continuous_const.add (continuous_const.mul (continuous_cos.pow 2)))
      fun v ↦ (one_add_gamma_mul_sq_pos hγ1 ⟨Real.neg_one_le_cos v, Real.cos_le_one v⟩).ne'
  have hdiff : spheroidGammaKernel γ - 2 / 5 = (3 / 2 : ℝ) * ∫ v in (0 : ℝ)..π,
      (sin v ^ 3 * cos v ^ 2 / (1 + γ * cos v ^ 2) - sin v ^ 3 * cos v ^ 2) := by
    rw [← hker, ← h0, ← mul_sub]; congr 1
    exact (intervalIntegral.integral_sub (hcont_g.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun v : ℝ ↦ sin v ^ 3 * cos v ^ 2).intervalIntegrable _ _)).symm
  have hbound : ∀ v ∈ uIoc (0 : ℝ) π,
      ‖sin v ^ 3 * cos v ^ 2 / (1 + γ * cos v ^ 2) - sin v ^ 3 * cos v ^ 2‖ ≤ 2 * |γ| :=
    fun v _ ↦ by
      have hga : |γ * cos v ^ 2| ≤ |γ| := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (cos v))]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.cos_sq_le_one v)
      have hden : (1 / 2 : ℝ) ≤ 1 + γ * cos v ^ 2 := by
        linarith [(abs_le.mp (hga.trans hγ_half.le)).1]
      have hnum : |sin v ^ 3 * cos v ^ 2 * (γ * cos v ^ 2)| ≤ |γ| := by
        have hs1 : |sin v| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one v)
        have hc1 : |cos v| ^ 4 ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one v)
        rw [show sin v ^ 3 * cos v ^ 2 * (γ * cos v ^ 2) = γ * (sin v ^ 3 * cos v ^ 4) by ring,
          abs_mul, abs_mul, abs_pow, abs_pow]
        exact mul_le_of_le_one_right (abs_nonneg _)
          ((mul_le_mul hs1 hc1 (by positivity) (by positivity)).trans_eq (one_mul 1))
      rw [Real.norm_eq_abs, div_sub' (by linarith : 1 + γ * cos v ^ 2 ≠ 0),
        show sin v ^ 3 * cos v ^ 2 - (1 + γ * cos v ^ 2) * (sin v ^ 3 * cos v ^ 2) =
          -(sin v ^ 3 * cos v ^ 2 * (γ * cos v ^ 2)) by ring,
        abs_div, abs_neg, abs_of_pos (by linarith : 0 < 1 + γ * cos v ^ 2)]
      calc |sin v ^ 3 * cos v ^ 2 * (γ * cos v ^ 2)| / (1 + γ * cos v ^ 2)
          ≤ |γ| / (1 / 2) := div_le_div₀ (abs_nonneg _) hnum (by norm_num) hden
        _ = 2 * |γ| := by ring
  have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs] at hnorm_int
  have hle : (3 / 2 : ℝ) * (2 * |γ| * |π - 0|) ≤ 12 * |γ| := by
    rw [sub_zero, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_le_four, abs_nonneg γ]
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  nlinarith

/-- Matrix integrand inside `(1, ∞)` of `totalFreeEnergySpheroid` (Eq. (A.5)). -/
def spheroidEnergyIntegrand (Φinf Φ lamBar lam v : ℝ) : ℝ :=
  let γ := gammaFormula Φ Φinf; let Γ := 1 + γ * cos v ^ 2
  Φ * (((Φinf ^ 2 - 1) / Φ ^ 2) * (Φinf ^ 2 / (lam ^ 2 * lamBar ^ 4) - 1) * (lam - lamBar) ^ 2 *
      (sin v ^ 3 * cos v ^ 2 / Γ) +
    (lam ^ 2 - lamBar ^ 2) * (1 - 1 / (lam ^ 2 * lamBar ^ 4)) * sin v ^ 3 +
    (2 * lamBar ^ 2 + 1 / lamBar ^ 4 - 3) * sin v * Γ)

theorem spheroidEnergyIntegrand_def (Φinf Φ lamBar lam v : ℝ) :
    spheroidEnergyIntegrand Φinf Φ lamBar lam v =
      let γ := gammaFormula Φ Φinf; let Γ := 1 + γ * cos v ^ 2
      Φ * (((Φinf ^ 2 - 1) / Φ ^ 2) * (Φinf ^ 2 / (lam ^ 2 * lamBar ^ 4) - 1) *
          (lam - lamBar) ^ 2 * (sin v ^ 3 * cos v ^ 2 / Γ) +
        (lam ^ 2 - lamBar ^ 2) * (1 - 1 / (lam ^ 2 * lamBar ^ 4)) * sin v ^ 3 +
        (2 * lamBar ^ 2 + 1 / lamBar ^ 4 - 3) * sin v * Γ) := by rfl

/-- Dimensionless spheroid matrix free-energy radial integrand (Eq. (38d)). -/
def spheroidPsiMatrixIntegrand (Φ₀ Φinf Φ lamBar lam Λ : ℝ) : ℝ :=
  (Φ / Φ₀) * Λ ^ 2 *
    (2 * (lam ^ 2 - lamBar ^ 2) * (1 - 1 / (lam ^ 2 * lamBar ^ 4)) +
      (2 + Φinf ^ 2 / Φ ^ 2) * (2 * lamBar ^ 2 + 1 / lamBar ^ 4 - 3) +
      ((Φinf ^ 2 - 1) / Φ ^ 2) * (Φinf ^ 2 / (lam ^ 2 * lamBar ^ 4) - 1) * (lam - lamBar) ^ 2 *
        spheroidGammaKernel (gammaFormula Φ Φinf))

theorem spheroidPsiMatrixIntegrand_def (Φ₀ Φinf Φ lamBar lam Λ : ℝ) :
    spheroidPsiMatrixIntegrand Φ₀ Φinf Φ lamBar lam Λ = (Φ / Φ₀) * Λ ^ 2 *
      (2 * (lam ^ 2 - lamBar ^ 2) * (1 - 1 / (lam ^ 2 * lamBar ^ 4)) +
        (2 + Φinf ^ 2 / Φ ^ 2) * (2 * lamBar ^ 2 + 1 / lamBar ^ 4 - 3) +
        ((Φinf ^ 2 - 1) / Φ ^ 2) * (Φinf ^ 2 / (lam ^ 2 * lamBar ^ 4) - 1) * (lam - lamBar) ^ 2 *
          spheroidGammaKernel (gammaFormula Φ Φinf)) := by rfl

/-- Total dimensional elastic free energy `Ψ` (Eq. (A.5)). -/
def spheroidTotalFreeEnergy (μ A₁ Φ₀ Φinf φ₀ lamStar : ℝ) (α : ℝ → ℝ) : ℝ :=
  (μ / 2) * A₁ ^ 3 * (∫ Λ in Ioi (1 : ℝ), ∫ v in (0 : ℝ)..π, ∫ _u in (0 : ℝ)..(2 * π),
    Λ ^ 2 * spheroidEnergyIntegrand Φinf (generalizedAspect Φ₀ Φinf Λ) (α Λ / Λ) (deriv α Λ) v) +
  (μ / 2) * lamStar ^ 3 * ∫ _X in inclusionRegion A₁ 1 Φ₀,
    (2 * (Φ₀ / φ₀) ^ (2 / 3 : ℝ) + (φ₀ / Φ₀) ^ (4 / 3 : ℝ) - 3)

theorem spheroidTotalFreeEnergy_def (μ A₁ Φ₀ Φinf φ₀ lamStar : ℝ) (α : ℝ → ℝ) :
    spheroidTotalFreeEnergy μ A₁ Φ₀ Φinf φ₀ lamStar α =
      (μ / 2) * A₁ ^ 3 * (∫ Λ in Ioi (1 : ℝ), ∫ v in (0 : ℝ)..π, ∫ _u in (0 : ℝ)..(2 * π),
        Λ ^ 2 * spheroidEnergyIntegrand Φinf (generalizedAspect Φ₀ Φinf Λ)
          (α Λ / Λ) (deriv α Λ) v) +
      (μ / 2) * lamStar ^ 3 * ∫ _X in inclusionRegion A₁ 1 Φ₀,
        (2 * (Φ₀ / φ₀) ^ (2 / 3 : ℝ) + (φ₀ / Φ₀) ^ (4 / 3 : ℝ) - 3) := by rfl

/-- Total dimensionless free energy `Ψ̄` (Eq. (38d)). -/
def spheroidPsiBar (Φ₀ Φinf φ₀ lamStar : ℝ) (α : ℝ → ℝ) : ℝ :=
  (∫ Λ in Ioi (1 : ℝ), spheroidPsiMatrixIntegrand Φ₀ Φinf
    (generalizedAspect Φ₀ Φinf Λ) (α Λ / Λ) (deriv α Λ) Λ) +
  lamStar ^ 3 * (2 * (Φ₀ / φ₀) ^ (2 / 3 : ℝ) + (φ₀ / Φ₀) ^ (4 / 3 : ℝ) - 3)

theorem spheroidPsiBar_def (Φ₀ Φinf φ₀ lamStar : ℝ) (α : ℝ → ℝ) :
    spheroidPsiBar Φ₀ Φinf φ₀ lamStar α = (∫ Λ in Ioi (1 : ℝ), spheroidPsiMatrixIntegrand Φ₀ Φinf
        (generalizedAspect Φ₀ Φinf Λ) (α Λ / Λ) (deriv α Λ) Λ) +
      lamStar ^ 3 * (2 * (Φ₀ / φ₀) ^ (2 / 3 : ℝ) + (φ₀ / Φ₀) ^ (4 / 3 : ℝ) - 3) := by rfl

/-- Connection between `firstInvariant_spheroidMatrix` multiplied by the volume Jacobian and
`Λ² * spheroidEnergyIntegrand` (Eq. (A.5)). -/
theorem spheroidEnergyIntegrand_eq_jacobian_mul_firstInvariant {A₁ Φ Φinf φ lamBar lam Λ u v : ℝ}
    (hA₁ : A₁ ≠ 0) (hΛ : Λ ≠ 0) (hΦ : Φ ≠ 0) (hlbar : lamBar ≠ 0) (hlam : lam ≠ 0)
    (hφ : φ / Φ = 1 / (lam * lamBar ^ 2)) (hΓ : 1 + gammaFormula Φ Φinf * cos v ^ 2 ≠ 0) :
    Φ * Λ ^ 2 * sin v * (1 + gammaFormula Φ Φinf * cos v ^ 2) *
        (Elasticity.tensorInvariant1 (leftCauchyGreen
          (spheroidMatrixFe A₁ Φ φ (gammaFormula Φ Φinf) lamBar lam Λ u v)) - 3) =
      Λ ^ 2 * spheroidEnergyIntegrand Φinf Φ lamBar lam v := by
  rw [firstInvariant_spheroidMatrix hA₁ hΛ hΦ hlbar hlam hφ hΓ, spheroidEnergyIntegrand_def]
  field_simp [hΓ]; ring

/-- Exact `(u, v)` integration of the matrix integrand at any `Λ` (Eq. (38d)). -/
theorem spheroidEnergyIntegrand_uv_integral {Φ₀ Φinf Φ lamBar lam Λ : ℝ} (hΦ₀ : Φ₀ ≠ 0)
    (hΦ : Φ ≠ 0) (hγ : -1 < gammaFormula Φ Φinf) :
    (∫ v in (0 : ℝ)..π, ∫ _u in (0 : ℝ)..(2 * π),
      Λ ^ 2 * spheroidEnergyIntegrand Φinf Φ lamBar lam v) =
      ((4 * π / 3) * Φ₀) * spheroidPsiMatrixIntegrand Φ₀ Φinf Φ lamBar lam Λ := by
  set γ := gammaFormula Φ Φinf
  have hv1 : ∫ v in (0 : ℝ)..π, sin v ^ 3 = 4 / 3 := by
    rw [integral_sin_pow_three, Real.cos_zero, Real.cos_pi]; norm_num
  have hv2 : ∫ v in (0 : ℝ)..π, sin v * (1 + γ * cos v ^ 2) = (2 / 3) * (2 + Φinf ^ 2 / Φ ^ 2) := by
    have hadd : ∫ v in (0 : ℝ)..π, (sin v + γ * (sin v * cos v ^ 2)) =
        (∫ v in (0 : ℝ)..π, sin v) + ∫ v in (0 : ℝ)..π, γ * (sin v * cos v ^ 2) :=
      intervalIntegral.integral_add (continuous_sin.intervalIntegrable _ _)
        (((continuous_sin.mul (continuous_cos.pow 2)).const_mul γ).intervalIntegrable _ _)
    rw [show (fun v : ℝ ↦ sin v * (1 + γ * cos v ^ 2)) =
        fun v ↦ sin v + γ * (sin v * cos v ^ 2) by ext v; ring, hadd,
      intervalIntegral.integral_const_mul, integral_sin, integral_sin_mul_cos_sq,
      Real.cos_zero, Real.cos_pi]
    dsimp [γ]; rw [gammaFormula_def]; ring
  have hci : Continuous (fun v ↦ sin v ^ 3 * cos v ^ 2 / (1 + γ * cos v ^ 2)) :=
    ((continuous_sin.pow 3).mul (continuous_cos.pow 2)).div
      (continuous_const.add (continuous_const.mul (continuous_cos.pow 2)))
      fun v ↦ (one_add_gamma_mul_sq_pos hγ ⟨Real.neg_one_le_cos v, Real.cos_le_one v⟩).ne'
  have hi1 := (hci.const_mul (((Φinf ^ 2 - 1) / Φ ^ 2) *
    (Φinf ^ 2 / (lam ^ 2 * lamBar ^ 4) - 1) * (lam - lamBar) ^ 2)).intervalIntegrable
      (μ := volume) 0 π
  have hi2 : IntervalIntegrable (fun v ↦
      (lam ^ 2 - lamBar ^ 2) * (1 - 1 / (lam ^ 2 * lamBar ^ 4)) * sin v ^ 3) volume 0 π :=
    (by fun_prop : Continuous fun v : ℝ ↦ _).intervalIntegrable 0 π
  have hi3 : IntervalIntegrable (fun v ↦
      (2 * lamBar ^ 2 + 1 / lamBar ^ 4 - 3) * (sin v * (1 + γ * cos v ^ 2))) volume 0 π :=
    (by fun_prop : Continuous fun v : ℝ ↦ _).intervalIntegrable 0 π
  have hcongr : (fun v : ℝ ↦ ∫ _u in (0 : ℝ)..(2 * π),
      Λ ^ 2 * spheroidEnergyIntegrand Φinf Φ lamBar lam v) =
      fun v ↦ (2 * π * Λ ^ 2 * Φ) *
        ((((Φinf ^ 2 - 1) / Φ ^ 2) * (Φinf ^ 2 / (lam ^ 2 * lamBar ^ 4) - 1) * (lam - lamBar) ^ 2 *
            (sin v ^ 3 * cos v ^ 2 / (1 + γ * cos v ^ 2)) +
          (lam ^ 2 - lamBar ^ 2) * (1 - 1 / (lam ^ 2 * lamBar ^ 4)) * sin v ^ 3) +
          (2 * lamBar ^ 2 + 1 / lamBar ^ 4 - 3) * (sin v * (1 + γ * cos v ^ 2))) := by
    ext v; rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, spheroidEnergyIntegrand_def]
    dsimp [γ]; ring
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hv1, hv2]
  have hk := integral_sin_cube_cos_sq_div_gamma hγ
  have hk' : ∫ v in (0 : ℝ)..π, sin v ^ 3 * cos v ^ 2 / (1 + γ * cos v ^ 2) =
      (2 / 3 : ℝ) * spheroidGammaKernel γ := by linarith
  rw [hk', spheroidPsiMatrixIntegrand_def]; dsimp [γ]; field_simp [hΦ₀, hΦ]; ring

/-- Reduction of `spheroidTotalFreeEnergy` (Eq. (A.5)) to `spheroidPsiBar`
(Eq. (38d)), covering `γ < 0` (`artanh`/`log`), `γ > 0` (`arctan`), and `γ = 0` (`2/5`). -/
theorem spheroidTotalFreeEnergy_eq_PsiSpheroid {μ A₁ Φ₀ Φinf φ₀ lamStar : ℝ} (hμ : μ ≠ 0)
    (hA₁ : 0 < A₁) (hΦ₀ : 0 < Φ₀) (hΦinf : 0 < Φinf) (α : ℝ → ℝ) :
    2 * spheroidTotalFreeEnergy μ A₁ Φ₀ Φinf φ₀ lamStar α / (μ * inclusionVolume A₁ 1 Φ₀) =
      spheroidPsiBar Φ₀ Φinf φ₀ lamStar α := by
  have hInc : ∫ _X in inclusionRegion A₁ 1 Φ₀,
      (2 * (Φ₀ / φ₀) ^ (2 / 3 : ℝ) + (φ₀ / Φ₀) ^ (4 / 3 : ℝ) - 3) =
      inclusionVolume A₁ 1 Φ₀ * (2 * (Φ₀ / φ₀) ^ (2 / 3 : ℝ) + (φ₀ / Φ₀) ^ (4 / 3 : ℝ) - 3) := by
    rw [setIntegral_const, smul_eq_mul, volume_spheroidInclusionRegion hA₁ hΦ₀]
  have hMat : (∫ Λ in Ioi (1 : ℝ), ∫ v in (0 : ℝ)..π, ∫ _u in (0 : ℝ)..(2 * π),
      Λ ^ 2 * spheroidEnergyIntegrand Φinf (generalizedAspect Φ₀ Φinf Λ)
        (α Λ / Λ) (deriv α Λ) v) =
      ((4 * π / 3) * Φ₀) * ∫ Λ in Ioi (1 : ℝ), spheroidPsiMatrixIntegrand Φ₀ Φinf
        (generalizedAspect Φ₀ Φinf Λ) (α Λ / Λ) (deriv α Λ) Λ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun Λ hΛ ↦ ?_
    have hΦ_pos := generalizedAspect_pos_of_one_le hΦ₀ Φinf hΛ.le
    have hγ : -1 < gammaFormula (generalizedAspect Φ₀ Φinf Λ) Φinf := by
      rw [gammaFormula_def]
      linarith [show 0 < Φinf ^ 2 / generalizedAspect Φ₀ Φinf Λ ^ 2 by positivity]
    exact spheroidEnergyIntegrand_uv_integral hΦ₀.ne' hΦ_pos.ne' hγ
  rw [spheroidTotalFreeEnergy_def, spheroidPsiBar_def, hInc, hMat, inclusionVolume_def]
  have hpi : (4 * π / 3 : ℝ) ≠ 0 := by positivity
  field_simp [hμ, hA₁.ne', hΦ₀.ne', hpi]

end

end Papers.arxiv_2411_04948
