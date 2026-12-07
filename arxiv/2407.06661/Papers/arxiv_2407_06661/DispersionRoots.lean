module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Eric Bonnetier, Alessandro
   Duca, "Networks of sign-changing metamaterials: existence and spectral properties",
   arXiv:2407.06661 (v2), https://arxiv.org/abs/2407.06661. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Transcendental Dispersion Equations and Irrational-Length Separation

This module establishes the complex and real root analysis for the transcendental dispersion
equations arising in the spectral theory of sign-changing star and tadpole networks in
Ammari--Bonnetier--Duca (`arXiv:2407.06661v2`):

1. Off-axis complex dispersion root exclusion (`sinh_mul_sinh_ne_sin_mul_sin_of_ne_zero`,
   `eq_zero_or_eq_zero_of_cos_mul_sinh_sub_sin_mul_cosh_eq_zero`).
2. Existence and uniqueness of real roots of `tan u = γ tanh(σ u)` on `(n π, (n + 1) π)` for
   `n ≥ 1` (`existsUnique_Ioo_tan_eq_mul_tanh`, `tanTanhRoot`) and the supercritical/subcritical
   fundamental `(0, π)` dichotomy (`existsUnique_Ioo_zero_pi_tan_eq_mul_tanh`, `tanTanhZeroRoot`,
   `tan_ne_mul_tanh_of_mem_Ioo_zero_pi`).
3. Hyperbolic-product root existence for negative-eigenvalue branches
   (`exists_pos_tanh_mul_tanh_eq`).
4. Irrational-length trigonometric separation (`not_sin_eq_zero_and_sin_eq_zero_of_div_notMem_rat`
   and companions).

## Main declarations

* `Papers.arxiv_2407_06661.eq_zero_or_eq_zero_of_cos_mul_sinh_sub_sin_mul_cosh_eq_zero`
* `Papers.arxiv_2407_06661.existsUnique_Ioo_tan_eq_mul_tanh`
* `Papers.arxiv_2407_06661.tanTanhRoot`
* `Papers.arxiv_2407_06661.existsUnique_Ioo_zero_pi_tan_eq_mul_tanh`
* `Papers.arxiv_2407_06661.tanTanhZeroRoot`
* `Papers.arxiv_2407_06661.tan_ne_mul_tanh_of_mem_Ioo_zero_pi`
* `Papers.arxiv_2407_06661.exists_pos_tanh_mul_tanh_eq`
* `Papers.arxiv_2407_06661.not_sin_eq_zero_and_sin_eq_zero_of_div_notMem_rat`

## Source correspondence

* Section 5.1 (`\ref{disp_rel}`), Section 5.2 (`\ref{disp_relbis}`), Section 5.4, Section 6.2,
  and Section 7 (`\ref{spec_tad}`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_06661

open Set Filter TopologicalSpace
open scoped ComplexConjugate Topology

/-! ### Off-axis complex dispersion root exclusion -/

/-- For `s > 0` and nonzero real numbers `a ≠ 0`, `b ≠ 0`, the hyperbolic product
`sinh(2 s a) sinh(2 b)` never equals the trigonometric product `sin(2 a) sin(2 s b)`. -/
theorem sinh_mul_sinh_ne_sin_mul_sin_of_ne_zero {s a b : ℝ} (hs : 0 < s)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    Real.sinh (2 * s * a) * Real.sinh (2 * b) ≠ Real.sin (2 * a) * Real.sin (2 * s * b) := by
  have h2sa : 0 < |2 * s * a| := abs_pos.2 (mul_ne_zero (mul_ne_zero two_ne_zero hs.ne') ha)
  have h2b : 0 < |2 * b| := abs_pos.2 (mul_ne_zero two_ne_zero hb)
  have hsinh1 : |2 * s * a| < |Real.sinh (2 * s * a)| := by
    rw [Real.abs_sinh, Real.self_lt_sinh_iff]; exact h2sa
  have hsinh2 : |2 * b| < |Real.sinh (2 * b)| := by
    rw [Real.abs_sinh, Real.self_lt_sinh_iff]; exact h2b
  have hlt : |Real.sin (2 * a) * Real.sin (2 * s * b)| <
      |Real.sinh (2 * s * a) * Real.sinh (2 * b)| := by
    calc |Real.sin (2 * a) * Real.sin (2 * s * b)|
        = |Real.sin (2 * a)| * |Real.sin (2 * s * b)| := abs_mul _ _
      _ ≤ |2 * a| * |2 * s * b| :=
          mul_le_mul Real.abs_sin_le_abs Real.abs_sin_le_abs (abs_nonneg _) (abs_nonneg _)
      _ = |2 * s * a| * |2 * b| := by
          rw [← abs_mul, ← abs_mul]; exact congrArg abs (by ring)
      _ < |Real.sinh (2 * s * a)| * |Real.sinh (2 * b)| :=
          mul_lt_mul'' hsinh1 hsinh2 (abs_nonneg _) (abs_nonneg _)
      _ = |Real.sinh (2 * s * a) * Real.sinh (2 * b)| := (abs_mul _ _).symm
  intro heq; rw [heq] at hlt; exact lt_irrefl _ hlt

private lemma two_cos_mul_sin_sub (z₁ z₂ : ℂ) :
    2 * Complex.cos z₁ * Complex.sin z₂ = Complex.sin (z₁ + z₂) - Complex.sin (z₁ - z₂) := by
  rw [Complex.sin_add, Complex.sin_sub]; ring

private lemma two_cos_conj_mul_sin (z₁ z₂ : ℂ) :
    2 * Complex.cos z₂ * Complex.sin z₁ = Complex.sin (z₁ + z₂) + Complex.sin (z₁ - z₂) := by
  rw [Complex.sin_add, Complex.sin_sub]; ring

private lemma two_sinh_mul_cosh_add (w₁ w₂ : ℂ) :
    2 * Complex.sinh w₁ * Complex.cosh w₂ = Complex.sinh (w₁ + w₂) + Complex.sinh (w₁ - w₂) := by
  rw [Complex.sinh_add, Complex.sinh_sub]; ring

private lemma two_sinh_conj_mul_cosh (w₁ w₂ : ℂ) :
    2 * Complex.sinh w₂ * Complex.cosh w₁ = Complex.sinh (w₁ + w₂) - Complex.sinh (w₁ - w₂) := by
  rw [Complex.sinh_add, Complex.sinh_sub]; ring

/-- Every complex solution `z = a + b I` (`a, b ∈ ℝ`) of the dispersion equation
`cos z sinh(s z) - x sin z cosh(s z) = 0` with `s > 0` and `x ∈ ℝ` lies on the real or
imaginary axis (`a = 0 ∨ b = 0`). -/
theorem eq_zero_or_eq_zero_of_cos_mul_sinh_sub_sin_mul_cosh_eq_zero {s x a b : ℝ}
    (hs : 0 < s)
    (h : Complex.cos ((a : ℂ) + (b : ℂ) * Complex.I) *
        Complex.sinh ((s : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I)) -
      (x : ℂ) * Complex.sin ((a : ℂ) + (b : ℂ) * Complex.I) *
        Complex.cosh ((s : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I)) = 0) :
    a = 0 ∨ b = 0 := by
  by_contra hab; push Not at hab
  set z : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
  set w : ℂ := (s : ℂ) * z
  set U : ℂ := Complex.cos z * Complex.sinh w
  set V : ℂ := Complex.sin z * Complex.cosh w
  have hUV : U - (x : ℂ) * V = 0 := by simpa only [U, V, w, z, mul_assoc] using h
  have hconjUV : conj U - (x : ℂ) * conj V = 0 := by
    have hc := congrArg conj hUV
    simpa only [map_sub, map_mul, Complex.conj_ofReal, map_zero] using hc
  have hcross : U * conj V - conj U * V = 0 := by linear_combination conj V * hUV - V * hconjUV
  have hUconj : conj U = Complex.cos (conj z) * Complex.sinh (conj w) := by
    simp [U, Complex.cos_conj, Complex.sinh_conj]
  have hVconj : conj V = Complex.sin (conj z) * Complex.cosh (conj w) := by
    simp [V, Complex.sin_conj, Complex.cosh_conj]
  have hz_add : z + conj z = ((2 * a : ℝ) : ℂ) := by simp [z]; ring
  have hz_sub : z - conj z = ((2 * b : ℝ) : ℂ) * Complex.I := by simp [z]; ring
  have hw_add : w + conj w = ((2 * s * a : ℝ) : ℂ) := by simp [w, z]; ring
  have hw_sub : w - conj w = ((2 * s * b : ℝ) : ℂ) * Complex.I := by simp [w, z]; ring
  have hp1 : 2 * Complex.cos z * Complex.sin (conj z) =
      (Real.sin (2 * a) : ℂ) - (Real.sinh (2 * b) : ℂ) * Complex.I := by
    rw [two_cos_mul_sin_sub, hz_add, hz_sub, Complex.sin_mul_I, Complex.ofReal_sin,
      Complex.ofReal_sinh]
  have hp2 : 2 * Complex.cos (conj z) * Complex.sin z =
      (Real.sin (2 * a) : ℂ) + (Real.sinh (2 * b) : ℂ) * Complex.I := by
    rw [two_cos_conj_mul_sin, hz_add, hz_sub, Complex.sin_mul_I, Complex.ofReal_sin,
      Complex.ofReal_sinh]
  have hq1 : 2 * Complex.sinh w * Complex.cosh (conj w) =
      (Real.sinh (2 * s * a) : ℂ) + (Real.sin (2 * s * b) : ℂ) * Complex.I := by
    rw [two_sinh_mul_cosh_add, hw_add, hw_sub, Complex.sinh_mul_I, Complex.ofReal_sinh,
      Complex.ofReal_sin]
  have hq2 : 2 * Complex.sinh (conj w) * Complex.cosh w =
      (Real.sinh (2 * s * a) : ℂ) - (Real.sin (2 * s * b) : ℂ) * Complex.I := by
    rw [two_sinh_conj_mul_cosh, hw_add, hw_sub, Complex.sinh_mul_I, Complex.ofReal_sinh,
      Complex.ofReal_sin]
  have hfour : (4 : ℂ) * (U * conj V - conj U * V) =
      2 * Complex.I * (((Real.sin (2 * a) * Real.sin (2 * s * b) -
        Real.sinh (2 * s * a) * Real.sinh (2 * b)) : ℝ) : ℂ) := by
    have h4 : (4 : ℂ) * (U * conj V - conj U * V) =
        (2 * Complex.cos z * Complex.sin (conj z)) *
          (2 * Complex.sinh w * Complex.cosh (conj w)) -
        (2 * Complex.cos (conj z) * Complex.sin z) *
          (2 * Complex.sinh (conj w) * Complex.cosh w) := by
      rw [hUconj, hVconj]; simp only [U, V]; ring
    rw [h4, hp1, hq1, hp2, hq2]; push_cast; ring
  rw [hcross, mul_zero, eq_comm, mul_eq_zero] at hfour
  have hreal0 : (((Real.sin (2 * a) * Real.sin (2 * s * b) -
      Real.sinh (2 * s * a) * Real.sinh (2 * b)) : ℝ) : ℂ) = 0 :=
    hfour.resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  exact sinh_mul_sinh_ne_sin_mul_sin_of_ne_zero hs hab.1 hab.2
    (sub_eq_zero.1 (Complex.ofReal_eq_zero.1 hreal0)).symm

/-! ### Root existence and uniqueness for `tan u = γ * tanh(σ * u)` -/

private lemma tanh_pos_of_pos {y : ℝ} (hy : 0 < y) : 0 < Real.tanh y := by
  rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.2 hy) (Real.cosh_pos y)

private lemma tanh_lt_one (y : ℝ) : Real.tanh y < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos y)]
  nlinarith [Real.cosh_sq_sub_sinh_sq y, Real.cosh_pos y]

private lemma hasDerivAt_tanh (y : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh y ^ 2) y := by
  have hfun : Real.tanh = fun t ↦ Real.sinh t / Real.cosh t := funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  refine ((Real.hasDerivAt_sinh y).div (Real.hasDerivAt_cosh y)
    (Real.cosh_pos y).ne').congr_deriv ?_
  congr 1; linear_combination Real.cosh_sq_sub_sinh_sq y

private lemma cos_add_nat_mul_pi (x : ℝ) (n : ℕ) :
    Real.cos (x + (n : ℝ) * Real.pi) = (-1 : ℝ) ^ n * Real.cos x := by
  rw [Real.cos_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]; ring

private lemma sin_add_nat_mul_pi (x : ℝ) (n : ℕ) :
    Real.sin (x + (n : ℝ) * Real.pi) = (-1 : ℝ) ^ n * Real.sin x := by
  rw [Real.sin_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]; ring

private lemma tan_add_nat_mul_pi (x : ℝ) (n : ℕ) :
    Real.tan (x + (n : ℝ) * Real.pi) = Real.tan x := by
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, sin_add_nat_mul_pi, cos_add_nat_mul_pi,
    mul_div_mul_left _ _ (pow_ne_zero n (by norm_num))]

/-- Every point `u ∈ (n π, (n + 1/2) π)` has nonvanishing cosine and sine. -/
theorem cos_ne_zero_and_sin_ne_zero_of_mem_Ioo_add_half_pi {n : ℕ} {u : ℝ}
    (hu : u ∈ Ioo ((n : ℝ) * Real.pi) (((n : ℝ) + 1 / 2) * Real.pi)) :
    Real.cos u ≠ 0 ∧ Real.sin u ≠ 0 := by
  set v : ℝ := u - (n : ℝ) * Real.pi
  have hv0 : 0 < v := sub_pos.2 hu.1
  have hvpi2 : v < Real.pi / 2 := by simp only [v]; linarith [hu.2]
  have hu_eq : u = v + (n : ℝ) * Real.pi := by simp [v]
  have hpow : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [hu_eq, cos_add_nat_mul_pi, sin_add_nat_mul_pi]
  exact ⟨mul_ne_zero hpow (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hvpi2⟩).ne',
    mul_ne_zero hpow (Real.sin_pos_of_pos_of_lt_pi hv0 (by linarith [Real.pi_pos])).ne'⟩

/-- Every solution `u ∈ (n π, (n + 1) π)` of `tan u = γ tanh(σ u)` (`γ > 0`, `σ > 0`) lies in the
left half-interval `(n π, (n + 1/2) π)`. -/
theorem mem_Ioo_add_half_pi_of_tan_eq_mul_tanh {γ σ u : ℝ} (hγ : 0 < γ) (hσ : 0 < σ)
    {n : ℕ} (hu : u ∈ Ioo ((n : ℝ) * Real.pi) (((n + 1 : ℕ) : ℝ) * Real.pi))
    (heq : Real.tan u = γ * Real.tanh (σ * u)) :
    u ∈ Ioo ((n : ℝ) * Real.pi) (((n : ℝ) + 1 / 2) * Real.pi) := by
  refine ⟨hu.1, ?_⟩
  by_contra hge; push Not at hge
  have hu_pos : 0 < u := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg n) Real.pi_pos.le) hu.1
  have hrhs_pos : 0 < γ * Real.tanh (σ * u) :=
    mul_pos hγ (tanh_pos_of_pos (mul_pos hσ hu_pos))
  set v : ℝ := u - (n : ℝ) * Real.pi
  have hv_ge : Real.pi / 2 ≤ v := by simp only [v]; linarith
  have hv_lt : v < Real.pi := by have h2 := hu.2; push_cast at h2; simp only [v]; linarith
  have hu_eq : u = v + (n : ℝ) * Real.pi := by simp [v]
  have htan_nonpos : Real.tan u ≤ 0 := by
    rw [hu_eq, tan_add_nat_mul_pi, Real.tan_eq_sin_div_cos]
    rcases eq_or_lt_of_le hv_ge with hveq | hvgt
    · rw [← hveq, Real.cos_pi_div_two, div_zero]
    · have hsin : 0 < Real.sin v :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hv_lt
      have hcos : Real.cos v < 0 := by
        have hsub : Real.cos v = -Real.cos (Real.pi - v) := by rw [Real.cos_pi_sub]; ring
        rw [hsub, neg_lt_zero]; exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      exact (div_neg_of_pos_of_neg hsin hcos).le
  linarith

private lemma hasDerivAt_tan_sub_mul_tanh {γ σ : ℝ} {n : ℕ} {u : ℝ}
    (hu : u ∈ Ico ((n : ℝ) * Real.pi) (((n : ℝ) + 1 / 2) * Real.pi)) :
    HasDerivAt (fun t ↦ Real.tan t - γ * Real.tanh (σ * t))
      (1 / Real.cos u ^ 2 - γ * σ / Real.cosh (σ * u) ^ 2) u := by
  set v : ℝ := u - (n : ℝ) * Real.pi
  have hvpi2 : v < Real.pi / 2 := by simp only [v]; linarith [hu.2]
  have hcos_v : 0 < Real.cos v :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, sub_nonneg.2 hu.1], hvpi2⟩
  have hcos_u : Real.cos u ≠ 0 := by
    have hu_eq : u = v + (n : ℝ) * Real.pi := by simp [v]
    rw [hu_eq, cos_add_nat_mul_pi]
    exact mul_ne_zero (pow_ne_zero n (by norm_num)) hcos_v.ne'
  have hdtanh : HasDerivAt (fun t ↦ γ * Real.tanh (σ * t)) (γ * σ / Real.cosh (σ * u) ^ 2) u :=
    ((((hasDerivAt_tanh (σ * u)).comp u
      ((hasDerivAt_id u).const_mul σ)).const_mul γ).congr_deriv (by ring))
  exact (Real.hasDerivAt_tan hcos_u).sub hdtanh

private lemma strictMonoOn_deriv_tan_sub_mul_tanh {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (n : ℕ) :
    StrictMonoOn (fun u ↦ 1 / Real.cos u ^ 2 - γ * σ / Real.cosh (σ * u) ^ 2)
      (Ico ((n : ℝ) * Real.pi) (((n : ℝ) + 1 / 2) * Real.pi)) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  set v₁ : ℝ := u₁ - (n : ℝ) * Real.pi
  set v₂ : ℝ := u₂ - (n : ℝ) * Real.pi
  have hv₁_nn : 0 ≤ v₁ := sub_nonneg.2 hu₁.1
  have hv₂_lt : v₂ < Real.pi / 2 := by simp only [v₂]; linarith [hu₂.2]
  have hcos_v₂_pos : 0 < Real.cos v₂ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hv₂_lt⟩
  have hcos_lt : Real.cos v₂ < Real.cos v₁ :=
    Real.strictAntiOn_cos ⟨hv₁_nn, by linarith [Real.pi_pos]⟩
      ⟨by linarith, by linarith [Real.pi_pos]⟩ (sub_lt_sub_right hlt _)
  have hcos_sq_eq : ∀ u : ℝ, Real.cos u ^ 2 = Real.cos (u - (n : ℝ) * Real.pi) ^ 2 := fun u ↦ by
    conv_lhs => rw [show u = (u - (n : ℝ) * Real.pi) + (n : ℝ) * Real.pi by ring]
    rw [cos_add_nat_mul_pi, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; simp
  have hinv_cos : 1 / Real.cos u₁ ^ 2 < 1 / Real.cos u₂ ^ 2 := by
    rw [hcos_sq_eq u₁, hcos_sq_eq u₂]
    exact one_div_lt_one_div_of_lt (sq_pos_of_pos hcos_v₂_pos)
      (pow_lt_pow_left₀ hcos_lt hcos_v₂_pos.le two_ne_zero)
  have hu₁_nn : 0 ≤ u₁ := le_trans (mul_nonneg (Nat.cast_nonneg n) Real.pi_pos.le) hu₁.1
  have hcosh_lt : Real.cosh (σ * u₁) < Real.cosh (σ * u₂) := by
    rw [Real.cosh_lt_cosh, abs_of_nonneg (mul_nonneg hσ.le hu₁_nn),
      abs_of_pos (mul_pos hσ (lt_of_le_of_lt hu₁_nn hlt))]
    exact mul_lt_mul_of_pos_left hlt hσ
  have hdiv_cosh : γ * σ / Real.cosh (σ * u₂) ^ 2 < γ * σ / Real.cosh (σ * u₁) ^ 2 :=
    div_lt_div_of_pos_left (mul_pos hγ hσ) (sq_pos_of_pos (Real.cosh_pos _))
      (pow_lt_pow_left₀ hcosh_lt (Real.cosh_pos _).le two_ne_zero)
  linarith

private lemma lt_irrefl_of_tan_sub_mul_tanh_eq_zero {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ)
    (n : ℕ) {u₁ u₀ : ℝ} (hlt : u₁ < u₀)
    (hu₀ : u₀ ∈ Ioo ((n : ℝ) * Real.pi) (((n : ℝ) + 1 / 2) * Real.pi))
    (hu₁ : u₁ ∈ Ioo ((n : ℝ) * Real.pi) (((n : ℝ) + 1 / 2) * Real.pi))
    (hga : Real.tan ((n : ℝ) * Real.pi) - γ * Real.tanh (σ * ((n : ℝ) * Real.pi)) ≤ 0)
    (h0 : Real.tan u₀ = γ * Real.tanh (σ * u₀))
    (h1 : Real.tan u₁ = γ * Real.tanh (σ * u₁)) : False := by
  set g : ℝ → ℝ := fun t ↦ Real.tan t - γ * Real.tanh (σ * t)
  obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_hasDerivAt_eq_slope g _ hu₁.1
    (fun x hx ↦ (hasDerivAt_tan_sub_mul_tanh
      ⟨hx.1, lt_trans (lt_of_le_of_lt hx.2 hlt) hu₀.2⟩).continuousAt.continuousWithinAt)
    (fun x hx ↦ hasDerivAt_tan_sub_mul_tanh ⟨hx.1.le, lt_trans (lt_trans hx.2 hlt) hu₀.2⟩)
  obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := exists_hasDerivAt_eq_slope g _ hlt
    (fun x hx ↦ (hasDerivAt_tan_sub_mul_tanh ⟨le_trans hu₁.1.le hx.1,
      lt_of_le_of_lt hx.2 hu₀.2⟩).continuousAt.continuousWithinAt)
    (fun x hx ↦ hasDerivAt_tan_sub_mul_tanh ⟨le_trans hu₁.1.le hx.1.le, lt_trans hx.2 hu₀.2⟩)
  have hc₁_nonneg : 0 ≤ 1 / Real.cos c₁ ^ 2 - γ * σ / Real.cosh (σ * c₁) ^ 2 := by
    rw [hc₁_eq, show g u₁ = 0 from sub_eq_zero.2 h1, zero_sub]
    exact div_nonneg (neg_nonneg.2 hga) (sub_pos.2 hu₁.1).le
  have hc₂_zero : 1 / Real.cos c₂ ^ 2 - γ * σ / Real.cosh (σ * c₂) ^ 2 = 0 := by
    rw [hc₂_eq, show g u₀ = 0 from sub_eq_zero.2 h0,
      show g u₁ = 0 from sub_eq_zero.2 h1, sub_self, zero_div]
  have hmono := strictMonoOn_deriv_tan_sub_mul_tanh hγ hσ n
    ⟨hc₁_mem.1.le, lt_trans (lt_trans hc₁_mem.2 hlt) hu₀.2⟩
    ⟨le_trans hu₁.1.le hc₂_mem.1.le, lt_trans hc₂_mem.2 hu₀.2⟩
    (lt_trans hc₁_mem.2 hc₂_mem.1)
  linarith

private lemma eq_of_tan_sub_mul_tanh_eq_zero_Ioo_half {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ)
    (n : ℕ) {u₀ u₁ : ℝ}
    (hu₀ : u₀ ∈ Ioo ((n : ℝ) * Real.pi) (((n : ℝ) + 1 / 2) * Real.pi))
    (hu₁ : u₁ ∈ Ioo ((n : ℝ) * Real.pi) (((n : ℝ) + 1 / 2) * Real.pi))
    (hga : Real.tan ((n : ℝ) * Real.pi) - γ * Real.tanh (σ * ((n : ℝ) * Real.pi)) ≤ 0)
    (h0 : Real.tan u₀ = γ * Real.tanh (σ * u₀))
    (h1 : Real.tan u₁ = γ * Real.tanh (σ * u₁)) : u₁ = u₀ := by
  rcases lt_trichotomy u₁ u₀ with hlt | rfl | hgt
  · exact False.elim (lt_irrefl_of_tan_sub_mul_tanh_eq_zero hγ hσ n hlt hu₀ hu₁ hga h0 h1)
  · rfl
  · exact False.elim (lt_irrefl_of_tan_sub_mul_tanh_eq_zero hγ hσ n hgt hu₁ hu₀ hga h1 h0)

/-- For every `n ≥ 1`, `γ > 0`, and `σ > 0`, the dispersion equation `tan u = γ tanh(σ u)` admits
a unique root in `(n π, (n + 1) π)`. -/
theorem existsUnique_Ioo_tan_eq_mul_tanh {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃! u, u ∈ Ioo ((n : ℝ) * Real.pi) (((n + 1 : ℕ) : ℝ) * Real.pi) ∧
      Real.tan u = γ * Real.tanh (σ * u) := by
  set g : ℝ → ℝ := fun u ↦ Real.tan u - γ * Real.tanh (σ * u)
  set a : ℝ := (n : ℝ) * Real.pi
  have ha_pos : 0 < a := mul_pos (Nat.cast_pos.2 hn) Real.pi_pos
  have hga : g a < 0 := by
    simp only [g, a, Real.tan_eq_sin_div_cos, Real.sin_nat_mul_pi, zero_div, zero_sub, neg_lt_zero]
    exact mul_pos hγ (tanh_pos_of_pos (mul_pos hσ ha_pos))
  set uR : ℝ := a + Real.arctan (γ + 1)
  have huR_gt : a < uR := by
    simp only [uR]; linarith [Real.arctan_pos.2 (by positivity : 0 < γ + 1)]
  have huR_lt_half : uR < ((n : ℝ) + 1 / 2) * Real.pi := by
    simp only [uR, a]; linarith [Real.arctan_lt_pi_div_two (γ + 1)]
  have hguR : 0 < g uR := by
    have htan : Real.tan uR = γ + 1 := by
      rw [show uR = Real.arctan (γ + 1) + (n : ℝ) * Real.pi by simp [uR, a]; ring,
        tan_add_nat_mul_pi, Real.tan_arctan]
    have htanh : γ * Real.tanh (σ * uR) < γ := by
      have h1 := mul_lt_mul_of_pos_left (tanh_lt_one (σ * uR)) hγ; rwa [mul_one] at h1
    simp only [g]; linarith
  have hcont : ContinuousOn g (Icc a uR) := fun x hx ↦
    (hasDerivAt_tan_sub_mul_tanh
      ⟨hx.1, lt_of_le_of_lt hx.2 huR_lt_half⟩).continuousAt.continuousWithinAt
  obtain ⟨u₀, hu₀_mem, hu₀_zero⟩ := intermediate_value_Ioo huR_gt.le hcont ⟨hga, hguR⟩
  have hu₀_half : u₀ ∈ Ioo a (((n : ℝ) + 1 / 2) * Real.pi) :=
    ⟨hu₀_mem.1, lt_trans hu₀_mem.2 huR_lt_half⟩
  have hu₀_eq : Real.tan u₀ = γ * Real.tanh (σ * u₀) := sub_eq_zero.1 hu₀_zero
  refine ⟨u₀, ⟨⟨hu₀_mem.1, by push_cast; linarith [Real.pi_pos, hu₀_half.2]⟩, hu₀_eq⟩, ?_⟩
  rintro u₁ ⟨hu₁_mem, hu₁_eq⟩
  exact eq_of_tan_sub_mul_tanh_eq_zero_Ioo_half hγ hσ n hu₀_half
    (mem_Ioo_add_half_pi_of_tan_eq_mul_tanh hγ hσ hu₁_mem hu₁_eq) hga.le hu₀_eq hu₁_eq

/-- The unique root in `(n π, (n + 1) π)` of `tan u = γ tanh(σ u)` for `n ≥ 1`, `γ > 0`,
`σ > 0`. -/
def tanTanhRoot {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) {n : ℕ} (hn : 1 ≤ n) : ℝ :=
  (existsUnique_Ioo_tan_eq_mul_tanh hγ hσ hn).choose

theorem tanTanhRoot_mem_Ioo {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) {n : ℕ} (hn : 1 ≤ n) :
    tanTanhRoot hγ hσ hn ∈ Ioo ((n : ℝ) * Real.pi) (((n + 1 : ℕ) : ℝ) * Real.pi) :=
  (existsUnique_Ioo_tan_eq_mul_tanh hγ hσ hn).choose_spec.1.1

theorem tan_tanTanhRoot {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) {n : ℕ} (hn : 1 ≤ n) :
    Real.tan (tanTanhRoot hγ hσ hn) = γ * Real.tanh (σ * tanTanhRoot hγ hσ hn) :=
  (existsUnique_Ioo_tan_eq_mul_tanh hγ hσ hn).choose_spec.1.2

theorem tanTanhRoot_mem_Ioo_half {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) {n : ℕ} (hn : 1 ≤ n) :
    tanTanhRoot hγ hσ hn ∈ Ioo ((n : ℝ) * Real.pi) (((n : ℝ) + 1 / 2) * Real.pi) :=
  mem_Ioo_add_half_pi_of_tan_eq_mul_tanh hγ hσ (tanTanhRoot_mem_Ioo hγ hσ hn)
    (tan_tanTanhRoot hγ hσ hn)

theorem tanTanhRoot_unique {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) {n : ℕ} (hn : 1 ≤ n)
    {u : ℝ} (hu : u ∈ Ioo ((n : ℝ) * Real.pi) (((n + 1 : ℕ) : ℝ) * Real.pi))
    (heq : Real.tan u = γ * Real.tanh (σ * u)) :
    u = tanTanhRoot hγ hσ hn :=
  (existsUnique_Ioo_tan_eq_mul_tanh hγ hσ hn).choose_spec.2 u ⟨hu, heq⟩

theorem cos_tanTanhRoot_ne_zero {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) {n : ℕ} (hn : 1 ≤ n) :
    Real.cos (tanTanhRoot hγ hσ hn) ≠ 0 :=
  (cos_ne_zero_and_sin_ne_zero_of_mem_Ioo_add_half_pi (tanTanhRoot_mem_Ioo_half hγ hσ hn)).1

theorem sin_tanTanhRoot_ne_zero {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) {n : ℕ} (hn : 1 ≤ n) :
    Real.sin (tanTanhRoot hγ hσ hn) ≠ 0 :=
  (cos_ne_zero_and_sin_ne_zero_of_mem_Ioo_add_half_pi (tanTanhRoot_mem_Ioo_half hγ hσ hn)).2

/-- In the supercritical regime `1 < γ σ` (`γ > 0`, `σ > 0`), the dispersion equation
`tan u = γ tanh(σ u)` admits a unique root in `(0, π)`, which lies in `(0, π / 2)`. -/
theorem existsUnique_Ioo_zero_pi_tan_eq_mul_tanh {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ)
    (hγσ : 1 < γ * σ) :
    ∃! u, u ∈ Ioo 0 Real.pi ∧ Real.tan u = γ * Real.tanh (σ * u) := by
  set g : ℝ → ℝ := fun u ↦ Real.tan u - γ * Real.tanh (σ * u)
  set g' : ℝ → ℝ := fun u ↦ 1 / Real.cos u ^ 2 - γ * σ / Real.cosh (σ * u) ^ 2
  have hg0 : g 0 = 0 := by simp [g]
  have hg'0 : g' 0 < 0 := by
    simp only [g', Real.cos_zero, mul_zero, Real.cosh_zero, one_pow, div_one]; linarith
  have hg'_cont : ContinuousAt g' 0 :=
    (continuousAt_const.div ((Real.continuous_cos.pow 2).continuousAt) (by simp)).sub
      (continuousAt_const.div
        (((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).pow 2).continuousAt)
        (by simp))
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.1 hg'_cont (-(g' 0) / 2) (by linarith)
  set uR : ℝ := Real.arctan (γ + 1)
  have huR_pos : 0 < uR := Real.arctan_pos.2 (by positivity)
  have huR_lt_half : uR < Real.pi / 2 := Real.arctan_lt_pi_div_two (γ + 1)
  have hguR : 0 < g uR := by
    have htan : Real.tan uR = γ + 1 := Real.tan_arctan (γ + 1)
    have htanh : γ * Real.tanh (σ * uR) < γ := by
      have h1 := mul_lt_mul_of_pos_left (tanh_lt_one (σ * uR)) hγ; rwa [mul_one] at h1
    simp only [g]; linarith
  set uL : ℝ := min (δ / 2) (uR / 2)
  have huL_pos : 0 < uL := lt_min (half_pos hδ) (half_pos huR_pos)
  have huL_lt_uR : uL < uR := lt_of_le_of_lt (min_le_right _ _) (half_lt_self huR_pos)
  have huL_lt_δ : uL < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hderiv0 : ∀ x ∈ Ico (0 : ℝ) (Real.pi / 2), HasDerivAt g (g' x) x := fun x hx ↦
    hasDerivAt_tan_sub_mul_tanh (n := 0)
      (by simp only [Nat.cast_zero, zero_mul, zero_add]; exact ⟨hx.1, by linarith [hx.2]⟩)
  have hguL : g uL < 0 := by
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' huL_pos
      (fun x hx ↦ (hderiv0 x ⟨hx.1, lt_trans (lt_of_le_of_lt hx.2 huL_lt_uR)
        huR_lt_half⟩).continuousAt.continuousWithinAt)
      (fun x hx ↦ hderiv0 x ⟨hx.1.le, lt_trans (lt_trans hx.2 huL_lt_uR) huR_lt_half⟩)
    have hc_dist : dist c 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hc_mem.1]; exact lt_trans hc_mem.2 huL_lt_δ
    have hgc_neg : g' c < 0 := by have hb := abs_lt.1 (hδ_lt hc_dist); linarith
    have hslope : g uL = g' c * uL := by
      rw [hc_eq, hg0, sub_zero, sub_zero, div_mul_cancel₀ _ huL_pos.ne']
    rw [hslope]; exact mul_neg_of_neg_of_pos hgc_neg huL_pos
  have hcont : ContinuousOn g (Icc uL uR) := fun x hx ↦
    (hderiv0 x ⟨le_trans huL_pos.le hx.1, lt_of_le_of_lt hx.2 huR_lt_half⟩).continuousAt
      |>.continuousWithinAt
  obtain ⟨u₀, hu₀_mem, hu₀_zero⟩ := intermediate_value_Ioo huL_lt_uR.le hcont ⟨hguL, hguR⟩
  have hu₀_half : u₀ ∈ Ioo ((0 : ℕ) * Real.pi) (((0 : ℕ) + 1 / 2 : ℝ) * Real.pi) := by
    simp only [Nat.cast_zero, zero_mul, zero_add]
    exact ⟨lt_trans huL_pos hu₀_mem.1, by linarith [lt_trans hu₀_mem.2 huR_lt_half]⟩
  have hu₀_eq : Real.tan u₀ = γ * Real.tanh (σ * u₀) := sub_eq_zero.1 hu₀_zero
  refine ⟨u₀, ⟨⟨lt_trans huL_pos hu₀_mem.1, by
    linarith [Real.pi_pos, lt_trans hu₀_mem.2 huR_lt_half]⟩, hu₀_eq⟩, ?_⟩
  rintro u₁ ⟨hu₁_mem, hu₁_eq⟩
  exact eq_of_tan_sub_mul_tanh_eq_zero_Ioo_half hγ hσ 0 hu₀_half
    (mem_Ioo_add_half_pi_of_tan_eq_mul_tanh hγ hσ (by simpa using hu₁_mem) hu₁_eq)
    (by simp) hu₀_eq hu₁_eq

/-- The unique fundamental root in `(0, π)` of `tan u = γ tanh(σ u)` when `1 < γ σ` (`γ > 0`,
`σ > 0`). -/
def tanTanhZeroRoot {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (hγσ : 1 < γ * σ) : ℝ :=
  (existsUnique_Ioo_zero_pi_tan_eq_mul_tanh hγ hσ hγσ).choose

theorem tanTanhZeroRoot_mem_Ioo {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (hγσ : 1 < γ * σ) :
    tanTanhZeroRoot hγ hσ hγσ ∈ Ioo 0 Real.pi :=
  (existsUnique_Ioo_zero_pi_tan_eq_mul_tanh hγ hσ hγσ).choose_spec.1.1

theorem tan_tanTanhZeroRoot {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (hγσ : 1 < γ * σ) :
    Real.tan (tanTanhZeroRoot hγ hσ hγσ) = γ * Real.tanh (σ * tanTanhZeroRoot hγ hσ hγσ) :=
  (existsUnique_Ioo_zero_pi_tan_eq_mul_tanh hγ hσ hγσ).choose_spec.1.2

theorem tanTanhZeroRoot_mem_Ioo_half {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (hγσ : 1 < γ * σ) :
    tanTanhZeroRoot hγ hσ hγσ ∈ Ioo 0 (Real.pi / 2) := by
  have hm := mem_Ioo_add_half_pi_of_tan_eq_mul_tanh hγ hσ (n := 0)
    (by simpa using tanTanhZeroRoot_mem_Ioo hγ hσ hγσ) (tan_tanTanhZeroRoot hγ hσ hγσ)
  exact ⟨by simpa using hm.1, by linarith [hm.2]⟩

theorem tanTanhZeroRoot_unique {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (hγσ : 1 < γ * σ)
    {u : ℝ} (hu : u ∈ Ioo 0 Real.pi) (heq : Real.tan u = γ * Real.tanh (σ * u)) :
    u = tanTanhZeroRoot hγ hσ hγσ :=
  (existsUnique_Ioo_zero_pi_tan_eq_mul_tanh hγ hσ hγσ).choose_spec.2 u ⟨hu, heq⟩

/-- In the subcritical or critical regime `γ σ ≤ 1` (`γ > 0`, `σ > 0`), the dispersion equation
`tan u = γ tanh(σ u)` has no solution in `(0, π)`. -/
theorem tan_ne_mul_tanh_of_mem_Ioo_zero_pi {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ)
    (hγσ : γ * σ ≤ 1) {u : ℝ} (hu : u ∈ Ioo 0 Real.pi) :
    Real.tan u ≠ γ * Real.tanh (σ * u) := by
  intro heq
  have hm := mem_Ioo_add_half_pi_of_tan_eq_mul_tanh hγ hσ (n := 0) (by simpa using hu) heq
  have hu_half : u ∈ Ioo 0 (Real.pi / 2) := ⟨by simpa using hm.1, by linarith [hm.2]⟩
  set g : ℝ → ℝ := fun t ↦ Real.tan t - γ * Real.tanh (σ * t)
  set g' : ℝ → ℝ := fun t ↦ 1 / Real.cos t ^ 2 - γ * σ / Real.cosh (σ * t) ^ 2
  have hderiv0 : ∀ x ∈ Ico (0 : ℝ) (Real.pi / 2), HasDerivAt g (g' x) x := fun x hx ↦
    hasDerivAt_tan_sub_mul_tanh (n := 0)
      (by simp only [Nat.cast_zero, zero_mul, zero_add]; exact ⟨hx.1, by linarith [hx.2]⟩)
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hu_half.1
    (fun x hx ↦ (hderiv0 x ⟨hx.1, lt_of_le_of_lt hx.2 hu_half.2⟩).continuousAt.continuousWithinAt)
    (fun x hx ↦ hderiv0 x ⟨hx.1.le, lt_trans hx.2 hu_half.2⟩)
  have hgc_zero : g' c = 0 := by
    rw [hc_eq, show g u = 0 from sub_eq_zero.2 heq, show g 0 = 0 by simp [g], sub_self, zero_div]
  have hg'0_nonneg : 0 ≤ g' 0 := by
    simp only [g', Real.cos_zero, mul_zero, Real.cosh_zero, one_pow, div_one]; linarith
  have hmono := strictMonoOn_deriv_tan_sub_mul_tanh hγ hσ 0 (by simp [Real.pi_pos])
    (by simp only [Nat.cast_zero, zero_mul, zero_add]
        exact ⟨hc_mem.1.le, by linarith [hc_mem.2, hu_half.2]⟩) hc_mem.1
  change g' 0 < g' c at hmono
  linarith

private lemma tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have hfun : Real.tanh = fun y : ℝ ↦ (1 - Real.exp (-(2 * y))) / (1 + Real.exp (-(2 * y))) := by
    ext y
    have h2 : Real.exp (-(2 * y)) = Real.exp (-y) * Real.exp (-y) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 : Real.exp y * Real.exp (-y) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hnum : (Real.exp y - Real.exp (-y)) / 2 =
        (Real.exp y / 2) * (1 - Real.exp (-(2 * y))) := by
      calc (Real.exp y - Real.exp (-y)) / 2
          = (Real.exp y - (Real.exp y * Real.exp (-y)) * Real.exp (-y)) / 2 := by rw [h1, one_mul]
        _ = (Real.exp y / 2) * (1 - Real.exp (-(2 * y))) := by rw [h2]; ring
    have hden : (Real.exp y + Real.exp (-y)) / 2 =
        (Real.exp y / 2) * (1 + Real.exp (-(2 * y))) := by
      calc (Real.exp y + Real.exp (-y)) / 2
          = (Real.exp y + (Real.exp y * Real.exp (-y)) * Real.exp (-y)) / 2 := by rw [h1, one_mul]
        _ = (Real.exp y / 2) * (1 + Real.exp (-(2 * y))) := by rw [h2]; ring
    have hpos : Real.exp y / 2 ≠ 0 := by positivity
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, hnum, hden,
      mul_div_mul_left _ _ hpos]
  rw [hfun]
  have hexp0 : Tendsto (fun y : ℝ ↦ Real.exp (-(2 * y))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop two_pos))
  have hlim0 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp0).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add hexp0) (by norm_num)
  simpa [Pi.div_def] using hlim0

/-- For any `a > 0`, `b > 0`, and `c ∈ (0, 1)`, there exists `κ > 0` solving
`tanh(κ a) * tanh(κ b) = c`. -/
theorem exists_pos_tanh_mul_tanh_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ κ > 0, Real.tanh (κ * a) * Real.tanh (κ * b) = c := by
  set f : ℝ → ℝ := fun κ ↦ Real.tanh (κ * a) * Real.tanh (κ * b)
  have hlim : Tendsto f atTop (𝓝 1) := by
    simpa [f] using (tendsto_tanh_atTop.comp (tendsto_id.atTop_mul_const ha)).mul
      (tendsto_tanh_atTop.comp (tendsto_id.atTop_mul_const hb))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (hlim.eventually (Ioi_mem_nhds hc1))
  set R : ℝ := max K 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  have hfR : c < f R := hK R (le_max_left K 1)
  have hf0 : f 0 < c := by simp [f, hc0]
  have hcont_tanh : Continuous Real.tanh :=
    continuous_iff_continuousAt.2 fun y ↦ (hasDerivAt_tanh y).continuousAt
  have hcont : ContinuousOn f (Icc 0 R) :=
    ((hcont_tanh.comp (continuous_id.mul continuous_const)).mul
      (hcont_tanh.comp (continuous_id.mul continuous_const))).continuousOn
  obtain ⟨κ, hκ_mem, hκ_eq⟩ := intermediate_value_Ioo hR_pos.le hcont ⟨hf0, hfR⟩
  exact ⟨κ, hκ_mem.1, hκ_eq⟩

/-! ### Irrational-length trigonometric separation -/

private lemma not_mul_eq_ratCast_mul_pi {L₁ L₂ ω : ℝ}
    (hirr : L₁ / L₂ ∉ Set.range ((↑) : ℚ → ℝ)) (hω : ω ≠ 0) (q₁ q₂ : ℚ)
    (hq₁ : ω * L₁ = (q₁ : ℝ) * Real.pi) (hq₂ : ω * L₂ = (q₂ : ℝ) * Real.pi) : False := by
  apply hirr; refine ⟨q₁ / q₂, ?_⟩
  rw [Rat.cast_div, eq_comm, ← mul_div_mul_left L₁ L₂ hω, hq₁, hq₂,
    mul_div_mul_right _ _ Real.pi_ne_zero]

/-- If `L₁ / L₂ ∉ ℚ` and `ω ≠ 0`, then `sin(ω L₁)` and `sin(ω L₂)` cannot both vanish. -/
theorem not_sin_eq_zero_and_sin_eq_zero_of_div_notMem_rat {L₁ L₂ ω : ℝ}
    (hirr : L₁ / L₂ ∉ Set.range ((↑) : ℚ → ℝ)) (hω : ω ≠ 0) :
    ¬ (Real.sin (ω * L₁) = 0 ∧ Real.sin (ω * L₂) = 0) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨k₁, hk₁⟩ := Real.sin_eq_zero_iff.1 h₁; obtain ⟨k₂, hk₂⟩ := Real.sin_eq_zero_iff.1 h₂
  exact not_mul_eq_ratCast_mul_pi hirr hω k₁ k₂ (by exact_mod_cast hk₁.symm)
    (by exact_mod_cast hk₂.symm)

/-- If `L₁ / L₂ ∉ ℚ` and `ω ≠ 0`, then `cos(ω L₁)` and `cos(ω L₂)` cannot both vanish. -/
theorem not_cos_eq_zero_and_cos_eq_zero_of_div_notMem_rat {L₁ L₂ ω : ℝ}
    (hirr : L₁ / L₂ ∉ Set.range ((↑) : ℚ → ℝ)) (hω : ω ≠ 0) :
    ¬ (Real.cos (ω * L₁) = 0 ∧ Real.cos (ω * L₂) = 0) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨k₁, hk₁⟩ := Real.cos_eq_zero_iff.1 h₁; obtain ⟨k₂, hk₂⟩ := Real.cos_eq_zero_iff.1 h₂
  exact not_mul_eq_ratCast_mul_pi hirr hω ((2 * k₁ + 1 : ℚ) / 2) ((2 * k₂ + 1 : ℚ) / 2)
    (by rw [hk₁]; push_cast; ring) (by rw [hk₂]; push_cast; ring)

/-- If `L₁ / L₂ ∉ ℚ` and `ω ≠ 0`, then `cos(ω L₁)` and `sin(ω L₂)` cannot both vanish. -/
theorem not_cos_eq_zero_and_sin_eq_zero_of_div_notMem_rat {L₁ L₂ ω : ℝ}
    (hirr : L₁ / L₂ ∉ Set.range ((↑) : ℚ → ℝ)) (hω : ω ≠ 0) :
    ¬ (Real.cos (ω * L₁) = 0 ∧ Real.sin (ω * L₂) = 0) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨k₁, hk₁⟩ := Real.cos_eq_zero_iff.1 h₁; obtain ⟨k₂, hk₂⟩ := Real.sin_eq_zero_iff.1 h₂
  exact not_mul_eq_ratCast_mul_pi hirr hω ((2 * k₁ + 1 : ℚ) / 2) k₂
    (by rw [hk₁]; push_cast; ring) (by exact_mod_cast hk₂.symm)

/-- If `L₁ / L₂ ∉ ℚ` and `ω ≠ 0`, then `sin(ω L₁)` and `cos(ω L₂)` cannot both vanish. -/
theorem not_sin_eq_zero_and_cos_eq_zero_of_div_notMem_rat {L₁ L₂ ω : ℝ}
    (hirr : L₁ / L₂ ∉ Set.range ((↑) : ℚ → ℝ)) (hω : ω ≠ 0) :
    ¬ (Real.sin (ω * L₁) = 0 ∧ Real.cos (ω * L₂) = 0) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨k₁, hk₁⟩ := Real.sin_eq_zero_iff.1 h₁; obtain ⟨k₂, hk₂⟩ := Real.cos_eq_zero_iff.1 h₂
  exact not_mul_eq_ratCast_mul_pi hirr hω k₁ ((2 * k₂ + 1 : ℚ) / 2)
    (by exact_mod_cast hk₁.symm) (by rw [hk₂]; push_cast; ring)

/-- If `L₁ / L₂ ∉ ℚ` and `ω ≠ 0`, then `cos(ω (L₁ / 2))` and `sin(ω L₂)` cannot both vanish. -/
theorem not_cos_mul_half_eq_zero_and_sin_eq_zero_of_div_notMem_rat {L₁ L₂ ω : ℝ}
    (hirr : L₁ / L₂ ∉ Set.range ((↑) : ℚ → ℝ)) (hω : ω ≠ 0) :
    ¬ (Real.cos (ω * (L₁ / 2)) = 0 ∧ Real.sin (ω * L₂) = 0) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨k₁, hk₁⟩ := Real.cos_eq_zero_iff.1 h₁; obtain ⟨k₂, hk₂⟩ := Real.sin_eq_zero_iff.1 h₂
  exact not_mul_eq_ratCast_mul_pi hirr hω (2 * k₁ + 1) k₂
    (by push_cast; linarith) (by exact_mod_cast hk₂.symm)

end Papers.arxiv_2407_06661
