module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shirong Chen, Yi C. Huang, Jian-Yang Zhang,
   "On a pointwise inequality for even Legendre polynomials in high dimensional spheres",
   arXiv:2410.20209v1, https://arxiv.org/abs/2410.20209v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerPositivity

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Trigonometric Bounds and Complex Imaginary-Power Estimates

Establishes the two-dimensional trigonometric evaluation of normalized spherical Gegenbauer
polynomials, the odd-multiple sine and double-angle cosine inequalities on the unit circle, the
planar complex imaginary-part power-difference inequality on $[-1, 1]^2$, and the resulting
real-part difference-integrand upper bounds used in the proof of the spectral-gap inequality for
even spherical Legendre polynomials.

## Main declarations

* `Polynomial.eval_sphericalGegenbauerPoly_two_dim_cos`: evaluates
  `Polynomial.sphericalGegenbauerPoly ℝ 2 ℓ` at `Real.cos Θ` to `Real.cos (ℓ * Θ)`.
* `Real.abs_sin_nat_mul_le`, `Real.abs_sin_odd_mul_le`, `Real.sin_odd_mul_le_of_mem_Icc`:
  inductive subadditivity bound `|sin (n * θ)| ≤ n * |sin θ|` and its odd-multiple specializations
  on `ℝ` and `[0, π]`, together with sharpness witness `Real.not_sin_odd_mul_le_forall` off
  `[0, π]`.
* `Real.cos_two_mul_sub_cos_two_mul_succ`, `Real.one_sub_cos_two_mul`,
  `Real.cos_two_mul_sub_le_iff_sin_odd_mul_le`, `Real.cos_two_mul_sub_cos_two_mul_succ_le`:
  sum-to-product identity, `[0, π]` equivalence with the odd-multiple sine bound, and unconditional
  even-multiple cosine difference inequality.
* `Real.cos_two_mul_sub_le_iff_sin_sq_sub_le`, `Real.sin_sq_succ_mul_sub_sin_sq_mul_le`:
  double-angle reformulation and squared-sine difference bound
  `sin ((ℓ + 1) * θ) ^ 2 - sin (ℓ * θ) ^ 2 ≤ (2 * ℓ + 1) * sin θ ^ 2`.
* `Complex.im_pow_succ_sq_sub_im_pow_sq_le`: polar-scaling inequality
  `((x + i s √(1 - x²)) ^ (ℓ + 1)).im ^ 2 - ((x + i s √(1 - x²)) ^ ℓ).im ^ 2 ≤
  (2 * ℓ + 1) * s ^ 2 * (1 - x ^ 2)` for `1 ≤ ℓ` and `x, s ∈ [-1, 1]`, accompanied by domain
  sharpness `Complex.not_im_pow_succ_sq_sub_im_pow_sq_le_of_unbounded_s` and constant sharpness
  `Complex.le_three_of_im_sq_sub_im_sq_le`.
* `Complex.re_sq_eq_normSq_sub_two_mul_im_sq`,
  `Complex.re_pow_two_mul_sub_pow_two_mul_succ_le_refined`,
  `Complex.re_pow_two_mul_sub_pow_two_mul_succ_le`: real-part square identity and refined /
  simplified upper bounds on `Re ((x + i s √(1 - x²)) ^ (2 * ℓ) -
  (x + i s √(1 - x²)) ^ (2 * (ℓ + 1)))`.

## Source correspondence

* `main.tex` (`arXiv:2410.20209v1`, Section 2, lines 114–169):
  - Two-dimensional cosine specialization (line 115):
    `Polynomial.eval_sphericalGegenbauerPoly_two_dim_cos`.
  - Unit-circle cosine inequality `\label{unit case}`, sum-to-product equivalence, and inductive
    sine bound (lines 117–124): `Real.cos_two_mul_sub_cos_two_mul_succ`,
    `Real.one_sub_cos_two_mul`, `Real.cos_two_mul_sub_le_iff_sin_odd_mul_le`,
    `Real.abs_sin_nat_mul_le`, `Real.abs_sin_odd_mul_le`, `Real.sin_odd_mul_le_of_mem_Icc`,
    `Real.cos_two_mul_sub_cos_two_mul_succ_le`.
  - Double-angle equivalence and `\label{unit case'}` (lines 132–135):
    `Real.cos_two_mul_sub_le_iff_sin_sq_sub_le`, `Real.sin_sq_succ_mul_sub_sin_sq_mul_le`.
  - Planar imaginary-part power-difference bound `\label{genlized version of unit case}`
    (lines 137–158): `Complex.im_pow_succ_sq_sub_im_pow_sq_le`.
  - Complex square real-part identity and difference-integrand bounds (lines 163–169):
    `Complex.re_sq_eq_normSq_sub_two_mul_im_sq`,
    `Complex.re_pow_two_mul_sub_pow_two_mul_succ_le_refined`,
    `Complex.re_pow_two_mul_sub_pow_two_mul_succ_le`.
-/

@[expose] public section

namespace Papers.arxiv_2410_20209

namespace Polynomial

/-- In ambient dimension `2`, the normalized spherical Gegenbauer polynomial of degree `ℓ`
evaluates at `Real.cos Θ` to `Real.cos (ℓ * Θ)`. -/
@[simp, grind =]
theorem eval_sphericalGegenbauerPoly_two_dim_cos (ℓ : ℕ) (Θ : ℝ) :
    (_root_.Polynomial.sphericalGegenbauerPoly ℝ 2 ℓ).eval (Real.cos Θ) =
      Real.cos ((ℓ : ℝ) * Θ) := by
  rw [_root_.Polynomial.sphericalGegenbauerPoly_two_dim_eq_chebyshevT,
    _root_.Polynomial.Chebyshev.T_real_cos, Int.cast_natCast]

end Polynomial

namespace Real

/-- For every `n : ℕ` and `θ : ℝ`, `|sin (n * θ)| ≤ n * |sin θ|`. -/
theorem abs_sin_nat_mul_le (n : ℕ) (θ : ℝ) :
    |Real.sin ((n : ℝ) * θ)| ≤ (n : ℝ) * |Real.sin θ| := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.sin_add]
    calc
      |Real.sin ((k : ℝ) * θ) * Real.cos θ + Real.cos ((k : ℝ) * θ) * Real.sin θ|
        ≤ |Real.sin ((k : ℝ) * θ) * Real.cos θ| +
            |Real.cos ((k : ℝ) * θ) * Real.sin θ| := abs_add_le _ _
      _ = |Real.sin ((k : ℝ) * θ)| * |Real.cos θ| +
            |Real.cos ((k : ℝ) * θ)| * |Real.sin θ| := by rw [abs_mul, abs_mul]
      _ ≤ ((k : ℝ) * |Real.sin θ|) * 1 + 1 * |Real.sin θ| := by
        gcongr
        · exact Real.abs_cos_le_one θ
        · exact Real.abs_cos_le_one ((k : ℝ) * θ)
      _ = ((k : ℝ) + 1) * |Real.sin θ| := by ring

/-- Odd-multiple sine modulus bound: `|sin ((2 * ℓ + 1) * θ)| ≤ (2 * ℓ + 1) * |sin θ|` for all
`ℓ : ℕ` and `θ : ℝ`. -/
theorem abs_sin_odd_mul_le (ℓ : ℕ) (θ : ℝ) :
    |Real.sin ((2 * (ℓ : ℝ) + 1) * θ)| ≤ (2 * (ℓ : ℝ) + 1) * |Real.sin θ| := by
  simpa [Nat.cast_add, Nat.cast_mul] using abs_sin_nat_mul_le (2 * ℓ + 1) θ

/-- On `[0, π]`, where `sin Θ ≥ 0`, the odd-multiple sine satisfies
`sin ((2 * ℓ + 1) * Θ) ≤ (2 * ℓ + 1) * sin Θ`. -/
theorem sin_odd_mul_le_of_mem_Icc (ℓ : ℕ) {Θ : ℝ} (hΘ : Θ ∈ Set.Icc (0 : ℝ) Real.pi) :
    Real.sin ((2 * (ℓ : ℝ) + 1) * Θ) ≤ (2 * (ℓ : ℝ) + 1) * Real.sin Θ := by
  have hsin : 0 ≤ Real.sin Θ := Real.sin_nonneg_of_mem_Icc hΘ
  exact (le_abs_self _).trans ((abs_sin_odd_mul_le ℓ Θ).trans_eq (by rw [abs_of_nonneg hsin]))

/-- Sum-to-product identity `cos (2 * ℓ * Θ) - cos (2 * (ℓ + 1) * Θ) =
2 * sin ((2 * ℓ + 1) * Θ) * sin Θ`. -/
theorem cos_two_mul_sub_cos_two_mul_succ (ℓ : ℕ) (Θ : ℝ) :
    Real.cos (2 * (ℓ : ℝ) * Θ) - Real.cos (2 * ((ℓ : ℝ) + 1) * Θ) =
      2 * Real.sin ((2 * (ℓ : ℝ) + 1) * Θ) * Real.sin Θ := by
  rw [Real.cos_sub_cos,
    show (2 * (ℓ : ℝ) * Θ + 2 * ((ℓ : ℝ) + 1) * Θ) / 2 = (2 * (ℓ : ℝ) + 1) * Θ by ring,
    show (2 * (ℓ : ℝ) * Θ - 2 * ((ℓ : ℝ) + 1) * Θ) / 2 = -Θ by ring,
    Real.sin_neg]
  ring

/-- Double-angle identity `1 - cos (2 * Θ) = 2 * sin Θ ^ 2`. -/
theorem one_sub_cos_two_mul (Θ : ℝ) : 1 - Real.cos (2 * Θ) = 2 * Real.sin Θ ^ 2 := by
  linear_combination -2 * Real.sin_sq_add_cos_sq Θ - Real.cos_two_mul Θ

/-- For `Θ ∈ [0, π]`, the adjacent even-cosine bound
`cos (2 * ℓ * Θ) - cos (2 * (ℓ + 1) * Θ) ≤ (2 * ℓ + 1) * (1 - cos (2 * Θ))` is equivalent to
`sin ((2 * ℓ + 1) * Θ) ≤ (2 * ℓ + 1) * sin Θ`. -/
theorem cos_two_mul_sub_le_iff_sin_odd_mul_le (ℓ : ℕ) {Θ : ℝ}
    (hΘ : Θ ∈ Set.Icc (0 : ℝ) Real.pi) :
    Real.cos (2 * (ℓ : ℝ) * Θ) - Real.cos (2 * ((ℓ : ℝ) + 1) * Θ) ≤
        (2 * (ℓ : ℝ) + 1) * (1 - Real.cos (2 * Θ)) ↔
      Real.sin ((2 * (ℓ : ℝ) + 1) * Θ) ≤ (2 * (ℓ : ℝ) + 1) * Real.sin Θ := by
  rw [cos_two_mul_sub_cos_two_mul_succ, one_sub_cos_two_mul]
  rcases eq_or_lt_of_le hΘ.1 with rfl | hpos
  · simp
  · rcases eq_or_lt_of_le hΘ.2 with rfl | hlt
    · have hodd : Real.sin ((2 * (ℓ : ℝ) + 1) * Real.pi) = 0 := by
        rw [show (2 * (ℓ : ℝ) + 1) * Real.pi = ((2 * ℓ + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring]
        exact Real.sin_nat_mul_pi (2 * ℓ + 1)
      simp [hodd]
    · have hsin : 0 < Real.sin Θ := Real.sin_pos_of_pos_of_lt_pi hpos hlt
      rw [show 2 * Real.sin ((2 * (ℓ : ℝ) + 1) * Θ) * Real.sin Θ =
          Real.sin ((2 * (ℓ : ℝ) + 1) * Θ) * (2 * Real.sin Θ) by ring,
        show (2 * (ℓ : ℝ) + 1) * (2 * Real.sin Θ ^ 2) =
          ((2 * (ℓ : ℝ) + 1) * Real.sin Θ) * (2 * Real.sin Θ) by ring]
      exact mul_le_mul_iff_left₀ (by positivity)

/-- Unconditional adjacent even-cosine inequality:
`cos (2 * ℓ * Θ) - cos (2 * (ℓ + 1) * Θ) ≤ (2 * ℓ + 1) * (1 - cos (2 * Θ))` for all `ℓ : ℕ` and
`Θ : ℝ`. -/
theorem cos_two_mul_sub_cos_two_mul_succ_le (ℓ : ℕ) (Θ : ℝ) :
    Real.cos (2 * (ℓ : ℝ) * Θ) - Real.cos (2 * ((ℓ : ℝ) + 1) * Θ) ≤
      (2 * (ℓ : ℝ) + 1) * (1 - Real.cos (2 * Θ)) := by
  rw [cos_two_mul_sub_cos_two_mul_succ, one_sub_cos_two_mul]
  calc
    2 * Real.sin ((2 * (ℓ : ℝ) + 1) * Θ) * Real.sin Θ
      ≤ |2 * Real.sin ((2 * (ℓ : ℝ) + 1) * Θ) * Real.sin Θ| := le_abs_self _
    _ = 2 * |Real.sin ((2 * (ℓ : ℝ) + 1) * Θ)| * |Real.sin Θ| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    _ ≤ 2 * ((2 * (ℓ : ℝ) + 1) * |Real.sin Θ|) * |Real.sin Θ| := by
      gcongr; exact abs_sin_odd_mul_le ℓ Θ
    _ = (2 * (ℓ : ℝ) + 1) * (2 * |Real.sin Θ| ^ 2) := by ring
    _ = (2 * (ℓ : ℝ) + 1) * (2 * Real.sin Θ ^ 2) := by rw [sq_abs]

/-- Double-angle equivalence between the adjacent even-cosine bound and the squared-sine difference
bound `sin ((ℓ + 1) * θ) ^ 2 - sin (ℓ * θ) ^ 2 ≤ (2 * ℓ + 1) * sin θ ^ 2`. -/
theorem cos_two_mul_sub_le_iff_sin_sq_sub_le (ℓ : ℕ) (θ : ℝ) :
    Real.cos (2 * (ℓ : ℝ) * θ) - Real.cos (2 * ((ℓ : ℝ) + 1) * θ) ≤
        (2 * (ℓ : ℝ) + 1) * (1 - Real.cos (2 * θ)) ↔
      Real.sin (((ℓ : ℝ) + 1) * θ) ^ 2 - Real.sin ((ℓ : ℝ) * θ) ^ 2 ≤
        (2 * (ℓ : ℝ) + 1) * Real.sin θ ^ 2 := by
  have h1 := one_sub_cos_two_mul ((ℓ : ℝ) * θ)
  have h2 := one_sub_cos_two_mul (((ℓ : ℝ) + 1) * θ)
  rw [show 2 * ((ℓ : ℝ) * θ) = 2 * (ℓ : ℝ) * θ by ring] at h1
  rw [show 2 * (((ℓ : ℝ) + 1) * θ) = 2 * ((ℓ : ℝ) + 1) * θ by ring] at h2
  rw [show Real.cos (2 * (ℓ : ℝ) * θ) - Real.cos (2 * ((ℓ : ℝ) + 1) * θ) =
      2 * (Real.sin (((ℓ : ℝ) + 1) * θ) ^ 2 - Real.sin ((ℓ : ℝ) * θ) ^ 2) by
        linear_combination h2 - h1,
    one_sub_cos_two_mul θ,
    show (2 * (ℓ : ℝ) + 1) * (2 * Real.sin θ ^ 2) =
      2 * ((2 * (ℓ : ℝ) + 1) * Real.sin θ ^ 2) by ring]
  exact mul_le_mul_iff_right₀ two_pos

/-- Squared-sine difference inequality
`sin ((ℓ + 1) * θ) ^ 2 - sin (ℓ * θ) ^ 2 ≤ (2 * ℓ + 1) * sin θ ^ 2` for all `ℓ : ℕ` and `θ : ℝ`. -/
theorem sin_sq_succ_mul_sub_sin_sq_mul_le (ℓ : ℕ) (θ : ℝ) :
    Real.sin (((ℓ : ℝ) + 1) * θ) ^ 2 - Real.sin ((ℓ : ℝ) * θ) ^ 2 ≤
      (2 * (ℓ : ℝ) + 1) * Real.sin θ ^ 2 :=
  (cos_two_mul_sub_le_iff_sin_sq_sub_le ℓ θ).mp (cos_two_mul_sub_cos_two_mul_succ_le ℓ θ)

/-- Sharpness of the interval hypothesis `Θ ∈ [0, π]` in `Real.sin_odd_mul_le_of_mem_Icc`: at
`ℓ = 1` and `Θ = -π / 6`, `sin (3 * Θ) = -1 > -3 / 2 = 3 * sin Θ`. -/
theorem not_sin_odd_mul_le_forall :
    ¬ ∀ (ℓ : ℕ) (Θ : ℝ), Real.sin ((2 * (ℓ : ℝ) + 1) * Θ) ≤ (2 * (ℓ : ℝ) + 1) * Real.sin Θ := by
  intro h
  have h1 := h 1 (-Real.pi / 6)
  rw [show (2 * ((1 : ℕ) : ℝ) + 1) * (-Real.pi / 6) = -(Real.pi / 2) by push_cast; ring,
    show (-Real.pi / 6 : ℝ) = -(Real.pi / 6) by ring,
    Real.sin_neg, Real.sin_neg, Real.sin_pi_div_two, Real.sin_pi_div_six] at h1
  norm_num at h1

end Real

namespace Complex

private lemma im_pow_eq_norm_pow_mul_sin_arg (z : ℂ) (n : ℕ) :
    (z ^ n).im = ‖z‖ ^ n * Real.sin ((n : ℝ) * z.arg) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z, mul_pow, ← Complex.exp_nat_mul]
  rw [show (n : ℂ) * ((z.arg : ℂ) * Complex.I) = (((n : ℝ) * z.arg : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]

private lemma normSq_planar_point {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (s : ℝ) :
    Complex.normSq ((x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)) =
      x ^ 2 + s ^ 2 * (1 - x ^ 2) := by
  have h1x : 0 ≤ 1 - x ^ 2 := by
    nlinarith [hx.1, hx.2]
  have hre : ((x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)).re = x := by simp
  have him : ((x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)).im =
      s * Real.sqrt (1 - x ^ 2) := by simp
  rw [Complex.normSq_apply, hre, him]
  calc
    x * x + s * Real.sqrt (1 - x ^ 2) * (s * Real.sqrt (1 - x ^ 2))
      = x ^ 2 + s ^ 2 * Real.sqrt (1 - x ^ 2) ^ 2 := by ring
    _ = x ^ 2 + s ^ 2 * (1 - x ^ 2) := by rw [Real.sq_sqrt h1x]

/-- For `1 ≤ ℓ` and `x, s ∈ [-1, 1]`, the imaginary parts of adjacent powers of
`x + i s √(1 - x²)` satisfy
`((x + i s √(1 - x²)) ^ (ℓ + 1)).im ^ 2 - ((x + i s √(1 - x²)) ^ ℓ).im ^ 2 ≤
(2 * ℓ + 1) * s ^ 2 * (1 - x ^ 2)`. -/
theorem im_pow_succ_sq_sub_im_pow_sq_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x s : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (((x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)) ^ (ℓ + 1)).im ^ 2 -
      (((x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)) ^ ℓ).im ^ 2 ≤
      (2 * (ℓ : ℝ) + 1) * s ^ 2 * (1 - x ^ 2) := by
  set z : ℂ := (x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
  have hnorm_sq : ‖z‖ ^ 2 ≤ 1 := by
    rw [Complex.sq_norm, normSq_planar_point hx s]
    nlinarith
  have hρ : ‖z‖ ≤ 1 := by
    nlinarith [norm_nonneg z]
  have hpow : 2 * ℓ = 2 * (ℓ - 1) + 2 := by omega
  have him_sq : z.im ^ 2 = s ^ 2 * (1 - x ^ 2) := by
    have him : z.im = s * Real.sqrt (1 - x ^ 2) := by simp [z]
    rw [him, mul_pow, Real.sq_sqrt h1x]
  calc
    (z ^ (ℓ + 1)).im ^ 2 - (z ^ ℓ).im ^ 2
      = (‖z‖ ^ (ℓ + 1) * Real.sin (((ℓ + 1 : ℕ) : ℝ) * z.arg)) ^ 2 -
          (‖z‖ ^ ℓ * Real.sin ((ℓ : ℝ) * z.arg)) ^ 2 := by
        rw [im_pow_eq_norm_pow_mul_sin_arg, im_pow_eq_norm_pow_mul_sin_arg]
    _ = ‖z‖ ^ (2 * ℓ) * ‖z‖ ^ 2 * Real.sin (((ℓ : ℝ) + 1) * z.arg) ^ 2 -
          ‖z‖ ^ (2 * ℓ) * Real.sin ((ℓ : ℝ) * z.arg) ^ 2 := by
        rw [Nat.cast_add, Nat.cast_one, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
          show (ℓ + 1) * 2 = 2 * ℓ + 2 by ring, pow_add, mul_comm ℓ 2]
    _ ≤ ‖z‖ ^ (2 * ℓ) * 1 * Real.sin (((ℓ : ℝ) + 1) * z.arg) ^ 2 -
          ‖z‖ ^ (2 * ℓ) * Real.sin ((ℓ : ℝ) * z.arg) ^ 2 := by
        gcongr
    _ = ‖z‖ ^ (2 * ℓ) *
          (Real.sin (((ℓ : ℝ) + 1) * z.arg) ^ 2 - Real.sin ((ℓ : ℝ) * z.arg) ^ 2) := by ring
    _ ≤ ‖z‖ ^ (2 * ℓ) * ((2 * (ℓ : ℝ) + 1) * Real.sin z.arg ^ 2) := by
        gcongr
        exact Real.sin_sq_succ_mul_sub_sin_sq_mul_le ℓ z.arg
    _ = ‖z‖ ^ (2 * (ℓ - 1)) * ((2 * (ℓ : ℝ) + 1) * (‖z‖ * Real.sin z.arg) ^ 2) := by
        rw [hpow, pow_add]; ring
    _ = ‖z‖ ^ (2 * (ℓ - 1)) * ((2 * (ℓ : ℝ) + 1) * s ^ 2 * (1 - x ^ 2)) := by
        rw [Complex.norm_mul_sin_arg, him_sq, mul_assoc]
    _ ≤ 1 * ((2 * (ℓ : ℝ) + 1) * s ^ 2 * (1 - x ^ 2)) := by
        gcongr
        exact pow_le_one₀ (norm_nonneg z) hρ
    _ = (2 * (ℓ : ℝ) + 1) * s ^ 2 * (1 - x ^ 2) := one_mul _

/-- Real part of a complex square: `(z ^ 2).re = Complex.normSq z - 2 * z.im ^ 2`. -/
theorem re_sq_eq_normSq_sub_two_mul_im_sq (z : ℂ) :
    (z ^ 2).re = Complex.normSq z - 2 * z.im ^ 2 := by
  rw [sq, Complex.mul_re, Complex.normSq_apply]
  ring

/-- Refined upper bound on the real part of the even-power difference integrand
`Re ((x + i s √(1 - x²)) ^ (2 * ℓ) - (x + i s √(1 - x²)) ^ (2 * (ℓ + 1)))` for `1 ≤ ℓ` and
`x, s ∈ [-1, 1]`. -/
theorem re_pow_two_mul_sub_pow_two_mul_succ_le_refined {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x s : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (((x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)) ^ (2 * ℓ) -
      ((x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)) ^ (2 * (ℓ + 1))).re ≤
      (4 * (ℓ : ℝ) + 2) * s ^ 2 * (1 - x ^ 2) +
        (x ^ 2 + s ^ 2 * (1 - x ^ 2)) ^ ℓ * (1 - x ^ 2 - s ^ 2 * (1 - x ^ 2)) := by
  set z : ℂ := (x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)
  have him_le := im_pow_succ_sq_sub_im_pow_sq_le hℓ hx hs
  have hre : (z ^ (2 * ℓ) - z ^ (2 * (ℓ + 1))).re =
      2 * ((z ^ (ℓ + 1)).im ^ 2 - (z ^ ℓ).im ^ 2) +
        (Complex.normSq (z ^ ℓ) - Complex.normSq (z ^ (ℓ + 1))) := by
    rw [Complex.sub_re, show z ^ (2 * ℓ) = (z ^ ℓ) ^ 2 by rw [mul_comm, pow_mul],
      show z ^ (2 * (ℓ + 1)) = (z ^ (ℓ + 1)) ^ 2 by rw [mul_comm, pow_mul],
      re_sq_eq_normSq_sub_two_mul_im_sq, re_sq_eq_normSq_sub_two_mul_im_sq]
    ring
  have hnsq : Complex.normSq (z ^ ℓ) - Complex.normSq (z ^ (ℓ + 1)) =
      (x ^ 2 + s ^ 2 * (1 - x ^ 2)) ^ ℓ * (1 - x ^ 2 - s ^ 2 * (1 - x ^ 2)) := by
    rw [map_pow, map_pow, normSq_planar_point hx s, pow_succ]
    ring
  rw [hre, hnsq]
  linarith

/-- Simplified polynomial-in-`(x, s)` upper bound on the real part of the even-power difference
integrand `Re ((x + i s √(1 - x²)) ^ (2 * ℓ) - (x + i s √(1 - x²)) ^ (2 * (ℓ + 1)))` for `1 ≤ ℓ`
and `x, s ∈ [-1, 1]`. -/
theorem re_pow_two_mul_sub_pow_two_mul_succ_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x s : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (((x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)) ^ (2 * ℓ) -
      ((x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)) ^ (2 * (ℓ + 1))).re ≤
      (4 * (ℓ : ℝ) + 2) * s ^ 2 * (1 - x ^ 2) + (1 - x ^ 2) * (1 - s ^ 2) := by
  have href := re_pow_two_mul_sub_pow_two_mul_succ_le_refined hℓ hx hs
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have h1s : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hbase_nonneg : 0 ≤ x ^ 2 + s ^ 2 * (1 - x ^ 2) := by positivity
  have hbase_le : x ^ 2 + s ^ 2 * (1 - x ^ 2) ≤ 1 := by nlinarith
  have hpow_le : (x ^ 2 + s ^ 2 * (1 - x ^ 2)) ^ ℓ ≤ 1 := pow_le_one₀ hbase_nonneg hbase_le
  have hrem : (x ^ 2 + s ^ 2 * (1 - x ^ 2)) ^ ℓ * (1 - x ^ 2 - s ^ 2 * (1 - x ^ 2)) ≤
      (1 - x ^ 2) * (1 - s ^ 2) := by
    rw [show 1 - x ^ 2 - s ^ 2 * (1 - x ^ 2) = (1 - x ^ 2) * (1 - s ^ 2) by ring]
    calc
      (x ^ 2 + s ^ 2 * (1 - x ^ 2)) ^ ℓ * ((1 - x ^ 2) * (1 - s ^ 2))
        ≤ 1 * ((1 - x ^ 2) * (1 - s ^ 2)) := by gcongr
      _ = (1 - x ^ 2) * (1 - s ^ 2) := one_mul _
  linarith

/-- Domain sharpness of `s ∈ [-1, 1]` in `Complex.im_pow_succ_sq_sub_im_pow_sq_le`: at `ℓ = 3`,
`x = 1 / 2 ∈ [-1, 1]`, and `s = 2`, the inequality fails (`1209 / 16 > 21`). -/
theorem not_im_pow_succ_sq_sub_im_pow_sq_le_of_unbounded_s :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ∃ x ∈ Set.Icc (-1 : ℝ) 1, ∃ s : ℝ,
      ¬ (((x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)) ^ (ℓ + 1)).im ^ 2 -
          (((x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)) ^ ℓ).im ^ 2 ≤
          (2 * (ℓ : ℝ) + 1) * s ^ 2 * (1 - x ^ 2) := by
  refine ⟨3, by decide, 1 / 2, ⟨by norm_num, by norm_num⟩, 2, ?_⟩
  set y : ℝ := Real.sqrt (1 - (1 / 2 : ℝ) ^ 2)
  have hy2 : y ^ 2 = 3 / 4 := by
    dsimp [y]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  set z : ℂ := ((1 / 2 : ℝ) : ℂ) + Complex.I * ((2 : ℝ) : ℂ) * (y : ℂ)
  have hz3 : (z ^ 3).im = -(9 / 2) * y := by
    simp only [z, pow_succ, pow_zero, one_mul, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linear_combination -8 * y * hy2
  have hz4 : (z ^ 4).im = -11 * y := by
    simp only [z, pow_succ, pow_zero, one_mul, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linear_combination -16 * y * hy2
  change ¬ (z ^ 4).im ^ 2 - (z ^ 3).im ^ 2 ≤
      (2 * ((3 : ℕ) : ℝ) + 1) * (2 : ℝ) ^ 2 * (1 - (1 / 2 : ℝ) ^ 2)
  rw [hz3, hz4]
  intro hle
  have hval : (-(11 * y)) ^ 2 - (-(9 / 2) * y) ^ 2 = 1209 / 16 := by
    linear_combination (403 / 4) * hy2
  rw [show -11 * y = -(11 * y) by ring, hval] at hle
  norm_num at hle

/-- Constant sharpness of `2 * ℓ + 1` in `Complex.im_pow_succ_sq_sub_im_pow_sq_le` at `ℓ = 1`:
any constant `c` bounding the difference by `c * s ^ 2 * (1 - x ^ 2)` across `x, s ∈ [-1, 1]`
must satisfy `3 ≤ c`. -/
theorem le_three_of_im_sq_sub_im_sq_le {c : ℝ}
    (hc : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      (((x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)) ^ 2).im ^ 2 -
        (((x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)) ^ 1).im ^ 2 ≤
        c * s ^ 2 * (1 - x ^ 2)) :
    3 ≤ c := by
  by_contra hlt
  push Not at hlt
  set u : ℝ := max (1 / 2) ((c + 5) / 8)
  have hu_ge : 1 / 2 ≤ u := le_max_left _ _
  have hu_lt : u < 1 := max_lt (by norm_num) (by linarith)
  have hu_gt : c < 4 * u - 1 := by
    rcases le_max_iff.mp (le_rfl : u ≤ max (1 / 2) ((c + 5) / 8)) with h | h
    · have hc_le : (c + 5) / 8 ≤ u := le_max_right _ _
      linarith
    · have hc_eq : u = (c + 5) / 8 := le_antisymm h (le_max_right _ _)
      linarith
  set x : ℝ := Real.sqrt u
  have hx_sq : x ^ 2 = u := Real.sq_sqrt (by linarith)
  have hx_mem : x ∈ Set.Icc (-1 : ℝ) 1 := by
    refine ⟨by linarith [Real.sqrt_nonneg u], ?_⟩
    exact Real.sqrt_le_one.mpr hu_lt.le
  have hinst := hc x hx_mem 1 ⟨by norm_num, by norm_num⟩
  set y : ℝ := Real.sqrt (1 - x ^ 2)
  have hy_sq : y ^ 2 = 1 - u := by
    dsimp [y]
    rw [Real.sq_sqrt (by linarith), hx_sq]
  have him2 : (((x : ℂ) + Complex.I * ((1 : ℝ) : ℂ) * (y : ℂ)) ^ 2).im = 2 * x * y := by
    simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him1 : (((x : ℂ) + Complex.I * ((1 : ℝ) : ℂ) * (y : ℂ)) ^ 1).im = y := by
    simp
  change (((x : ℂ) + Complex.I * ((1 : ℝ) : ℂ) * (y : ℂ)) ^ 2).im ^ 2 -
      (((x : ℂ) + Complex.I * ((1 : ℝ) : ℂ) * (y : ℂ)) ^ 1).im ^ 2 ≤
      c * (1 : ℝ) ^ 2 * (1 - x ^ 2) at hinst
  rw [him2, him1, hx_sq] at hinst
  have hlhs : (2 * x * y) ^ 2 - y ^ 2 = (4 * u - 1) * (1 - u) := by
    calc
      (2 * x * y) ^ 2 - y ^ 2 = (4 * x ^ 2 - 1) * y ^ 2 := by ring
      _ = (4 * u - 1) * (1 - u) := by rw [hx_sq, hy_sq]
  rw [hlhs] at hinst
  nlinarith

end Complex

end Papers.arxiv_2410_20209
