module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ergun Akleman, Somyung (David) Oh,
   Youyou Wang, Bekir Tevfik Akgun, Jianer Chen, "Projective Holder-Minkowski Colors:
   A Generalized Set of Commutative & Associative Operations with Inverse Elements for
   Representing and Manipulating Colors", arXiv:2402.10934, https://arxiv.org/abs/2402.10934.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10934.AlgebrasApplications

import Mathlib.Tactic.Positivity

/-!
# Compiled Counterexamples for `README.md#formalization-notes`

Formalizes compiling counterexamples on genuine `HMColor ℝ`, `HMColor ℂ`, `Real.rpow`,
`Complex.cpow`, and `hpRealFinset` carriers for the statements in Akleman et al.
(`arXiv:2402.10934`) that require additional domain, normalization, or branch-cut hypotheses.

## Main declarations

- `Papers.arxiv_2402_10934.erratum_rpft_exp_factor`: counterexample to `subsec_RPFT` periodic
  factor extraction past the principal branch cut (`p = 2`, `x₀ = x₁ = 1`, `ω * t = π`).
- `Papers.arxiv_2402_10934.erratum_classical_zero_display`: counterexample to the Section 9.3
  unexponentiated `p → 0` display `x₀ * x₁` (`x₀ = x₁ = 2`, true limit `√(2 * 2) = 2 ≠ 4`).
- `Papers.arxiv_2402_10934.erratum_themMink0_unnormalized`: counterexample to `themMink0` Remark 1
  when `a₀ + a₁ ≠ 1` (`a₀ = a₁ = x₀ = x₁ = 1`).
- `Papers.arxiv_2402_10934.erratum_them1_complex_neg_ray`: counterexample to weak averaging on
  `HMColor ℂ` for same-ray negative colors under principal `Complex.cpow` (`p = 2`, `x₀ = -1`,
  `x₁ = -2`).
- `Papers.arxiv_2402_10934.erratum_lemma1_neg_gamma`: counterexample to qualitative
  proportionality of power functions for negative exponents (`γ = -1`).
- `Papers.arxiv_2402_10934.erratum_them3_neg_scale`: counterexample to scale invariance for
  negative scales (`a = -1`, `p = 2`).
- `Papers.arxiv_2402_10934.erratum_them5_complex_id`: counterexample to `(0, 0)` acting as an
  unconditional identity on `HMColor ℂ` under principal `Complex.cpow` (`p = 2`, `v = (-1, 1)`).
- `Papers.arxiv_2402_10934.erratum_them6_non_int_inv`: counterexample to `hmInv` for
  non-integer `p` under principal `Complex.cpow` (`p = 1/2`, `n = 0`, `v = (1, 1)`).
- `Papers.arxiv_2402_10934.erratum_them6_neg_int_singularity`: singularity of `hmInv` at
  negative integers (`p = -1`, `0 ^ (-1)` inner sum with `1 / p < 0` and norm blow-up `→ +∞`).
- `Papers.arxiv_2402_10934.erratum_them2_complex_assoc_lt_one`: counterexample to associativity
  on `HMColor ℂ` points under principal `Complex.cpow` for `0 < p < 1` (`p = 2/3`).
- `Papers.arxiv_2402_10934.erratum_filter_atBot_den`: counterexample showing Section 12.1's
  `p → -∞` denominator `max(w)` differs from the true limit `min(w * c) / min(w)` (`w = ![1, 2]`,
  `c = ![1, 1]`).
- `Papers.arxiv_2402_10934.erratum_them01_endpoint_unattainable`,
  `Papers.arxiv_2402_10934.erratum_them01_endpoint_real_complex`,
  `Papers.arxiv_2402_10934.erratum_them01_base_forces_zero`: unattainability of `x₁` when
  `a₀ ≠ 0, x₀ ≠ x₁` in `them01`.
-/

public section

namespace Papers.arxiv_2402_10934

open Filter Topology

/-- Counterexample to periodic factor extraction past the principal branch cut under
`Complex.cpow`: at `p = 2`, `x₀ = x₁ = 1`, `ω = π`, `t = 1`, `exp(i * π) = -1` does not factor out
of `hpComplex 2`. -/
theorem erratum_rpft_exp_factor :
    hpComplex 2
      ⟨(1 : ℂ) * Complex.exp (Complex.I * (Real.pi : ℂ) * (1 : ℝ)), 1⟩
      ⟨(1 : ℂ) * Complex.exp (Complex.I * (Real.pi : ℂ) * (1 : ℝ)), 1⟩ ≠
      ⟨(hpComplex 2 ⟨(1 : ℂ), 1⟩ ⟨(1 : ℂ), 1⟩).x *
          Complex.exp (Complex.I * (Real.pi : ℂ) * (1 : ℝ)),
       (hpComplex 2 ⟨(1 : ℂ), 1⟩ ⟨(1 : ℂ), 1⟩).a⟩ := by
  intro h
  have hx := congrArg HMColor.x h
  have hexp : Complex.exp (Complex.I * (Real.pi : ℂ) * ((1 : ℝ) : ℂ)) = -1 := by
    rw [Complex.ofReal_one, mul_one, mul_comm, Complex.exp_pi_mul_I]
  have h2 : ((2 : ℝ) : ℂ) = (2 : ℕ) := by norm_num
  have hhalf : (((2 : ℝ) : ℂ)⁻¹) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  simp only [hpComplex_x, hexp] at hx
  have hpow1 : (1 * (-1 : ℂ)) ^ ((2 : ℝ) : ℂ) + (1 * (-1 : ℂ)) ^ ((2 : ℝ) : ℂ) =
      ((2 : ℝ) : ℂ) := by
    rw [h2, Complex.cpow_natCast]; norm_num
  have hpow2 : (1 : ℂ) ^ ((2 : ℝ) : ℂ) + (1 : ℂ) ^ ((2 : ℝ) : ℂ) = ((2 : ℝ) : ℂ) := by
    rw [h2, Complex.cpow_natCast]; norm_num
  rw [hpow1, hpow2, hhalf] at hx
  have hs2 : ((2 : ℝ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cpow (by norm_num), Real.sqrt_eq_rpow]
  rw [hs2] at hx
  have hre := congrArg Complex.re hx
  simp only [Complex.ofReal_re, mul_neg, mul_one, Complex.neg_re] at hre
  have hpos : 0 < Real.sqrt 2 := by positivity
  linarith

/-- Counterexample to the unexponentiated `p → 0` product display: for `a₀ = a₁ = 1` and
`x₀ = x₁ = 2`, `C(H_p)` converges to `√(2 * 2) = 2 ≠ 4 = 2 * 2`. -/
theorem erratum_classical_zero_display :
    ¬ Tendsto (fun p : ℝ ↦ (hpReal p ⟨1 * 2, 1⟩ ⟨1 * 2, 1⟩).proj) (𝓝[≠] 0) (𝓝 (2 * 2)) := by
  intro h
  have h0 := tendsto_proj_hpReal_zero (a₀ := 1) (a₁ := 1) (x₀ := 2) (x₁ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq := tendsto_nhds_unique h0 h
  have hsqrt : Real.sqrt (2 * 2) = 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  linarith

/-- Counterexample to unnormalized `p → 0` weighted sum limit: for `a₀ = a₁ = x₀ = x₁ = 1`
(`a₀ + a₁ = 2 ≠ 1`), `(a₀ x₀^p + a₁ x₁^p)^(1/p) = 2^(1/p)` does not converge to `1` as
`p → 0`. -/
theorem erratum_themMink0_unnormalized :
    ¬ Tendsto (fun p : ℝ ↦ ((1 : ℝ) * (1 : ℝ) ^ p + 1 * 1 ^ p) ^ (1 / p)) (𝓝[≠] 0)
        (𝓝 ((1 : ℝ) ^ ((1 : ℝ) / (1 + 1)) * 1 ^ ((1 : ℝ) / (1 + 1)))) := by
  intro h
  have hlim_eq : (1 : ℝ) ^ ((1 : ℝ) / (1 + 1)) * 1 ^ ((1 : ℝ) / (1 + 1)) = 1 := by norm_num
  rw [hlim_eq] at h
  have hball := (Metric.tendsto_nhdsWithin_nhds.mp h) (1 / 2) (by norm_num)
  rcases hball with ⟨δ, hδ, hmem⟩
  let p : ℝ := min (δ / 2) (1 / 2)
  have hp_pos : 0 < p := lt_min (half_pos hδ) (by norm_num)
  have hp_ne : p ≠ 0 := hp_pos.ne'
  have hp_lt : dist p 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hp_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hp_le1 : p ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  have hdist := hmem hp_ne hp_lt
  have hval : ((1 : ℝ) * (1 : ℝ) ^ p + 1 * 1 ^ p) ^ (1 / p) = (2 : ℝ) ^ (1 / p) := by
    norm_num
  have htwo : (2 : ℝ) ≤ (2 : ℝ) ^ (1 / p) := by
    have h1p : (1 : ℝ) ≤ 1 / p := (one_le_div hp_pos).mpr hp_le1
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ (1 / p) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1p
  rw [hval, Real.dist_eq, abs_of_nonneg (by linarith)] at hdist
  linarith

/-- Counterexample to weak averaging on `HMColor ℂ` under principal `Complex.cpow`: for `p = 2`,
`a₀ = a₁ = 1`, `x₀ = -1`, `x₁ = -2`, the ratios `a₁ / a₀ = 1` and `x₁ / x₀ = 2 ≥ 1` are positive
reals, yet `(C(H₂((-1, 1), (-2, 1))) / x₀).re = -√(5/2) < 1`. -/
theorem erratum_them1_complex_neg_ray :
    let a₀ : ℂ := 1; let a₁ : ℂ := 1; let x₀ : ℂ := -1; let x₁ : ℂ := -2
    isPosReal (a₁ / a₀) ∧ isPosReal (x₁ / x₀) ∧ 1 ≤ (x₁ / x₀).re ∧
      ((hpComplex 2 ⟨a₀ * x₀, a₀⟩ ⟨a₁ * x₁, a₁⟩).proj / x₀).re < 1 := by
  dsimp only
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, ?_⟩
  rw [HMColor.proj_mk, hpComplex_x, hpComplex_a]
  have h2 : ((2 : ℝ) : ℂ) = (2 : ℕ) := by norm_num
  have hhalf : (((2 : ℝ) : ℂ)⁻¹) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  have hnum : (1 * (-1 : ℂ)) ^ ((2 : ℝ) : ℂ) + (1 * (-2 : ℂ)) ^ ((2 : ℝ) : ℂ) =
      ((5 : ℝ) : ℂ) := by
    rw [h2, Complex.cpow_natCast, Complex.cpow_natCast]; norm_num
  have hden : (1 : ℂ) ^ ((2 : ℝ) : ℂ) + (1 : ℂ) ^ ((2 : ℝ) : ℂ) = ((2 : ℝ) : ℂ) := by
    rw [h2, Complex.cpow_natCast]; norm_num
  dsimp only
  rw [hnum, hden, hhalf, ← Complex.ofReal_cpow (by norm_num), ← Complex.ofReal_cpow (by norm_num)]
  have hs5 : (5 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 5 := (Real.sqrt_eq_rpow 5).symm
  have hs2 : (2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 2 := (Real.sqrt_eq_rpow 2).symm
  rw [hs5, hs2]
  have hpos5 : 0 < Real.sqrt 5 := by positivity
  have hpos2 : 0 < Real.sqrt 2 := by positivity
  have hre : (((Real.sqrt 5 : ℝ) : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) / -1).re =
      -(Real.sqrt 5 / Real.sqrt 2) := by
    rw [div_neg, div_one, ← Complex.ofReal_div]; simp
  rw [hre]
  nlinarith [div_pos hpos5 hpos2]

/-- Counterexample to qualitative proportionality of power functions for negative exponents:
for `γ = -1 ≠ 0`, `z ↦ z ^ (-1 : ℝ)` is strictly decreasing on `(0, ∞)` and hence not
qualitatively proportional to `z ↦ z`. -/
theorem erratum_lemma1_neg_gamma :
    ¬ QualitativelyProportionalOn (Set.Ioi (0 : ℝ)) (fun z ↦ z) (fun z ↦ z ^ (-1 : ℝ)) := by
  intro h
  rw [qualitativelyProportionalOn_iff_mono] at h
  have h12 := h 1 (by norm_num) 2 (by norm_num) (by norm_num)
  norm_num at h12

/-- Counterexample to scale invariance for negative scaling factors: at `p = 2` and `a = -1`,
`C(H₂(((-1) * 1, 1), ((-1) * 1, 1))) = 1 ≠ -1 = (-1) * C(H₂((1, 1), (1, 1)))`. -/
theorem erratum_them3_neg_scale :
    (hpReal 2 ⟨1 * ((-1 : ℝ) * 1), 1⟩ ⟨1 * ((-1 : ℝ) * 1), 1⟩).proj ≠
      (-1 : ℝ) * (hpReal 2 ⟨1 * 1, 1⟩ ⟨1 * 1, 1⟩).proj := by
  have hlhs : (hpReal 2 ⟨1 * ((-1 : ℝ) * 1), 1⟩ ⟨1 * ((-1 : ℝ) * 1), 1⟩).proj = 1 := by
    rw [HMColor.proj_mk, hpReal_x, hpReal_a]
    norm_num
  have hrhs : (hpReal 2 ⟨1 * 1, 1⟩ ⟨1 * 1, 1⟩).proj = 1 := by
    rw [HMColor.proj_mk, hpReal_x, hpReal_a]
    norm_num
  rw [hlhs, hrhs]
  norm_num

/-- Counterexample to `(0, 0)` acting as an unconditional identity on `HMColor ℂ` under principal
`Complex.cpow`: for `p = 2` and the point `v = (-1, 1)`, `hpComplex 2 v 0 = (1, 1) ≠ v`. -/
theorem erratum_them5_complex_id :
    hpComplex 2 ⟨-1, 1⟩ 0 ≠ ⟨-1, 1⟩ := by
  intro h
  have hx := congrArg HMColor.x h
  have hp0 : ((2 : ℝ) : ℂ) ≠ 0 := by norm_num
  have h2 : ((2 : ℝ) : ℂ) = (2 : ℕ) := by norm_num
  simp only [hpComplex_x, HMColor.zero_x, Complex.zero_cpow hp0, add_zero] at hx
  rw [h2, Complex.cpow_natCast] at hx
  norm_num at hx

/-- Counterexample to complex inverse formula for non-integer `p` under principal `Complex.cpow`:
for `p = 1/2`, `n = 0`, and `v = (1, 1)`, `hmInv (1/2) 0 v = v` and
`hpComplex (1/2) v (hmInv (1/2) 0 v) = (4, 4) ≠ 0`. -/
theorem erratum_them6_non_int_inv :
    hpComplex (1 / 2) ⟨1, 1⟩ (hmInv (1 / 2) 0 ⟨1, 1⟩) ≠ 0 := by
  have hexp :
      Complex.exp (Complex.I * (2 * ((0 : ℕ) : ℂ) + 1) * Real.pi / ((1 / 2 : ℝ) : ℂ)) = 1 := by
    have harg : Complex.I * (2 * ((0 : ℕ) : ℂ) + 1) * Real.pi / ((1 / 2 : ℝ) : ℂ) =
        2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_two_pi_mul_I]
  have hinv : hmInv (1 / 2) 0 ⟨1, 1⟩ = ⟨1, 1⟩ := by
    ext
    · rw [hmInv_x]; exact (mul_one _).trans (by convert hexp)
    · rw [hmInv_a]; exact (mul_one _).trans (by convert hexp)
  rw [hinv]
  intro h
  have hx := congrArg HMColor.x h
  simp only [hpComplex_x, HMColor.zero_x, Complex.one_cpow] at hx
  have hinv2 : (((1 / 2 : ℝ) : ℂ))⁻¹ = ((2 : ℕ) : ℂ) := by norm_num
  rw [hinv2, Complex.cpow_natCast] at hx
  norm_num at hx

private lemma exp_I_mul_ofReal_pow {r θ : ℝ} (hr : 0 < r) (hθ₁ : -Real.pi < θ) (hθ₂ : θ ≤ Real.pi)
    (q : ℝ) :
    ((r : ℂ) * Complex.exp (((θ : ℝ) : ℂ) * Complex.I)) ^ (q : ℂ) =
      ((r ^ q : ℝ) : ℂ) * Complex.exp (((q * θ : ℝ) : ℂ) * Complex.I) := by
  have hexp_ne : Complex.exp (((θ : ℝ) : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hprod_ne : (r : ℂ) * Complex.exp (((θ : ℝ) : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero hr_ne hexp_ne
  have hlog_exp : Complex.log (Complex.exp (((θ : ℝ) : ℂ) * Complex.I)) =
      ((θ : ℝ) : ℂ) * Complex.I := by
    refine Complex.log_exp ?_ ?_
    · simpa [Complex.mul_im] using hθ₁
    · simpa [Complex.mul_im] using hθ₂
  rw [Complex.cpow_def_of_ne_zero hprod_ne, mul_comm (r : ℂ),
    Complex.log_mul_ofReal r hr _ hexp_ne, hlog_exp, add_mul, Complex.exp_add]
  congr 1
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Real.rpow_def_of_pos hr]
  · congr 1
    push_cast
    ring

private lemma cpow_im_of_angle {z : ℂ} (hz : z ≠ 0) (q : ℝ) :
    (z ^ (q : ℂ)).im = ‖z‖ ^ q * Real.sin (q * z.arg) := by
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hpolar : z = ((‖z‖ : ℝ) : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I z).symm
  conv_lhs => rw [hpolar, exp_I_mul_ofReal_pow hnorm_pos (Complex.neg_pi_lt_arg z)
    (Complex.arg_le_pi z) q, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
    Complex.I_im, Complex.I_re]
  ring

private lemma cpow_norm_of_pos_re {z : ℂ} (hz : 0 < ‖z‖) (q : ℝ) :
    ‖z ^ (q : ℂ)‖ = ‖z‖ ^ q := by
  have hpolar : z = ((‖z‖ : ℝ) : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I z).symm
  conv_lhs => rw [hpolar, exp_I_mul_ofReal_pow hz (Complex.neg_pi_lt_arg z)
    (Complex.arg_le_pi z) q]
  rw [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hz.le q),
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma arg_pos_of_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < z.arg := by
  have h0 : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr hz.le
  have hne : z.arg ≠ 0 := fun harg ↦ by
    have h0' : 0 ≤ z.re ∧ z.im = 0 := Complex.arg_eq_zero_iff.mp harg
    linarith
  exact lt_of_le_of_ne h0 hne.symm

/-- Counterexample to associativity on `HMColor ℂ` points under principal `Complex.cpow`
for `0 < p < 1`: at `p = 2 / 3`, associativity fails on the points `v₀ = (-1, 1)`,
`v₁ = (exp (-i * 3π/4), 1)`, `v₂ = (1, 1)`. -/
theorem erratum_them2_complex_assoc_lt_one :
    let v₀ : HMColor ℂ := ⟨-1, 1⟩
    let v₁ : HMColor ℂ := ⟨Complex.exp (((-(3 * Real.pi / 4) : ℝ) : ℂ) * Complex.I), 1⟩
    let v₂ : HMColor ℂ := ⟨1, 1⟩
    hpComplex (2 / 3) (hpComplex (2 / 3) v₀ v₁) v₂ ≠
      hpComplex (2 / 3) v₀ (hpComplex (2 / 3) v₁ v₂) := by
  intro v₀ v₁ v₂ h
  have hx := congrArg HMColor.x h
  -- Evaluate v₀.x ^ (2/3) = exp(i * 2π/3) and v₁.x ^ (2/3) = -I.
  have hv0_pow : (-1 : ℂ) ^ ((2 / 3 : ℝ) : ℂ) =
      Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one]
    congr 1
    push_cast
    ring
  have hv1_pow : v₁.x ^ ((2 / 3 : ℝ) : ℂ) = -Complex.I := by
    have h1 : v₁.x = ((1 : ℝ) : ℂ) *
        Complex.exp (((-(3 * Real.pi / 4) : ℝ) : ℂ) * Complex.I) := by
      simp [v₁]
    rw [h1, exp_I_mul_ofReal_pow (by norm_num) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (2 / 3)]
    have hmul : (((2 / 3 : ℝ) * -(3 * Real.pi / 4) : ℝ) : ℂ) * Complex.I =
        (-(Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [Real.one_rpow, Complex.ofReal_one, one_mul, hmul, Complex.exp_mul_I]
    simp [Complex.cos_neg, Complex.sin_neg, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  -- Explicit coordinates of s₀₁ := v₀.x^(2/3) + v₁.x^(2/3).
  set s₀₁ : ℂ := (-1 : ℂ) ^ ((2 / 3 : ℝ) : ℂ) + v₁.x ^ ((2 / 3 : ℝ) : ℂ)
  have hexp_2pi3 : Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) =
      ((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I]
    have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      have h : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
      rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]
      norm_num
    have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      have h : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
      rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  have hs01_re : s₀₁.re = -1 / 2 := by
    dsimp only [s₀₁]
    rw [hv0_pow, hv1_pow, hexp_2pi3]
    norm_num
  have hs01_im : s₀₁.im = Real.sqrt 3 / 2 - 1 := by
    dsimp only [s₀₁]
    rw [hv0_pow, hv1_pow, hexp_2pi3]
    simp
    ring
  have hsqrt3_gt1 : 1 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt3_lt2 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs01_im_neg : s₀₁.im < 0 := by linarith
  have hs01_re_neg : s₀₁.re < 0 := by linarith
  have hs01_ne : s₀₁ ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hs01_re; norm_num at hs01_re
  -- Show s₀₁.arg ∈ (-π, -2π/3).
  have hs01_arg_gt : -Real.pi < s₀₁.arg := Complex.neg_pi_lt_arg s₀₁
  have hs01_arg_lt : s₀₁.arg < -2 * Real.pi / 3 := by
    have hpolar : s₀₁ = ((‖s₀₁‖ : ℝ) : ℂ) * Complex.exp ((s₀₁.arg : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I s₀₁).symm
    have hnorm_pos : 0 < ‖s₀₁‖ := norm_pos_iff.mpr hs01_ne
    have hprod_im : (s₀₁ * Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)).im =
        (1 - Real.sqrt 3) / 2 := by
      rw [hexp_2pi3, Complex.mul_im, hs01_re, hs01_im]
      simp
      ring
    have him_eq : (s₀₁ * Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)).im =
        ‖s₀₁‖ * Real.sin (s₀₁.arg + 2 * Real.pi / 3) := by
      conv_lhs => rw [hpolar, mul_assoc, ← Complex.exp_add]
      have hadd : (s₀₁.arg : ℂ) * Complex.I + ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I =
          ((s₀₁.arg + 2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hadd, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
        Complex.I_im, Complex.I_re]
      ring
    have hsin_neg : Real.sin (s₀₁.arg + 2 * Real.pi / 3) < 0 := by
      have hmul_neg : ‖s₀₁‖ * Real.sin (s₀₁.arg + 2 * Real.pi / 3) < 0 := by
        rw [← him_eq, hprod_im]; linarith
      nlinarith
    have hs01_arg_neg : s₀₁.arg < 0 := Complex.arg_neg_iff.mpr hs01_im_neg
    by_contra hge
    push Not at hge
    have hlo : 0 ≤ s₀₁.arg + 2 * Real.pi / 3 := by linarith
    have hhi : s₀₁.arg + 2 * Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
    have hsin_nonneg := Real.sin_nonneg_of_nonneg_of_le_pi hlo hhi
    linarith
  -- Compute t_lhs = (s₀₁ ^ (3/2)) ^ (2/3): its imaginary part is positive and norm < 1.
  have hnorm_sq : ‖s₀₁‖ ^ 2 < 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hs01_re, hs01_im]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hnorm_lt1 : ‖s₀₁‖ < 1 := by nlinarith [norm_nonneg s₀₁]
  have hinv_eq : (((2 / 3 : ℝ) : ℂ)⁻¹) = ((3 / 2 : ℝ) : ℂ) := by norm_num
  have hpow1_im_pos : 0 < (s₀₁ ^ ((3 / 2 : ℝ) : ℂ)).im := by
    rw [cpow_im_of_angle hs01_ne (3 / 2)]
    have hsin_pos : 0 < Real.sin (3 / 2 * s₀₁.arg) := by
      have hshift : Real.sin (3 / 2 * s₀₁.arg) = Real.sin (3 / 2 * s₀₁.arg + 2 * Real.pi) :=
        (Real.sin_add_two_pi _).symm
      rw [hshift]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hs01_ne) _) hsin_pos
  have hpow1_ne : s₀₁ ^ ((3 / 2 : ℝ) : ℂ) ≠ 0 := by
    intro h0; rw [h0, Complex.zero_im] at hpow1_im_pos; exact lt_irrefl 0 hpow1_im_pos
  have hpow1_norm : ‖s₀₁ ^ ((3 / 2 : ℝ) : ℂ)‖ < 1 := by
    rw [cpow_norm_of_pos_re (norm_pos_iff.mpr hs01_ne)]
    exact Real.rpow_lt_one (norm_nonneg _) hnorm_lt1 (by norm_num)
  set t_lhs : ℂ := (s₀₁ ^ ((3 / 2 : ℝ) : ℂ)) ^ ((2 / 3 : ℝ) : ℂ)
  have ht_arg_pos : 0 < (s₀₁ ^ ((3 / 2 : ℝ) : ℂ)).arg := arg_pos_of_im_pos hpow1_im_pos
  have ht_arg_lt : (s₀₁ ^ ((3 / 2 : ℝ) : ℂ)).arg < Real.pi :=
    Complex.arg_lt_pi_iff.mpr (Or.inr hpow1_im_pos.ne')
  have ht_im_pos : 0 < t_lhs.im := by
    dsimp only [t_lhs]
    rw [cpow_im_of_angle hpow1_ne (2 / 3)]
    have hsin_pos : 0 < Real.sin (2 / 3 * (s₀₁ ^ ((3 / 2 : ℝ) : ℂ)).arg) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hpow1_ne) _) hsin_pos
  have ht_norm_lt1 : ‖t_lhs‖ < 1 := by
    dsimp only [t_lhs]
    rw [cpow_norm_of_pos_re (norm_pos_iff.mpr hpow1_ne)]
    exact Real.rpow_lt_one (norm_nonneg _) hpow1_norm (by norm_num)
  have hre_t_gt : -1 < t_lhs.re := by
    have hle : |t_lhs.re| ≤ ‖t_lhs‖ := Complex.abs_re_le_norm t_lhs
    linarith [neg_abs_le t_lhs.re]
  -- Hence w_lhs := t_lhs + 1 has re > 0, im > 0, so w_lhs^(3/2) has im > 0.
  set w_lhs : ℂ := t_lhs + (1 : ℂ) ^ ((2 / 3 : ℝ) : ℂ)
  have hw_lhs_re : 0 < w_lhs.re := by
    simp only [w_lhs, Complex.one_cpow, Complex.add_re, Complex.one_re]; linarith
  have hw_lhs_im : 0 < w_lhs.im := by
    simp only [w_lhs, Complex.one_cpow, Complex.add_im, Complex.one_im, add_zero]; exact ht_im_pos
  have hw_lhs_ne : w_lhs ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hw_lhs_re; linarith
  have hw_lhs_arg_pos : 0 < w_lhs.arg := arg_pos_of_im_pos hw_lhs_im
  have hw_lhs_arg_lt : w_lhs.arg < Real.pi / 2 :=
    (Complex.arg_lt_pi_div_two_iff).mpr (Or.inl hw_lhs_re)
  have hlhs_im_pos : 0 < (w_lhs ^ ((3 / 2 : ℝ) : ℂ)).im := by
    rw [cpow_im_of_angle hw_lhs_ne (3 / 2)]
    have hsin_pos : 0 < Real.sin (3 / 2 * w_lhs.arg) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hw_lhs_ne) _) hsin_pos
  -- On the RHS, s₁₂ = v₁.x^(2/3) + 1 = 1 - I lies in |arg| < π/2, so ((1-I)^(3/2))^(2/3) = 1 - I.
  set s₁₂ : ℂ := v₁.x ^ ((2 / 3 : ℝ) : ℂ) + (1 : ℂ) ^ ((2 / 3 : ℝ) : ℂ)
  have hs12_eq : s₁₂ = 1 - Complex.I := by
    simp only [s₁₂, hv1_pow, Complex.one_cpow]; ring
  have hs12_re : s₁₂.re = 1 := by simp [hs12_eq]
  have hs12_arg_gt : -(Real.pi / 2) < s₁₂.arg :=
    (Complex.neg_pi_div_two_lt_arg_iff).mpr (Or.inl (by linarith))
  have hs12_arg_lt : s₁₂.arg < Real.pi / 2 :=
    (Complex.arg_lt_pi_div_two_iff).mpr (Or.inl (by linarith))
  have hs12_cancel : (s₁₂ ^ ((3 / 2 : ℝ) : ℂ)) ^ ((2 / 3 : ℝ) : ℂ) = s₁₂ := by
    have him1 : -Real.pi < (Complex.log s₁₂ * ((3 / 2 : ℝ) : ℂ)).im := by
      rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add, Complex.log_im]
      linarith [Real.pi_pos]
    have him2 : (Complex.log s₁₂ * ((3 / 2 : ℝ) : ℂ)).im ≤ Real.pi := by
      rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add, Complex.log_im]
      linarith [Real.pi_pos]
    rw [← Complex.cpow_mul ((2 / 3 : ℝ) : ℂ) him1 him2]
    have hmul : ((3 / 2 : ℝ) : ℂ) * ((2 / 3 : ℝ) : ℂ) = 1 := by norm_num
    rw [hmul, Complex.cpow_one]
  -- Hence w_rhs = v₀.x^(2/3) + (1 - I) = s₀₁ + 1 has re > 0, im < 0, so w_rhs^(3/2) has im < 0.
  set w_rhs : ℂ := (-1 : ℂ) ^ ((2 / 3 : ℝ) : ℂ) + (s₁₂ ^ ((3 / 2 : ℝ) : ℂ)) ^ ((2 / 3 : ℝ) : ℂ)
  have hw_rhs_eq : w_rhs = s₀₁ + 1 := by
    dsimp only [w_rhs, s₀₁]
    rw [hs12_cancel, hs12_eq, hv1_pow]
    ring
  have hw_rhs_re : 0 < w_rhs.re := by
    rw [hw_rhs_eq, Complex.add_re, Complex.one_re, hs01_re]; norm_num
  have hw_rhs_im : w_rhs.im < 0 := by
    rw [hw_rhs_eq, Complex.add_im, Complex.one_im, add_zero]; exact hs01_im_neg
  have hw_rhs_ne : w_rhs ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hw_rhs_re; linarith
  have hw_rhs_arg_neg : w_rhs.arg < 0 := Complex.arg_neg_iff.mpr hw_rhs_im
  have hw_rhs_arg_gt : -(Real.pi / 2) < w_rhs.arg :=
    (Complex.neg_pi_div_two_lt_arg_iff).mpr (Or.inl hw_rhs_re)
  have hrhs_im_neg : (w_rhs ^ ((3 / 2 : ℝ) : ℂ)).im < 0 := by
    rw [cpow_im_of_angle hw_rhs_ne (3 / 2)]
    have hsin_neg : Real.sin (3 / 2 * w_rhs.arg) < 0 := by
      have hpos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -(3 / 2 * w_rhs.arg))
        (by linarith [Real.pi_pos])
      rw [Real.sin_neg] at hpos
      linarith
    have hrpow_pos : 0 < ‖w_rhs‖ ^ (3 / 2 : ℝ) :=
      Real.rpow_pos_of_pos (norm_pos_iff.mpr hw_rhs_ne) _
    nlinarith
  simp only [hpComplex_x, v₀, v₁, v₂, hinv_eq] at hx
  have him_eq := congrArg Complex.im hx
  change (w_lhs ^ ((3 / 2 : ℝ) : ℂ)).im = (w_rhs ^ ((3 / 2 : ℝ) : ℂ)).im at him_eq
  linarith

/-- Counterexample showing a `p → -∞` denominator `max(w)` disagrees with the true `p → -∞` limit
`min(w * c) / min(w)` for positive non-constant weights `w = ![1, 2]` and constant colors
`c = ![1, 1]`. -/
theorem erratum_filter_atBot_den :
    let s : Finset (Fin 2) := Finset.univ
    let hs : s.Nonempty := ⟨0, Finset.mem_univ _⟩
    let w : Fin 2 → ℝ := ![1, 2]
    let c : Fin 2 → ℝ := ![1, 1]
    (∀ i ∈ s, 0 < w i) ∧ (∀ i ∈ s, 0 < c i) ∧
      Tendsto (fun p : ℝ ↦ (hpRealFinset p s (fun i ↦ ⟨w i * c i, w i⟩)).proj) atBot (𝓝 1) ∧
      (s.inf' hs (fun i ↦ w i * c i)) / s.sup' hs w ≠ 1 := by
  dsimp only
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 2)), (0 : ℝ) < ![1, 2] i := fun i _ ↦ by
    fin_cases i <;> norm_num
  have hc : ∀ i ∈ (Finset.univ : Finset (Fin 2)), (0 : ℝ) < ![1, 1] i := fun i _ ↦ by
    fin_cases i <;> norm_num
  have hinf_wc : Finset.univ.inf' ⟨0, Finset.mem_univ _⟩
      (fun i : Fin 2 ↦ (![1, 2] i : ℝ) * ![1, 1] i) = 1 := by
    apply le_antisymm
    · simpa using Finset.inf'_le (fun i : Fin 2 ↦ (![1, 2] i : ℝ) * ![1, 1] i) (Finset.mem_univ 0)
    · refine (Finset.le_inf'_iff _ _).mpr fun i _ ↦ ?_
      fin_cases i <;> norm_num
  have hinf_w : Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ (![1, 2] : Fin 2 → ℝ) = 1 := by
    apply le_antisymm
    · simpa using Finset.inf'_le (![1, 2] : Fin 2 → ℝ) (Finset.mem_univ 0)
    · refine (Finset.le_inf'_iff _ _).mpr fun i _ ↦ ?_
      fin_cases i <;> norm_num
  have hsup_w : Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (![1, 2] : Fin 2 → ℝ) = 2 := by
    apply le_antisymm
    · refine (Finset.sup'_le_iff _ _).mpr fun i _ ↦ ?_
      fin_cases i <;> norm_num
    · simpa using Finset.le_sup' (![1, 2] : Fin 2 → ℝ) (Finset.mem_univ 1)
  refine ⟨hw, hc, ?_, ?_⟩
  · have h := tendsto_proj_hpRealFinset_atBot Finset.univ ⟨0, Finset.mem_univ _⟩ hw hc
    simpa [hinf_wc, hinf_w] using h
  · rw [hinf_wc, hsup_w]
    norm_num

/-- Singularity of the Hölder–Minkowski inverse formula for negative integers `p < 0`: at
`p = -1`, `n = 0`, and `v = (1, 1)`, the inner power sum vanishes while `1 / p = -1 < 0`, and
along `⟨-(1 + ε), -1⟩` as `ε → 0+`, `‖(hpComplex (-1) v ⟨-(1 + ε), -1⟩).x‖ → +∞` rather than
vanishing. -/
theorem erratum_them6_neg_int_singularity :
    let v : HMColor ℂ := ⟨1, 1⟩
    let inv0 : HMColor ℂ := hmInv (-1) 0 v
    (v.x ^ ((-1 : ℝ) : ℂ) + inv0.x ^ ((-1 : ℝ) : ℂ) = 0 ∧ ((-1 : ℝ)⁻¹ : ℝ) < 0) ∧
      Tendsto (fun ε : ℝ ↦ ‖(hpComplex (-1) v ⟨-(1 + (ε : ℂ)), -1⟩).x‖) (𝓝[>] 0) atTop := by
  dsimp only
  have hneg1 : ((-1 : ℝ) : ℂ) = -1 := by norm_num
  have hexp : Complex.exp (Complex.I * (Real.pi : ℂ) / -1) = -1 := by
    have harg : Complex.I * (Real.pi : ℂ) / -1 = -(Real.pi * Complex.I) := by ring
    rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  refine ⟨⟨?_, by norm_num⟩, ?_⟩
  · simp only [hmInv_x, hneg1, Nat.cast_zero, mul_zero, zero_add, mul_one,
      Complex.cpow_neg_one, hexp]
    norm_num
  · have htend : Tendsto (fun ε : ℝ ↦ 1 + ε⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
      tendsto_const_nhds.add_atTop tendsto_inv_nhdsGT_zero
    refine htend.congr' (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_)
    have h1ε : (1 : ℂ) + (ε : ℂ) ≠ 0 := by
      have : ((1 + ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      simpa using this
    have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    have hx_eq :
        (hpComplex (-1) ⟨1, 1⟩ ⟨-(1 + (ε : ℂ)), -1⟩).x = (((1 + ε⁻¹ : ℝ)) : ℂ) := by
      simp only [hpComplex_x, hneg1, inv_neg, inv_one, Complex.cpow_neg_one, inv_one]
      have halg : (1 + -(1 + (ε : ℂ))⁻¹)⁻¹ = (1 + (ε : ℂ)⁻¹) := by
        field_simp [h1ε, hε0]
        ring
      rw [halg]
      push_cast
      rfl
    dsimp only
    rw [hx_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- Unattainability of the second endpoint `x₁` in two-point projective addition: whenever `a₀ ≠ 0`
and `x₀ ≠ x₁` in a field `α`, no finite weight `a₁ : α` with `a₀ + a₁ ≠ 0` satisfies
`C((a₀ x₀, a₀) + (a₁ x₁, a₁)) = x₁`. -/
theorem erratum_them01_endpoint_unattainable {α : Type*} [Field α] {a₀ x₀ x₁ : α}
    (ha₀ : a₀ ≠ 0) (hx : x₀ ≠ x₁) (a₁ : α) (hsum : a₀ + a₁ ≠ 0) :
    (HMColor.mk (a₀ * x₀) a₀ + HMColor.mk (a₁ * x₁) a₁).proj ≠ x₁ := by
  rw [HMColor.proj_eq_div, HMColor.add_x, HMColor.add_a]
  intro h
  have heq : a₀ * x₀ + a₁ * x₁ = x₁ * (a₀ + a₁) := (div_eq_iff hsum).mp h
  have hmul : a₀ * (x₀ - x₁) = 0 := by linear_combination heq
  rcases mul_eq_zero.mp hmul with h0 | hx0
  · exact ha₀ h0
  · exact hx (sub_eq_zero.mp hx0)

/-- Concrete real and complex counterexamples showing that `(x₁, 1)` cannot be realized as
`C((1 · 0, 1) + (a₁ · 1, a₁))` for any `a₁` with `1 + a₁ ≠ 0`. -/
theorem erratum_them01_endpoint_real_complex :
    (¬ ∃ a₁ : ℝ, (1 + a₁ ≠ 0) ∧
      (HMColor.mk (1 * 0) 1 + HMColor.mk (a₁ * 1) a₁).proj = 1) ∧
    (¬ ∃ a₁ : ℂ, (1 + a₁ ≠ 0) ∧
      (HMColor.mk (1 * 0) 1 + HMColor.mk (a₁ * 1) a₁).proj = 1) :=
  ⟨fun ⟨a₁, hs, h⟩ ↦ erratum_them01_endpoint_unattainable one_ne_zero zero_ne_one a₁ hs h,
   fun ⟨a₁, hs, h⟩ ↦ erratum_them01_endpoint_unattainable one_ne_zero zero_ne_one a₁ hs h⟩

/-- Recovering `x₀` in two-point projective addition (`x₀ ≠ x₁`, `a₀ + a₁ ≠ 0`) forces `a₁ = 0`. -/
theorem erratum_them01_base_forces_zero {α : Type*} [Field α] {a₀ x₀ x₁ a₁ : α}
    (hx : x₀ ≠ x₁) (hsum : a₀ + a₁ ≠ 0)
    (h : (HMColor.mk (a₀ * x₀) a₀ + HMColor.mk (a₁ * x₁) a₁).proj = x₀) :
    a₁ = 0 := by
  rw [HMColor.proj_eq_div, HMColor.add_x, HMColor.add_a] at h
  have heq : a₀ * x₀ + a₁ * x₁ = x₀ * (a₀ + a₁) := (div_eq_iff hsum).mp h
  have hmul : a₁ * (x₁ - x₀) = 0 := by linear_combination heq
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hx.symm)

end Papers.arxiv_2402_10934
