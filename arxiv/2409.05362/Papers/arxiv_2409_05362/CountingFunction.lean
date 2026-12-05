module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Imoto, Tetsuo Deguchi, "Exact Bethe
   quantum numbers of the massive XXZ chain in the two down-spin sector", arXiv:2409.05362 (v1),
   https://arxiv.org/abs/2409.05362. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05362.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Counting Function, Möbius Representation, and Quantum-Number Difference

This module formalizes Section 6 (`sec:intro_counting`, `sec:Deriv_count_function`,
`sec:repre_tan^2`) and Appendix C (`sec:massive_real_quantum`) of Imoto and Deguchi
(`arXiv:2409.05362v1`):

- Complex logarithm and `2 arctan` splitting identities underlying `eq:CF1`.
- The Möbius polynomials `mobiusDPos`, `mobiusDNeg`, `mobiusEPos`, `mobiusENeg`, `mobiusL`,
  `mobiusLHS`, and `mobiusC`, together with the linear-fractional representation `eq:Im` and the
  closed formula `tanSqX` for $\tan^2 x$ (`eq:real1`), plus proof that `tanSqX` is real whenever
  its denominator is nonzero.
- The counting-function derivation of the first logarithmic BAE, the Appendix C quantum-number
  difference identity $J_1 - J_2 = n$, the true identity
  $2\pi W(x, \gamma, \zeta) = \frac{\pi}{N}(J_1 + J_2)$ for $|\gamma\zeta| < \pi/2$, and an
  explicit valid-solution counterexample refuting `eq:BAE_counting_function_real`.
-/

public section

namespace Papers.arxiv_2409_05362

/-! ## Complex Logarithm and Arctangent Splitting Identities -/

private lemma complex_ofReal_add_I_mul_ne_zero {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (a : ℂ) + Complex.I * (b : ℂ) ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, mul_zero, Complex.zero_re] at hre
  apply ha; linarith

private lemma complex_ofReal_sub_I_mul_ne_zero {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (a : ℂ) - Complex.I * (b : ℂ) ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, mul_zero, Complex.zero_re] at hre
  apply ha; linarith

/-- Principal complex logarithm of $(1 + i u)/(1 - i u)$ for real $u$. -/
theorem complex_log_one_add_I_div (u : ℝ) :
    Complex.log ((1 + Complex.I * (u : ℂ)) / (1 - Complex.I * (u : ℂ))) =
      2 * Complex.I * (Real.arctan u : ℂ) := by
  set θ : ℝ := Real.arctan u
  have hcos : 0 < Real.cos θ := Real.cos_arctan_pos u
  have hu : (u : ℂ) = (Real.sin θ : ℂ) / (Real.cos θ : ℂ) := by
    have htan : Real.sin θ / Real.cos θ = u := by
      rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
    rw [← htan, Complex.ofReal_div]
  have hcosC : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos.ne'
  have hpos_exp : (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  have hneg_exp : (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) =
      Complex.exp (-((θ : ℂ) * Complex.I)) := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  have hratio : (1 + Complex.I * (u : ℂ)) / (1 - Complex.I * (u : ℂ)) =
      Complex.exp (2 * Complex.I * (θ : ℂ)) := by
    rw [hu]
    calc
      (1 + Complex.I * ((Real.sin θ : ℂ) / (Real.cos θ : ℂ))) /
          (1 - Complex.I * ((Real.sin θ : ℂ) / (Real.cos θ : ℂ)))
          = ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) /
              ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ)) := by
            field_simp [hcosC]
      _ = Complex.exp ((θ : ℂ) * Complex.I) / Complex.exp (-((θ : ℂ) * Complex.I)) := by
            rw [hpos_exp, hneg_exp]
      _ = Complex.exp (2 * Complex.I * (θ : ℂ)) := by
            rw [← Complex.exp_sub]; congr 1; ring
  have him : (2 * Complex.I * (θ : ℂ)).im = 2 * θ := by
    simp only [Complex.mul_im, Complex.re_ofNat, Complex.I_re, Complex.im_ofNat, Complex.I_im,
      add_zero, Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one]
    ring
  rw [hratio]
  exact Complex.log_exp (by rw [him]; linarith [Real.neg_pi_div_two_lt_arctan u])
    (by rw [him]; linarith [Real.arctan_lt_pi_div_two u])

/-- Principal complex logarithm of $(a + i b)/(a - i b)$ for $a > 0$ and real $b$. -/
theorem complex_log_pos_add_I_div {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Complex.log (((a : ℂ) + Complex.I * (b : ℂ)) / ((a : ℂ) - Complex.I * (b : ℂ))) =
      2 * Complex.I * (Real.arctan (b / a) : ℂ) := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hrew : ((a : ℂ) + Complex.I * (b : ℂ)) / ((a : ℂ) - Complex.I * (b : ℂ)) =
      (1 + Complex.I * ((b / a : ℝ) : ℂ)) / (1 - Complex.I * ((b / a : ℝ) : ℂ)) := by
    push_cast; field_simp [haC]
  rw [hrew]
  exact complex_log_one_add_I_div (b / a)

/-- Exponential form of $2 i \arctan(b / a)$ for $a > 0$ and real $b$. -/
theorem complex_exp_two_I_arctan {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Complex.exp (2 * Complex.I * (Real.arctan (b / a) : ℂ)) =
      ((a : ℂ) + Complex.I * (b : ℂ)) / ((a : ℂ) - Complex.I * (b : ℂ)) := by
  have hne : ((a : ℂ) + Complex.I * (b : ℂ)) / ((a : ℂ) - Complex.I * (b : ℂ)) ≠ 0 :=
    div_ne_zero (complex_ofReal_add_I_mul_ne_zero ha.ne' b)
      (complex_ofReal_sub_I_mul_ne_zero ha.ne' b)
  rw [← complex_log_pos_add_I_div ha b, Complex.exp_log hne]

/-- Splitting identity for $2 \arctan(\tan x_1 / \tanh(\zeta/2))$ into symmetric and
antisymmetric parts, together with its complex exponential form. -/
theorem two_mul_arctan_eq_counting_split {ζ : ℝ} (hζ : 0 < ζ) (x₁ x₂ : ℝ) :
    let t := Real.tanh (ζ / 2)
    2 * Real.arctan (Real.tan x₁ / t) =
      (Real.arctan (Real.tan x₁ / t) + Real.arctan (Real.tan x₂ / t)) +
      (Real.arctan (Real.tan x₁ / t) - Real.arctan (Real.tan x₂ / t)) ∧
    Complex.exp
      (2 * Complex.I *
        ((Real.arctan (Real.tan x₁ / t) - Real.arctan (Real.tan x₂ / t) : ℝ) : ℂ)) =
      ((t : ℂ) + Complex.I * (Real.tan x₁ : ℂ)) *
        ((t : ℂ) - Complex.I * (Real.tan x₂ : ℂ)) /
      (((t : ℂ) - Complex.I * (Real.tan x₁ : ℂ)) *
        ((t : ℂ) + Complex.I * (Real.tan x₂ : ℂ))) := by
  intro t
  refine ⟨by ring, ?_⟩
  have ht : 0 < t := (tanh_half_mem_Ioo hζ).1
  have hexp :
      2 * Complex.I *
          ((Real.arctan (Real.tan x₁ / t) - Real.arctan (Real.tan x₂ / t) : ℝ) : ℂ) =
        2 * Complex.I * (Real.arctan (Real.tan x₁ / t) : ℂ) -
        2 * Complex.I * (Real.arctan (Real.tan x₂ / t) : ℂ) := by
    push_cast; ring
  rw [hexp, Complex.exp_sub, complex_exp_two_I_arctan ht (Real.tan x₁),
    complex_exp_two_I_arctan ht (Real.tan x₂), div_div_div_eq]

/-! ## Möbius Polynomials and the $\tan^2 x$ Representation -/

/-- Sign-parameterized denominator polynomial $D(\zeta, \phi)_\pm$ in the $\tan^2 x$
representation. -/
noncomputable def mobiusD (s ζ φ : ℝ) : ℂ :=
  -(Real.tanh (ζ / 2) : ℂ) ^ 2 * (Real.tan φ : ℂ) ^ 2 +
    (s : ℂ) * (2 * Complex.I * (Real.tanh (ζ / 2) : ℂ) * (Real.tan φ : ℂ)) + 1

/-- Definitional expansion of `mobiusD`. -/
lemma mobiusD_def (s ζ φ : ℝ) :
    mobiusD s ζ φ =
      -(Real.tanh (ζ / 2) : ℂ) ^ 2 * (Real.tan φ : ℂ) ^ 2 +
        (s : ℂ) * (2 * Complex.I * (Real.tanh (ζ / 2) : ℂ) * (Real.tan φ : ℂ)) + 1 := by
  rfl

/-- Positive-sign Möbius polynomial $D(\zeta, \phi)_+$. -/
noncomputable def mobiusDPos (ζ φ : ℝ) : ℂ := mobiusD 1 ζ φ

/-- Definitional expansion of `mobiusDPos`. -/
lemma mobiusDPos_def (ζ φ : ℝ) :
    mobiusDPos ζ φ =
      -(Real.tanh (ζ / 2) : ℂ) ^ 2 * (Real.tan φ : ℂ) ^ 2 +
        2 * Complex.I * (Real.tanh (ζ / 2) : ℂ) * (Real.tan φ : ℂ) + 1 := by
  simp [mobiusDPos, mobiusD_def]

/-- Negative-sign Möbius polynomial $D(\zeta, \phi)_-$. -/
noncomputable def mobiusDNeg (ζ φ : ℝ) : ℂ := mobiusD (-1) ζ φ

/-- Definitional expansion of `mobiusDNeg`. -/
lemma mobiusDNeg_def (ζ φ : ℝ) :
    mobiusDNeg ζ φ =
      -(Real.tanh (ζ / 2) : ℂ) ^ 2 * (Real.tan φ : ℂ) ^ 2 -
        2 * Complex.I * (Real.tanh (ζ / 2) : ℂ) * (Real.tan φ : ℂ) + 1 := by
  simp [mobiusDNeg, mobiusD_def]; ring

/-- Positive-sign Möbius polynomial $E(\zeta, \phi)_+$. -/
noncomputable def mobiusEPos (ζ φ : ℝ) : ℂ :=
  (Real.tanh (ζ / 2) : ℂ) ^ 2 +
    2 * Complex.I * (Real.tanh (ζ / 2) : ℂ) * (Real.tan φ : ℂ) - (Real.tan φ : ℂ) ^ 2

/-- Definitional expansion of `mobiusEPos`. -/
lemma mobiusEPos_def (ζ φ : ℝ) :
    mobiusEPos ζ φ =
      (Real.tanh (ζ / 2) : ℂ) ^ 2 +
        2 * Complex.I * (Real.tanh (ζ / 2) : ℂ) * (Real.tan φ : ℂ) - (Real.tan φ : ℂ) ^ 2 := by
  rfl

/-- Negative-sign Möbius polynomial $E(\zeta, \phi)_-$. -/
noncomputable def mobiusENeg (ζ φ : ℝ) : ℂ :=
  (Real.tanh (ζ / 2) : ℂ) ^ 2 -
    2 * Complex.I * (Real.tanh (ζ / 2) : ℂ) * (Real.tan φ : ℂ) - (Real.tan φ : ℂ) ^ 2

/-- Definitional expansion of `mobiusENeg`. -/
lemma mobiusENeg_def (ζ φ : ℝ) :
    mobiusENeg ζ φ =
      (Real.tanh (ζ / 2) : ℂ) ^ 2 -
        2 * Complex.I * (Real.tanh (ζ / 2) : ℂ) * (Real.tan φ : ℂ) - (Real.tan φ : ℂ) ^ 2 := by
  rfl

/-- Unimodular factor $L(\zeta, \phi)$ appearing in the $\tan^2 x$ formula. -/
noncomputable def mobiusL (ζ φ : ℝ) : ℂ :=
  ((Real.tanh ζ : ℂ) * (1 - (Real.tan φ : ℂ) ^ 2) - 2 * Complex.I * (Real.tan φ : ℂ)) /
    ((Real.tanh ζ : ℂ) * (1 - (Real.tan φ : ℂ) ^ 2) + 2 * Complex.I * (Real.tan φ : ℂ))

/-- Definitional expansion of `mobiusL`. -/
lemma mobiusL_def (ζ φ : ℝ) :
    mobiusL ζ φ =
      ((Real.tanh ζ : ℂ) * (1 - (Real.tan φ : ℂ) ^ 2) - 2 * Complex.I * (Real.tan φ : ℂ)) /
        ((Real.tanh ζ : ℂ) * (1 - (Real.tan φ : ℂ) ^ 2) + 2 * Complex.I * (Real.tan φ : ℂ)) := by
  rfl

/-- Left-hand side rational product in the imaginary-part cancellation equation. -/
noncomputable def mobiusLHS (x φ ζ : ℝ) : ℂ :=
  let t := (Real.tanh (ζ / 2) : ℂ)
  ((t + Complex.I * (Real.tan (x - φ) : ℂ)) * (t - Complex.I * (Real.tan (x + φ) : ℂ))) /
    ((t - Complex.I * (Real.tan (x - φ) : ℂ)) * (t + Complex.I * (Real.tan (x + φ) : ℂ)))

/-- Definitional expansion of `mobiusLHS`. -/
lemma mobiusLHS_def (x φ ζ : ℝ) :
    mobiusLHS x φ ζ =
      (((Real.tanh (ζ / 2) : ℂ) + Complex.I * (Real.tan (x - φ) : ℂ)) *
        ((Real.tanh (ζ / 2) : ℂ) - Complex.I * (Real.tan (x + φ) : ℂ))) /
      (((Real.tanh (ζ / 2) : ℂ) - Complex.I * (Real.tan (x - φ) : ℂ)) *
        ((Real.tanh (ζ / 2) : ℂ) + Complex.I * (Real.tan (x + φ) : ℂ))) := by
  rfl

/-- Unimodular coefficient $C = e^{2\pi i n / N} (L(\zeta, \phi)^2)^{1/N}$. -/
noncomputable def mobiusC (N : ℕ) (n : ℤ) (φ ζ : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (N : ℂ)) *
    (mobiusL ζ φ ^ 2) ^ ((1 : ℂ) / (N : ℂ))

/-- Definitional expansion of `mobiusC`. -/
lemma mobiusC_def (N : ℕ) (n : ℤ) (φ ζ : ℝ) :
    mobiusC N n φ ζ =
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (N : ℂ)) *
        (mobiusL ζ φ ^ 2) ^ ((1 : ℂ) / (N : ℂ)) := by
  rfl

/-- Explicit rational formula for $\tan^2 x$ in terms of $C$, $D_\pm$, and $E_\pm$. -/
noncomputable def tanSqX (N : ℕ) (n : ℤ) (φ ζ : ℝ) : ℂ :=
  (mobiusC N n φ ζ * mobiusEPos ζ φ - mobiusENeg ζ φ) /
    (mobiusDNeg ζ φ - mobiusC N n φ ζ * mobiusDPos ζ φ)

/-- Definitional expansion of `tanSqX`. -/
lemma tanSqX_def (N : ℕ) (n : ℤ) (φ ζ : ℝ) :
    tanSqX N n φ ζ =
      (mobiusC N n φ ζ * mobiusEPos ζ φ - mobiusENeg ζ φ) /
        (mobiusDNeg ζ φ - mobiusC N n φ ζ * mobiusDPos ζ φ) := by
  rfl

private lemma mobiusL_den_ne_zero {ζ : ℝ} (hζ : 0 < ζ) (φ : ℝ) :
    (Real.tanh ζ : ℂ) * (1 - (Real.tan φ : ℂ) ^ 2) + 2 * Complex.I * (Real.tan φ : ℂ) ≠ 0 := by
  have hth : 0 < Real.tanh ζ := (tanh_mem_Ioo hζ).1
  set a : ℝ := Real.tanh ζ * (1 - Real.tan φ ^ 2)
  set b : ℝ := 2 * Real.tan φ
  have hrew :
      (Real.tanh ζ : ℂ) * (1 - (Real.tan φ : ℂ) ^ 2) + 2 * Complex.I * (Real.tan φ : ℂ) =
        (a : ℂ) + Complex.I * (b : ℂ) := by
    simp only [a, b, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  rw [hrew]
  intro h
  have hre := congr_arg Complex.re h
  have him := congr_arg Complex.im h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, Complex.add_im, Complex.mul_im, one_mul, mul_zero,
    Complex.zero_re, Complex.zero_im] at hre him
  have htan : Real.tan φ = 0 := by linarith
  simp only [a, htan, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    mul_one] at hre
  linarith

/-- Representation of $L(\zeta, \phi)$ as
$(\tanh\zeta + i\tan(-2\phi))/(\tanh\zeta - i\tan(-2\phi))$. -/
theorem mobiusL_eq_ratio {ζ φ : ℝ} (hζ : 0 < ζ)
    (hcos1 : Real.cos φ ≠ 0) (hcos2 : Real.cos (2 * φ) ≠ 0) :
    mobiusL ζ φ =
      ((Real.tanh ζ : ℂ) + Complex.I * (Real.tan (-2 * φ) : ℂ)) /
        ((Real.tanh ζ : ℂ) - Complex.I * (Real.tan (-2 * φ) : ℂ)) := by
  have hth : 0 < Real.tanh ζ := (tanh_mem_Ioo hζ).1
  have hcos2_eq : Real.cos (2 * φ) = Real.cos φ ^ 2 * (1 - Real.tan φ ^ 2) := by
    rw [two_mul, Real.cos_add, Real.tan_eq_sin_div_cos]
    field_simp [hcos1]
  have h1sub : 1 - Real.tan φ ^ 2 ≠ 0 := fun h0 ↦
    hcos2 (by rw [hcos2_eq, h0, mul_zero])
  have htan2 : Real.tan (-2 * φ) = -(2 * Real.tan φ) / (1 - Real.tan φ ^ 2) := by
    rw [neg_mul, Real.tan_neg, Real.tan_eq_sin_div_cos, two_mul, Real.sin_add, Real.cos_add,
      Real.tan_eq_sin_div_cos]
    field_simp [hcos1, h1sub]; ring
  have htan2C : (Real.tan (-2 * φ) : ℂ) =
      -(2 * (Real.tan φ : ℂ)) / (1 - (Real.tan φ : ℂ) ^ 2) := by
    rw [htan2]
    simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
  have h1subC : 1 - (Real.tan φ : ℂ) ^ 2 ≠ 0 := by
    have : ((1 - Real.tan φ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1sub
    simpa only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow] using this
  rw [mobiusL_def, div_eq_div_iff (mobiusL_den_ne_zero hζ φ)
    (complex_ofReal_sub_I_mul_ne_zero hth.ne' _), htan2C]
  field_simp [h1subC]; ring

/-- Squared identity for $L(\zeta, \phi)$ matching the double-angle tangent ratio. -/
theorem mobiusL_sq_eq_ratio {ζ φ : ℝ} (hζ : 0 < ζ)
    (hcos1 : Real.cos φ ≠ 0) (hcos2 : Real.cos (2 * φ) ≠ 0) :
    mobiusL ζ φ ^ 2 =
      (((Real.tanh ζ : ℂ) + Complex.I * (Real.tan (-2 * φ) : ℂ)) /
        ((Real.tanh ζ : ℂ) - Complex.I * (Real.tan (-2 * φ) : ℂ))) ^ 2 := by
  rw [mobiusL_eq_ratio hζ hcos1 hcos2]

private lemma tan_add_sub_of_prod_ne_zero {x φ : ℝ} (hcosx : Real.cos x ≠ 0)
    (hcosφ : Real.cos φ ≠ 0) (hprod : 1 - Real.tan x ^ 2 * Real.tan φ ^ 2 ≠ 0) :
    1 - Real.tan x * Real.tan φ ≠ 0 ∧ 1 + Real.tan x * Real.tan φ ≠ 0 ∧
    Real.tan (x + φ) = (Real.tan x + Real.tan φ) / (1 - Real.tan x * Real.tan φ) ∧
    Real.tan (x - φ) = (Real.tan x - Real.tan φ) / (1 + Real.tan x * Real.tan φ) := by
  have hmul : (1 - Real.tan x * Real.tan φ) * (1 + Real.tan x * Real.tan φ) =
      1 - Real.tan x ^ 2 * Real.tan φ ^ 2 := by ring
  have h1 : 1 - Real.tan x * Real.tan φ ≠ 0 := fun h ↦ by
    rw [h, zero_mul] at hmul; exact hprod hmul.symm
  have h2 : 1 + Real.tan x * Real.tan φ ≠ 0 := fun h ↦ by
    rw [h, mul_zero] at hmul; exact hprod hmul.symm
  have hcos_add : Real.cos (x + φ) ≠ 0 := by
    rw [Real.cos_add]; intro h0; apply h1
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    field_simp [hcosx, hcosφ]; rw [h0, mul_zero]
  have hcos_sub : Real.cos (x - φ) ≠ 0 := by
    rw [Real.cos_sub]; intro h0; apply h2
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    field_simp [hcosx, hcosφ]; rw [h0, mul_zero]
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [Real.tan_eq_sin_div_cos, Real.sin_add, Real.cos_add,
      Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    field_simp [hcosx, hcosφ, hcos_add, h1]
  · rw [Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub,
      Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    field_simp [hcosx, hcosφ, hcos_sub, h2]

/-- Non-vanishing of the denominator $E(\zeta, \phi)_+ + D(\zeta, \phi)_+ \tan^2 x$
whenever $\zeta > 0$ and $1 - \tan^2 x \tan^2\phi \ne 0$. -/
theorem mobiusLinear_den_ne_zero {ζ x φ : ℝ} (hζ : 0 < ζ)
    (hprod : 1 - Real.tan x ^ 2 * Real.tan φ ^ 2 ≠ 0) :
    mobiusEPos ζ φ + mobiusDPos ζ φ * (Real.tan x : ℂ) ^ 2 ≠ 0 := by
  have ht : 0 < Real.tanh (ζ / 2) := (tanh_half_mem_Ioo hζ).1
  set u := Real.tan x
  set v := Real.tan φ
  have hmul : (1 + u * v) * (1 - u * v) = 1 - u ^ 2 * v ^ 2 := by ring
  have hp1 : 1 + u * v ≠ 0 := fun h ↦ by rw [h, zero_mul] at hmul; exact hprod hmul.symm
  have hp2 : 1 - u * v ≠ 0 := fun h ↦ by rw [h, mul_zero] at hmul; exact hprod hmul.symm
  have hfac : mobiusEPos ζ φ + mobiusDPos ζ φ * (u : ℂ) ^ 2 =
      ((Real.tanh (ζ / 2) * (1 + u * v) : ℝ) - Complex.I * ((u - v : ℝ) : ℂ)) *
        ((Real.tanh (ζ / 2) * (1 - u * v) : ℝ) + Complex.I * ((u + v : ℝ) : ℂ)) := by
    rw [mobiusEPos_def, mobiusDPos_def]
    simp only [u, v, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_one]
    ring_nf; simp [Complex.I_sq]; ring
  rw [hfac]
  exact mul_ne_zero (complex_ofReal_sub_I_mul_ne_zero (mul_ne_zero ht.ne' hp1) _)
    (complex_ofReal_add_I_mul_ne_zero (mul_ne_zero ht.ne' hp2) _)

/-- Reduction of the complex product ratio to a linear-fractional expression in $\tan^2 x$. -/
theorem mobiusLHS_eq_linear_fractional {ζ x φ : ℝ} (hζ : 0 < ζ)
    (hcosx : Real.cos x ≠ 0) (hcosφ : Real.cos φ ≠ 0)
    (hprod : 1 - Real.tan x ^ 2 * Real.tan φ ^ 2 ≠ 0) :
    mobiusLHS x φ ζ =
      (mobiusENeg ζ φ + mobiusDNeg ζ φ * (Real.tan x : ℂ) ^ 2) /
        (mobiusEPos ζ φ + mobiusDPos ζ φ * (Real.tan x : ℂ) ^ 2) := by
  have ht : 0 < Real.tanh (ζ / 2) := (tanh_half_mem_Ioo hζ).1
  rcases tan_add_sub_of_prod_ne_zero hcosx hcosφ hprod with ⟨h1, h2, hadd, hsub⟩
  have hdenLHS :
      ((Real.tanh (ζ / 2) : ℂ) - Complex.I * (Real.tan (x - φ) : ℂ)) *
        ((Real.tanh (ζ / 2) : ℂ) + Complex.I * (Real.tan (x + φ) : ℂ)) ≠ 0 :=
    mul_ne_zero (complex_ofReal_sub_I_mul_ne_zero ht.ne' _)
      (complex_ofReal_add_I_mul_ne_zero ht.ne' _)
  rw [mobiusLHS_def, div_eq_div_iff hdenLHS (mobiusLinear_den_ne_zero hζ hprod),
    hadd, hsub, mobiusEPos_def, mobiusENeg_def, mobiusDPos_def, mobiusDNeg_def]
  simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_mul]
  have h1C : (1 - (Real.tan x : ℂ) * (Real.tan φ : ℂ)) ≠ 0 := by
    have : ((1 - Real.tan x * Real.tan φ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1
    simpa only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul] using this
  have h2C : (1 + (Real.tan x : ℂ) * (Real.tan φ : ℂ)) ≠ 0 := by
    have : ((1 + Real.tan x * Real.tan φ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2
    simpa only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul] using this
  field_simp [h1C, h2C]
  ring_nf; simp [Complex.I_sq]

/-- Equivalence between the linear-fractional Möbius equation in $X$ and `X = tanSqX N n φ ζ`. -/
theorem tanSqX_eq_tan_sq {N : ℕ} {n : ℤ} {φ ζ : ℝ} {X : ℂ}
    (hden : mobiusDNeg ζ φ - mobiusC N n φ ζ * mobiusDPos ζ φ ≠ 0)
    (hE : mobiusEPos ζ φ + mobiusDPos ζ φ * X ≠ 0) :
    (mobiusENeg ζ φ + mobiusDNeg ζ φ * X) / (mobiusEPos ζ φ + mobiusDPos ζ φ * X) =
        mobiusC N n φ ζ ↔
      X = tanSqX N n φ ζ := by
  rw [tanSqX_def, div_eq_iff hE]
  constructor
  · intro h; apply eq_div_of_mul_eq hden; linear_combination h
  · intro h
    have hmul : (mobiusDNeg ζ φ - mobiusC N n φ ζ * mobiusDPos ζ φ) * X =
        mobiusC N n φ ζ * mobiusEPos ζ φ - mobiusENeg ζ φ := by
      rw [h, mul_div_cancel₀ _ hden]
    linear_combination hmul

/-- Solution of the Möbius equation for $\tan^2 x$ whenever $\zeta > 0$,
$1 - \tan^2 x \tan^2\phi \ne 0$, and the denominator $D_- - C D_+$ is nonzero. -/
theorem tan_sq_eq_tanSqX_of_mobiusLHS {N : ℕ} {n : ℤ} {ζ x φ : ℝ} (hζ : 0 < ζ)
    (hcosx : Real.cos x ≠ 0) (hcosφ : Real.cos φ ≠ 0)
    (hprod : 1 - Real.tan x ^ 2 * Real.tan φ ^ 2 ≠ 0)
    (hden : mobiusDNeg ζ φ - mobiusC N n φ ζ * mobiusDPos ζ φ ≠ 0)
    (hEq : mobiusLHS x φ ζ = mobiusC N n φ ζ) :
    (Real.tan x : ℂ) ^ 2 = tanSqX N n φ ζ := by
  rw [mobiusLHS_eq_linear_fractional hζ hcosx hcosφ hprod] at hEq
  exact (tanSqX_eq_tan_sq hden (mobiusLinear_den_ne_zero hζ hprod)).mp hEq

/-- The unimodular factor $L(\zeta, \phi)$ has norm $1$ for all $\zeta > 0$. -/
theorem norm_mobiusL_eq_one (φ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    ‖mobiusL ζ φ‖ = 1 := by
  rw [mobiusL_def, norm_div]
  set z : ℂ :=
    (Real.tanh ζ : ℂ) * (1 - (Real.tan φ : ℂ) ^ 2) + 2 * Complex.I * (Real.tan φ : ℂ)
  have hconj :
      (Real.tanh ζ : ℂ) * (1 - (Real.tan φ : ℂ) ^ 2) - 2 * Complex.I * (Real.tan φ : ℂ) =
        starRingEnd ℂ z := by
    simp only [z, map_add, map_mul, map_sub, map_one, map_pow, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I]
    ring
  rw [hconj, Complex.norm_conj]
  exact div_self (norm_ne_zero_iff.mpr (mobiusL_den_ne_zero hζ φ))

/-- The coefficient `mobiusC N n φ ζ` lies on the unit circle for all $N \ge 1$ and
$\zeta > 0$. -/
theorem norm_mobiusC_eq_one (N : ℕ) (hN : 0 < N) (n : ℤ) (φ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    ‖mobiusC N n φ ζ‖ = 1 := by
  rw [mobiusC_def, norm_mul]
  have hexp_re : (2 * Real.pi * Complex.I * (n : ℂ) / (N : ℂ)).re = 0 := by
    have hdiv :
        2 * Real.pi * Complex.I * (n : ℂ) / (N : ℂ) =
          (((2 * Real.pi * (n : ℝ) / (N : ℝ) : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    rw [hdiv]; simp
  have hnorm_exp : ‖Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (N : ℂ))‖ = 1 := by
    rw [Complex.norm_exp, hexp_re, Real.exp_zero]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcpow_arg : (1 : ℂ) / (N : ℂ) = (((1 : ℝ) / (N : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  have hnorm_cpow : ‖(mobiusL ζ φ ^ 2) ^ ((1 : ℂ) / (N : ℂ))‖ = 1 := by
    rw [hcpow_arg, Complex.norm_cpow_of_imp (fun _ hre ↦
        absurd hre (by simpa [Complex.ofReal_re] using (one_div_pos.mpr hNpos).ne')),
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one,
      norm_pow, norm_mobiusL_eq_one φ hζ, one_pow, Real.one_rpow]
  rw [hnorm_exp, hnorm_cpow, mul_one]

private lemma mobiusE_conj (ζ φ : ℝ) :
    starRingEnd ℂ (mobiusEPos ζ φ) = mobiusENeg ζ φ ∧
    starRingEnd ℂ (mobiusENeg ζ φ) = mobiusEPos ζ φ := by
  rw [mobiusEPos_def, mobiusENeg_def]
  constructor <;>
  · simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring

private lemma mobiusD_conj (ζ φ : ℝ) :
    starRingEnd ℂ (mobiusDPos ζ φ) = mobiusDNeg ζ φ ∧
    starRingEnd ℂ (mobiusDNeg ζ φ) = mobiusDPos ζ φ := by
  rw [mobiusDPos_def, mobiusDNeg_def]
  constructor <;>
  · simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_one, map_ofNat,
      Complex.conj_ofReal, Complex.conj_I]
    ring

/-- The rational expression `tanSqX N n φ ζ` is purely real whenever $N \ge 1$, $\zeta > 0$,
and its denominator is nonzero. -/
theorem tanSqX_im_eq_zero (N : ℕ) (hN : 0 < N) (n : ℤ) (φ : ℝ) {ζ : ℝ} (hζ : 0 < ζ)
    (hden : mobiusDNeg ζ φ - mobiusC N n φ ζ * mobiusDPos ζ φ ≠ 0) :
    (tanSqX N n φ ζ).im = 0 := by
  have hnormC : ‖mobiusC N n φ ζ‖ = 1 := norm_mobiusC_eq_one N hN n φ hζ
  have hCmul : mobiusC N n φ ζ * starRingEnd ℂ (mobiusC N n φ ζ) = 1 := by
    have hns : Complex.normSq (mobiusC N n φ ζ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnormC, one_pow]
    apply Complex.ext
    · simpa [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply, sq] using hns
    · simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  have hE := mobiusE_conj ζ φ
  have hD := mobiusD_conj ζ φ
  have hden_conj : mobiusDPos ζ φ - starRingEnd ℂ (mobiusC N n φ ζ) * mobiusDNeg ζ φ ≠ 0 := by
    have h := star_ne_zero.mpr hden
    change starRingEnd ℂ (mobiusDNeg ζ φ - mobiusC N n φ ζ * mobiusDPos ζ φ) ≠ 0 at h
    simpa only [map_sub, map_mul, hD.1, hD.2] using h
  have hconj_eq : starRingEnd ℂ (tanSqX N n φ ζ) = tanSqX N n φ ζ := by
    rw [tanSqX_def, map_div₀, map_sub, map_mul, map_sub, map_mul, hE.1, hE.2, hD.1, hD.2,
      div_eq_div_iff hden_conj hden]
    linear_combination
      (mobiusEPos ζ φ * mobiusDNeg ζ φ - mobiusENeg ζ φ * mobiusDPos ζ φ) * hCmul
  have him := congr_arg Complex.im hconj_eq
  rw [Complex.conj_im] at him
  linarith

/-! ## Counting Function Equations, Quantum-Number Difference, and Counterexample -/

/-- For $N \ge 1$ and $|\gamma\zeta| < \pi/2$, any real solution of the logarithmic BAE
satisfies $2\pi W(x, \gamma, \zeta) = \frac{\pi}{N}(J_1 + J_2)$. -/
theorem two_pi_mul_countingW_eq_sum_bqn {N : ℕ} (hN : 0 < N) {ζ J₁ J₂ x γ : ℝ}
    (hγζ : |γ * ζ| < Real.pi / 2)
    (hBAE : SatisfiesLogBAE N ζ J₁ J₂ (x - γ * ζ / 2) (x + γ * ζ / 2)) :
    2 * Real.pi * countingW N x γ ζ = Real.pi / N * (J₁ + J₂) := by
  rw [abs_lt] at hγζ
  have hgNeg : gaussFloor (-(γ * ζ)) = 0 := gaussFloor_eq_zero (by linarith) (by linarith)
  have hgPos : gaussFloor (γ * ζ) = 0 := gaussFloor_eq_zero (by linarith) (by linarith)
  rw [satisfiesLogBAE_iff, satisfiesLogBAE1_iff, satisfiesLogBAE2_iff] at hBAE
  rcases hBAE with ⟨h1, h2⟩
  rw [show (x - γ * ζ / 2) - (x + γ * ζ / 2) = -(γ * ζ) by ring, hgNeg] at h1
  rw [show (x + γ * ζ / 2) - (x - γ * ζ / 2) = γ * ζ by ring, hgPos] at h2
  simp only [Real.tan_neg, neg_div, Real.arctan_neg, Int.cast_zero, mul_zero, add_zero] at h1 h2
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [two_pi_mul_countingW, hgNeg]
  simp only [Int.cast_zero, mul_zero, sub_zero]
  field_simp [hNne] at h1 h2 ⊢
  linear_combination h1 + h2

/-- Whenever $\mu_1$ and $\mu_2(\mu_1)$ satisfy the second logarithmic BAE with $N > 0$, the
height function evaluates identically to $J_2$. -/
theorem heightFn_eq_of_satisfiesLogBAE2 {N : ℕ} (hN : 0 < N) {ζ J₂ μ₁ : ℝ}
    (h2 : SatisfiesLogBAE2 N ζ J₂ μ₁ (mu2 N ζ μ₁)) :
    heightFn N ζ μ₁ = J₂ := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [satisfiesLogBAE2_iff] at h2
  rw [heightFn_def]
  have hmul := congr_arg (fun t ↦ (N : ℝ) / (2 * Real.pi) * t) h2
  field_simp [hNne, Real.pi_ne_zero] at hmul ⊢
  linarith

/-- When $J_1 = J_2$ and $x + \gamma\zeta/2 = \mu_2(\zeta, x - \gamma\zeta/2)$, the counting
function satisfies $2\pi W = 2 \cdot \frac{\pi}{N} h$, twice the formula claimed in the source. -/
theorem two_pi_mul_countingW_eq_two_mul_heightFn {N : ℕ} (hN : 0 < N) {ζ J x γ : ℝ}
    (hγζ : |γ * ζ| < Real.pi / 2)
    (hmu2 : x + γ * ζ / 2 = mu2 N ζ (x - γ * ζ / 2))
    (hBAE : SatisfiesLogBAE N ζ J J (x - γ * ζ / 2) (x + γ * ζ / 2)) :
    2 * Real.pi * countingW N x γ ζ =
      2 * (Real.pi / N * heightFn N ζ (x - γ * ζ / 2)) := by
  have hsum := two_pi_mul_countingW_eq_sum_bqn hN hγζ hBAE
  have hh : heightFn N ζ (x - γ * ζ / 2) = J := by
    apply heightFn_eq_of_satisfiesLogBAE2 hN
    rw [← hmu2]
    exact (satisfiesLogBAE_iff _ _ _ _ _ _).mp hBAE |>.2
  rw [hh, hsum]; ring

/-- Counting-function characterization of the first logarithmic BAE and the quantum-number
difference $J_1 - J_2 = n$ under $|\gamma\zeta| < \pi/2$. -/
theorem satisfiesLogBAE_of_countingW_and_im {N : ℕ} (hN : 0 < N) {n : ℤ} {ζ J₁ J₂ x γ : ℝ}
    (hγζ : |γ * ζ| < Real.pi / 2)
    (hphase :
      2 * Real.arctan (Real.tan (x - γ * ζ / 2) / Real.tanh (ζ / 2)) -
        2 * Real.arctan (Real.tan (x + γ * ζ / 2) / Real.tanh (ζ / 2)) =
        2 * Real.pi * (n : ℝ) / N - 4 / N * Real.arctan (Real.tan (γ * ζ) / Real.tanh ζ))
    (hW : 2 * Real.pi / N * J₁ = 2 * Real.pi * countingW N x γ ζ + Real.pi * (n : ℝ) / N) :
    SatisfiesLogBAE1 N ζ J₁ (x - γ * ζ / 2) (x + γ * ζ / 2) ∧
    (SatisfiesLogBAE N ζ J₁ J₂ (x - γ * ζ / 2) (x + γ * ζ / 2) → J₁ - J₂ = (n : ℝ)) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hγζ' := abs_lt.mp hγζ
  have hgNeg : gaussFloor (-(γ * ζ)) = 0 := gaussFloor_eq_zero (by linarith) (by linarith)
  constructor
  · rw [satisfiesLogBAE1_iff]
    rw [two_pi_mul_countingW, hgNeg] at hW
    simp only [Int.cast_zero, mul_zero, sub_zero] at hW
    rw [show (x - γ * ζ / 2) - (x + γ * ζ / 2) = -(γ * ζ) by ring, hgNeg]
    simp only [Real.tan_neg, neg_div, Real.arctan_neg, Int.cast_zero, mul_zero, add_zero]
    linear_combination (1 / 2 : ℝ) * hphase - hW
  · intro hBAE
    have hsum := two_pi_mul_countingW_eq_sum_bqn hN hγζ hBAE
    rw [hsum] at hW
    have hmul := congr_arg (fun t ↦ (N : ℝ) / Real.pi * t) hW
    field_simp [hNne, Real.pi_ne_zero] at hmul
    linarith

/-- Bridge from the lifted phase equation to the complex Möbius constraint `mobiusLHS = mobiusC`
within the principal logarithm domain $|\tan(\gamma\zeta)| < \tanh\zeta$. -/
theorem mobiusLHS_eq_mobiusC_of_phase {N : ℕ} (hN : 0 < N) {n : ℤ} {ζ x γ : ℝ}
    (hζ : 0 < ζ) (hγζ : |γ * ζ| < Real.pi / 2)
    (htan : |Real.tan (γ * ζ)| < Real.tanh ζ)
    (hphase :
      2 * Real.arctan (Real.tan (x - γ * ζ / 2) / Real.tanh (ζ / 2)) -
        2 * Real.arctan (Real.tan (x + γ * ζ / 2) / Real.tanh (ζ / 2)) =
        2 * Real.pi * (n : ℝ) / N - 4 / N * Real.arctan (Real.tan (γ * ζ) / Real.tanh ζ)) :
    mobiusLHS x (γ * ζ / 2) ζ = mobiusC N n (γ * ζ / 2) ζ := by
  have hNneC : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr hN.ne')
  have hsplit := (two_mul_arctan_eq_counting_split hζ (x - γ * ζ / 2) (x + γ * ζ / 2)).2
  rw [mobiusLHS_def, ← hsplit]
  have hbd := abs_lt.mp hγζ
  have hcos1 : Real.cos (γ * ζ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hcos2 : Real.cos (2 * (γ * ζ / 2)) ≠ 0 := by
    rw [show 2 * (γ * ζ / 2) = γ * ζ by ring]
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hth : 0 < Real.tanh ζ := (tanh_mem_Ioo hζ).1
  have hL : mobiusL ζ (γ * ζ / 2) ^ 2 =
      Complex.exp (-4 * Complex.I * (Real.arctan (Real.tan (γ * ζ) / Real.tanh ζ) : ℂ)) := by
    rw [mobiusL_sq_eq_ratio hζ hcos1 hcos2, show -2 * (γ * ζ / 2) = -(γ * ζ) by ring,
      Real.tan_neg, ← complex_exp_two_I_arctan hth (-Real.tan (γ * ζ)), neg_div,
      Real.arctan_neg, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hα_bd : |Real.arctan (Real.tan (γ * ζ) / Real.tanh ζ)| < Real.pi / 4 := by
    have hlt1 : |Real.tan (γ * ζ) / Real.tanh ζ| < 1 := by
      rw [abs_div, abs_of_pos hth, div_lt_one hth]; exact htan
    rw [abs_lt] at hlt1 ⊢
    rw [← Real.arctan_one, ← Real.arctan_neg]
    exact ⟨Real.arctan_strictMono hlt1.1, Real.arctan_strictMono hlt1.2⟩
  have himL : (-4 * Complex.I * (Real.arctan (Real.tan (γ * ζ) / Real.tanh ζ) : ℂ)).im =
      -4 * Real.arctan (Real.tan (γ * ζ) / Real.tanh ζ) := by
    simp only [Complex.mul_im, Complex.neg_re, Complex.re_ofNat, Complex.I_re, Complex.neg_im,
      Complex.im_ofNat, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hlogL : Complex.log (mobiusL ζ (γ * ζ / 2) ^ 2) =
      -4 * Complex.I * (Real.arctan (Real.tan (γ * ζ) / Real.tanh ζ) : ℂ) := by
    have ha := abs_lt.mp hα_bd
    rw [hL]
    exact Complex.log_exp (by rw [himL]; linarith) (by rw [himL]; linarith)
  have hLne : mobiusL ζ (γ * ζ / 2) ^ 2 ≠ 0 := by rw [hL]; exact Complex.exp_ne_zero _
  rw [mobiusC_def, Complex.cpow_def_of_ne_zero hLne, hlogL, ← Complex.exp_add]
  congr 1
  have hphaseC :
      ((2 * Real.arctan (Real.tan (x - γ * ζ / 2) / Real.tanh (ζ / 2)) -
          2 * Real.arctan (Real.tan (x + γ * ζ / 2) / Real.tanh (ζ / 2)) : ℝ) : ℂ) =
        ((2 * Real.pi * (n : ℝ) / N -
          4 / N * Real.arctan (Real.tan (γ * ζ) / Real.tanh ζ) : ℝ) : ℂ) := by
    exact_mod_cast hphase
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_natCast, Complex.ofReal_intCast] at hphaseC
  have hleft :
      2 * Complex.I *
          ((Real.arctan (Real.tan (x - γ * ζ / 2) / Real.tanh (ζ / 2)) : ℂ) -
            (Real.arctan (Real.tan (x + γ * ζ / 2) / Real.tanh (ζ / 2)) : ℂ)) =
        Complex.I *
          (2 * (Real.pi : ℂ) * (n : ℂ) / (N : ℂ) -
            4 / (N : ℂ) * (Real.arctan (Real.tan (γ * ζ) / Real.tanh ζ) : ℂ)) := by
    rw [← hphaseC]; ring
  rw [Complex.ofReal_sub, hleft]
  field_simp [hNneC]; ring

/-- Combined bridge to the complex multiplicative BAE when valid quantum numbers and
non-singular rapidities satisfy the logarithmic BAE and counting-function equation. -/
theorem satisfiesMultBAE_of_countingW_and_im {N : ℕ} (hN : 0 < N) {n : ℤ} {ζ J₁ J₂ x γ : ℝ}
    (hζ : 0 < ζ) (hγζ : |γ * ζ| < Real.pi / 2)
    (hJ₁ : IsValidBQN N J₁) (hJ₂ : IsValidBQN N J₂)
    (hc1 : Real.cos (x - γ * ζ / 2) ≠ 0) (hc2 : Real.cos (x + γ * ζ / 2) ≠ 0)
    (hBAE : SatisfiesLogBAE N ζ J₁ J₂ (x - γ * ζ / 2) (x + γ * ζ / 2))
    (hW : 2 * Real.pi / N * J₁ = 2 * Real.pi * countingW N x γ ζ + Real.pi * (n : ℝ) / N) :
    SatisfiesMultBAE N ζ ((x - γ * ζ / 2 : ℝ) : ℂ) ((x + γ * ζ / 2 : ℝ) : ℂ) ∧
    J₁ - J₂ = (n : ℝ) := by
  have hcd : Real.cos ((x - γ * ζ / 2) - (x + γ * ζ / 2)) ≠ 0 := by
    have hbd := abs_lt.mp hγζ
    rw [show (x - γ * ζ / 2) - (x + γ * ζ / 2) = -(γ * ζ) by ring, Real.cos_neg]
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  refine ⟨satisfiesMultBAE_of_satisfiesLogBAE hN hζ hJ₁ hJ₂ hc1 hc2 hcd hBAE, ?_⟩
  have hsum := two_pi_mul_countingW_eq_sum_bqn hN hγζ hBAE
  rw [hsum] at hW
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hmul := congr_arg (fun t ↦ (N : ℝ) / Real.pi * t) hW
  field_simp [hNne, Real.pi_ne_zero] at hmul
  linarith

/-- Explicit valid BAE solution ($N = 4$, $\zeta = 1$, $J_1 = J_2 = 3/2$, $\gamma = 0$) where the
counting function equals twice the claimed height-function relation. -/
theorem erratum_countingW_witness :
    let x := Real.arctan (Real.tanh (1 / 2 : ℝ) * Real.tan (3 * Real.pi / 8))
    IsValidBQN 4 (3 / 2) ∧ Real.cos x ≠ 0 ∧ mu2 4 1 x = x ∧
    SatisfiesLogBAE 4 1 (3 / 2) (3 / 2) x x ∧
    2 * Real.pi * countingW 4 x 0 1 ≠ Real.pi / 4 * heightFn 4 1 x := by
  intro x
  have hpi : 0 < Real.pi := Real.pi_pos
  have htpos : 0 < Real.tanh (1 / 2 : ℝ) := (tanh_half_mem_Ioo one_pos).1
  have hcosx : Real.cos x ≠ 0 := (Real.cos_arctan_pos _).ne'
  have h38 : 3 * Real.pi / 8 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith
  have harc_div : Real.arctan (Real.tan x / Real.tanh (1 / 2 : ℝ)) = 3 * Real.pi / 8 := by
    rw [Real.tan_arctan, mul_div_cancel_left₀ _ htpos.ne']
    exact Real.arctan_tan h38.1 h38.2
  have hA : phaseA 4 1 x = 3 * Real.pi / 2 := by
    rw [phaseA_def]; norm_num [one_div]; rw [harc_div]; ring
  have h3pi2 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
  have hsinA : Real.sin (phaseA 4 1 x) = -1 := by
    rw [hA, h3pi2, Real.sin_add_pi, Real.sin_pi_div_two]
  have hcosA : Real.cos (phaseA 4 1 x) = 0 := by
    rw [hA, h3pi2, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have hmu2 : mu2 4 1 x = x := by
    rw [mu2_def, mu2Tan_def, hsinA, hcosA]
    simp only [mul_neg, mul_one, mul_zero, add_zero, sub_zero, neg_div_neg_eq, div_one]
    exact Real.arctan_tan (Real.neg_pi_div_two_lt_arctan _) (Real.arctan_lt_pi_div_two _)
  have hvalid : IsValidBQN 4 (3 / 2) := by rw [isValidBQN_iff]; exact ⟨0, by norm_num⟩
  have hBAE1 : SatisfiesLogBAE1 4 1 (3 / 2) x x := by
    rw [satisfiesLogBAE1_iff, sub_self, Real.tan_zero, zero_div, Real.arctan_zero,
      gaussFloor_eq_zero (by linarith) (by linarith)]
    norm_num [one_div]; rw [harc_div]; ring
  have hBAE : SatisfiesLogBAE 4 1 (3 / 2) (3 / 2) x x := by
    rw [satisfiesLogBAE_iff]
    refine ⟨hBAE1, ?_⟩
    rw [satisfiesLogBAE2_iff, sub_self, Real.tan_zero, zero_div, Real.arctan_zero,
      gaussFloor_eq_zero (by linarith) (by linarith)]
    norm_num [one_div]; rw [harc_div]; ring
  have hW : 2 * Real.pi * countingW 4 x 0 1 = 3 * Real.pi / 4 := by
    rw [two_pi_mul_countingW]
    simp only [zero_mul, zero_div, sub_zero, add_zero, neg_zero]
    rw [gaussFloor_eq_zero (by linarith) (by linarith)]
    norm_num [one_div]; rw [harc_div]; ring
  have hh : heightFn 4 1 x = 3 / 2 := by
    rw [heightFn_def, hmu2, sub_self, Real.tan_zero, zero_div, Real.arctan_zero,
      gaussFloor_eq_zero (by linarith) (by linarith)]
    norm_num [one_div]; rw [harc_div]; field_simp [hpi.ne']; ring
  refine ⟨hvalid, hcosx, hmu2, hBAE, ?_⟩
  rw [hW, hh]
  intro heq; linarith

/-- Counterexample refuting the unscaled counting-function identity
$2\pi W(x, \gamma, \zeta) = \frac{\pi}{N} h(\zeta, x - \gamma\zeta/2)$. -/
theorem erratum_countingW_ne_pi_div_N_heightFn :
    let x := Real.arctan (Real.tanh (1 / 2 : ℝ) * Real.tan (3 * Real.pi / 8))
    2 * Real.pi * countingW 4 x 0 1 ≠ Real.pi / 4 * heightFn 4 1 x :=
  erratum_countingW_witness.2.2.2.2

end Papers.arxiv_2409_05362
