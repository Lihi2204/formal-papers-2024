module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergiy Shklyar,
"First-order planar autoregressive model", arXiv:2402.01563 (v1),
https://arxiv.org/abs/2402.01563v1 (DOI: 10.15559/24-VMSTA263; Modern Stochastics:
Theory and Applications 12(1), 83-121, 2025). Original paper copyright (c) 2024
the author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Integral.Prod

/-!
# First-Order Planar Autoregressive Model: Core Definitions and Random Field Carriers

Foundational definitions, algebraic and trigonometric identities, and second-order $L^2(\Omega, P)$
random field carriers for the first-order planar autoregressive model
$$X_{i,j} = a X_{i-1,j} + b X_{i,j-1} + c X_{i-1,j-1} + \epsilon_{i,j}$$
on the two-dimensional integer lattice $\mathbb{Z}^2$.

## Main declarations

- `planarFactor1`, `planarFactor2`, `planarFactor3`, `planarFactor4`, `planarDiscriminant`:
  the four linear coefficient factors $1 - a - b - c$, $1 - a + b + c$, $1 + a - b + c$,
  $1 + a + b - c$ and their product $D$.
- `planarCharPoly`, `planarDenom`, `planarSpectralDensity`: the characteristic trigonometric
  polynomial, squared-modulus denominator $g(\nu_1, \nu_2)$, and spectral density
  $\sigma_\epsilon^2 / g$.
- `planarAlpha`, `planarBeta`: the axial geometric-decay autocovariance ratios $\alpha$ and
  $\beta$.
- `planarTransferCoeff`, `planarCausalCoeff`: Fourier transfer coefficients $\psi_{k,l}$ on
  $\mathbb{Z}^2$ and explicit causal binomial sums on $\mathbb{N}^2$.
- `IsPlanarStationary`, `planarAutocov`, `planarAutocov_flip_fst`, `planarAutocov_flip_snd`,
  `IsPlanarWhiteNoise`, `IsPlanarARSol`, `HasPlanarSpectralDensity`, `IsPlanarCausal`,
  `IsJointlyPlanarStationary`, `planarFieldSpan`, `IsPlanarPurelyNondeterministic`: canonical
  $L^2(\Omega, P)$ random field predicates and closed Hilbert subspaces.

## Source correspondence

- `\label{eq:difeq1}`, `\label{eq:difeq1a}`: `IsPlanarARSol`.
- `\label{eq:def-sd-1}`, `\label{eq:sdensX}`: `HasPlanarSpectralDensity`,
  `planarSpectralDensity`, `hasPlanarSpectralDensity_iff_cos`,
  `HasPlanarSpectralDensity.planarAutocov_eq_intervalIntegral`.
- `\label{eq:psi-as-int}`: `planarTransferCoeff`, `ofReal_planarTransferCoeff_eq_integral`.
- `\label{eq:ABC-denom}`, `\label{eq:def-auni}`: `planarDenom_eq_trig`,
  `planarBeta`, `planarAlpha`.
- `\label{neq:causal_abscon}`,
  `\label{eq:deff1..f4}`: `IsPlanarCausal`, `planarCausalCoeff`, `planarFactor1`,
  `planarFactor2`, `planarFactor3`, `planarFactor4`.
- `\label{eq:defpndT}`: `planarFieldSpan`, `IsPlanarPurelyNondeterministic`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_01563

open Filter MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ENNReal NNReal ProbabilityTheory Real Topology

/-! ### Coefficient factors, discriminant, and characteristic denominator -/

/-- First linear coefficient factor $f_1 = 1 - a - b - c$ of the planar AR(1) model. -/
def planarFactor1 (a b c : ℝ) : ℝ := 1 - a - b - c

lemma planarFactor1_def (a b c : ℝ) : planarFactor1 a b c = 1 - a - b - c := rfl

@[simp, grind =]
lemma planarFactor1_apply (a b c : ℝ) : planarFactor1 a b c = 1 - a - b - c := rfl

/-- Second linear coefficient factor $f_2 = 1 - a + b + c$ of the planar AR(1) model. -/
def planarFactor2 (a b c : ℝ) : ℝ := 1 - a + b + c

lemma planarFactor2_def (a b c : ℝ) : planarFactor2 a b c = 1 - a + b + c := rfl

@[simp, grind =]
lemma planarFactor2_apply (a b c : ℝ) : planarFactor2 a b c = 1 - a + b + c := rfl

/-- Third linear coefficient factor $f_3 = 1 + a - b + c$ of the planar AR(1) model. -/
def planarFactor3 (a b c : ℝ) : ℝ := 1 + a - b + c

lemma planarFactor3_def (a b c : ℝ) : planarFactor3 a b c = 1 + a - b + c := rfl

@[simp, grind =]
lemma planarFactor3_apply (a b c : ℝ) : planarFactor3 a b c = 1 + a - b + c := rfl

/-- Fourth linear coefficient factor $f_4 = 1 + a + b - c$ of the planar AR(1) model. -/
def planarFactor4 (a b c : ℝ) : ℝ := 1 + a + b - c

lemma planarFactor4_def (a b c : ℝ) : planarFactor4 a b c = 1 + a + b - c := rfl

@[simp, grind =]
lemma planarFactor4_apply (a b c : ℝ) : planarFactor4 a b c = 1 + a + b - c := rfl

/-- Discriminant $D = (1 - a - b - c)(1 - a + b + c)(1 + a - b + c)(1 + a + b - c)$ governing
existence of a stationary solution to the planar AR(1) equation. -/
def planarDiscriminant (a b c : ℝ) : ℝ :=
  planarFactor1 a b c * planarFactor2 a b c * planarFactor3 a b c * planarFactor4 a b c

lemma planarDiscriminant_def (a b c : ℝ) :
    planarDiscriminant a b c =
      planarFactor1 a b c * planarFactor2 a b c * planarFactor3 a b c * planarFactor4 a b c := rfl

@[simp, grind =]
lemma planarDiscriminant_apply (a b c : ℝ) :
    planarDiscriminant a b c =
      (1 - a - b - c) * (1 - a + b + c) * (1 + a - b + c) * (1 + a + b - c) := rfl

/-- The four linear planar factors sum identically to $4$. -/
theorem sum_planarFactors (a b c : ℝ) :
    planarFactor1 a b c + planarFactor2 a b c + planarFactor3 a b c + planarFactor4 a b c = 4 := by
  simp only [planarFactor1_apply, planarFactor2_apply, planarFactor3_apply, planarFactor4_apply]
  ring

/-- First difference-of-squares representation $(1 + a^2 - b^2 - c^2)^2 - 4(a + b c)^2 = D$. -/
theorem sq_sub_four_mul_sq_eq_planarDiscriminant_first (a b c : ℝ) :
    (1 + a ^ 2 - b ^ 2 - c ^ 2) ^ 2 - 4 * (a + b * c) ^ 2 = planarDiscriminant a b c := by
  simp only [planarDiscriminant_apply]
  ring

/-- Second difference-of-squares representation $(1 - a^2 + b^2 - c^2)^2 - 4(a c + b)^2 = D$. -/
theorem sq_sub_four_mul_sq_eq_planarDiscriminant_second (a b c : ℝ) :
    (1 - a ^ 2 + b ^ 2 - c ^ 2) ^ 2 - 4 * (a * c + b) ^ 2 = planarDiscriminant a b c := by
  simp only [planarDiscriminant_apply]
  ring

/-- Symmetric difference-of-squares representation $(1 + c^2 - a^2 - b^2)^2 - 4(a b + c)^2 = D$. -/
theorem sq_sub_four_mul_sq_eq_planarDiscriminant_sym (a b c : ℝ) :
    (1 + c ^ 2 - a ^ 2 - b ^ 2) ^ 2 - 4 * (a * b + c) ^ 2 = planarDiscriminant a b c := by
  simp only [planarDiscriminant_apply]
  ring

/-- Characteristic polynomial
$g_1(\nu_1, \nu_2) = 1 - a e^{2\pi \mathrm{i}\nu_1} - b e^{2\pi \mathrm{i}\nu_2} -
c e^{2\pi \mathrm{i}(\nu_1 + \nu_2)}$ of the planar AR(1) model. -/
noncomputable def planarCharPoly (a b c : ℝ) (ν : ℝ × ℝ) : ℂ :=
  1 - (a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν.1) -
    (b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν.2) -
    (c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (ν.1 + ν.2))

lemma planarCharPoly_def (a b c : ℝ) :
    planarCharPoly a b c = fun ν ↦
      1 - (a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν.1) -
        (b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν.2) -
        (c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (ν.1 + ν.2)) := rfl

@[simp, grind =]
lemma planarCharPoly_apply (a b c : ℝ) (ν : ℝ × ℝ) :
    planarCharPoly a b c ν =
      1 - (a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν.1) -
        (b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν.2) -
        (c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (ν.1 + ν.2)) := rfl

/-- Complex conjugation of the characteristic polynomial corresponds to frequency negation. -/
theorem conj_planarCharPoly (a b c : ℝ) (ν : ℝ × ℝ) :
    conj (planarCharPoly a b c ν) = planarCharPoly a b c (-ν) := by
  simp only [planarCharPoly_apply, map_sub, map_one, map_mul, map_add, map_ofNat,
    Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, Prod.fst_neg, Prod.snd_neg,
    Complex.ofReal_neg]
  congr 1
  · congr 1
    · congr 2; simp only [mul_neg, neg_mul]
    · congr 2; simp only [mul_neg, neg_mul]
  · congr 2; rw [mul_add, mul_add]; simp only [mul_neg, neg_mul]

/-- Periodicity of `planarCharPoly` by $1$ in the first frequency coordinate. -/
theorem planarCharPoly_add_one_fst (a b c : ℝ) (ν : ℝ × ℝ) :
    planarCharPoly a b c (ν.1 + 1, ν.2) = planarCharPoly a b c ν := by
  have hexp (x : ℝ) :
      Complex.exp (2 * Real.pi * Complex.I * ((x + 1 : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) := by
    push_cast
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((x : ℂ) + 1) =
      2 * Real.pi * Complex.I * x + 2 * Real.pi * Complex.I by ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [planarCharPoly_apply]
  rw [hexp ν.1, show (((ν.1 + 1 : ℝ) : ℂ) + (ν.2 : ℂ)) = (((ν.1 + ν.2) + 1 : ℝ) : ℂ) by
    push_cast; ring, hexp (ν.1 + ν.2), Complex.ofReal_add]

/-- Periodicity of `planarCharPoly` by $1$ in the second frequency coordinate. -/
theorem planarCharPoly_add_one_snd (a b c : ℝ) (ν : ℝ × ℝ) :
    planarCharPoly a b c (ν.1, ν.2 + 1) = planarCharPoly a b c ν := by
  have hexp (x : ℝ) :
      Complex.exp (2 * Real.pi * Complex.I * ((x + 1 : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) := by
    push_cast
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((x : ℂ) + 1) =
      2 * Real.pi * Complex.I * x + 2 * Real.pi * Complex.I by ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [planarCharPoly_apply]
  rw [hexp ν.2, show ((ν.1 : ℂ) + ((ν.2 + 1 : ℝ) : ℂ)) = (((ν.1 + ν.2) + 1 : ℝ) : ℂ) by
    push_cast; ring, hexp (ν.1 + ν.2), Complex.ofReal_add]

/-- Continuity of `planarCharPoly` on $\mathbb{R}^2$. -/
@[continuity, fun_prop]
theorem continuous_planarCharPoly (a b c : ℝ) : Continuous (planarCharPoly a b c) := by
  rw [planarCharPoly_def]
  fun_prop

/-- Squared-modulus spectral denominator $g(\nu_1, \nu_2) = |g_1(\nu_1, \nu_2)|^2$. -/
noncomputable def planarDenom (a b c : ℝ) (ν : ℝ × ℝ) : ℝ :=
  ‖planarCharPoly a b c ν‖ ^ 2

lemma planarDenom_def (a b c : ℝ) :
    planarDenom a b c = fun ν ↦ ‖planarCharPoly a b c ν‖ ^ 2 := rfl

@[simp, grind =]
lemma planarDenom_apply (a b c : ℝ) (ν : ℝ × ℝ) :
    planarDenom a b c ν = ‖planarCharPoly a b c ν‖ ^ 2 := rfl

/-- Nonnegativity of the spectral denominator $g(\nu_1, \nu_2) \ge 0$. -/
theorem planarDenom_nonneg (a b c : ℝ) (ν : ℝ × ℝ) : 0 ≤ planarDenom a b c ν :=
  sq_nonneg _

/-- `planarDenom` vanishes if and only if `planarCharPoly` vanishes. -/
@[grind =]
theorem planarDenom_eq_zero_iff {a b c : ℝ} {ν : ℝ × ℝ} :
    planarDenom a b c ν = 0 ↔ planarCharPoly a b c ν = 0 := by
  rw [planarDenom_apply, sq_eq_zero_iff, norm_eq_zero]

/-- Explicit trigonometric expansion of the spectral denominator $g(\nu_1, \nu_2)$. -/
theorem planarDenom_eq_trig (a b c : ℝ) (ν : ℝ × ℝ) :
    planarDenom a b c ν =
      (1 + a ^ 2 + b ^ 2 + c ^ 2 + 2 * (a * c - b) * Real.cos (2 * Real.pi * ν.2)) +
        2 * ((b * c - a) + (a * b - c) * Real.cos (2 * Real.pi * ν.2)) *
          Real.cos (2 * Real.pi * ν.1) +
        2 * (a * b + c) * Real.sin (2 * Real.pi * ν.1) * Real.sin (2 * Real.pi * ν.2) := by
  rw [planarDenom_apply, Complex.sq_norm, Complex.normSq_apply]
  have hexp (θ : ℝ) :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)) =
        (Real.cos (2 * Real.pi * θ) : ℂ) + (Real.sin (2 * Real.pi * θ) : ℂ) * Complex.I := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) =
      ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [planarCharPoly_apply, ← Complex.ofReal_add ν.1 ν.2, hexp ν.1, hexp ν.2, hexp (ν.1 + ν.2),
    show 2 * Real.pi * (ν.1 + ν.2) = 2 * Real.pi * ν.1 + 2 * Real.pi * ν.2 by ring,
    Real.cos_add, Real.sin_add]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.add_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.add_im]
  have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * ν.1)
  have h2 := Real.sin_sq_add_cos_sq (2 * Real.pi * ν.2)
  linear_combination (a ^ 2 + c ^ 2 * Real.cos (2 * Real.pi * ν.2) ^ 2 +
      c ^ 2 * Real.sin (2 * Real.pi * ν.2) ^ 2 + 2 * a * c * Real.cos (2 * Real.pi * ν.2)) * h1 +
    (b ^ 2 + c ^ 2 + 2 * b * c * Real.cos (2 * Real.pi * ν.1)) * h2

/-- Evenness $g(-\nu) = g(\nu)$ of the spectral denominator. -/
@[grind =]
theorem planarDenom_neg (a b c : ℝ) (ν : ℝ × ℝ) :
    planarDenom a b c (-ν) = planarDenom a b c ν := by
  rw [planarDenom_apply, ← conj_planarCharPoly, RCLike.norm_conj, planarDenom_apply]

/-- Periodicity of `planarDenom` by $1$ in the first frequency coordinate. -/
theorem planarDenom_add_one_fst (a b c : ℝ) (ν : ℝ × ℝ) :
    planarDenom a b c (ν.1 + 1, ν.2) = planarDenom a b c ν := by
  simp only [planarDenom_apply, planarCharPoly_add_one_fst]

/-- Periodicity of `planarDenom` by $1$ in the second frequency coordinate. -/
theorem planarDenom_add_one_snd (a b c : ℝ) (ν : ℝ × ℝ) :
    planarDenom a b c (ν.1, ν.2 + 1) = planarDenom a b c ν := by
  simp only [planarDenom_apply, planarCharPoly_add_one_snd]

/-- Continuity of `planarDenom` on $\mathbb{R}^2$. -/
@[continuity, fun_prop]
theorem continuous_planarDenom (a b c : ℝ) : Continuous (planarDenom a b c) := by
  rw [planarDenom_def]
  exact (continuous_planarCharPoly a b c).norm.pow 2

/-- Candidate spectral density $f_X(\nu_1, \nu_2) = \sigma^2 / g(\nu_1, \nu_2)$ of a stationary
solution to the planar AR(1) equation. -/
noncomputable def planarSpectralDensity (a b c σSq : ℝ) (ν : ℝ × ℝ) : ℝ :=
  σSq / planarDenom a b c ν

lemma planarSpectralDensity_def (a b c σSq : ℝ) :
    planarSpectralDensity a b c σSq = fun ν ↦ σSq / planarDenom a b c ν := rfl

@[simp, grind =]
lemma planarSpectralDensity_apply (a b c σSq : ℝ) (ν : ℝ × ℝ) :
    planarSpectralDensity a b c σSq ν = σSq / planarDenom a b c ν := rfl

/-- Evenness of `planarSpectralDensity` under frequency negation. -/
@[grind =]
theorem planarSpectralDensity_neg (a b c σSq : ℝ) (ν : ℝ × ℝ) :
    planarSpectralDensity a b c σSq (-ν) = planarSpectralDensity a b c σSq ν := by
  simp only [planarSpectralDensity_apply, planarDenom_neg]

/-- Horizontal geometric-decay ratio
$\alpha = \frac{2(a + b c)}{1 + a^2 - b^2 - c^2 + \mathrm{sign}(1 + a^2 - b^2 - c^2)\sqrt{D}}$
for the autocovariance along $h_2 = 0$. -/
noncomputable def planarAlpha (a b c : ℝ) : ℝ :=
  2 * (a + b * c) /
    (1 + a ^ 2 - b ^ 2 - c ^ 2 +
      Real.sign (1 + a ^ 2 - b ^ 2 - c ^ 2) * Real.sqrt (planarDiscriminant a b c))

lemma planarAlpha_def (a b c : ℝ) :
    planarAlpha a b c =
      2 * (a + b * c) /
        (1 + a ^ 2 - b ^ 2 - c ^ 2 +
          Real.sign (1 + a ^ 2 - b ^ 2 - c ^ 2) * Real.sqrt (planarDiscriminant a b c)) := rfl

@[simp, grind =]
lemma planarAlpha_apply (a b c : ℝ) :
    planarAlpha a b c =
      2 * (a + b * c) /
        (1 + a ^ 2 - b ^ 2 - c ^ 2 +
          Real.sign (1 + a ^ 2 - b ^ 2 - c ^ 2) * Real.sqrt (planarDiscriminant a b c)) := rfl

/-- Vertical geometric-decay ratio
$\beta = \frac{2(a c + b)}{1 - a^2 + b^2 - c^2 + \mathrm{sign}(1 - a^2 + b^2 - c^2)\sqrt{D}}$
for the autocovariance along $h_1 = 0$. -/
noncomputable def planarBeta (a b c : ℝ) : ℝ :=
  2 * (a * c + b) /
    (1 - a ^ 2 + b ^ 2 - c ^ 2 +
      Real.sign (1 - a ^ 2 + b ^ 2 - c ^ 2) * Real.sqrt (planarDiscriminant a b c))

lemma planarBeta_def (a b c : ℝ) :
    planarBeta a b c =
      2 * (a * c + b) /
        (1 - a ^ 2 + b ^ 2 - c ^ 2 +
          Real.sign (1 - a ^ 2 + b ^ 2 - c ^ 2) * Real.sqrt (planarDiscriminant a b c)) := rfl

@[simp, grind =]
lemma planarBeta_apply (a b c : ℝ) :
    planarBeta a b c =
      2 * (a * c + b) /
        (1 - a ^ 2 + b ^ 2 - c ^ 2 +
          Real.sign (1 - a ^ 2 + b ^ 2 - c ^ 2) * Real.sqrt (planarDiscriminant a b c)) := rfl

private lemma abs_two_mul_div_add_sign_sqrt_lt_one {u v D : ℝ}
    (hD : 0 < D) (hident : u ^ 2 - 4 * v ^ 2 = D) :
    u ≠ 0 ∧ |2 * v / (u + Real.sign u * Real.sqrt D)| < 1 := by
  have hu2 : 4 * v ^ 2 + D = u ^ 2 := by linarith
  have hu_pos : 0 < u ^ 2 := by nlinarith
  have hu : u ≠ 0 := by intro h0; subst h0; norm_num at hu_pos
  refine ⟨hu, ?_⟩
  have h2v : |2 * v| < |u| := by
    rw [← sq_lt_sq]
    nlinarith
  have hsqrt : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hdenom_eq : |u + Real.sign u * Real.sqrt D| = |u| + Real.sqrt D := by
    rcases lt_trichotomy u 0 with hun | rfl | hup
    · rw [Real.sign_of_neg hun, abs_of_neg hun]
      have hneg : u + -1 * Real.sqrt D < 0 := by linarith
      rw [abs_of_neg hneg]
      ring
    · exact (hu rfl).elim
    · rw [Real.sign_of_pos hup, abs_of_pos hup]
      have hpos : 0 < u + 1 * Real.sqrt D := by linarith
      rw [abs_of_pos hpos]
      ring
  have hdenom_pos : 0 < |u + Real.sign u * Real.sqrt D| := by
    rw [hdenom_eq]
    linarith [abs_nonneg u]
  rw [abs_div, div_lt_one hdenom_pos, hdenom_eq]
  linarith

/-- When $D > 0$, the quantity $1 + a^2 - b^2 - c^2$ is nonzero. -/
theorem one_add_sq_sub_sq_sub_sq_ne_zero_of_planarDiscriminant_pos {a b c : ℝ}
    (hD : 0 < planarDiscriminant a b c) :
    1 + a ^ 2 - b ^ 2 - c ^ 2 ≠ 0 :=
  (abs_two_mul_div_add_sign_sqrt_lt_one hD
    (sq_sub_four_mul_sq_eq_planarDiscriminant_first a b c)).1

/-- When $D > 0$, the quantity $1 - a^2 + b^2 - c^2$ is nonzero. -/
theorem one_sub_sq_add_sq_sub_sq_ne_zero_of_planarDiscriminant_pos {a b c : ℝ}
    (hD : 0 < planarDiscriminant a b c) :
    1 - a ^ 2 + b ^ 2 - c ^ 2 ≠ 0 :=
  (abs_two_mul_div_add_sign_sqrt_lt_one hD
    (sq_sub_four_mul_sq_eq_planarDiscriminant_second a b c)).1

/-- When $D > 0$, the horizontal ratio $\alpha$ satisfies $|\alpha| < 1$. -/
theorem abs_planarAlpha_lt_one_of_planarDiscriminant_pos {a b c : ℝ}
    (hD : 0 < planarDiscriminant a b c) :
    |planarAlpha a b c| < 1 :=
  (abs_two_mul_div_add_sign_sqrt_lt_one hD
    (sq_sub_four_mul_sq_eq_planarDiscriminant_first a b c)).2

/-- When $D > 0$, the vertical ratio $\beta$ satisfies $|\beta| < 1$. -/
theorem abs_planarBeta_lt_one_of_planarDiscriminant_pos {a b c : ℝ}
    (hD : 0 < planarDiscriminant a b c) :
    |planarBeta a b c| < 1 :=
  (abs_two_mul_div_add_sign_sqrt_lt_one hD
    (sq_sub_four_mul_sq_eq_planarDiscriminant_second a b c)).2

/-- Fourier transfer coefficient
$\psi_{k,l} = \mathrm{Re} \int_{-1/2}^{1/2} \int_{-1/2}^{1/2}
\frac{\exp(-2\pi \mathrm{i}(k \nu_1 + l \nu_2))}{g_1(\nu_1, \nu_2)} \, d\nu_2 \, d\nu_1$
for $(k, l) \in \mathbb{Z}^2$. -/
noncomputable def planarTransferCoeff (a b c : ℝ) (k l : ℤ) : ℝ :=
  (∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
    Complex.exp (-2 * Real.pi * Complex.I * (k * ν₁ + l * ν₂)) /
      planarCharPoly a b c (ν₁, ν₂)).re

lemma planarTransferCoeff_def (a b c : ℝ) :
    planarTransferCoeff a b c = fun (k l : ℤ) ↦
      (∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
        Complex.exp (-2 * Real.pi * Complex.I * (k * ν₁ + l * ν₂)) /
          planarCharPoly a b c (ν₁, ν₂)).re := rfl

@[simp, grind =]
lemma planarTransferCoeff_apply (a b c : ℝ) (k l : ℤ) :
    planarTransferCoeff a b c k l =
      (∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
        Complex.exp (-2 * Real.pi * Complex.I * (k * ν₁ + l * ν₂)) /
          planarCharPoly a b c (ν₁, ν₂)).re := rfl

/-- The complex double integral defining $\psi_{k,l}$ has zero imaginary part by the symmetry
$(\nu_1, \nu_2) \mapsto (-\nu_1, -\nu_2)$. -/
theorem planarTransferCoeff_integral_im_eq_zero (a b c : ℝ) (k l : ℤ) :
    (∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
      Complex.exp (-2 * Real.pi * Complex.I * (k * ν₁ + l * ν₂)) /
        planarCharPoly a b c (ν₁, ν₂)).im = 0 := by
  have hconj :
      conj (∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
        Complex.exp (-2 * Real.pi * Complex.I * (k * ν₁ + l * ν₂)) /
          planarCharPoly a b c (ν₁, ν₂)) =
        ∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
          Complex.exp (-2 * Real.pi * Complex.I * (k * ν₁ + l * ν₂)) /
            planarCharPoly a b c (ν₁, ν₂) := by
    have hinner (ν₁ : ℝ) :
        conj (∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
          Complex.exp (-2 * Real.pi * Complex.I * (k * ν₁ + l * ν₂)) /
            planarCharPoly a b c (ν₁, ν₂)) =
          ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
            Complex.exp (-2 * Real.pi * Complex.I * (k * (-ν₁ : ℝ) + l * ν₂)) /
              planarCharPoly a b c (-ν₁, ν₂) := by
      rw [intervalIntegral.integral_of_le (by norm_num), ← integral_conj,
        ← intervalIntegral.integral_of_le (by norm_num)]
      have hsub := intervalIntegral.integral_comp_neg (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
        (fun ν₂ : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (k * (-ν₁ : ℝ) + l * ν₂)) /
          planarCharPoly a b c (-ν₁, ν₂))
      rw [show -(1 / 2 : ℝ) = -1 / 2 by ring, show -(-1 / 2 : ℝ) = 1 / 2 by ring] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun ν₂ _ ↦ ?_
      rw [map_div₀, ← Complex.exp_conj]
      have hpoly := conj_planarCharPoly a b c (ν₁, ν₂)
      rw [Prod.neg_mk] at hpoly
      rw [hpoly]
      congr 2
      simp only [map_mul, map_neg, map_ofNat, map_add, map_intCast, Complex.conj_ofReal,
        Complex.conj_I, Complex.ofReal_neg]
      ring
    calc conj (∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
            Complex.exp (-2 * Real.pi * Complex.I * (k * ν₁ + l * ν₂)) /
              planarCharPoly a b c (ν₁, ν₂))
        = ∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2),
            conj (∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
              Complex.exp (-2 * Real.pi * Complex.I * (k * ν₁ + l * ν₂)) /
                planarCharPoly a b c (ν₁, ν₂)) := by
          rw [intervalIntegral.integral_of_le (by norm_num), ← integral_conj,
            ← intervalIntegral.integral_of_le (by norm_num)]
      _ = ∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2),
            ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
              Complex.exp (-2 * Real.pi * Complex.I * (k * (-ν₁ : ℝ) + l * ν₂)) /
                planarCharPoly a b c (-ν₁, ν₂) := by
          refine intervalIntegral.integral_congr fun ν₁ _ ↦ hinner ν₁
      _ = ∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
            Complex.exp (-2 * Real.pi * Complex.I * (k * ν₁ + l * ν₂)) /
              planarCharPoly a b c (ν₁, ν₂) := by
          have hsub := intervalIntegral.integral_comp_neg (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
            (fun ν₁ : ℝ ↦ ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
              Complex.exp (-2 * Real.pi * Complex.I * (k * ν₁ + l * ν₂)) /
                planarCharPoly a b c (ν₁, ν₂))
          rw [show -(1 / 2 : ℝ) = -1 / 2 by ring, show -(-1 / 2 : ℝ) = 1 / 2 by ring] at hsub
          exact hsub
  exact Complex.conj_eq_iff_im.mp hconj

/-- Coercing `planarTransferCoeff a b c k l` to $\mathbb{C}$ recovers the exact complex double
integral. -/
theorem ofReal_planarTransferCoeff_eq_integral (a b c : ℝ) (k l : ℤ) :
    ((planarTransferCoeff a b c k l : ℝ) : ℂ) =
      ∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
        Complex.exp (-2 * Real.pi * Complex.I * (k * ν₁ + l * ν₂)) /
          planarCharPoly a b c (ν₁, ν₂) := by
  apply Complex.ext
  · rw [Complex.ofReal_re, planarTransferCoeff_apply]
  · rw [Complex.ofReal_im, planarTransferCoeff_integral_im_eq_zero]

/-- Explicit causal transfer coefficient
$\psi_{k,l} = \sum_{m=0}^{\min(k, l)} \binom{k}{m} \binom{l}{m} a^{k-m} b^{l-m} (a b + c)^m$
for $(k, l) \in \mathbb{N}^2$. -/
def planarCausalCoeff (a b c : ℝ) (k l : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (min k l + 1),
    (Nat.choose k m : ℝ) * (Nat.choose l m : ℝ) * a ^ (k - m) * b ^ (l - m) * (a * b + c) ^ m

lemma planarCausalCoeff_def (a b c : ℝ) :
    planarCausalCoeff a b c = fun k l ↦
      ∑ m ∈ Finset.range (min k l + 1),
        (Nat.choose k m : ℝ) * (Nat.choose l m : ℝ) *
          a ^ (k - m) * b ^ (l - m) * (a * b + c) ^ m := rfl

@[simp, grind =]
lemma planarCausalCoeff_apply (a b c : ℝ) (k l : ℕ) :
    planarCausalCoeff a b c k l =
      ∑ m ∈ Finset.range (min k l + 1),
        (Nat.choose k m : ℝ) * (Nat.choose l m : ℝ) *
          a ^ (k - m) * b ^ (l - m) * (a * b + c) ^ m := rfl

@[grind =]
lemma planarCausalCoeff_zero_zero (a b c : ℝ) :
    planarCausalCoeff a b c 0 0 = 1 := by
  simp [planarCausalCoeff_apply]

/-! ### Canonical probability and Hilbert-space carriers on $(\Omega, P)$ -/

section ProbabilityCarriers

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Wide-sense stationarity of a planar random field $X : \mathbb{Z} \times \mathbb{Z} \to \Omega
\to \mathbb{R}$ with respect to $P$: every site belongs to $L^2(P)$, the expectation is constant
across $\mathbb{Z}^2$, and $\mathrm{Cov}_P(X_p, X_{p - h}) = \mathrm{Cov}_P(X_h, X_{(0, 0)})$. -/
def IsPlanarStationary (X : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) : Prop :=
  (∀ p : ℤ × ℤ, MemLp (X p) 2 P) ∧
    (∀ p : ℤ × ℤ, ∫ ω, X p ω ∂P = ∫ ω, X (0, 0) ω ∂P) ∧
    (∀ p h : ℤ × ℤ, cov[X p, X (p - h); P] = cov[X h, X (0, 0); P])

lemma isPlanarStationary_def (X : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) :
    IsPlanarStationary X P =
      ((∀ p : ℤ × ℤ, MemLp (X p) 2 P) ∧
        (∀ p : ℤ × ℤ, ∫ ω, X p ω ∂P = ∫ ω, X (0, 0) ω ∂P) ∧
        (∀ p h : ℤ × ℤ, cov[X p, X (p - h); P] = cov[X h, X (0, 0); P])) := rfl

@[simp, grind =]
lemma isPlanarStationary_iff {X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω} :
    IsPlanarStationary X P ↔
      (∀ p : ℤ × ℤ, MemLp (X p) 2 P) ∧
        (∀ p : ℤ × ℤ, ∫ ω, X p ω ∂P = ∫ ω, X (0, 0) ω ∂P) ∧
        (∀ p h : ℤ × ℤ, cov[X p, X (p - h); P] = cov[X h, X (0, 0); P]) := Iff.rfl

lemma IsPlanarStationary.memLp {X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω}
    (hX : IsPlanarStationary X P) (p : ℤ × ℤ) : MemLp (X p) 2 P := hX.1 p

lemma IsPlanarStationary.integral_eq {X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω}
    (hX : IsPlanarStationary X P) (p : ℤ × ℤ) :
    ∫ ω, X p ω ∂P = ∫ ω, X (0, 0) ω ∂P := hX.2.1 p

lemma IsPlanarStationary.cov_sub_eq {X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω}
    (hX : IsPlanarStationary X P) (p h : ℤ × ℤ) :
    cov[X p, X (p - h); P] = cov[X h, X (0, 0); P] := hX.2.2 p h

lemma IsPlanarStationary.cov_eq {X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω}
    (hX : IsPlanarStationary X P) (p q : ℤ × ℤ) :
    cov[X p, X q; P] = cov[X (p - q), X (0, 0); P] := by
  have := hX.cov_sub_eq p (p - q)
  rwa [sub_sub_cancel] at this

/-- Lag-$h$ autocovariance $\gamma_X(h) = \mathrm{Cov}_P(X_h, X_{(0, 0)})$ of a planar random
field. -/
noncomputable def planarAutocov (X : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) (h : ℤ × ℤ) : ℝ :=
  cov[X h, X (0, 0); P]

lemma planarAutocov_def (X : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) :
    planarAutocov X P = fun h ↦ cov[X h, X (0, 0); P] := rfl

@[simp, grind =]
lemma planarAutocov_apply (X : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) (h : ℤ × ℤ) :
    planarAutocov X P h = cov[X h, X (0, 0); P] := rfl

/-- For a stationary planar field, $\mathrm{Cov}_P(X_p, X_{p - h}) = \gamma_X(h)$. -/
theorem IsPlanarStationary.cov_sub_eq_planarAutocov {X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω}
    (hX : IsPlanarStationary X P) (p h : ℤ × ℤ) :
    cov[X p, X (p - h); P] = planarAutocov X P h :=
  hX.cov_sub_eq p h

/-- For a stationary planar field, $\mathrm{Cov}_P(X_p, X_q) = \gamma_X(p - q)$. -/
theorem IsPlanarStationary.cov_eq_planarAutocov {X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω}
    (hX : IsPlanarStationary X P) (p q : ℤ × ℤ) :
    cov[X p, X q; P] = planarAutocov X P (p - q) :=
  hX.cov_eq p q

/-- Even symmetry $\gamma_X(-h) = \gamma_X(h)$ of the autocovariance function of a stationary
planar field. -/
@[grind =]
theorem IsPlanarStationary.planarAutocov_neg {X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω}
    (hX : IsPlanarStationary X P) (h : ℤ × ℤ) :
    planarAutocov X P (-h) = planarAutocov X P h := by
  have h0 : ((0, 0) : ℤ × ℤ) - h = -h := by ext <;> simp
  calc planarAutocov X P (-h)
      = planarAutocov X P (((0, 0) : ℤ × ℤ) - h) := by rw [h0]
    _ = cov[X (0, 0), X h; P] := (hX.cov_eq (0, 0) h).symm
    _ = cov[X h, X (0, 0); P] := covariance_comm _ _
    _ = planarAutocov X P h := rfl

/-- At lag $(0, 0)$, the autocovariance of a stationary planar field equals the common variance
$\mathrm{Var}_P(X_p)$. -/
theorem IsPlanarStationary.planarAutocov_zero_eq_variance {X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω}
    (hX : IsPlanarStationary X P) (p : ℤ × ℤ) :
    planarAutocov X P (0, 0) = Var[X p; P] := by
  have hcov : cov[X p, X p; P] = planarAutocov X P (0, 0) := by
    have h0 : p - p = (0, 0) := by ext <;> simp
    rw [hX.cov_eq_planarAutocov p p, h0]
  rw [← hcov, covariance_self (hX.memLp p).aemeasurable]

/-- Translation $(i, j) \mapsto X_{(i, j) + k}$ preserves planar wide-sense stationarity. -/
theorem IsPlanarStationary.shift {X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω}
    (hX : IsPlanarStationary X P) (k : ℤ × ℤ) :
    IsPlanarStationary (fun p ↦ X (p + k)) P := by
  refine ⟨fun p ↦ hX.memLp (p + k), fun p ↦ ?_, fun p h ↦ ?_⟩
  · exact (hX.integral_eq (p + k)).trans (hX.integral_eq ((0, 0) + k)).symm
  · have hidx : (p + k) - (p - h + k) = (h + k) - ((0, 0) + k) := by ext <;> simp
    rw [hX.cov_eq (p + k) (p - h + k), hidx, ← hX.cov_eq (h + k) ((0, 0) + k)]

/-- Point reflection $(i, j) \mapsto X_{(-i, -j)}$ preserves planar wide-sense stationarity. -/
theorem IsPlanarStationary.neg_index {X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω}
    (hX : IsPlanarStationary X P) :
    IsPlanarStationary (fun p ↦ X (-p.1, -p.2)) P := by
  refine ⟨fun p ↦ hX.memLp (-p.1, -p.2), fun p ↦ ?_, fun p h ↦ ?_⟩
  · simpa using hX.integral_eq (-p.1, -p.2)
  · have h1 : ((-p.1, -p.2) : ℤ × ℤ) - (-(p - h).1, -(p - h).2) = (-h.1, -h.2) := by
      ext <;> dsimp <;> ring
    have h2 : ((-h.1, -h.2) : ℤ × ℤ) - (-(0 : ℤ), -(0 : ℤ)) = (-h.1, -h.2) := by
      ext <;> simp
    rw [hX.cov_eq, h1, hX.cov_eq (-h.1, -h.2) (-(0 : ℤ), -(0 : ℤ)), h2]

/-- Point reflection $(i, j) \mapsto X_{(-i, -j)}$ preserves the autocovariance function of a
stationary planar field. -/
theorem IsPlanarStationary.planarAutocov_neg_index {X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω}
    (hX : IsPlanarStationary X P) (h : ℤ × ℤ) :
    planarAutocov (fun p ↦ X (-p.1, -p.2)) P h = planarAutocov X P h := by
  simp only [planarAutocov_apply, neg_zero]
  exact hX.planarAutocov_neg h

/-- Horizontal index reflection $(i, j) \mapsto X_{(-i, j)}$ preserves planar wide-sense
stationarity. -/
theorem IsPlanarStationary.flip_fst {X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω}
    (hX : IsPlanarStationary X P) :
    IsPlanarStationary (fun p ↦ X (-p.1, p.2)) P := by
  refine ⟨fun p ↦ hX.memLp (-p.1, p.2), fun p ↦ ?_, fun p h ↦ ?_⟩
  · simpa using hX.integral_eq (-p.1, p.2)
  · have h1 : ((-p.1, p.2) : ℤ × ℤ) - (-(p - h).1, (p - h).2) = (-h.1, h.2) := by
      ext <;> dsimp <;> ring
    have h2 : ((-h.1, h.2) : ℤ × ℤ) - (-(0 : ℤ), (0 : ℤ)) = (-h.1, h.2) := by
      ext <;> simp
    rw [hX.cov_eq, h1, hX.cov_eq (-h.1, h.2) (-(0 : ℤ), 0), h2]

/-- Horizontal index reflection $(i, j) \mapsto X_{(-i, j)}$ negates the first lag coordinate of
`planarAutocov`. -/
theorem planarAutocov_flip_fst (X : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) (h : ℤ × ℤ) :
    planarAutocov (fun p ↦ X (-p.1, p.2)) P h = planarAutocov X P (-h.1, h.2) := by
  simp [planarAutocov_apply]

/-- Vertical index reflection $(i, j) \mapsto X_{(i, -j)}$ preserves planar wide-sense
stationarity. -/
theorem IsPlanarStationary.flip_snd {X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω}
    (hX : IsPlanarStationary X P) :
    IsPlanarStationary (fun p ↦ X (p.1, -p.2)) P := by
  refine ⟨fun p ↦ hX.memLp (p.1, -p.2), fun p ↦ ?_, fun p h ↦ ?_⟩
  · simpa using hX.integral_eq (p.1, -p.2)
  · have h1 : ((p.1, -p.2) : ℤ × ℤ) - ((p - h).1, -(p - h).2) = (h.1, -h.2) := by
      ext <;> dsimp <;> ring
    have h2 : ((h.1, -h.2) : ℤ × ℤ) - ((0 : ℤ), -(0 : ℤ)) = (h.1, -h.2) := by
      ext <;> simp
    rw [hX.cov_eq, h1, hX.cov_eq (h.1, -h.2) (0, -(0 : ℤ)), h2]

/-- Vertical index reflection $(i, j) \mapsto X_{(i, -j)}$ negates the second lag coordinate of
`planarAutocov`. -/
theorem planarAutocov_flip_snd (X : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) (h : ℤ × ℤ) :
    planarAutocov (fun p ↦ X (p.1, -p.2)) P h = planarAutocov X P (h.1, -h.2) := by
  simp [planarAutocov_apply]

/-- Planar white noise $\epsilon : \mathbb{Z} \times \mathbb{Z} \to \Omega \to \mathbb{R}$ with
variance parameter $\sigma^2$ under $P$: $L^2(P)$ random variables with zero mean, common variance
$\sigma^2$, and zero pairwise covariance at distinct sites. -/
def IsPlanarWhiteNoise (ε : ℤ × ℤ → Ω → ℝ) (σSq : ℝ) (P : Measure Ω) : Prop :=
  (∀ p : ℤ × ℤ, MemLp (ε p) 2 P) ∧
    (∀ p : ℤ × ℤ, ∫ ω, ε p ω ∂P = 0) ∧
    (∀ p : ℤ × ℤ, Var[ε p; P] = σSq) ∧
    (∀ p q : ℤ × ℤ, p ≠ q → cov[ε p, ε q; P] = 0)

lemma isPlanarWhiteNoise_def (ε : ℤ × ℤ → Ω → ℝ) (σSq : ℝ) (P : Measure Ω) :
    IsPlanarWhiteNoise ε σSq P =
      ((∀ p : ℤ × ℤ, MemLp (ε p) 2 P) ∧
        (∀ p : ℤ × ℤ, ∫ ω, ε p ω ∂P = 0) ∧
        (∀ p : ℤ × ℤ, Var[ε p; P] = σSq) ∧
        (∀ p q : ℤ × ℤ, p ≠ q → cov[ε p, ε q; P] = 0)) := rfl

@[simp, grind =]
lemma isPlanarWhiteNoise_iff {ε : ℤ × ℤ → Ω → ℝ} {σSq : ℝ} {P : Measure Ω} :
    IsPlanarWhiteNoise ε σSq P ↔
      (∀ p : ℤ × ℤ, MemLp (ε p) 2 P) ∧
        (∀ p : ℤ × ℤ, ∫ ω, ε p ω ∂P = 0) ∧
        (∀ p : ℤ × ℤ, Var[ε p; P] = σSq) ∧
        (∀ p q : ℤ × ℤ, p ≠ q → cov[ε p, ε q; P] = 0) := Iff.rfl

lemma IsPlanarWhiteNoise.memLp {ε : ℤ × ℤ → Ω → ℝ} {σSq : ℝ} {P : Measure Ω}
    (hε : IsPlanarWhiteNoise ε σSq P) (p : ℤ × ℤ) : MemLp (ε p) 2 P := hε.1 p

lemma IsPlanarWhiteNoise.integral_eq_zero {ε : ℤ × ℤ → Ω → ℝ} {σSq : ℝ} {P : Measure Ω}
    (hε : IsPlanarWhiteNoise ε σSq P) (p : ℤ × ℤ) : ∫ ω, ε p ω ∂P = 0 := hε.2.1 p

lemma IsPlanarWhiteNoise.variance_eq {ε : ℤ × ℤ → Ω → ℝ} {σSq : ℝ} {P : Measure Ω}
    (hε : IsPlanarWhiteNoise ε σSq P) (p : ℤ × ℤ) : Var[ε p; P] = σSq := hε.2.2.1 p

lemma IsPlanarWhiteNoise.cov_eq_zero {ε : ℤ × ℤ → Ω → ℝ} {σSq : ℝ} {P : Measure Ω}
    (hε : IsPlanarWhiteNoise ε σSq P) {p q : ℤ × ℤ} (hpq : p ≠ q) :
    cov[ε p, ε q; P] = 0 := hε.2.2.2 p q hpq

/-- Autocovariance of planar white noise equals $\sigma^2$ at lag $(0, 0)$ and $0$ elsewhere. -/
theorem IsPlanarWhiteNoise.planarAutocov_eq {ε : ℤ × ℤ → Ω → ℝ} {σSq : ℝ} {P : Measure Ω}
    (hε : IsPlanarWhiteNoise ε σSq P) (h : ℤ × ℤ) :
    planarAutocov ε P h = if h = (0, 0) then σSq else 0 := by
  rw [planarAutocov_apply]
  split_ifs with hh
  · subst hh
    rw [covariance_self (hε.memLp (0, 0)).aemeasurable, hε.variance_eq]
  · exact hε.cov_eq_zero hh

/-- Every planar white noise field is wide-sense stationary. -/
theorem IsPlanarWhiteNoise.isPlanarStationary {ε : ℤ × ℤ → Ω → ℝ} {σSq : ℝ} {P : Measure Ω}
    (hε : IsPlanarWhiteNoise ε σSq P) :
    IsPlanarStationary ε P := by
  refine ⟨hε.memLp, fun p ↦ by rw [hε.integral_eq_zero p, hε.integral_eq_zero (0, 0)],
    fun p h ↦ ?_⟩
  by_cases hh : h = (0, 0)
  · subst hh
    have hp : p - (0, 0) = p := sub_zero p
    rw [hp, covariance_self (hε.memLp p).aemeasurable,
      covariance_self (hε.memLp (0, 0)).aemeasurable, hε.variance_eq, hε.variance_eq]
  · have hp : p ≠ p - h := by
      intro heq
      apply hh
      have := sub_eq_self.mp heq.symm
      exact this
    rw [hε.cov_eq_zero hp, hε.cov_eq_zero hh]

/-- The second moment $\int \epsilon_p^2 \, dP$ of planar white noise equals $\sigma^2$. -/
theorem IsPlanarWhiteNoise.integral_sq_eq {ε : ℤ × ℤ → Ω → ℝ} {σSq : ℝ} {P : Measure Ω}
    (hε : IsPlanarWhiteNoise ε σSq P) (p : ℤ × ℤ) :
    ∫ ω, (ε p ω) ^ 2 ∂P = σSq := by
  rw [← variance_of_integral_eq_zero (hε.memLp p).aemeasurable (hε.integral_eq_zero p),
    hε.variance_eq]

/-- Almost-everywhere solution predicate for the first-order planar autoregressive equation
$X_{i,j} = a X_{i-1,j} + b X_{i,j-1} + c X_{i-1,j-1} + \epsilon_{i,j}$. -/
def IsPlanarARSol (a b c : ℝ) (ε X : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ i j : ℤ, ∀ᵐ ω ∂P,
    X (i, j) ω = a * X (i - 1, j) ω + b * X (i, j - 1) ω + c * X (i - 1, j - 1) ω + ε (i, j) ω

lemma isPlanarARSol_def (a b c : ℝ) (ε X : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) :
    IsPlanarARSol a b c ε X P =
      (∀ i j : ℤ, ∀ᵐ ω ∂P,
        X (i, j) ω = a * X (i - 1, j) ω + b * X (i, j - 1) ω +
          c * X (i - 1, j - 1) ω + ε (i, j) ω) := rfl

@[simp, grind =]
lemma isPlanarARSol_iff {a b c : ℝ} {ε X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω} :
    IsPlanarARSol a b c ε X P ↔
      ∀ i j : ℤ, ∀ᵐ ω ∂P,
        X (i, j) ω = a * X (i - 1, j) ω + b * X (i, j - 1) ω +
          c * X (i - 1, j - 1) ω + ε (i, j) ω := Iff.rfl

/-- Predicate stating that an integrable function $f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$
on $[-1/2, 1/2]^2$ is a spectral density for the planar field $X$ under $P$:
$\gamma_X(h_1, h_2) = \iint_{[-1/2, 1/2]^2} e^{2\pi \mathrm{i}(h_1 \nu_1 + h_2 \nu_2)}
f(\nu_1, \nu_2) \, d\nu_1 \, d\nu_2$. -/
def HasPlanarSpectralDensity (X : ℤ × ℤ → Ω → ℝ) (f : ℝ × ℝ → ℝ) (P : Measure Ω) : Prop :=
  IntegrableOn f (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) volume ∧
    ∀ h₁ h₂ : ℤ,
      ((planarAutocov X P (h₁, h₂) : ℝ) : ℂ) =
        ∫ ν in Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2),
          Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1 + h₂ * ν.2)) * (f ν : ℂ)

lemma hasPlanarSpectralDensity_def (X : ℤ × ℤ → Ω → ℝ) (f : ℝ × ℝ → ℝ) (P : Measure Ω) :
    HasPlanarSpectralDensity X f P =
      (IntegrableOn f (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) volume ∧
        ∀ h₁ h₂ : ℤ,
          ((planarAutocov X P (h₁, h₂) : ℝ) : ℂ) =
            ∫ ν in Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2),
              Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1 + h₂ * ν.2)) * (f ν : ℂ)) := rfl

@[simp, grind =]
lemma hasPlanarSpectralDensity_iff {X : ℤ × ℤ → Ω → ℝ} {f : ℝ × ℝ → ℝ} {P : Measure Ω} :
    HasPlanarSpectralDensity X f P ↔
      IntegrableOn f (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) volume ∧
        ∀ h₁ h₂ : ℤ,
          ((planarAutocov X P (h₁, h₂) : ℝ) : ℂ) =
            ∫ ν in Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2),
              Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1 + h₂ * ν.2)) * (f ν : ℂ) := Iff.rfl

private lemma integrableOn_exp_mul_of_integrableOn {f : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) volume)
    (h₁ h₂ : ℤ) :
    IntegrableOn
      (fun ν : ℝ × ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1 + h₂ * ν.2)) * (f ν : ℂ))
      (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) volume := by
  refine Integrable.bdd_mul (c := 1) hf.ofReal
    (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun ν ↦ ?_)
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * ((h₁ : ℂ) * ν.1 + (h₂ : ℂ) * ν.2) =
        (((2 * Real.pi * (h₁ * ν.1 + h₂ * ν.2) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Iterated `intervalIntegral` representation of the autocovariance function of a field possessing
spectral density $f$. -/
theorem HasPlanarSpectralDensity.planarAutocov_eq_intervalIntegral
    {X : ℤ × ℤ → Ω → ℝ} {f : ℝ × ℝ → ℝ} {P : Measure Ω}
    (hf : HasPlanarSpectralDensity X f P) (h₁ h₂ : ℤ) :
    ((planarAutocov X P (h₁, h₂) : ℝ) : ℂ) =
      ∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
        Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν₁ + h₂ * ν₂)) * (f (ν₁, ν₂) : ℂ) := by
  have hint := integrableOn_exp_mul_of_integrableOn hf.1 h₁ h₂
  rw [hf.2 h₁ h₂, Measure.volume_eq_prod ℝ ℝ,
    setIntegral_prod _ (by rwa [← Measure.volume_eq_prod ℝ ℝ])]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  refine intervalIntegral.integral_congr fun ν₁ _ ↦ ?_
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]

/-- Real cosine representation of the autocovariance function from `HasPlanarSpectralDensity`. -/
theorem HasPlanarSpectralDensity.planarAutocov_eq_cos_integral
    {X : ℤ × ℤ → Ω → ℝ} {f : ℝ × ℝ → ℝ} {P : Measure Ω}
    (hf : HasPlanarSpectralDensity X f P) (h₁ h₂ : ℤ) :
    planarAutocov X P (h₁, h₂) =
      ∫ ν in Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2),
        Real.cos (2 * Real.pi * (h₁ * ν.1 + h₂ * ν.2)) * f ν := by
  have hint := integrableOn_exp_mul_of_integrableOn hf.1 h₁ h₂
  have hre := congrArg (fun z : ℂ ↦ Complex.reCLM z) (hf.2 h₁ h₂)
  rw [Complex.reCLM_apply, Complex.ofReal_re, ← Complex.reCLM.integral_comp_comm hint] at hre
  rw [hre]
  refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun ν _ ↦ ?_
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * ((h₁ : ℂ) * ν.1 + (h₂ : ℂ) * ν.2) =
        (((2 * Real.pi * (h₁ * ν.1 + h₂ * ν.2) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [Complex.reCLM_apply, harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.mul_im,
    Complex.add_im, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Iterated `intervalIntegral` cosine formula for the autocovariance function under
`HasPlanarSpectralDensity`. -/
theorem HasPlanarSpectralDensity.planarAutocov_eq_cos_intervalIntegral
    {X : ℤ × ℤ → Ω → ℝ} {f : ℝ × ℝ → ℝ} {P : Measure Ω}
    (hf : HasPlanarSpectralDensity X f P) (h₁ h₂ : ℤ) :
    planarAutocov X P (h₁, h₂) =
      ∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
        Real.cos (2 * Real.pi * (h₁ * ν₁ + h₂ * ν₂)) * f (ν₁, ν₂) := by
  have hint : IntegrableOn
      (fun ν : ℝ × ℝ ↦ Real.cos (2 * Real.pi * (h₁ * ν.1 + h₂ * ν.2)) * f ν)
      (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) volume := by
    refine Integrable.bdd_mul (c := 1) hf.1 (Continuous.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun ν ↦ ?_)
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  rw [hf.planarAutocov_eq_cos_integral h₁ h₂, Measure.volume_eq_prod ℝ ℝ,
    setIntegral_prod _ (by rwa [← Measure.volume_eq_prod ℝ ℝ])]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  refine intervalIntegral.integral_congr fun ν₁ _ ↦ ?_
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]

/-- For an even function $f(-\nu) = f(\nu)$, `HasPlanarSpectralDensity X f P` is equivalent to
integrability on $[-1/2, 1/2]^2$ together with the real cosine integral representation. -/
theorem hasPlanarSpectralDensity_iff_cos {X : ℤ × ℤ → Ω → ℝ} {f : ℝ × ℝ → ℝ} {P : Measure Ω}
    (heven : ∀ ν : ℝ × ℝ, f (-ν) = f ν) :
    HasPlanarSpectralDensity X f P ↔
      IntegrableOn f (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) volume ∧
        ∀ h₁ h₂ : ℤ,
          planarAutocov X P (h₁, h₂) =
            ∫ ν in Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2),
              Real.cos (2 * Real.pi * (h₁ * ν.1 + h₂ * ν.2)) * f ν := by
  refine ⟨fun hf ↦ ⟨hf.1, hf.planarAutocov_eq_cos_integral⟩, fun ⟨hf_int, hcos⟩ ↦ ⟨hf_int, ?_⟩⟩
  intro h₁ h₂
  have hint := integrableOn_exp_mul_of_integrableOn hf_int h₁ h₂
  have harg (ν : ℝ × ℝ) :
      2 * (Real.pi : ℂ) * Complex.I * ((h₁ : ℂ) * ν.1 + (h₂ : ℂ) * ν.2) =
        (((2 * Real.pi * (h₁ * ν.1 + h₂ * ν.2) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  apply Complex.ext
  · rw [Complex.ofReal_re, hcos h₁ h₂, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm hint]
    refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun ν _ ↦ ?_
    rw [Complex.reCLM_apply, harg ν, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.mul_im,
      Complex.add_im, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  · rw [Complex.ofReal_im]
    symm
    have him :
        (∫ ν in Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2),
          Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1 + h₂ * ν.2)) * (f ν : ℂ)).im =
          ∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
            Real.sin (2 * Real.pi * (h₁ * ν₁ + h₂ * ν₂)) * f (ν₁, ν₂) := by
      have hsin_int : IntegrableOn
          (fun ν : ℝ × ℝ ↦ Real.sin (2 * Real.pi * (h₁ * ν.1 + h₂ * ν.2)) * f ν)
          (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) volume := by
        refine Integrable.bdd_mul (c := 1) hf_int (Continuous.aestronglyMeasurable (by fun_prop))
          (Filter.Eventually.of_forall fun ν ↦ ?_)
        rw [Real.norm_eq_abs]
        exact Real.abs_sin_le_one _
      rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
      have hcongr :
          ∫ ν in Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2),
            Complex.imCLM
              (Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1 + h₂ * ν.2)) * (f ν : ℂ)) =
            ∫ ν in Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2),
              Real.sin (2 * Real.pi * (h₁ * ν.1 + h₂ * ν.2)) * f ν := by
        refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun ν _ ↦ ?_
        rw [Complex.imCLM_apply, harg ν, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.add_im, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, mul_one, add_zero, zero_add]
      rw [hcongr, Measure.volume_eq_prod ℝ ℝ,
        setIntegral_prod _ (by rwa [← Measure.volume_eq_prod ℝ ℝ]),
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
      refine intervalIntegral.integral_congr fun ν₁ _ ↦ ?_
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    rw [him]
    set J := ∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
      Real.sin (2 * Real.pi * (h₁ * ν₁ + h₂ * ν₂)) * f (ν₁, ν₂)
    have hJ : J = -J := by
      have hsub1 := intervalIntegral.integral_comp_neg (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
        (fun ν₁ : ℝ ↦ ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
          Real.sin (2 * Real.pi * (h₁ * ν₁ + h₂ * ν₂)) * f (ν₁, ν₂))
      rw [show -(1 / 2 : ℝ) = -1 / 2 by ring, show -(-1 / 2 : ℝ) = 1 / 2 by ring] at hsub1
      calc J
          = ∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
              Real.sin (2 * Real.pi * (h₁ * (-ν₁) + h₂ * ν₂)) * f (-ν₁, ν₂) := hsub1.symm
        _ = ∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2),
              -(∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
                Real.sin (2 * Real.pi * (h₁ * ν₁ + h₂ * ν₂)) * f (ν₁, ν₂)) := by
            refine intervalIntegral.integral_congr fun ν₁ _ ↦ ?_
            have hsub2 := intervalIntegral.integral_comp_neg
              (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
              (fun ν₂ : ℝ ↦ Real.sin (2 * Real.pi * (h₁ * (-ν₁) + h₂ * ν₂)) * f (-ν₁, ν₂))
            rw [show -(1 / 2 : ℝ) = -1 / 2 by ring, show -(-1 / 2 : ℝ) = 1 / 2 by ring] at hsub2
            rw [← hsub2, ← intervalIntegral.integral_neg]
            refine intervalIntegral.integral_congr fun ν₂ _ ↦ ?_
            have hf_eq : f (-ν₁, -ν₂) = f (ν₁, ν₂) := by simpa using heven (ν₁, ν₂)
            rw [hf_eq, show 2 * Real.pi * (h₁ * -ν₁ + h₂ * -ν₂) =
              -(2 * Real.pi * (h₁ * ν₁ + h₂ * ν₂)) by ring, Real.sin_neg, neg_mul]
        _ = -J := intervalIntegral.integral_neg
    linarith

/-- Causality of a planar random field $X$ with respect to $\epsilon$ under $P$: existence of an
absolutely summable coefficient array $\psi : \mathbb{N} \times \mathbb{N} \to \mathbb{R}$ such
that $X_{i,j} = \sum_{(k, l) \in \mathbb{N}^2} \psi_{k,l} \epsilon_{i-k, j-l}$ almost everywhere. -/
def IsPlanarCausal (ε X : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∃ ψ : ℕ × ℕ → ℝ, Summable (fun p ↦ |ψ p|) ∧
    ∀ i j : ℤ, ∀ᵐ ω ∂P,
      X (i, j) ω = ∑' p : ℕ × ℕ, ψ p * ε (i - (p.1 : ℤ), j - (p.2 : ℤ)) ω

lemma isPlanarCausal_def (ε X : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) :
    IsPlanarCausal ε X P =
      (∃ ψ : ℕ × ℕ → ℝ, Summable (fun p ↦ |ψ p|) ∧
        ∀ i j : ℤ, ∀ᵐ ω ∂P,
          X (i, j) ω = ∑' p : ℕ × ℕ, ψ p * ε (i - (p.1 : ℤ), j - (p.2 : ℤ)) ω) := rfl

@[simp, grind =]
lemma isPlanarCausal_iff {ε X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω} :
    IsPlanarCausal ε X P ↔
      ∃ ψ : ℕ × ℕ → ℝ, Summable (fun p ↦ |ψ p|) ∧
        ∀ i j : ℤ, ∀ᵐ ω ∂P,
          X (i, j) ω = ∑' p : ℕ × ℕ, ψ p * ε (i - (p.1 : ℤ), j - (p.2 : ℤ)) ω := Iff.rfl

/-- Joint wide-sense stationarity of two planar random fields $X$ and $Y$ under $P$: both fields
are wide-sense stationary and their cross-covariance $\mathrm{Cov}_P(X_{p + h}, Y_p)$ depends only
on the lag $h$. -/
def IsJointlyPlanarStationary (X Y : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) : Prop :=
  IsPlanarStationary X P ∧ IsPlanarStationary Y P ∧
    ∀ p h : ℤ × ℤ, cov[X (p + h), Y p; P] = cov[X h, Y (0, 0); P]

lemma isJointlyPlanarStationary_def (X Y : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) :
    IsJointlyPlanarStationary X Y P =
      (IsPlanarStationary X P ∧ IsPlanarStationary Y P ∧
        ∀ p h : ℤ × ℤ, cov[X (p + h), Y p; P] = cov[X h, Y (0, 0); P]) := rfl

@[simp, grind =]
lemma isJointlyPlanarStationary_iff {X Y : ℤ × ℤ → Ω → ℝ} {P : Measure Ω} :
    IsJointlyPlanarStationary X Y P ↔
      IsPlanarStationary X P ∧ IsPlanarStationary Y P ∧
        ∀ p h : ℤ × ℤ, cov[X (p + h), Y p; P] = cov[X h, Y (0, 0); P] := Iff.rfl

/-- Closed linear subspace of $L^2(\Omega, P)$ generated by $\{X_p : p \in S\}$. -/
noncomputable def planarFieldSpan (X : ℤ × ℤ → Ω → ℝ) (P : Measure Ω)
    (S : Set (ℤ × ℤ)) : Submodule ℝ (Lp ℝ 2 P) :=
  (Submodule.span ℝ
    {f : Lp ℝ 2 P | ∃ p ∈ S, ∃ hp : MemLp (X p) 2 P, f = hp.toLp (X p)}).topologicalClosure

lemma planarFieldSpan_def (X : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) (S : Set (ℤ × ℤ)) :
    planarFieldSpan X P S =
      (Submodule.span ℝ
        {f : Lp ℝ 2 P | ∃ p ∈ S, ∃ hp : MemLp (X p) 2 P, f = hp.toLp (X p)}).topologicalClosure :=
  rfl

/-- Monotonicity of `planarFieldSpan` with respect to the index set $S$. -/
theorem planarFieldSpan_mono {X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω} {S T : Set (ℤ × ℤ)}
    (hST : S ⊆ T) : planarFieldSpan X P S ≤ planarFieldSpan X P T := by
  refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
  rintro f ⟨p, hpS, hp, rfl⟩
  exact ⟨p, hST hpS, hp, rfl⟩

/-- Every $L^2$ observation $X_p$ with $p \in S$ belongs to `planarFieldSpan X P S`. -/
theorem mem_planarFieldSpan {X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω} {S : Set (ℤ × ℤ)}
    {p : ℤ × ℤ} (hpS : p ∈ S) (hp : MemLp (X p) 2 P) :
    hp.toLp (X p) ∈ planarFieldSpan X P S :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨p, hpS, hp, rfl⟩)

/-- Closedness of `planarFieldSpan X P S` in $L^2(\Omega, P)$. -/
theorem isClosed_planarFieldSpan (X : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) (S : Set (ℤ × ℤ)) :
    IsClosed (planarFieldSpan X P S : Set (Lp ℝ 2 P)) :=
  Submodule.isClosed_topologicalClosure _

/-- Tjøstheim pure nondeterminism of an $L^2$ planar random field $X$: the full closed span equals
the closed span of the axial innovation intersections across all lattice sites $p \in \mathbb{Z}^2$.
-/
def IsPlanarPurelyNondeterministic (X : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) : Prop :=
  (∀ p : ℤ × ℤ, MemLp (X p) 2 P) ∧
    planarFieldSpan X P Set.univ =
      (⨆ p : ℤ × ℤ,
        planarFieldSpan X P {q | q.1 ≤ p.1} ⊓
          (planarFieldSpan X P {q | q.1 < p.1})ᗮ ⊓
          planarFieldSpan X P {q | q.2 ≤ p.2} ⊓
          (planarFieldSpan X P {q | q.2 < p.2})ᗮ).topologicalClosure

lemma isPlanarPurelyNondeterministic_def (X : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) :
    IsPlanarPurelyNondeterministic X P =
      ((∀ p : ℤ × ℤ, MemLp (X p) 2 P) ∧
        planarFieldSpan X P Set.univ =
          (⨆ p : ℤ × ℤ,
            planarFieldSpan X P {q | q.1 ≤ p.1} ⊓
              (planarFieldSpan X P {q | q.1 < p.1})ᗮ ⊓
              planarFieldSpan X P {q | q.2 ≤ p.2} ⊓
              (planarFieldSpan X P {q | q.2 < p.2})ᗮ).topologicalClosure) := rfl

@[simp, grind =]
lemma isPlanarPurelyNondeterministic_iff {X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω} :
    IsPlanarPurelyNondeterministic X P ↔
      (∀ p : ℤ × ℤ, MemLp (X p) 2 P) ∧
        planarFieldSpan X P Set.univ =
          (⨆ p : ℤ × ℤ,
            planarFieldSpan X P {q | q.1 ≤ p.1} ⊓
              (planarFieldSpan X P {q | q.1 < p.1})ᗮ ⊓
              planarFieldSpan X P {q | q.2 ≤ p.2} ⊓
              (planarFieldSpan X P {q | q.2 < p.2})ᗮ).topologicalClosure := Iff.rfl

end ProbabilityCarriers

end Papers.arxiv_2402_01563
