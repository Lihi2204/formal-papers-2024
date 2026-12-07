module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr B. Plachenov, Aleksei. P. Kiselev,
   "Unidirectional pulses: relatively undistorted quasi-spherical waves, Fourier-Bessel
   integrals, and plane-waves decompositions", arXiv:2403.09694 (v3),
   https://arxiv.org/abs/2403.09694v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Quasi-Spherical Relatively Undistorted Waves

This module formalizes Section 1 of Plachenov and Kiselev (`arXiv:2403.09694v3`):
the 3D homogeneous wave equation, the branch-consistent complex distance `S`, the
quasi-spherical phase `θ = S - z - i * b` (`b = c * τ > 0`), quasi-spherical waves
`u = f(θ) / S`, the partial-fraction unidirectional splash pulse, and the complex
coordinate replacement linking spherical and quasi-spherical waves.

## Main declarations

- `Papers.arxiv_2403_09694.cylRadius`: cylindrical radius `ρ = √(x² + y²)`.
- `Papers.arxiv_2403_09694.waveOperator`: 3D d'Alembertian `∂ₓ² u + ∂ᵧ² u + ∂_z² u - c⁻² ∂ₜ² u`.
- `Papers.arxiv_2403_09694.quasiSphericalS`: analytic branch `S = √(c² (t + i τ)² - ρ²)` with
  `S|_{x=y=0} = c (t + i τ)`.
- `Papers.arxiv_2403_09694.quasiSphericalPhase`: quasi-spherical phase `θ = S - z - i (c τ)`.
- `Papers.arxiv_2403_09694.quasiSphericalWave`: quasi-spherical wave `u = f(θ) / S`.
- `Papers.arxiv_2403_09694.waveOperator_quasiSphericalWave`: proof that every quasi-spherical
  wave with holomorphic waveform `f` satisfies the 3D wave equation.
- `Papers.arxiv_2403_09694.splashPulsePartialFraction_eq_quasiSphericalWave`: identification of
  `1 / (S (S - z_*))` with a quasi-spherical wave.

## Source correspondence

- `main.tex` eq. `\eqref{we}` (line 56): `waveOperator`.
- `main.tex` eqs. `\eqref{IS}`–`\eqref{**}` (lines 80–95): `splashPulsePartialFraction`,
  `im_quasiSphericalS_ge`, `splashPulsePartialFraction_eq_quasiSphericalWave`.
- `main.tex` eqs. `\eqref{RNDW}`–`\eqref{thetaqsph}` (lines 106–114): `quasiSphericalWave`,
  `quasiSphericalPhase`, `im_quasiSphericalPhase_nonneg`, `waveOperator_quasiSphericalWave`.
- `main.tex` eq. `\eqref{ctzb}` (lines 125–132): `complexReplacement_spherical_to_quasiSpherical`.

## Formalization Notes

- `main.tex` lines 134–135: substituting $f(\theta) = -1 / (\theta + i (b - \zeta))$ directly into
  `\eqref{RNDW}` gives $-u_{\mathrm{IS}}$ rather than $+u_{\mathrm{IS}}$ (`\eqref{IS}`); repaired
  with a leading minus sign in `splashPulsePartialFraction_eq_quasiSphericalWave` and witnessed by
  `splashPulse_sign_counterexample` (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2403_09694

open Complex

private lemma complex_sqrt_sq (z : ℂ) : z.sqrt ^ 2 = z := by
  by_cases hz : z = 0
  · simp [hz]
  · simp only [Complex.sqrt, sq, ← cpow_add _ _ hz]
    norm_num

private lemma cpow_neg_half_eq_sqrt_inv (z : ℂ) : z ^ (-1 / 2 : ℂ) = z.sqrt⁻¹ := by
  rw [Complex.sqrt, ← cpow_neg]
  congr 1
  ring

private lemma complex_sqrt_re_nonneg (z : ℂ) : 0 ≤ z.sqrt.re := by
  rw [Complex.sqrt_eq_real_add_ite]
  split_ifs <;> simp [Real.sqrt_nonneg, div_nonneg]

private lemma complex_sqrt_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ((x : ℝ) : ℂ).sqrt = ((Real.sqrt x : ℝ) : ℂ) := by
  rw [Complex.sqrt_eq_real_add_ite]
  simp [Real.norm_of_nonneg hx]

private lemma complex_sqrt_sq_of_re_pos {z : ℂ} (hz : 0 < z.re) : (z ^ 2).sqrt = z := by
  rw [Complex.sqrt_eq_real_add_ite]
  have hnorm : ‖z ^ 2‖ = z.re ^ 2 + z.im ^ 2 := by
    rw [norm_pow, Complex.sq_norm, normSq_apply]
    ring
  have hre : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
    simp [sq, mul_re]
  have him : (z ^ 2).im = 2 * z.re * z.im := by
    simp only [sq, mul_im]
    ring
  have h1 : (‖z ^ 2‖ + (z ^ 2).re) / 2 = z.re ^ 2 := by linarith
  have h2 : (‖z ^ 2‖ - (z ^ 2).re) / 2 = z.im ^ 2 := by linarith
  rw [h1, h2, Real.sqrt_sq (le_of_lt hz), Real.sqrt_sq_eq_abs, him]
  by_cases hy : 0 ≤ z.im
  · have hprod : 0 ≤ 2 * z.re * z.im := by positivity
    simp [hprod, abs_of_nonneg hy, re_add_im]
  · push Not at hy
    have hprod : ¬ 0 ≤ 2 * z.re * z.im := by nlinarith
    simp only [hprod, ↓reduceIte, abs_of_neg hy, ofReal_neg, mul_neg, one_mul, neg_mul,
      neg_neg]
    exact re_add_im z

/-- Spatial position vector in `ℝ³` represented on `EuclideanSpace ℝ (Fin 3)`. -/
abbrev SpaceVec := EuclideanSpace ℝ (Fin 3)

/-- Construct a spatial vector `(x, y, z)` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def mkSpaceVec (x y z : ℝ) : SpaceVec :=
  WithLp.toLp 2 ![x, y, z]

@[simp]
lemma mkSpaceVec_zero (x y z : ℝ) : mkSpaceVec x y z 0 = x := rfl

@[simp]
lemma mkSpaceVec_one (x y z : ℝ) : mkSpaceVec x y z 1 = y := rfl

@[simp]
lemma mkSpaceVec_two (x y z : ℝ) : mkSpaceVec x y z 2 = z := rfl

@[simp]
lemma mkSpaceVec_coord (R : SpaceVec) : mkSpaceVec (R 0) (R 1) (R 2) = R := by
  ext i
  fin_cases i <;> rfl

/-- Cylindrical radius `ρ = √(x² + y²)` in the transverse `(x, y)`-plane (`main.tex` line 77). -/
noncomputable def cylRadius (R : SpaceVec) : ℝ :=
  Real.sqrt (R 0 ^ 2 + R 1 ^ 2)

lemma cylRadius_def (R : SpaceVec) : cylRadius R = Real.sqrt (R 0 ^ 2 + R 1 ^ 2) := rfl

@[simp]
lemma cylRadius_nonneg (R : SpaceVec) : 0 ≤ cylRadius R :=
  Real.sqrt_nonneg _

@[simp]
lemma cylRadius_sq (R : SpaceVec) : cylRadius R ^ 2 = R 0 ^ 2 + R 1 ^ 2 :=
  Real.sq_sqrt (by positivity)

@[simp]
lemma cylRadius_mkSpaceVec (x y z : ℝ) :
    cylRadius (mkSpaceVec x y z) = Real.sqrt (x ^ 2 + y ^ 2) := rfl

/-- Complexified time `t_* = t + i τ` (`main.tex` eq. `\eqref{**}`). -/
noncomputable def complexTime (t τ : ℝ) : ℂ :=
  (t : ℂ) + I * (τ : ℂ)

lemma complexTime_def (t τ : ℝ) : complexTime t τ = (t : ℂ) + I * (τ : ℂ) := rfl

@[simp]
lemma complexTime_re (t τ : ℝ) : (complexTime t τ).re = t := by
  simp [complexTime]

@[simp]
lemma complexTime_im (t τ : ℝ) : (complexTime t τ).im = τ := by
  simp [complexTime]

/-- Complexified axial coordinate `z_* = z + i ζ` (`main.tex` eq. `\eqref{**}`). -/
noncomputable def complexAxial (z ζ : ℝ) : ℂ :=
  (z : ℂ) + I * (ζ : ℂ)

lemma complexAxial_def (z ζ : ℝ) : complexAxial z ζ = (z : ℂ) + I * (ζ : ℂ) := rfl

/-- Radicand `ρ² - c² (t + i τ)²` whose principal square root multiplied by `i` yields the
analytic branch of `√(c² t_*² - ρ²)` agreeing with `c t_*` on the `z`-axis. -/
noncomputable def quasiSphericalRadicand (c τ t : ℝ) (R : SpaceVec) : ℂ :=
  ((R 0 ^ 2 + R 1 ^ 2 : ℝ) : ℂ) - ((c : ℂ) * complexTime t τ) ^ 2

lemma quasiSphericalRadicand_def (c τ t : ℝ) (R : SpaceVec) :
    quasiSphericalRadicand c τ t R =
      ((R 0 ^ 2 + R 1 ^ 2 : ℝ) : ℂ) - ((c : ℂ) * complexTime t τ) ^ 2 := rfl

lemma quasiSphericalRadicand_re (c τ t : ℝ) (R : SpaceVec) :
    (quasiSphericalRadicand c τ t R).re = R 0 ^ 2 + R 1 ^ 2 + (c * τ) ^ 2 - (c * t) ^ 2 := by
  simp only [quasiSphericalRadicand, complexTime, sq, sub_re, ofReal_re, mul_re, add_re,
    I_re, mul_zero, I_im, add_im, ofReal_im, mul_im, zero_add]
  ring

lemma quasiSphericalRadicand_im (c τ t : ℝ) (R : SpaceVec) :
    (quasiSphericalRadicand c τ t R).im = -2 * c ^ 2 * t * τ := by
  simp only [quasiSphericalRadicand, complexTime, sq, sub_im, ofReal_im, mul_im, add_re,
    ofReal_re, I_re, mul_zero, I_im, add_im, mul_re, zero_sub, zero_add]
  ring

/-- For `c > 0` and `τ > 0`, the radicand `ρ² - c² (t + i τ)²` lies everywhere in the complex
slit plane `ℂ \ (-∞, 0]`, ensuring smooth global evaluation of `Complex.sqrt`. -/
theorem quasiSphericalRadicand_mem_slitPlane {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ)
    (t : ℝ) (R : SpaceVec) :
    quasiSphericalRadicand c τ t R ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases ht : t = 0
  · left
    rw [quasiSphericalRadicand_re, ht]
    have h1 : 0 ≤ R 0 ^ 2 + R 1 ^ 2 := by positivity
    have h2 : 0 < (c * τ) ^ 2 := by positivity
    linarith
  · right
    rw [quasiSphericalRadicand_im]
    have h1 : 0 < c ^ 2 := sq_pos_of_pos hc
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt h1)) ht) (ne_of_gt hτ)

/-- Branch-consistent complex distance `S(t, R) = √(c² t_*² - ρ²)` satisfying `S|_{x=y=0} = c t_*`
(`main.tex` eq. `\eqref{S}`, line 90). Represented analytically as `i √(ρ² - c² t_*²)`. -/
noncomputable def quasiSphericalS (c τ t : ℝ) (R : SpaceVec) : ℂ :=
  I * Complex.sqrt (quasiSphericalRadicand c τ t R)

lemma quasiSphericalS_def (c τ t : ℝ) (R : SpaceVec) :
    quasiSphericalS c τ t R = I * Complex.sqrt (quasiSphericalRadicand c τ t R) := rfl

/-- Fundamental algebraic identity `S(t, R)² = c² t_*² - ρ²` (`main.tex` eq. `\eqref{S}`). -/
@[simp]
theorem quasiSphericalS_sq (c τ t : ℝ) (R : SpaceVec) :
    quasiSphericalS c τ t R ^ 2 =
      ((c : ℂ) * complexTime t τ) ^ 2 - (cylRadius R ^ 2 : ℝ) := by
  rw [quasiSphericalS_def, mul_pow, I_sq, complex_sqrt_sq, quasiSphericalRadicand_def, cylRadius_sq]
  ring

/-- Normalization on `x = y = 0`: `S(t, (0, 0, z)) = c t_*` (`main.tex` line 90). -/
theorem quasiSphericalS_on_axis {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) (t z : ℝ) :
    quasiSphericalS c τ t (mkSpaceVec 0 0 z) = (c : ℂ) * complexTime t τ := by
  rw [quasiSphericalS_def, quasiSphericalRadicand_def]
  have hrad : ((mkSpaceVec 0 0 z 0 ^ 2 + mkSpaceVec 0 0 z 1 ^ 2 : ℝ) : ℂ) -
      ((c : ℂ) * complexTime t τ) ^ 2 = (((c * τ : ℝ) : ℂ) - I * ((c * t : ℝ) : ℂ)) ^ 2 := by
    simp only [mkSpaceVec_zero, mkSpaceVec_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, ofReal_zero, zero_sub, complexTime]
    push_cast
    ring_nf
    rw [I_sq]
    ring
  have hre : ((((c * τ : ℝ) : ℂ) - I * ((c * t : ℝ) : ℂ))).re > 0 := by
    simp only [sub_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self,
      sub_zero]
    exact mul_pos hc hτ
  rw [hrad, complex_sqrt_sq_of_re_pos hre]
  simp only [complexTime]
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- Lower bound `Im S(t, R) ≥ c τ > 0` for all `t ∈ ℝ` and `R ∈ ℝ³` (`main.tex` line 92). -/
theorem im_quasiSphericalS_ge {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) (t : ℝ) (R : SpaceVec) :
    c * τ ≤ (quasiSphericalS c τ t R).im := by
  set S := quasiSphericalS c τ t R
  set X := S.re
  set Y := S.im
  have hsq : S ^ 2 = ((c : ℂ) * complexTime t τ) ^ 2 - (cylRadius R ^ 2 : ℝ) :=
    quasiSphericalS_sq c τ t R
  have hre : X ^ 2 - Y ^ 2 = (c * t) ^ 2 - (c * τ) ^ 2 - cylRadius R ^ 2 := by
    have := congrArg Complex.re hsq
    simp only [sq, mul_re, sub_re, complexTime, add_re, ofReal_re, I_re, mul_zero,
      I_im, add_im, ofReal_im, mul_im, zero_add] at this
    dsimp only [X, Y]
    linarith
  have him : X * Y = c ^ 2 * t * τ := by
    have := congrArg Complex.im hsq
    simp only [sq, mul_im, sub_im, complexTime, add_re, ofReal_re, I_re, mul_zero,
      I_im, add_im, ofReal_im, mul_re, zero_add] at this
    dsimp only [X, Y]
    linarith
  have hY_ne : Y ≠ 0 := by
    intro hY0
    rw [hY0, mul_zero] at him
    have ht0 : t = 0 := by
      rcases mul_eq_zero.mp him.symm with h1 | hτ0
      · rcases mul_eq_zero.mp h1 with hc0 | ht0
        · exact absurd (sq_eq_zero_iff.mp hc0) (ne_of_gt hc)
        · exact ht0
      · exact absurd hτ0 (ne_of_gt hτ)
    rw [hY0, ht0] at hre
    have h1 : 0 ≤ X ^ 2 := sq_nonneg X
    have h2 : 0 ≤ cylRadius R ^ 2 := sq_nonneg _
    have h3 : 0 < (c * τ) ^ 2 := sq_pos_of_pos (mul_pos hc hτ)
    linarith
  have hY_abs : c * τ ≤ |Y| := by
    have hX : X = c ^ 2 * t * τ / Y := eq_div_of_mul_eq hY_ne him
    have hpoly : 0 ≤ (Y ^ 2 - (c * τ) ^ 2) * (Y ^ 2 + (c * t) ^ 2) := by
      have hsub : X ^ 2 - Y ^ 2 ≤ (c * t) ^ 2 - (c * τ) ^ 2 := by
        have : 0 ≤ cylRadius R ^ 2 := sq_nonneg _
        linarith
      rw [hX, div_pow] at hsub
      have hY2_pos : 0 < Y ^ 2 := sq_pos_of_ne_zero hY_ne
      rw [div_sub' (ne_of_gt hY2_pos), div_le_iff₀ hY2_pos] at hsub
      nlinarith
    have hpos : 0 < Y ^ 2 + (c * t) ^ 2 := by positivity
    have hY2 : (c * τ) ^ 2 ≤ Y ^ 2 := by nlinarith
    exact (sq_le_sq.mp hY2).trans' (le_abs_self _)
  have hY_pos : 0 < Y := by
    by_cases ht : t = 0
    · have hrad : quasiSphericalRadicand c τ 0 R =
          (((R 0 ^ 2 + R 1 ^ 2 + (c * τ) ^ 2 : ℝ)) : ℂ) := by
        apply Complex.ext
        · rw [quasiSphericalRadicand_re, ofReal_re]
          ring
        · rw [quasiSphericalRadicand_im, ofReal_im]
          ring
      have hS0 : S = I * ((Real.sqrt (R 0 ^ 2 + R 1 ^ 2 + (c * τ) ^ 2) : ℝ) : ℂ) := by
        have hS0' : S = quasiSphericalS c τ 0 R := by simp [S, ht]
        rw [hS0', quasiSphericalS_def, hrad, complex_sqrt_ofReal_nonneg (by positivity)]
      have hY0 : Y = Real.sqrt (R 0 ^ 2 + R 1 ^ 2 + (c * τ) ^ 2) := by
        simp [Y, hS0]
      rw [hY0]
      exact Real.sqrt_pos.mpr (by positivity)
    · have hsqrt_re : 0 ≤ (Complex.sqrt (quasiSphericalRadicand c τ t R)).re :=
        complex_sqrt_re_nonneg _
      have hY_eq : Y = (Complex.sqrt (quasiSphericalRadicand c τ t R)).re := by
        simp [Y, S, quasiSphericalS_def]
      exact lt_of_le_of_ne (hY_eq ▸ hsqrt_re) hY_ne.symm
  rwa [abs_of_pos hY_pos] at hY_abs

theorem quasiSphericalS_ne_zero {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) (t : ℝ) (R : SpaceVec) :
    quasiSphericalS c τ t R ≠ 0 := by
  intro h0
  have := im_quasiSphericalS_ge hc hτ t R
  rw [h0, zero_im] at this
  linarith [mul_pos hc hτ]

/-- Quasi-spherical phase `θ(t, R) = S(t, R) - z - i b` with `b = c τ` (`main.tex` eq.
`\eqref{thetaqsph}`, line 111). -/
noncomputable def quasiSphericalPhase (c τ t : ℝ) (R : SpaceVec) : ℂ :=
  quasiSphericalS c τ t R - (R 2 : ℂ) - I * ((c * τ : ℝ) : ℂ)

lemma quasiSphericalPhase_def (c τ t : ℝ) (R : SpaceVec) :
    quasiSphericalPhase c τ t R =
      quasiSphericalS c τ t R - (R 2 : ℂ) - I * ((c * τ : ℝ) : ℂ) := rfl

/-- The quasi-spherical phase takes values in the closed upper half-plane `Im θ ≥ 0` everywhere
(`main.tex` line 129). -/
theorem im_quasiSphericalPhase_nonneg {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ)
    (t : ℝ) (R : SpaceVec) :
    0 ≤ (quasiSphericalPhase c τ t R).im := by
  rw [quasiSphericalPhase_def]
  simp only [sub_im, ofReal_im, sub_zero, mul_im, I_re, ofReal_re, zero_mul, I_im, one_mul,
    zero_add]
  linarith [im_quasiSphericalS_ge hc hτ t R]

/-- Quasi-spherical relatively undistorted wave `u(t, R) = f(θ(t, R)) / S(t, R)`
(`main.tex` eq. `\eqref{RNDW}`, line 107). -/
noncomputable def quasiSphericalWave (f : ℂ → ℂ) (c τ t : ℝ) (R : SpaceVec) : ℂ :=
  f (quasiSphericalPhase c τ t R) / quasiSphericalS c τ t R

lemma quasiSphericalWave_def (f : ℂ → ℂ) (c τ t : ℝ) (R : SpaceVec) :
    quasiSphericalWave f c τ t R =
      f (quasiSphericalPhase c τ t R) / quasiSphericalS c τ t R := rfl

/-- The 3D homogeneous wave operator (d'Alembertian)
`□_c u = ∂²u/∂x² + ∂²u/∂y² + ∂²u/∂z² - c⁻² ∂²u/∂t²` (`main.tex` eq. `\eqref{we}`, line 57). -/
noncomputable def waveOperator (c : ℝ) (u : ℝ → SpaceVec → ℂ) (t : ℝ) (R : SpaceVec) : ℂ :=
  deriv (fun x' ↦ deriv (fun x'' ↦ u t (mkSpaceVec x'' (R 1) (R 2))) x') (R 0) +
  deriv (fun y' ↦ deriv (fun y'' ↦ u t (mkSpaceVec (R 0) y'' (R 2))) y') (R 1) +
  deriv (fun z' ↦ deriv (fun z'' ↦ u t (mkSpaceVec (R 0) (R 1) z'')) z') (R 2) -
  ((c ^ 2 : ℝ) : ℂ)⁻¹ * deriv (fun t' ↦ deriv (fun t'' ↦ u t'' R) t') t

section WaveVerification

private noncomputable def sScalar (b ct ρsq : ℝ) : ℂ :=
  I * Complex.sqrt ((ρsq : ℂ) - ((ct : ℂ) + I * (b : ℂ)) ^ 2)

private lemma sScalar_eq_quasiSphericalS (c τ t : ℝ) (R : SpaceVec) :
    quasiSphericalS c τ t R = sScalar (c * τ) (c * t) (R 0 ^ 2 + R 1 ^ 2) := by
  simp only [quasiSphericalS, sScalar]
  congr 2
  rw [quasiSphericalRadicand_def, complexTime_def]
  push_cast
  ring

private lemma radicandScalar_mem_slitPlane {b : ℝ} (hb : 0 < b) (ct : ℝ) {ρsq : ℝ} (hρ : 0 ≤ ρsq) :
    ((ρsq : ℂ) - ((ct : ℂ) + I * (b : ℂ)) ^ 2) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases hct : ct = 0
  · left
    have hre : (((ρsq : ℂ) - ((ct : ℂ) + I * (b : ℂ)) ^ 2)).re = ρsq + b ^ 2 := by
      simp [hct, sq]
    rw [hre]
    nlinarith [sq_pos_of_pos hb]
  · right
    have him : (((ρsq : ℂ) - ((ct : ℂ) + I * (b : ℂ)) ^ 2)).im = -2 * ct * b := by
      simp only [sq, sub_im, ofReal_im, mul_im, add_re, ofReal_re, I_re, zero_mul, add_zero, I_im,
        one_mul, add_im, mul_re, mul_zero, sub_self, zero_add, zero_sub]
      ring
    rw [him]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hct) (ne_of_gt hb)

private lemma hasDerivAt_sScalar_ρsq {b : ℝ} (hb : 0 < b) (ct : ℝ) {ρsq : ℝ} (hρ : 0 ≤ ρsq) :
    HasDerivAt (fun r : ℝ ↦ sScalar b ct r) (-(2 * sScalar b ct ρsq)⁻¹) ρsq := by
  have hslit := radicandScalar_mem_slitPlane hb ct hρ
  have hlin : HasDerivAt (fun r : ℝ ↦ (r : ℂ) - ((ct : ℂ) + I * (b : ℂ)) ^ 2) 1 ρsq := by
    simpa using ((hasDerivAt_id ρsq).ofReal_comp).sub_const (((ct : ℂ) + I * (b : ℂ)) ^ 2)
  have hsqrt : HasDerivAt (fun r : ℝ ↦ Complex.sqrt ((r : ℂ) - ((ct : ℂ) + I * (b : ℂ)) ^ 2))
      (((ρsq : ℂ) - ((ct : ℂ) + I * (b : ℂ)) ^ 2) ^ (-1 / 2 : ℂ) / 2) ρsq := by
    simpa only [Function.comp_def, one_smul] using (Complex.hasDerivAt_sqrt hslit).scomp ρsq hlin
  have hmul : HasDerivAt (fun r : ℝ ↦ sScalar b ct r)
      (I * (((ρsq : ℂ) - ((ct : ℂ) + I * (b : ℂ)) ^ 2) ^ (-1 / 2 : ℂ) / 2)) ρsq :=
    hsqrt.const_mul I
  convert hmul using 1
  have hsqrt_ne : Complex.sqrt ((ρsq : ℂ) - ((ct : ℂ) + I * (b : ℂ)) ^ 2) ≠ 0 := by
    intro h0
    have hsq : Complex.sqrt ((ρsq : ℂ) - ((ct : ℂ) + I * (b : ℂ)) ^ 2) ^ 2 = 0 := by rw [h0]; ring
    rw [complex_sqrt_sq] at hsq
    exact slitPlane_ne_zero hslit hsq
  rw [cpow_neg_half_eq_sqrt_inv]
  simp only [sScalar]
  field_simp [hsqrt_ne, I_ne_zero]
  rw [I_sq]

private lemma hasDerivAt_sScalar_ct {b : ℝ} (hb : 0 < b) (ct ρsq : ℝ) (hρ : 0 ≤ ρsq) :
    HasDerivAt (fun s : ℝ ↦ sScalar b s ρsq)
      (((ct : ℂ) + I * (b : ℂ)) / sScalar b ct ρsq) ct := by
  have hslit := radicandScalar_mem_slitPlane hb ct hρ
  have hlin : HasDerivAt (fun s : ℝ ↦ (ρsq : ℂ) - ((s : ℂ) + I * (b : ℂ)) ^ 2)
      (-2 * ((ct : ℂ) + I * (b : ℂ))) ct := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) + I * (b : ℂ)) 1 ct := by
      simpa using ((hasDerivAt_id ct).ofReal_comp).add_const (I * (b : ℂ))
    have h2 : HasDerivAt (fun s : ℝ ↦ ((s : ℂ) + I * (b : ℂ)) ^ 2)
        (2 * ((ct : ℂ) + I * (b : ℂ)) ^ 1 * 1) ct := h1.pow 2
    simpa [pow_one] using h2.const_sub (ρsq : ℂ)
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Complex.sqrt ((ρsq : ℂ) - ((s : ℂ) + I * (b : ℂ)) ^ 2))
      ((-2 * ((ct : ℂ) + I * (b : ℂ))) •
        (((ρsq : ℂ) - ((ct : ℂ) + I * (b : ℂ)) ^ 2) ^ (-1 / 2 : ℂ) / 2)) ct := by
    simpa only [Function.comp_def] using (Complex.hasDerivAt_sqrt hslit).scomp ct hlin
  have hmul : HasDerivAt (fun s : ℝ ↦ sScalar b s ρsq)
      (I * ((-2 * ((ct : ℂ) + I * (b : ℂ))) •
        (((ρsq : ℂ) - ((ct : ℂ) + I * (b : ℂ)) ^ 2) ^ (-1 / 2 : ℂ) / 2))) ct :=
    hsqrt.const_mul I
  convert hmul using 1
  have hsqrt_ne : Complex.sqrt ((ρsq : ℂ) - ((ct : ℂ) + I * (b : ℂ)) ^ 2) ≠ 0 := by
    intro h0
    have hsq : Complex.sqrt ((ρsq : ℂ) - ((ct : ℂ) + I * (b : ℂ)) ^ 2) ^ 2 = 0 := by rw [h0]; ring
    rw [complex_sqrt_sq] at hsq
    exact slitPlane_ne_zero hslit hsq
  rw [cpow_neg_half_eq_sqrt_inv, smul_eq_mul]
  simp only [sScalar]
  field_simp [hsqrt_ne, I_ne_zero]
  rw [I_sq]
  ring

private lemma hasDerivAt_sScalar_x {b : ℝ} (hb : 0 < b) (ct x y : ℝ) :
    HasDerivAt (fun x' : ℝ ↦ sScalar b ct (x' ^ 2 + y ^ 2))
      (-(x : ℂ) / sScalar b ct (x ^ 2 + y ^ 2)) x := by
  have hpoly : HasDerivAt (fun x' : ℝ ↦ x' ^ 2 + y ^ 2) (2 * x) x := by
    simpa using (((hasDerivAt_id x).pow 2).add_const (y ^ 2))
  have hcomp : HasDerivAt (fun x' : ℝ ↦ sScalar b ct (x' ^ 2 + y ^ 2))
      ((2 * x) • -(2 * sScalar b ct (x ^ 2 + y ^ 2))⁻¹) x := by
    simpa only [Function.comp_def] using
      (hasDerivAt_sScalar_ρsq hb ct (by positivity)).scomp x hpoly
  convert hcomp using 1
  have hS_ne : sScalar b ct (x ^ 2 + y ^ 2) ≠ 0 := by
    have := quasiSphericalS_ne_zero zero_lt_one hb ct (mkSpaceVec x y 0)
    simpa [sScalar_eq_quasiSphericalS] using this
  rw [real_smul]
  push_cast
  field_simp [hS_ne]

private lemma hasDerivAt_sScalar_y {b : ℝ} (hb : 0 < b) (ct x y : ℝ) :
    HasDerivAt (fun y' : ℝ ↦ sScalar b ct (x ^ 2 + y' ^ 2))
      (-(y : ℂ) / sScalar b ct (x ^ 2 + y ^ 2)) y := by
  have hpoly : HasDerivAt (fun y' : ℝ ↦ x ^ 2 + y' ^ 2) (2 * y) y := by
    simpa using (((hasDerivAt_id y).pow 2).const_add (x ^ 2))
  have hcomp : HasDerivAt (fun y' : ℝ ↦ sScalar b ct (x ^ 2 + y' ^ 2))
      ((2 * y) • -(2 * sScalar b ct (x ^ 2 + y ^ 2))⁻¹) y := by
    simpa only [Function.comp_def] using
      (hasDerivAt_sScalar_ρsq hb ct (by positivity)).scomp y hpoly
  convert hcomp using 1
  have hS_ne : sScalar b ct (x ^ 2 + y ^ 2) ≠ 0 := by
    have := quasiSphericalS_ne_zero zero_lt_one hb ct (mkSpaceVec x y 0)
    simpa [sScalar_eq_quasiSphericalS] using this
  rw [real_smul]
  push_cast
  field_simp [hS_ne]

private noncomputable def waveScalar (f : ℂ → ℂ) (b ct x y z : ℝ) : ℂ :=
  let S := sScalar b ct (x ^ 2 + y ^ 2)
  f (S - (z : ℂ) - I * (b : ℂ)) / S

private lemma waveScalar_eq_quasiSphericalWave (f : ℂ → ℂ) (c τ t : ℝ) (R : SpaceVec) :
    quasiSphericalWave f c τ t R = waveScalar f (c * τ) (c * t) (R 0) (R 1) (R 2) := by
  simp only [quasiSphericalWave, quasiSphericalPhase, waveScalar, sScalar_eq_quasiSphericalS]

private lemma waveScalar_d2_x {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {b : ℝ} (hb : 0 < b)
    (hmem : ∀ ct x y z : ℝ, sScalar b ct (x ^ 2 + y ^ 2) - (z : ℂ) - I * (b : ℂ) ∈ U)
    (ct x y z : ℝ) :
    deriv (fun x' ↦ deriv (fun x'' ↦ waveScalar f b ct x'' y z) x') x =
      let S := sScalar b ct (x ^ 2 + y ^ 2)
      let θ := S - (z : ℂ) - I * (b : ℂ)
      ((x : ℂ) ^ 2 / S ^ 3) * deriv (deriv f) θ +
      ((-S ^ 2 - 3 * (x : ℂ) ^ 2) / S ^ 4) * deriv f θ +
      ((3 * (x : ℂ) ^ 2 + S ^ 2) / S ^ 5) * f θ := by
  have hf1 : DifferentiableOn ℂ (deriv f) U := hf.deriv hU
  have hd1 : ∀ x' : ℝ, deriv (fun x'' ↦ waveScalar f b ct x'' y z) x' =
      let S' := sScalar b ct (x' ^ 2 + y ^ 2)
      let θ' := S' - (z : ℂ) - I * (b : ℂ)
      (-(x' : ℂ) / S' ^ 2) * deriv f θ' + ((x' : ℂ) / S' ^ 3) * f θ' := by
    intro x'
    set S' := sScalar b ct (x' ^ 2 + y ^ 2)
    set θ' := S' - (z : ℂ) - I * (b : ℂ)
    have hS'_ne : S' ≠ 0 := by
      have := quasiSphericalS_ne_zero zero_lt_one hb ct (mkSpaceVec x' y z)
      simpa [sScalar_eq_quasiSphericalS, S'] using this
    have hS'_d := hasDerivAt_sScalar_x hb ct x' y
    have hθ'_d : HasDerivAt (fun x'' : ℝ ↦ sScalar b ct (x'' ^ 2 + y ^ 2) - (z : ℂ) - I * (b : ℂ))
        (-(x' : ℂ) / S') x' := (hS'_d.sub_const _).sub_const _
    have hdf0 : HasDerivAt f (deriv f θ') θ' :=
      (hf.differentiableAt (hU.mem_nhds (hmem ct x' y z))).hasDerivAt
    have hf_d : HasDerivAt
        (fun x'' : ℝ ↦ f (sScalar b ct (x'' ^ 2 + y ^ 2) - (z : ℂ) - I * (b : ℂ)))
        ((-(x' : ℂ) / S') • deriv f θ') x' := by
      simpa only [Function.comp_def] using hdf0.scomp x' hθ'_d
    have hdiv : HasDerivAt (fun x'' : ℝ ↦ waveScalar f b ct x'' y z)
        (((-(x' : ℂ) / S') • deriv f θ' * S' - f θ' * (-(x' : ℂ) / S')) / S' ^ 2) x' :=
      hf_d.div hS'_d hS'_ne
    rw [hdiv.deriv, smul_eq_mul]
    dsimp only [S', θ']
    field_simp [hS'_ne]
    ring
  simp_rw [hd1]
  set S := sScalar b ct (x ^ 2 + y ^ 2)
  set θ := S - (z : ℂ) - I * (b : ℂ)
  have hS_ne : S ≠ 0 := by
    have := quasiSphericalS_ne_zero zero_lt_one hb ct (mkSpaceVec x y z)
    simpa [sScalar_eq_quasiSphericalS, S] using this
  have hS_d := hasDerivAt_sScalar_x hb ct x y
  have hθ_d : HasDerivAt (fun x' : ℝ ↦ sScalar b ct (x' ^ 2 + y ^ 2) - (z : ℂ) - I * (b : ℂ))
      (-(x : ℂ) / S) x := (hS_d.sub_const _).sub_const _
  have hdf0 : HasDerivAt f (deriv f θ) θ :=
    (hf.differentiableAt (hU.mem_nhds (hmem ct x y z))).hasDerivAt
  have hdf1 : HasDerivAt (deriv f) (deriv (deriv f) θ) θ :=
    (hf1.differentiableAt (hU.mem_nhds (hmem ct x y z))).hasDerivAt
  have hf_d : HasDerivAt (fun x' : ℝ ↦ f (sScalar b ct (x' ^ 2 + y ^ 2) - (z : ℂ) - I * (b : ℂ)))
      ((-(x : ℂ) / S) • deriv f θ) x := by
    simpa only [Function.comp_def] using hdf0.scomp x hθ_d
  have hf'_d : HasDerivAt
      (fun x' : ℝ ↦ deriv f (sScalar b ct (x' ^ 2 + y ^ 2) - (z : ℂ) - I * (b : ℂ)))
      ((-(x : ℂ) / S) • deriv (deriv f) θ) x := by
    simpa only [Function.comp_def] using hdf1.scomp x hθ_d
  have hx_d : HasDerivAt (fun x' : ℝ ↦ -(x' : ℂ)) (-1) x := by
    simpa only [Function.comp_def, Complex.ofReal_one, one_smul] using
      (hasDerivAt_neg (x : ℂ)).scomp x ((hasDerivAt_id x).ofReal_comp)
  have hx_pos_d : HasDerivAt (fun x' : ℝ ↦ (x' : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have hS2_d : HasDerivAt (fun x' : ℝ ↦ sScalar b ct (x' ^ 2 + y ^ 2) ^ 2)
      (2 * S ^ 1 * (-(x : ℂ) / S)) x := hS_d.pow 2
  have hS3_d : HasDerivAt (fun x' : ℝ ↦ sScalar b ct (x' ^ 2 + y ^ 2) ^ 3)
      (3 * S ^ 2 * (-(x : ℂ) / S)) x := hS_d.pow 3
  have hq1 : HasDerivAt (fun x' : ℝ ↦ -(x' : ℂ) / sScalar b ct (x' ^ 2 + y ^ 2) ^ 2)
      ((-1 * S ^ 2 - (-(x : ℂ)) * (2 * S ^ 1 * (-(x : ℂ) / S))) / (S ^ 2) ^ 2) x :=
    hx_d.div hS2_d (pow_ne_zero 2 hS_ne)
  have hq2 : HasDerivAt (fun x' : ℝ ↦ (x' : ℂ) / sScalar b ct (x' ^ 2 + y ^ 2) ^ 3)
      ((1 * S ^ 3 - (x : ℂ) * (3 * S ^ 2 * (-(x : ℂ) / S))) / (S ^ 3) ^ 2) x :=
    hx_pos_d.div hS3_d (pow_ne_zero 3 hS_ne)
  have htot : HasDerivAt
      (fun x' : ℝ ↦ -(x' : ℂ) / sScalar b ct (x' ^ 2 + y ^ 2) ^ 2 *
        deriv f (sScalar b ct (x' ^ 2 + y ^ 2) - (z : ℂ) - I * (b : ℂ)) +
        (x' : ℂ) / sScalar b ct (x' ^ 2 + y ^ 2) ^ 3 *
        f (sScalar b ct (x' ^ 2 + y ^ 2) - (z : ℂ) - I * (b : ℂ)))
      (((-1 * S ^ 2 - (-(x : ℂ)) * (2 * S ^ 1 * (-(x : ℂ) / S))) / (S ^ 2) ^ 2) * deriv f θ +
        (-(x : ℂ) / S ^ 2) * ((-(x : ℂ) / S) • deriv (deriv f) θ) +
        (((1 * S ^ 3 - (x : ℂ) * (3 * S ^ 2 * (-(x : ℂ) / S))) / (S ^ 3) ^ 2) * f θ +
        ((x : ℂ) / S ^ 3) * ((-(x : ℂ) / S) • deriv f θ))) x :=
    (hq1.mul hf'_d).add (hq2.mul hf_d)
  rw [htot.deriv, smul_eq_mul, smul_eq_mul]
  dsimp only [S, θ]
  field_simp [hS_ne]
  ring

private lemma waveScalar_d2_y {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {b : ℝ} (hb : 0 < b)
    (hmem : ∀ ct x y z : ℝ, sScalar b ct (x ^ 2 + y ^ 2) - (z : ℂ) - I * (b : ℂ) ∈ U)
    (ct x y z : ℝ) :
    deriv (fun y' ↦ deriv (fun y'' ↦ waveScalar f b ct x y'' z) y') y =
      let S := sScalar b ct (x ^ 2 + y ^ 2)
      let θ := S - (z : ℂ) - I * (b : ℂ)
      ((y : ℂ) ^ 2 / S ^ 3) * deriv (deriv f) θ +
      ((-S ^ 2 - 3 * (y : ℂ) ^ 2) / S ^ 4) * deriv f θ +
      ((3 * (y : ℂ) ^ 2 + S ^ 2) / S ^ 5) * f θ := by
  have hsymm : ∀ x' y' : ℝ, waveScalar f b ct x' y' z = waveScalar f b ct y' x' z := by
    intro x' y'
    simp only [waveScalar, add_comm (x' ^ 2) (y' ^ 2)]
  simp_rw [hsymm x]
  have h := waveScalar_d2_x hU hf hb
    (fun ct' a c' z' ↦ by simpa [add_comm] using hmem ct' c' a z') ct y x z
  simpa [add_comm (y ^ 2) (x ^ 2)] using h

private lemma waveScalar_d2_z {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {b : ℝ}
    (hmem : ∀ ct x y z : ℝ, sScalar b ct (x ^ 2 + y ^ 2) - (z : ℂ) - I * (b : ℂ) ∈ U)
    (ct x y z : ℝ) :
    deriv (fun z' ↦ deriv (fun z'' ↦ waveScalar f b ct x y z'') z') z =
      let S := sScalar b ct (x ^ 2 + y ^ 2)
      let θ := S - (z : ℂ) - I * (b : ℂ)
      (1 / S) * deriv (deriv f) θ := by
  have hf1 : DifferentiableOn ℂ (deriv f) U := hf.deriv hU
  set S := sScalar b ct (x ^ 2 + y ^ 2)
  have hd1 : ∀ z' : ℝ, deriv (fun z'' ↦ waveScalar f b ct x y z'') z' =
      -(deriv f (S - (z' : ℂ) - I * (b : ℂ)) / S) := by
    intro z'
    have hθ_d : HasDerivAt (fun z'' : ℝ ↦ S - (z'' : ℂ) - I * (b : ℂ)) (-1) z' := by
      simpa using (((hasDerivAt_id z').ofReal_comp).const_sub S).sub_const (I * (b : ℂ))
    have hdf0 : HasDerivAt f (deriv f (S - (z' : ℂ) - I * (b : ℂ))) (S - (z' : ℂ) - I * (b : ℂ)) :=
      (hf.differentiableAt (hU.mem_nhds (hmem ct x y z'))).hasDerivAt
    have hf_d : HasDerivAt (fun z'' : ℝ ↦ f (S - (z'' : ℂ) - I * (b : ℂ)))
        ((-1 : ℂ) • deriv f (S - (z' : ℂ) - I * (b : ℂ))) z' := by
      simpa only [Function.comp_def] using hdf0.scomp z' hθ_d
    have hdiv : HasDerivAt (fun z'' : ℝ ↦ waveScalar f b ct x y z'')
        (((-1 : ℂ) • deriv f (S - (z' : ℂ) - I * (b : ℂ))) / S) z' := hf_d.div_const S
    rw [hdiv.deriv, smul_eq_mul]
    ring
  simp_rw [hd1]
  have hθ_d : HasDerivAt (fun z' : ℝ ↦ S - (z' : ℂ) - I * (b : ℂ)) (-1) z := by
    simpa using (((hasDerivAt_id z).ofReal_comp).const_sub S).sub_const (I * (b : ℂ))
  have hdf1 : HasDerivAt (deriv f) (deriv (deriv f) (S - (z : ℂ) - I * (b : ℂ)))
      (S - (z : ℂ) - I * (b : ℂ)) :=
    (hf1.differentiableAt (hU.mem_nhds (hmem ct x y z))).hasDerivAt
  have hf'_d : HasDerivAt (fun z' : ℝ ↦ deriv f (S - (z' : ℂ) - I * (b : ℂ)))
      ((-1 : ℂ) • deriv (deriv f) (S - (z : ℂ) - I * (b : ℂ))) z := by
    simpa only [Function.comp_def] using hdf1.scomp z hθ_d
  have hneg : HasDerivAt (fun z' : ℝ ↦ -(deriv f (S - (z' : ℂ) - I * (b : ℂ)) / S))
      (-(((-1 : ℂ) • deriv (deriv f) (S - (z : ℂ) - I * (b : ℂ))) / S)) z :=
    (hf'_d.div_const S).neg
  rw [hneg.deriv, smul_eq_mul]
  dsimp only [S]
  ring

private lemma waveScalar_d2_ct {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {b : ℝ} (hb : 0 < b)
    (hmem : ∀ ct x y z : ℝ, sScalar b ct (x ^ 2 + y ^ 2) - (z : ℂ) - I * (b : ℂ) ∈ U)
    (ct x y z : ℝ) :
    deriv (fun s' ↦ deriv (fun s'' ↦ waveScalar f b s'' x y z) s') ct =
      let S := sScalar b ct (x ^ 2 + y ^ 2)
      let θ := S - (z : ℂ) - I * (b : ℂ)
      let ctStar := (ct : ℂ) + I * (b : ℂ)
      (ctStar ^ 2 / S ^ 3) * deriv (deriv f) θ +
      ((S ^ 2 - 3 * ctStar ^ 2) / S ^ 4) * deriv f θ +
      ((3 * ctStar ^ 2 - S ^ 2) / S ^ 5) * f θ := by
  have hf1 : DifferentiableOn ℂ (deriv f) U := hf.deriv hU
  have hd1 : ∀ s' : ℝ, deriv (fun s'' ↦ waveScalar f b s'' x y z) s' =
      let S' := sScalar b s' (x ^ 2 + y ^ 2)
      let θ' := S' - (z : ℂ) - I * (b : ℂ)
      let ctS' := (s' : ℂ) + I * (b : ℂ)
      (ctS' / S' ^ 2) * deriv f θ' - (ctS' / S' ^ 3) * f θ' := by
    intro s'
    set S' := sScalar b s' (x ^ 2 + y ^ 2)
    set θ' := S' - (z : ℂ) - I * (b : ℂ)
    set ctS' := (s' : ℂ) + I * (b : ℂ)
    have hS'_ne : S' ≠ 0 := by
      have := quasiSphericalS_ne_zero zero_lt_one hb s' (mkSpaceVec x y z)
      simpa [sScalar_eq_quasiSphericalS, S'] using this
    have hS'_d := hasDerivAt_sScalar_ct hb s' (x ^ 2 + y ^ 2) (by positivity)
    have hθ'_d : HasDerivAt (fun s'' : ℝ ↦ sScalar b s'' (x ^ 2 + y ^ 2) - (z : ℂ) - I * (b : ℂ))
        (ctS' / S') s' := (hS'_d.sub_const _).sub_const _
    have hdf0 : HasDerivAt f (deriv f θ') θ' :=
      (hf.differentiableAt (hU.mem_nhds (hmem s' x y z))).hasDerivAt
    have hf_d : HasDerivAt (fun s'' : ℝ ↦ f (sScalar b s'' (x ^ 2 + y ^ 2) - (z : ℂ) - I * (b : ℂ)))
        ((ctS' / S') • deriv f θ') s' := by
      simpa only [Function.comp_def] using hdf0.scomp s' hθ'_d
    have hdiv : HasDerivAt (fun s'' : ℝ ↦ waveScalar f b s'' x y z)
        (((ctS' / S') • deriv f θ' * S' - f θ' * (ctS' / S')) / S' ^ 2) s' :=
      hf_d.div hS'_d hS'_ne
    rw [hdiv.deriv, smul_eq_mul]
    dsimp only [S', θ', ctS']
    field_simp [hS'_ne]
  simp_rw [hd1]
  set S := sScalar b ct (x ^ 2 + y ^ 2)
  set θ := S - (z : ℂ) - I * (b : ℂ)
  set ctStar := (ct : ℂ) + I * (b : ℂ)
  have hS_ne : S ≠ 0 := by
    have := quasiSphericalS_ne_zero zero_lt_one hb ct (mkSpaceVec x y z)
    simpa [sScalar_eq_quasiSphericalS, S] using this
  have hS_d := hasDerivAt_sScalar_ct hb ct (x ^ 2 + y ^ 2) (by positivity)
  have hθ_d : HasDerivAt (fun s' : ℝ ↦ sScalar b s' (x ^ 2 + y ^ 2) - (z : ℂ) - I * (b : ℂ))
      (ctStar / S) ct := (hS_d.sub_const _).sub_const _
  have hdf0 : HasDerivAt f (deriv f θ) θ :=
    (hf.differentiableAt (hU.mem_nhds (hmem ct x y z))).hasDerivAt
  have hdf1 : HasDerivAt (deriv f) (deriv (deriv f) θ) θ :=
    (hf1.differentiableAt (hU.mem_nhds (hmem ct x y z))).hasDerivAt
  have hf_d : HasDerivAt (fun s' : ℝ ↦ f (sScalar b s' (x ^ 2 + y ^ 2) - (z : ℂ) - I * (b : ℂ)))
      ((ctStar / S) • deriv f θ) ct := by
    simpa only [Function.comp_def] using hdf0.scomp ct hθ_d
  have hf'_d : HasDerivAt
      (fun s' : ℝ ↦ deriv f (sScalar b s' (x ^ 2 + y ^ 2) - (z : ℂ) - I * (b : ℂ)))
      ((ctStar / S) • deriv (deriv f) θ) ct := by
    simpa only [Function.comp_def] using hdf1.scomp ct hθ_d
  have hct_d : HasDerivAt (fun s' : ℝ ↦ (s' : ℂ) + I * (b : ℂ)) 1 ct := by
    simpa using ((hasDerivAt_id ct).ofReal_comp).add_const (I * (b : ℂ))
  have hS2_d : HasDerivAt (fun s' : ℝ ↦ sScalar b s' (x ^ 2 + y ^ 2) ^ 2)
      (2 * S ^ 1 * (ctStar / S)) ct := hS_d.pow 2
  have hS3_d : HasDerivAt (fun s' : ℝ ↦ sScalar b s' (x ^ 2 + y ^ 2) ^ 3)
      (3 * S ^ 2 * (ctStar / S)) ct := hS_d.pow 3
  have hq1 : HasDerivAt (fun s' : ℝ ↦ ((s' : ℂ) + I * (b : ℂ)) / sScalar b s' (x ^ 2 + y ^ 2) ^ 2)
      ((1 * S ^ 2 - ctStar * (2 * S ^ 1 * (ctStar / S))) / (S ^ 2) ^ 2) ct :=
    hct_d.div hS2_d (pow_ne_zero 2 hS_ne)
  have hq2 : HasDerivAt (fun s' : ℝ ↦ ((s' : ℂ) + I * (b : ℂ)) / sScalar b s' (x ^ 2 + y ^ 2) ^ 3)
      ((1 * S ^ 3 - ctStar * (3 * S ^ 2 * (ctStar / S))) / (S ^ 3) ^ 2) ct :=
    hct_d.div hS3_d (pow_ne_zero 3 hS_ne)
  have htot : HasDerivAt
      (fun s' : ℝ ↦ ((s' : ℂ) + I * (b : ℂ)) / sScalar b s' (x ^ 2 + y ^ 2) ^ 2 *
        deriv f (sScalar b s' (x ^ 2 + y ^ 2) - (z : ℂ) - I * (b : ℂ)) -
        ((s' : ℂ) + I * (b : ℂ)) / sScalar b s' (x ^ 2 + y ^ 2) ^ 3 *
        f (sScalar b s' (x ^ 2 + y ^ 2) - (z : ℂ) - I * (b : ℂ)))
      (((1 * S ^ 2 - ctStar * (2 * S ^ 1 * (ctStar / S))) / (S ^ 2) ^ 2) * deriv f θ +
        (ctStar / S ^ 2) * ((ctStar / S) • deriv (deriv f) θ) -
        (((1 * S ^ 3 - ctStar * (3 * S ^ 2 * (ctStar / S))) / (S ^ 3) ^ 2) * f θ +
        (ctStar / S ^ 3) * ((ctStar / S) • deriv f θ))) ct :=
    (hq1.mul hf'_d).sub (hq2.mul hf_d)
  rw [htot.deriv, smul_eq_mul, smul_eq_mul]
  dsimp only [S, θ, ctStar]
  field_simp [hS_ne]
  ring

private lemma waveScalar_d2_t {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (c b : ℝ) (hc : 0 < c) (hb : 0 < b)
    (hmem : ∀ ct x y z : ℝ, sScalar b ct (x ^ 2 + y ^ 2) - (z : ℂ) - I * (b : ℂ) ∈ U)
    (t x y z : ℝ) :
    ((c ^ 2 : ℝ) : ℂ)⁻¹ *
        deriv (fun t' ↦ deriv (fun t'' ↦ waveScalar f b (c * t'') x y z) t') t =
      deriv (fun s' ↦ deriv (fun s'' ↦ waveScalar f b s'' x y z) s') (c * t) := by
  have hd1 : ∀ t' : ℝ, deriv (fun t'' ↦ waveScalar f b (c * t'') x y z) t' =
      (c : ℂ) * deriv (fun s'' ↦ waveScalar f b s'' x y z) (c * t') := by
    intro t'
    have hmul_r : HasDerivAt (fun t'' : ℝ ↦ c * t'') c t' := by
      simpa using (hasDerivAt_id t').const_mul c
    have hdiff_s : DifferentiableAt ℝ (fun s'' : ℝ ↦ waveScalar f b s'' x y z) (c * t') := by
      set S' := sScalar b (c * t') (x ^ 2 + y ^ 2)
      set θ' := S' - (z : ℂ) - I * (b : ℂ)
      have hS'_ne : S' ≠ 0 := by
        have := quasiSphericalS_ne_zero zero_lt_one hb (c * t') (mkSpaceVec x y z)
        simpa [sScalar_eq_quasiSphericalS, S'] using this
      have hS'_d := hasDerivAt_sScalar_ct hb (c * t') (x ^ 2 + y ^ 2) (by positivity)
      have hθ'_d : HasDerivAt (fun s'' : ℝ ↦ sScalar b s'' (x ^ 2 + y ^ 2) - (z : ℂ) - I * (b : ℂ))
          (((c * t' : ℝ) + I * (b : ℂ)) / S') (c * t') := (hS'_d.sub_const _).sub_const _
      have hdf0 : HasDerivAt f (deriv f θ') θ' :=
        (hf.differentiableAt (hU.mem_nhds (hmem (c * t') x y z))).hasDerivAt
      have hf_d : HasDerivAt
          (fun s'' : ℝ ↦ f (sScalar b s'' (x ^ 2 + y ^ 2) - (z : ℂ) - I * (b : ℂ)))
          ((((c * t' : ℝ) + I * (b : ℂ)) / S') • deriv f θ') (c * t') := by
        simpa only [Function.comp_def] using hdf0.scomp (c * t') hθ'_d
      exact (hf_d.div hS'_d hS'_ne).differentiableAt
    have hcomp : HasDerivAt (fun t'' : ℝ ↦ waveScalar f b (c * t'') x y z)
        (c • deriv (fun s'' : ℝ ↦ waveScalar f b s'' x y z) (c * t')) t' := by
      simpa only [Function.comp_def] using hdiff_s.hasDerivAt.scomp t' hmul_r
    rw [hcomp.deriv, real_smul]
  simp_rw [hd1]
  have hmul_r : HasDerivAt (fun t' : ℝ ↦ c * t') c t := by
    simpa using (hasDerivAt_id t).const_mul c
  have hdiff2 : DifferentiableAt ℝ
      (fun s' : ℝ ↦ deriv (fun s'' ↦ waveScalar f b s'' x y z) s') (c * t) := by
    have hf1 : DifferentiableOn ℂ (deriv f) U := hf.deriv hU
    have hd1' : ∀ s' : ℝ, deriv (fun s'' ↦ waveScalar f b s'' x y z) s' =
        let S' := sScalar b s' (x ^ 2 + y ^ 2)
        let θ' := S' - (z : ℂ) - I * (b : ℂ)
        let ctS' := (s' : ℂ) + I * (b : ℂ)
        (ctS' / S' ^ 2) * deriv f θ' - (ctS' / S' ^ 3) * f θ' := by
      intro s'
      set S' := sScalar b s' (x ^ 2 + y ^ 2)
      set θ' := S' - (z : ℂ) - I * (b : ℂ)
      set ctS' := (s' : ℂ) + I * (b : ℂ)
      have hS'_ne : S' ≠ 0 := by
        have := quasiSphericalS_ne_zero zero_lt_one hb s' (mkSpaceVec x y z)
        simpa [sScalar_eq_quasiSphericalS, S'] using this
      have hS'_d := hasDerivAt_sScalar_ct hb s' (x ^ 2 + y ^ 2) (by positivity)
      have hθ'_d : HasDerivAt (fun s'' : ℝ ↦ sScalar b s'' (x ^ 2 + y ^ 2) - (z : ℂ) - I * (b : ℂ))
          (ctS' / S') s' := (hS'_d.sub_const _).sub_const _
      have hdf0 : HasDerivAt f (deriv f θ') θ' :=
        (hf.differentiableAt (hU.mem_nhds (hmem s' x y z))).hasDerivAt
      have hf_d : HasDerivAt
          (fun s'' : ℝ ↦ f (sScalar b s'' (x ^ 2 + y ^ 2) - (z : ℂ) - I * (b : ℂ)))
          ((ctS' / S') • deriv f θ') s' := by
        simpa only [Function.comp_def] using hdf0.scomp s' hθ'_d
      have hdiv : HasDerivAt (fun s'' : ℝ ↦ waveScalar f b s'' x y z)
          (((ctS' / S') • deriv f θ' * S' - f θ' * (ctS' / S')) / S' ^ 2) s' :=
        hf_d.div hS'_d hS'_ne
      rw [hdiv.deriv, smul_eq_mul]
      dsimp only [S', θ', ctS']
      field_simp [hS'_ne]
    simp_rw [hd1']
    set S := sScalar b (c * t) (x ^ 2 + y ^ 2)
    set θ := S - (z : ℂ) - I * (b : ℂ)
    set ctStar := ((c * t : ℝ) : ℂ) + I * (b : ℂ)
    have hS_ne : S ≠ 0 := by
      have := quasiSphericalS_ne_zero zero_lt_one hb (c * t) (mkSpaceVec x y z)
      simpa [sScalar_eq_quasiSphericalS, S] using this
    have hS_d := hasDerivAt_sScalar_ct hb (c * t) (x ^ 2 + y ^ 2) (by positivity)
    have hθ_d : HasDerivAt (fun s' : ℝ ↦ sScalar b s' (x ^ 2 + y ^ 2) - (z : ℂ) - I * (b : ℂ))
        (ctStar / S) (c * t) := (hS_d.sub_const _).sub_const _
    have hdf0 : HasDerivAt f (deriv f θ) θ :=
      (hf.differentiableAt (hU.mem_nhds (hmem (c * t) x y z))).hasDerivAt
    have hdf1 : HasDerivAt (deriv f) (deriv (deriv f) θ) θ :=
      (hf1.differentiableAt (hU.mem_nhds (hmem (c * t) x y z))).hasDerivAt
    have hf_d : HasDerivAt (fun s' : ℝ ↦ f (sScalar b s' (x ^ 2 + y ^ 2) - (z : ℂ) - I * (b : ℂ)))
        ((ctStar / S) • deriv f θ) (c * t) := by
      simpa only [Function.comp_def] using hdf0.scomp (c * t) hθ_d
    have hf'_d : HasDerivAt
        (fun s' : ℝ ↦ deriv f (sScalar b s' (x ^ 2 + y ^ 2) - (z : ℂ) - I * (b : ℂ)))
        ((ctStar / S) • deriv (deriv f) θ) (c * t) := by
      simpa only [Function.comp_def] using hdf1.scomp (c * t) hθ_d
    have hct_d : HasDerivAt (fun s' : ℝ ↦ (s' : ℂ) + I * (b : ℂ)) 1 (c * t) := by
      simpa using ((hasDerivAt_id (c * t)).ofReal_comp).add_const (I * (b : ℂ))
    have hS2_d : HasDerivAt (fun s' : ℝ ↦ sScalar b s' (x ^ 2 + y ^ 2) ^ 2)
        (2 * S ^ 1 * (ctStar / S)) (c * t) := hS_d.pow 2
    have hS3_d : HasDerivAt (fun s' : ℝ ↦ sScalar b s' (x ^ 2 + y ^ 2) ^ 3)
        (3 * S ^ 2 * (ctStar / S)) (c * t) := hS_d.pow 3
    have hq1 := hct_d.div hS2_d (pow_ne_zero 2 hS_ne)
    have hq2 := hct_d.div hS3_d (pow_ne_zero 3 hS_ne)
    exact ((hq1.mul hf'_d).sub (hq2.mul hf_d)).differentiableAt
  have hcomp2 : HasDerivAt
      (fun t' : ℝ ↦ (c : ℂ) * deriv (fun s'' ↦ waveScalar f b s'' x y z) (c * t'))
      ((c : ℂ) *
        (c • deriv (fun s' ↦ deriv (fun s'' ↦ waveScalar f b s'' x y z) s') (c * t))) t := by
    simpa only [Function.comp_def] using (hdiff2.hasDerivAt.scomp t hmul_r).const_mul (c : ℂ)
  rw [hcomp2.deriv, real_smul]
  have hc_ne : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hc)
  push_cast
  field_simp [hc_ne]

/-- Every quasi-spherical wave `u(t, R) = f(θ) / S` whose waveform `f` is holomorphic on an
open neighborhood of the closed upper half-plane `{w : ℂ | 0 ≤ w.im}` satisfies the 3D
homogeneous wave equation `□_c u = 0` everywhere (`main.tex` lines 97–115). -/
theorem waveOperator_quasiSphericalWave {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ)
    {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hU_sub : {w : ℂ | 0 ≤ w.im} ⊆ U)
    (hf : DifferentiableOn ℂ f U) (t : ℝ) (R : SpaceVec) :
    waveOperator c (quasiSphericalWave f c τ) t R = 0 := by
  have hb : 0 < c * τ := mul_pos hc hτ
  have hmem : ∀ ct x y z : ℝ,
      sScalar (c * τ) ct (x ^ 2 + y ^ 2) - (z : ℂ) - I * ((c * τ : ℝ) : ℂ) ∈ U := by
    intro ct x y z
    apply hU_sub
    have h := im_quasiSphericalPhase_nonneg zero_lt_one hb ct (mkSpaceVec x y z)
    simpa [quasiSphericalPhase, sScalar_eq_quasiSphericalS] using h
  simp only [waveOperator]
  have hx_eq : (fun x'' ↦ quasiSphericalWave f c τ t (mkSpaceVec x'' (R 1) (R 2))) =
      fun x'' ↦ waveScalar f (c * τ) (c * t) x'' (R 1) (R 2) := by
    ext x''; exact waveScalar_eq_quasiSphericalWave f c τ t _
  have hy_eq : (fun y'' ↦ quasiSphericalWave f c τ t (mkSpaceVec (R 0) y'' (R 2))) =
      fun y'' ↦ waveScalar f (c * τ) (c * t) (R 0) y'' (R 2) := by
    ext y''; exact waveScalar_eq_quasiSphericalWave f c τ t _
  have hz_eq : (fun z'' ↦ quasiSphericalWave f c τ t (mkSpaceVec (R 0) (R 1) z'')) =
      fun z'' ↦ waveScalar f (c * τ) (c * t) (R 0) (R 1) z'' := by
    ext z''; exact waveScalar_eq_quasiSphericalWave f c τ t _
  have ht_eq : (fun t'' ↦ quasiSphericalWave f c τ t'' R) =
      fun t'' ↦ waveScalar f (c * τ) (c * t'') (R 0) (R 1) (R 2) := by
    ext t''; exact waveScalar_eq_quasiSphericalWave f c τ t'' R
  rw [hx_eq, hy_eq, hz_eq, ht_eq]
  rw [waveScalar_d2_x hU hf hb hmem, waveScalar_d2_y hU hf hb hmem,
    waveScalar_d2_z hU hf hmem, waveScalar_d2_t hU hf c (c * τ) hc hb hmem,
    waveScalar_d2_ct hU hf hb hmem]
  set S := sScalar (c * τ) (c * t) (R 0 ^ 2 + R 1 ^ 2)
  set θ := S - (R 2 : ℂ) - I * ((c * τ : ℝ) : ℂ)
  set ctStar := ((c * t : ℝ) : ℂ) + I * ((c * τ : ℝ) : ℂ)
  have hS_ne : S ≠ 0 := by
    have := quasiSphericalS_ne_zero hc hτ t R
    simpa [sScalar_eq_quasiSphericalS, S] using this
  have hS_sq : S ^ 2 = ctStar ^ 2 - (R 0 : ℂ) ^ 2 - (R 1 : ℂ) ^ 2 := by
    have := quasiSphericalS_sq c τ t R
    rw [sScalar_eq_quasiSphericalS, cylRadius_sq] at this
    simp only [complexTime, S, ctStar] at this ⊢
    push_cast at this ⊢
    linear_combination this
  dsimp only [S, θ, ctStar] at hS_ne hS_sq ⊢
  field_simp [hS_ne]
  linear_combination hS_sq * (deriv (deriv f) θ * S ^ 2 - 3 * deriv f θ * S + 3 * f θ)

end WaveVerification

/-- Simplest localized unidirectional solution (partial-fraction splash pulse)
`u_IS(t, R) = 1 / (S (S - z_*))` (`main.tex` eq. `\eqref{IS}`, line 81). -/
noncomputable def splashPulsePartialFraction (c τ ζ t : ℝ) (R : SpaceVec) : ℂ :=
  (quasiSphericalS c τ t R * (quasiSphericalS c τ t R - complexAxial (R 2) ζ))⁻¹

lemma splashPulsePartialFraction_def (c τ ζ t : ℝ) (R : SpaceVec) :
    splashPulsePartialFraction c τ ζ t R =
      (quasiSphericalS c τ t R * (quasiSphericalS c τ t R - complexAxial (R 2) ζ))⁻¹ := rfl

/-- Under the non-singularity condition `ζ < c τ`, the denominator `S (S - z_*)` never vanishes
(`main.tex` line 93). -/
theorem splashPulsePartialFraction_denom_ne_zero {c τ ζ : ℝ} (hc : 0 < c) (hτ : 0 < τ)
    (hζ : ζ < c * τ) (t : ℝ) (R : SpaceVec) :
    quasiSphericalS c τ t R * (quasiSphericalS c τ t R - complexAxial (R 2) ζ) ≠ 0 := by
  apply mul_ne_zero (quasiSphericalS_ne_zero hc hτ t R)
  intro h0
  have him := congrArg Complex.im h0
  simp only [sub_im, complexAxial, add_im, ofReal_im, mul_im, I_re, ofReal_re, zero_mul, I_im,
    one_mul, zero_add, zero_im, sub_eq_zero] at him
  linarith [im_quasiSphericalS_ge hc hτ t R]

/-- Identification of the partial-fraction splash pulse `\eqref{IS}` with the quasi-spherical
wave `\eqref{RNDW}` generated by `f(θ) = -1 / (θ + i (b - ζ))` (`main.tex` lines 134–135). -/
theorem splashPulsePartialFraction_eq_quasiSphericalWave (c τ ζ t : ℝ) (R : SpaceVec) :
    splashPulsePartialFraction c τ ζ t R =
      -quasiSphericalWave (fun θ ↦ -1 / (θ + I * ((c * τ - ζ : ℝ) : ℂ))) c τ t R := by
  simp only [splashPulsePartialFraction, quasiSphericalWave, quasiSphericalPhase, complexAxial]
  have hθ : quasiSphericalS c τ t R - (R 2 : ℂ) - I * ((c * τ : ℝ) : ℂ) +
      I * ((c * τ - ζ : ℝ) : ℂ) =
      quasiSphericalS c τ t R - ((R 2 : ℂ) + I * (ζ : ℂ)) := by
    push_cast
    ring
  rw [hθ, mul_inv]
  ring

/-- **Counterexample to the un-negated sign in `main.tex` lines 134–135**:
for $c = 1$, $\tau = 1$ ($b = c\tau = 1$), $\zeta = 0$, $t = 0$, and $\mathbf{R} = \mathbf{0}$,
the splash pulse `\eqref{IS}` evaluates to $u_{\mathrm{IS}}(0, \mathbf{0}) = 1 / (i \cdot i) = -1$,
whereas substituting $f(\theta) = -1 / (\theta + i(b - \zeta))$ directly into `\eqref{RNDW}`
gives $f(0) / S(0, \mathbf{0}) = (-1/i) / i = 1 \ne -1$. -/
theorem splashPulse_sign_counterexample :
    splashPulsePartialFraction 1 1 0 0 0 ≠
      quasiSphericalWave (fun θ ↦ -1 / (θ + I * ((1 * 1 - 0 : ℝ) : ℂ))) 1 1 0 0 := by
  rw [splashPulsePartialFraction_eq_quasiSphericalWave]
  have hne : quasiSphericalWave (fun θ ↦ -1 / (θ + I * ((1 * 1 - 0 : ℝ) : ℂ))) 1 1 0 0 ≠ 0 := by
    rw [quasiSphericalWave_def]
    have hS : quasiSphericalS 1 1 0 0 ≠ 0 :=
      quasiSphericalS_ne_zero zero_lt_one zero_lt_one 0 0
    have hθ : quasiSphericalPhase 1 1 0 0 + I * ((1 * 1 - 0 : ℝ) : ℂ) ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      rw [quasiSphericalPhase_def] at him
      simp only [PiLp.zero_apply, ofReal_zero, sub_zero, sub_im, mul_im, I_re, zero_mul,
        I_im, ofReal_re, ofReal_im, one_mul, zero_add, add_im, zero_im] at him
      linarith [im_quasiSphericalS_ge zero_lt_one zero_lt_one 0 (0 : SpaceVec)]
    exact div_ne_zero (div_ne_zero (by norm_num) hθ) hS
  intro h0
  have h2 :
      (2 : ℂ) * quasiSphericalWave (fun θ ↦ -1 / (θ + I * ((1 * 1 - 0 : ℝ) : ℂ))) 1 1 0 0 = 0 := by
    linear_combination -h0
  exact hne ((mul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- Complex coordinate replacement `z ↦ i (c t + i b)`, `c t ↦ i (z + i b)` sending the
spherical phase `R_sph - c t` with `R_sph = i S` to `i θ` (`main.tex` eq. `\eqref{ctzb}`,
lines 125–132). -/
theorem complexReplacement_spherical_to_quasiSpherical (f : ℂ → ℂ) (c τ t : ℝ) (R : SpaceVec) :
    let S := quasiSphericalS c τ t R
    let θ := quasiSphericalPhase c τ t R
    let rSph := I * S
    let ctRepl := I * ((R 2 : ℂ) + I * ((c * τ : ℝ) : ℂ))
    rSph - ctRepl = I * θ ∧
      f (rSph - ctRepl) / rSph = (fun w ↦ f (I * w) / I) θ / S := by
  dsimp only [quasiSphericalPhase]
  refine ⟨?_, ?_⟩
  · ring
  · have h1 : I * quasiSphericalS c τ t R - I * ((R 2 : ℂ) + I * ((c * τ : ℝ) : ℂ)) =
        I * (quasiSphericalS c τ t R - (R 2 : ℂ) - I * ((c * τ : ℝ) : ℂ)) := by ring
    rw [h1, div_div, mul_comm I (quasiSphericalS c τ t R)]

end Papers.arxiv_2403_09694
