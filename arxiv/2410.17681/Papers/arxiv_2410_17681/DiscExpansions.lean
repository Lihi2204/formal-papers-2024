module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan L. Acosta Babb, "A partial converse to
   the Riemann--Lebesgue lemma for Bessel--Fourier series of order zero", arXiv:2410.17681 (v1),
   https://arxiv.org/abs/2410.17681. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BesselZero
public import Papers.arxiv_2410_17681.BesselCoefficients

import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Two-Dimensional Bessel--Fourier Expansions on the Euclidean Unit Disk

Formalization of the two-dimensional Bessel--Fourier expansion on the Euclidean unit disk
`B_1(0) ⊂ ℝ²` (`intro.tex`, lines 40--60) and its radial polar reductions from Acosta Babb,
*A partial converse to the Riemann--Lebesgue lemma for Bessel--Fourier series of order zero*
(`arXiv:2410.17681v1`), proved under standard Lean axioms.

1. **2D Bessel--Fourier expansions**: `unitDiskPhase`, the `L²(B_1)`-normalized conjugated
   coefficient `besselFourierCoeff2D`, partial sums `besselFourierPartialSum2D`, general-order
   Lommel normalization `integral_besselJ_natCast_sq_mul`, and the sign-erratum counterexample
   `besselFourierCoeff2DUnconjugated_mode_one_eq_zero` refuting the unconjugated `e^{2πinθ}`
   kernel in `intro.tex` line 49.
2. **Radial polar reductions**: `integrableOn_radial_ball`,
   `intervalIntegrable_mul_iff_integrableOn_Icc`, radial disk integrals, vanishing of `n ≠ 0`
   coefficients (`besselFourierCoeff2D_radial_eq_zero`), reduction of `n = 0` coefficients to
   `besselFourierCoeff` (`besselFourierCoeff2D_radial_zero_eq`), radial partial-sum reduction
   (`besselFourierPartialSum2D_radial_eq`), and `setIntegral_ball_besselJ_zero_eq`.

## Main declarations (`Papers.arxiv_2410_17681`)

* `unitDiskPhase`, `unitDiskPhase_def`, `unitDiskPhase_zero`, `exp_I_mul_unitDiskPhase_polar`.
* `besselFourierCoeff2D`, `besselFourierCoeff2D_def`, `besselFourierCoeff2D_zero_idx`,
  `besselFourierCoeff2DUnconjugated`, `besselFourierCoeff2DUnconjugated_def`,
  `besselFourierCoeff2DUnconjugated_zero_idx`, `besselFourierPartialSum2D`,
  `besselFourierPartialSum2D_def`, `besselFourierPartialSum2D_zero_left`.
* `besselJ_add_one_besselJNatZero_ne_zero`, `integral_besselJ_natCast_sq_mul`,
  `unitDiskBesselMode`, `unitDiskBesselMode_def`, `exists_mem_ball_unitDiskBesselMode_ne_zero`,
  `besselFourierCoeff2D_mode_eq_one`, `besselFourierCoeff2D_mode_one_eq_one`,
  `besselFourierCoeff2DUnconjugated_mode_one_eq_zero`.
* `integrableOn_radial_ball`, `intervalIntegrable_mul_iff_integrableOn_Icc`,
  `setIntegral_ball_radial_real`, `setIntegral_ball_radial_complex`,
  `besselFourierCoeff2D_radial_eq_zero`, `besselFourierCoeff2D_radial_zero_eq`,
  `besselFourierPartialSum2D_radial_eq`, `setIntegral_ball_besselJ_zero_eq`.

## Source correspondence

* `intro.tex` (lines 40--60):
  - `\label{eqn:BFseries}`: `besselFourierCoeff2D`, `besselFourierPartialSum2D`,
    `besselFourierCoeff2D_radial_eq_zero`, `besselFourierCoeff2D_radial_zero_eq`,
    `besselFourierPartialSum2D_radial_eq`.
  - Literal unconjugated coefficient formula (line 49): `besselFourierCoeff2DUnconjugated`,
    `besselFourierCoeff2DUnconjugated_mode_one_eq_zero`.

## Formalization Notes

* In `intro.tex` line 49 (`arXiv:2410.17681v1`), the 2D Bessel--Fourier coefficient formula prints
  `e^{2πinθ}` instead of the conjugated kernel `e^{-2πinθ}` required for projection onto the mode
  `J_{|n|}(j_{|n|,m} r) e^{2πinθ}`. On `unitDiskBesselMode 1 1`, the conjugated formula returns
  `1` (`besselFourierCoeff2D_mode_one_eq_one`) while the unconjugated formula returns `0`
  (`besselFourierCoeff2DUnconjugated_mode_one_eq_zero`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Real
open scoped Topology Real

namespace Papers.arxiv_2410_17681

/-! ### 1. Planar Polar Phase, 2D Bessel--Fourier Coefficients, and Conjugation Sign Erratum -/

/-- Polar angle `φ(p) = arg(p₀ + i p₁)` of a point `p ∈ ℝ² = EuclideanSpace ℝ (Fin 2)`. -/
def unitDiskPhase (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Complex.arg ⟨p 0, p 1⟩

/-- Unfolding formula for `Papers.arxiv_2410_17681.unitDiskPhase`. -/
lemma unitDiskPhase_def (p : EuclideanSpace ℝ (Fin 2)) :
    unitDiskPhase p = Complex.arg ⟨p 0, p 1⟩ := by rfl

@[simp, grind =]
theorem unitDiskPhase_zero : unitDiskPhase 0 = 0 := by
  simp [unitDiskPhase_def, show (⟨(0 : ℝ), 0⟩ : ℂ) = 0 from Complex.ext rfl rfl]

/-- On a positive ray `(r cos θ, r sin θ)` (`r > 0`), `exp (i n φ(p)) = exp (i n θ)`. -/
theorem exp_I_mul_unitDiskPhase_polar {r : ℝ} (hr : 0 < r) (n : ℤ) (θ : ℝ) :
    Complex.exp (Complex.I * (n : ℂ) *
        (unitDiskPhase (WithLp.toLp 2 ![r * cos θ, r * sin θ]) : ℂ)) =
      Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) := by
  let z : ℂ := ⟨r * cos θ, r * sin θ⟩
  have hphase : unitDiskPhase (WithLp.toLp 2 ![r * cos θ, r * sin θ]) = Complex.arg z := rfl
  have hz_eq : z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    exact Complex.ext
      (by rw [Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
        Complex.ofReal_im, neg_zero, add_zero])
      (by rw [Complex.im_ofReal_mul, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
        Complex.ofReal_re, zero_add])
  have hnorm : ‖z‖ = r := by
    rw [hz_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hexp1 : Complex.exp ((Complex.arg z : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    have hmul := Complex.norm_mul_exp_arg_mul_I z
    rw [hnorm] at hmul
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') (hmul.trans hz_eq)
  have hpow := congrArg (fun w : ℂ ↦ w ^ n) hexp1
  rw [← Complex.exp_int_mul, ← Complex.exp_int_mul] at hpow
  rw [hphase]
  convert hpow using 2 <;> ring

private lemma measurable_unitDiskPhase : Measurable unitDiskPhase := by
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ (⟨p 0, p 1⟩ : ℂ)) := by
    rw [show (fun p : EuclideanSpace ℝ (Fin 2) ↦ (⟨p 0, p 1⟩ : ℂ)) =
        fun p ↦ ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I) by
      funext p; apply Complex.ext <;> simp]
    exact (Complex.continuous_ofReal.comp (EuclideanSpace.proj 0).continuous).add
      ((Complex.continuous_ofReal.comp (EuclideanSpace.proj 1).continuous).mul continuous_const)
  exact Complex.measurable_arg.comp hcont.measurable

private lemma exp_I_mul_unitDiskPhase_smul_circleSphereHomeomorph {r : ℝ} (hr : 0 < r) (n : ℤ)
    (t : AddCircle (2 * π)) :
    Complex.exp (Complex.I * (n : ℂ) *
        (unitDiskPhase (r • (TauCeti.circleSphereHomeomorph t :
          EuclideanSpace ℝ (Fin 2))) : ℂ)) =
      _root_.fourier (T := 2 * π) n t := by
  induction t using QuotientAddGroup.induction_on with | H θ =>
  rw [TauCeti.circleSphereHomeomorph_coe]
  have hsmul : r • WithLp.toLp 2 ![cos θ, sin θ] =
      WithLp.toLp 2 ![r * cos θ, r * sin θ] := by
    ext i; fin_cases i <;> simp
  rw [hsmul, exp_I_mul_unitDiskPhase_polar hr n θ, _root_.fourier_coe_apply]
  congr 1
  push_cast
  field_simp [pi_ne_zero]

/-- `L²(B_1)`-normalized two-dimensional Bessel--Fourier coefficient
`c_{n,m}(f) = (π J_{|n|+1}(j_{|n|,m})²)⁻¹ ∫_{B_1(0)} f(p) J_{|n|}(j_{|n|,m} ‖p‖) e^{-i n φ(p)} dp`
for `n : ℤ`, `m : ℕ` (`0` at the dummy index `m = 0`). -/
def besselFourierCoeff2D (f : EuclideanSpace ℝ (Fin 2) → ℂ) (n : ℤ) (m : ℕ) : ℂ :=
  ((1 : ℝ) / (π * besselJ ((n.natAbs + 1 : ℕ) : ℝ) (besselJNatZero n.natAbs m) ^ 2) : ℂ) *
    ∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      f p * (besselJ (n.natAbs : ℝ) (besselJNatZero n.natAbs m * ‖p‖) : ℂ) *
        Complex.exp (-Complex.I * (n : ℂ) * (unitDiskPhase p : ℂ))

/-- Unfolding formula for `Papers.arxiv_2410_17681.besselFourierCoeff2D`. -/
lemma besselFourierCoeff2D_def (f : EuclideanSpace ℝ (Fin 2) → ℂ) (n : ℤ) (m : ℕ) :
    besselFourierCoeff2D f n m =
      ((1 : ℝ) / (π * besselJ ((n.natAbs + 1 : ℕ) : ℝ) (besselJNatZero n.natAbs m) ^ 2) : ℂ) *
        ∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          f p * (besselJ (n.natAbs : ℝ) (besselJNatZero n.natAbs m * ‖p‖) : ℂ) *
            Complex.exp (-Complex.I * (n : ℂ) * (unitDiskPhase p : ℂ)) := by rfl

@[simp, grind =]
theorem besselFourierCoeff2D_zero_idx (f : EuclideanSpace ℝ (Fin 2) → ℂ) (n : ℤ) :
    besselFourierCoeff2D f n 0 = 0 := by
  have hne : ((n.natAbs + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [besselFourierCoeff2D_def, besselJNatZero_zero, besselJ_zero, ite_eq_right hne]
  simp

/-- Unconjugated coefficient formula from `intro.tex` line 49 (`e^{+i n φ}` in place of
`e^{-i n φ}`). -/
def besselFourierCoeff2DUnconjugated (f : EuclideanSpace ℝ (Fin 2) → ℂ) (n : ℤ) (m : ℕ) : ℂ :=
  ((1 : ℝ) / (π * besselJ ((n.natAbs + 1 : ℕ) : ℝ) (besselJNatZero n.natAbs m) ^ 2) : ℂ) *
    ∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      f p * (besselJ (n.natAbs : ℝ) (besselJNatZero n.natAbs m * ‖p‖) : ℂ) *
        Complex.exp (Complex.I * (n : ℂ) * (unitDiskPhase p : ℂ))

/-- Unfolding formula for `Papers.arxiv_2410_17681.besselFourierCoeff2DUnconjugated`. -/
lemma besselFourierCoeff2DUnconjugated_def (f : EuclideanSpace ℝ (Fin 2) → ℂ) (n : ℤ)
    (m : ℕ) :
    besselFourierCoeff2DUnconjugated f n m =
      ((1 : ℝ) / (π * besselJ ((n.natAbs + 1 : ℕ) : ℝ) (besselJNatZero n.natAbs m) ^ 2) : ℂ) *
        ∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          f p * (besselJ (n.natAbs : ℝ) (besselJNatZero n.natAbs m * ‖p‖) : ℂ) *
            Complex.exp (Complex.I * (n : ℂ) * (unitDiskPhase p : ℂ)) := by rfl

@[simp, grind =]
theorem besselFourierCoeff2DUnconjugated_zero_idx (f : EuclideanSpace ℝ (Fin 2) → ℂ) (n : ℤ) :
    besselFourierCoeff2DUnconjugated f n 0 = 0 := by
  have hne : ((n.natAbs + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [besselFourierCoeff2DUnconjugated_def, besselJNatZero_zero, besselJ_zero, ite_eq_right hne]
  simp

/-- Rectangular `(M, N)` partial sum `S_{M, N}(f)(p)` of the two-dimensional Bessel--Fourier
series of `f` on the unit disk (`\label{eqn:BFseries}`, `conc.tex` lines 48--49). -/
def besselFourierPartialSum2D (f : EuclideanSpace ℝ (Fin 2) → ℂ) (M N : ℕ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ∑ m ∈ Finset.Icc 1 M,
    besselFourierCoeff2D f n m *
      (besselJ (n.natAbs : ℝ) (besselJNatZero n.natAbs m * ‖p‖) : ℂ) *
      Complex.exp (Complex.I * (n : ℂ) * (unitDiskPhase p : ℂ))

/-- Unfolding formula for `Papers.arxiv_2410_17681.besselFourierPartialSum2D`. -/
lemma besselFourierPartialSum2D_def (f : EuclideanSpace ℝ (Fin 2) → ℂ) (M N : ℕ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    besselFourierPartialSum2D f M N p =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ∑ m ∈ Finset.Icc 1 M,
        besselFourierCoeff2D f n m *
          (besselJ (n.natAbs : ℝ) (besselJNatZero n.natAbs m * ‖p‖) : ℂ) *
          Complex.exp (Complex.I * (n : ℂ) * (unitDiskPhase p : ℂ)) := by rfl

@[simp, grind =]
theorem besselFourierPartialSum2D_zero_left (f : EuclideanSpace ℝ (Fin 2) → ℂ) (N : ℕ)
    (p : EuclideanSpace ℝ (Fin 2)) : besselFourierPartialSum2D f 0 N p = 0 := by
  simp [besselFourierPartialSum2D_def]

/-! ### General-Order Lommel Normalization and Conjugation Sign Erratum -/

/-- Nonvanishing `J_{n + 1}(j_{n, m}) ≠ 0` for all `n : ℕ` and `1 ≤ m`. -/
theorem besselJ_add_one_besselJNatZero_ne_zero (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    besselJ ((n + 1 : ℕ) : ℝ) (besselJNatZero n m) ≠ 0 := by
  have hj_pos : besselJNatZero n m ≠ 0 := (besselJNatZero_pos n hm).ne'
  have hderiv : deriv (besselJ (n : ℝ)) (besselJNatZero n m) =
      -besselJ ((n + 1 : ℕ) : ℝ) (besselJNatZero n m) := by
    have hd := deriv_besselJ_int (n : ℤ) hj_pos
    rw [Int.cast_natCast, besselJ_besselJNatZero n hm, mul_zero, zero_sub,
      show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring] at hd
    exact hd
  have hne := deriv_besselJ_besselJNatZero_ne_zero n hm
  rw [hderiv, neg_ne_zero] at hne
  exact hne

private lemma hasDerivAt_besselJ_natCast_mul_local (n : ℕ) (c x : ℝ) :
    HasDerivAt (fun t ↦ besselJ (n : ℝ) (c * t)) (c * deriv (besselJ (n : ℝ)) (c * x)) x :=
  (((analyticAt_besselJ_natCast n (c * x)).differentiableAt.hasDerivAt.comp x
    (by simpa using (hasDerivAt_id' x).const_mul c))).congr_deriv (mul_comm _ _)

private lemma hasDerivAt_deriv_besselJ_natCast_mul_local (n : ℕ) (c x : ℝ) :
    HasDerivAt (fun t ↦ deriv (besselJ (n : ℝ)) (c * t))
      (c * deriv (deriv (besselJ (n : ℝ))) (c * x)) x :=
  (((analyticAt_besselJ_natCast n (c * x)).deriv.differentiableAt.hasDerivAt.comp x
    (by simpa using (hasDerivAt_id' x).const_mul c))).congr_deriv (mul_comm _ _)

/-- **General-order Lommel normalization**: for every `n : ℕ` and `1 ≤ m`,
`∫ x in 0..1, J_n(j_{n, m} x)^2 * x = J_{n + 1}(j_{n, m})^2 / 2`. -/
theorem integral_besselJ_natCast_sq_mul (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∫ x in (0 : ℝ)..1, besselJ (n : ℝ) (besselJNatZero n m * x) ^ 2 * x =
      besselJ ((n + 1 : ℕ) : ℝ) (besselJNatZero n m) ^ 2 / 2 := by
  set α : ℝ := besselJNatZero n m
  have hα : α ≠ 0 := (besselJNatZero_pos n hm).ne'
  let F : ℝ → ℝ := fun x ↦
    (1 / 2) * (x ^ 2 * deriv (besselJ (n : ℝ)) (α * x) ^ 2 +
      (x ^ 2 - (n : ℝ) ^ 2 / α ^ 2) * besselJ (n : ℝ) (α * x) ^ 2)
  have hF_deriv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F (besselJ (n : ℝ) (α * x) ^ 2 * x) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t ↦ deriv (besselJ (n : ℝ)) (α * t) ^ 2)
        (2 * deriv (besselJ (n : ℝ)) (α * x) * (α * deriv (deriv (besselJ (n : ℝ))) (α * x))) x :=
      ((hasDerivAt_deriv_besselJ_natCast_mul_local n α x).pow 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t ↦ besselJ (n : ℝ) (α * t) ^ 2)
        (2 * besselJ (n : ℝ) (α * x) * (α * deriv (besselJ (n : ℝ)) (α * x))) x :=
      ((hasDerivAt_besselJ_natCast_mul_local n α x).pow 2).congr_deriv (by ring)
    have hx2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have hx2c : HasDerivAt (fun t : ℝ ↦ t ^ 2 - (n : ℝ) ^ 2 / α ^ 2) (2 * x) x := by
      simpa using hx2.sub_const ((n : ℝ) ^ 2 / α ^ 2)
    refine ((((hx2.fun_mul h1).fun_add (hx2c.fun_mul h2)).const_mul (1 / 2))).congr_deriv ?_
    have ho := sq_mul_deriv_deriv_besselJ_int_add (n : ℤ) (α * x)
    rw [Int.cast_natCast] at ho
    set A : ℝ := deriv (deriv (besselJ (n : ℝ))) (α * x)
    set B : ℝ := deriv (besselJ (n : ℝ)) (α * x)
    set C : ℝ := besselJ (n : ℝ) (α * x)
    change (1 / 2) * (2 * x * B ^ 2 + x ^ 2 * (2 * B * (α * A)) +
      (2 * x * C ^ 2 + (x ^ 2 - (n : ℝ) ^ 2 / α ^ 2) * (2 * C * (α * B)))) = C ^ 2 * x
    field_simp [hα]
    linear_combination B * ho
  have hcont : Continuous (fun x : ℝ ↦ besselJ (n : ℝ) (α * x) ^ 2 * x) :=
    (((continuous_besselJ_natCast n).comp (continuous_const.mul continuous_id)).pow 2).mul
      continuous_id
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hcont.intervalIntegrable 0 1)
  have hF0 : F 0 = 0 := by
    dsimp only [F]
    rw [zero_pow two_ne_zero, zero_mul, zero_add, mul_zero, zero_sub]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [besselJ_zero, ite_eq_right (Nat.cast_ne_zero.mpr hn.ne')]
      ring
  have hF1 : F 1 = besselJ ((n + 1 : ℕ) : ℝ) α ^ 2 / 2 := by
    have hd : deriv (besselJ (n : ℝ)) α = -besselJ ((n + 1 : ℕ) : ℝ) α := by
      have h := deriv_besselJ_int (n : ℤ) hα
      rw [Int.cast_natCast, besselJ_besselJNatZero n hm, mul_zero, zero_sub,
        show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring] at h
      exact h
    dsimp only [F]
    rw [one_pow, one_mul, mul_one, besselJ_besselJNatZero n hm, zero_pow two_ne_zero, mul_zero,
      add_zero, hd, neg_sq]
    ring
  rw [hftc, hF1, hF0, sub_zero]

/-- Polar-coordinate unit-disk eigenmode `e_{n, m}(p) = J_{|n|}(j_{|n|, m} ‖p‖) e^{i n φ(p)}`. -/
def unitDiskBesselMode (n : ℤ) (m : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (besselJ (n.natAbs : ℝ) (besselJNatZero n.natAbs m * ‖p‖) : ℂ) *
    Complex.exp (Complex.I * (n : ℂ) * (unitDiskPhase p : ℂ))

/-- Unfolding formula for `Papers.arxiv_2410_17681.unitDiskBesselMode`. -/
lemma unitDiskBesselMode_def (n : ℤ) (m : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    unitDiskBesselMode n m p =
      (besselJ (n.natAbs : ℝ) (besselJNatZero n.natAbs m * ‖p‖) : ℂ) *
        Complex.exp (Complex.I * (n : ℂ) * (unitDiskPhase p : ℂ)) := by rfl

/-- Every mode `unitDiskBesselMode n m` (`1 ≤ m`) is nonzero on `Metric.ball 0 1`. -/
theorem exists_mem_ball_unitDiskBesselMode_ne_zero (n : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, unitDiskBesselMode n m p ≠ 0 := by
  set k : ℕ := n.natAbs
  set s : ℝ := besselJNatZero k m
  have hs_ne : s ≠ 0 := (besselJNatZero_pos k hm).ne'
  have hcont : Continuous fun t : ℝ ↦ besselJReduced k (s ^ 2 * t ^ 2) :=
    (contDiff_besselJReduced k).continuous.comp (continuous_const.mul (continuous_pow 2))
  have h0 : 0 < besselJReduced k (s ^ 2 * 0 ^ 2) := by
    rw [zero_pow two_ne_zero, mul_zero, besselJReduced_zero]; positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hcont.continuousAt.eventually (Ioi_mem_nhds h0))
  let r : ℝ := min (1 / 2) (δ / 2)
  have hr0 : 0 < r := lt_min (by positivity) (half_pos hδ)
  have hr1 : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hrδ : dist r 0 < δ := by
    rw [dist_zero_right, Real.norm_of_nonneg hr0.le]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hJ : besselJ (k : ℝ) (s * r) ≠ 0 := by
    rw [besselJ_natCast_eq_pow_mul_besselJReduced, show (s * r) ^ 2 = s ^ 2 * r ^ 2 by ring]
    exact mul_ne_zero (pow_ne_zero k (div_ne_zero (mul_ne_zero hs_ne hr0.ne') two_ne_zero))
      (hball hrδ).ne'
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r, 0]
  have hp_norm : ‖p‖ = r := by
    have hsq : ‖p‖ ^ 2 = r ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [p, Real.norm_eq_abs, sq_abs]
    rw [← sq_eq_sq₀ (norm_nonneg p) hr0.le]
    exact hsq
  have hp_mem : p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_ball, dist_zero_right, hp_norm]
    exact hr1
  refine ⟨p, hp_mem, ?_⟩
  rw [unitDiskBesselMode_def, hp_norm]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hJ) (Complex.exp_ne_zero _)

/-! ### Polar Integration Helpers on `EuclideanSpace ℝ (Fin 2)` -/

private lemma toSphere_euclideanTwo_eq_smul :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere =
      ENNReal.ofReal (2 * π) •
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := by
  have huniv : (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere univ =
      ENNReal.ofReal (2 * π) := by
    rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin]
    norm_num
  have hpos : ENNReal.ofReal (2 * π) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr two_pi_pos).ne'
  rw [TauCeti.Probability.uniformSphereMeasure_def, huniv, smul_smul,
    ENNReal.mul_inv_cancel hpos ENNReal.ofReal_ne_top, one_smul]

private lemma setIntegral_sphere_exp_I_mul_unitDiskPhase {r : ℝ} (hr : 0 < r) (k : ℤ) :
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Complex.exp (Complex.I * (k : ℂ) *
          (unitDiskPhase (r • (θ : EuclideanSpace ℝ (Fin 2))) : ℂ))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere =
      if k = 0 then (2 * π : ℂ) else 0 := by
  have hfact : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  rw [toSphere_euclideanTwo_eq_smul, integral_smul_measure,
    ENNReal.toReal_ofReal two_pi_pos.le, Complex.real_smul,
    ← TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle]
  have hmeas : AEStronglyMeasurable
      (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        Complex.exp (Complex.I * (k : ℂ) *
          (unitDiskPhase (r • (θ : EuclideanSpace ℝ (Fin 2))) : ℂ)))
      (AddCircle.haarAddCircle.map TauCeti.circleSphereHomeomorph) := by
    refine (Complex.continuous_exp.measurable.comp ?_).aestronglyMeasurable
    have hsmul : Measurable
        (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          r • (θ : EuclideanSpace ℝ (Fin 2))) :=
      (by fun_prop : Continuous fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        r • (θ : EuclideanSpace ℝ (Fin 2))).measurable
    exact measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (measurable_unitDiskPhase.comp hsmul))
  rw [integral_map TauCeti.circleSphereHomeomorph.measurable.aemeasurable hmeas]
  have hcongr : (fun t : AddCircle (2 * π) ↦
        Complex.exp (Complex.I * (k : ℂ) *
          (unitDiskPhase (r • (TauCeti.circleSphereHomeomorph t :
            EuclideanSpace ℝ (Fin 2))) : ℂ))) =
      fun t ↦ _root_.fourier (T := 2 * π) k t :=
    funext (exp_I_mul_unitDiskPhase_smul_circleSphereHomeomorph hr k)
  rw [hcongr]
  split_ifs with hk
  · subst hk
    simp
  · have hzero : ∫ t : AddCircle (2 * π), _root_.fourier (T := 2 * π) k t
        ∂AddCircle.haarAddCircle = 0 :=
      integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
        (_root_.fourier_add_half_inv_index hk two_pi_pos)
    rw [hzero, mul_zero]

private lemma integrableOn_ball_ofReal_mul_besselJ {g : ℝ → ℝ}
    (hg : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ (g ‖p‖ : ℂ))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) (n : ℕ) (s : ℝ) (k : ℤ) :
    IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) ↦
        (g ‖p‖ : ℂ) * (besselJ (n : ℝ) (s * ‖p‖) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (unitDiskPhase p : ℂ)))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin 2) ↦
        (g ‖p‖ : ℂ) * (besselJ (n : ℝ) (s * ‖p‖) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (unitDiskPhase p : ℂ))) =
      fun p ↦ (g ‖p‖ : ℂ) * ((besselJ (n : ℝ) (s * ‖p‖) : ℂ) *
        Complex.exp (Complex.I * (k : ℂ) * (unitDiskPhase p : ℂ))) := by
    ext p; ring
  rw [heq]
  have hm1 : Measurable fun p : EuclideanSpace ℝ (Fin 2) ↦
      (besselJ (n : ℝ) (s * ‖p‖) : ℂ) :=
    (Complex.continuous_ofReal.comp
      ((continuous_besselJ_natCast n).comp (continuous_const.mul continuous_norm))).measurable
  have hm2 : Measurable fun p : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (Complex.I * (k : ℂ) * (unitDiskPhase p : ℂ)) :=
    Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_unitDiskPhase))
  refine hg.mul_bdd (c := 1) (hm1.mul hm2).aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hexp_norm : ‖Complex.exp (Complex.I * (k : ℂ) * (unitDiskPhase p : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (Complex.I * (k : ℂ) * (unitDiskPhase p : ℂ)).re = 0 := by simp
    rw [hre, Real.exp_zero]
  rw [hexp_norm, mul_one]
  exact abs_besselJ_natCast_le_one n (s * ‖p‖)

private lemma setIntegral_ball_radial_mul_besselJ_exp {g : ℝ → ℝ}
    (hg : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ (g ‖p‖ : ℂ))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) (n : ℕ) (s : ℝ) (k : ℤ) :
    ∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (g ‖p‖ : ℂ) * (besselJ (n : ℝ) (s * ‖p‖) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (unitDiskPhase p : ℂ)) =
      if k = 0 then
        (2 * π : ℂ) *
          ((∫ r in (0 : ℝ)..1, g r * besselJ (n : ℝ) (s * r) * r : ℝ) : ℂ)
      else 0 := by
  have hint := integrableOn_ball_ofReal_mul_besselJ hg n s k
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint, finrank_euclideanSpace_fin]
  have hcongr : ∫ r in Ioo (0 : ℝ) 1, r ^ (2 - 1) •
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (g ‖r • (θ : EuclideanSpace ℝ (Fin 2))‖ : ℂ) *
          (besselJ (n : ℝ) (s * ‖r • (θ : EuclideanSpace ℝ (Fin 2))‖) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) *
            (unitDiskPhase (r • (θ : EuclideanSpace ℝ (Fin 2))) : ℂ))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere =
      ∫ r in Ioo (0 : ℝ) 1, (r : ℂ) *
        (((g r * besselJ (n : ℝ) (s * r) : ℝ) : ℂ) *
          if k = 0 then (2 * π : ℂ) else 0) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r (hr : r ∈ Ioo 0 1) ↦ ?_
    have hr_pos : 0 < r := hr.1
    have hnorm : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖r • (θ : EuclideanSpace ℝ (Fin 2))‖ = r := fun θ ↦ by
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr_pos.le]
    simp only [Nat.reduceSub, pow_one, Complex.real_smul]
    congr 1
    have hind : (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          (g ‖r • (θ : EuclideanSpace ℝ (Fin 2))‖ : ℂ) *
            (besselJ (n : ℝ) (s * ‖r • (θ : EuclideanSpace ℝ (Fin 2))‖) : ℂ) *
            Complex.exp (Complex.I * (k : ℂ) *
              (unitDiskPhase (r • (θ : EuclideanSpace ℝ (Fin 2))) : ℂ))) =
        fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          ((g r * besselJ (n : ℝ) (s * r) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (k : ℂ) *
              (unitDiskPhase (r • (θ : EuclideanSpace ℝ (Fin 2))) : ℂ)) := by
      ext θ; rw [hnorm θ, Complex.ofReal_mul]
    rw [hind, integral_const_mul, setIntegral_sphere_exp_I_mul_unitDiskPhase hr_pos k]
  rw [hcongr]
  split_ifs with hk
  · have hrew : (fun r : ℝ ↦
        (r : ℂ) * (((g r * besselJ (n : ℝ) (s * r) : ℝ) : ℂ) * (2 * π : ℂ))) =
        fun r ↦ (2 * π : ℂ) * ((g r * besselJ (n : ℝ) (s * r) * r : ℝ) : ℂ) := by
      ext r; push_cast; ring
    rw [hrew, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_ofReal]
  · simp

/-- Each mode `unitDiskBesselMode n m` (`1 ≤ m`) has conjugated 2D Bessel--Fourier
coefficient `1` at index `(n, m)`. -/
theorem besselFourierCoeff2D_mode_eq_one (n : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    besselFourierCoeff2D (unitDiskBesselMode n m) n m = 1 := by
  have hint_sq : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) ↦
        (besselJ (n.natAbs : ℝ) (besselJNatZero n.natAbs m * ‖p‖) : ℂ))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ((Complex.continuous_ofReal.comp ((continuous_besselJ_natCast n.natAbs).comp
      (continuous_const.mul continuous_norm))).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
  have hcongr : (fun p : EuclideanSpace ℝ (Fin 2) ↦
        unitDiskBesselMode n m p *
          (besselJ (n.natAbs : ℝ) (besselJNatZero n.natAbs m * ‖p‖) : ℂ) *
          Complex.exp (-Complex.I * (n : ℂ) * (unitDiskPhase p : ℂ))) =
      fun p ↦ (besselJ (n.natAbs : ℝ) (besselJNatZero n.natAbs m * ‖p‖) : ℂ) *
        (besselJ (n.natAbs : ℝ) (besselJNatZero n.natAbs m * ‖p‖) : ℂ) *
        Complex.exp (Complex.I * ((0 : ℤ) : ℂ) * (unitDiskPhase p : ℂ)) := by
    ext p
    rw [unitDiskBesselMode_def, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    have hexp_inv : Complex.exp (Complex.I * (n : ℂ) * (unitDiskPhase p : ℂ)) *
        Complex.exp (-Complex.I * (n : ℂ) * (unitDiskPhase p : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have harg : Complex.I * (n : ℂ) * (unitDiskPhase p : ℂ) +
          -Complex.I * (n : ℂ) * (unitDiskPhase p : ℂ) = 0 := by ring
      rw [harg, Complex.exp_zero]
    calc (besselJ (n.natAbs : ℝ) (besselJNatZero n.natAbs m * ‖p‖) : ℂ) *
            Complex.exp (Complex.I * (n : ℂ) * (unitDiskPhase p : ℂ)) *
            (besselJ (n.natAbs : ℝ) (besselJNatZero n.natAbs m * ‖p‖) : ℂ) *
            Complex.exp (-Complex.I * (n : ℂ) * (unitDiskPhase p : ℂ))
        = (besselJ (n.natAbs : ℝ) (besselJNatZero n.natAbs m * ‖p‖) : ℂ) *
            (besselJ (n.natAbs : ℝ) (besselJNatZero n.natAbs m * ‖p‖) : ℂ) *
            (Complex.exp (Complex.I * (n : ℂ) * (unitDiskPhase p : ℂ)) *
              Complex.exp (-Complex.I * (n : ℂ) * (unitDiskPhase p : ℂ))) := by ring
      _ = _ := by rw [hexp_inv, mul_one]
  have hrad := setIntegral_ball_radial_mul_besselJ_exp
    (g := fun r ↦ besselJ (n.natAbs : ℝ) (besselJNatZero n.natAbs m * r))
    hint_sq n.natAbs (besselJNatZero n.natAbs m) 0
  rw [besselFourierCoeff2D_def, hcongr, hrad, ite_eq_left rfl]
  have hint_val : ∫ r in (0 : ℝ)..1,
        besselJ (n.natAbs : ℝ) (besselJNatZero n.natAbs m * r) *
          besselJ (n.natAbs : ℝ) (besselJNatZero n.natAbs m * r) * r =
      besselJ ((n.natAbs + 1 : ℕ) : ℝ) (besselJNatZero n.natAbs m) ^ 2 / 2 := by
    simpa only [sq] using integral_besselJ_natCast_sq_mul n.natAbs hm
  rw [hint_val]
  have hJ_ne : besselJ ((n.natAbs : ℝ) + 1) (besselJNatZero n.natAbs m) ≠ 0 := by
    have h0 := besselJ_add_one_besselJNatZero_ne_zero n.natAbs hm
    push_cast at h0
    exact h0
  push_cast
  field_simp [pi_ne_zero, Complex.ofReal_ne_zero.mpr hJ_ne]
  exact div_self (Complex.ofReal_ne_zero.mpr hJ_ne)

/-- At `(1, 1)`, the conjugated coefficient `besselFourierCoeff2D (unitDiskBesselMode 1 1) 1 1`
equals `1`. -/
theorem besselFourierCoeff2D_mode_one_eq_one :
    besselFourierCoeff2D (unitDiskBesselMode 1 1) 1 1 = 1 :=
  besselFourierCoeff2D_mode_eq_one 1 le_rfl

/-- **Sign erratum counterexample (`intro.tex`, line 49)**: for the nonzero eigenmode
`e_{1, 1}(p) = J_1(j_{1, 1} ‖p‖) e^{i φ(p)}`, the unconjugated coefficient formula gives `0`,
whereas the conjugated coefficient equals `1`. -/
theorem besselFourierCoeff2DUnconjugated_mode_one_eq_zero :
    besselFourierCoeff2DUnconjugated (unitDiskBesselMode 1 1) 1 1 = 0 := by
  have hint_sq : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) ↦
        (besselJ ((1 : ℤ).natAbs : ℝ) (besselJNatZero (1 : ℤ).natAbs 1 * ‖p‖) : ℂ))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ((Complex.continuous_ofReal.comp ((continuous_besselJ_natCast 1).comp
      (continuous_const.mul continuous_norm))).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
  have hcongr : (fun p : EuclideanSpace ℝ (Fin 2) ↦
        unitDiskBesselMode 1 1 p *
          (besselJ ((1 : ℤ).natAbs : ℝ) (besselJNatZero (1 : ℤ).natAbs 1 * ‖p‖) : ℂ) *
          Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (unitDiskPhase p : ℂ))) =
      fun p ↦ (besselJ ((1 : ℤ).natAbs : ℝ) (besselJNatZero (1 : ℤ).natAbs 1 * ‖p‖) : ℂ) *
        (besselJ ((1 : ℤ).natAbs : ℝ) (besselJNatZero (1 : ℤ).natAbs 1 * ‖p‖) : ℂ) *
        Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * (unitDiskPhase p : ℂ)) := by
    ext p
    rw [unitDiskBesselMode_def]
    have hexp : Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (unitDiskPhase p : ℂ)) *
        Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (unitDiskPhase p : ℂ)) =
        Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * (unitDiskPhase p : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc _ = (besselJ ((1 : ℤ).natAbs : ℝ) (besselJNatZero (1 : ℤ).natAbs 1 * ‖p‖) : ℂ) *
            (besselJ ((1 : ℤ).natAbs : ℝ) (besselJNatZero (1 : ℤ).natAbs 1 * ‖p‖) : ℂ) *
            (Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (unitDiskPhase p : ℂ)) *
              Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (unitDiskPhase p : ℂ))) := by ring
      _ = _ := by rw [hexp]
  have hrad := setIntegral_ball_radial_mul_besselJ_exp
    (g := fun r ↦ besselJ ((1 : ℤ).natAbs : ℝ) (besselJNatZero (1 : ℤ).natAbs 1 * r))
    hint_sq (1 : ℤ).natAbs (besselJNatZero (1 : ℤ).natAbs 1) 2
  rw [besselFourierCoeff2DUnconjugated_def, hcongr, hrad, ite_eq_right (by norm_num), mul_zero]

/-! ### 2. Radial Integrability and Polar Reductions -/

/-- A radial function `p ↦ (g ‖p‖ : ℂ)` is integrable on the planar unit disk `ball 0 1` if
and only if `x ↦ x * g x` is integrable on `[0, 1]`. -/
theorem integrableOn_radial_ball {g : ℝ → ℝ} :
    IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ (g ‖p‖ : ℂ))
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ↔
      IntegrableOn (fun x : ℝ ↦ x * g x) (Set.Icc 0 1) := by
  have h1 := TauCeti.integrableOn_fun_norm_sub_addHaar (E := EuclideanSpace ℝ (Fin 2))
    (μ := volume) (f := fun y : ℝ ↦ (g y : ℂ)) (c := 0) (r := 1)
  simp only [sub_zero, finrank_euclideanSpace_fin, Nat.reduceSub, pow_one,
    Complex.real_smul] at h1
  have h2 : IntegrableOn (fun y : ℝ ↦ (y : ℂ) * (g y : ℂ)) (Set.Ioo 0 1) ↔
      IntegrableOn (fun x : ℝ ↦ x * g x) (Set.Ioo 0 1) := by
    have heq : (fun y : ℝ ↦ (y : ℂ) * (g y : ℂ)) = fun y : ℝ ↦ ((y * g y : ℝ) : ℂ) := by
      ext y; push_cast; rfl
    rw [heq, IntegrableOn, IntegrableOn]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact (Complex.reCLM.integrable_comp h).congr
        (Eventually.of_forall fun y ↦ by simp)
    · exact (Complex.ofRealCLM.integrable_comp h).congr
        (Eventually.of_forall fun y ↦ by simp)
  have h3 : IntegrableOn (fun x : ℝ ↦ x * g x) (Set.Ioo 0 1) ↔
      IntegrableOn (fun x : ℝ ↦ x * g x) (Set.Icc 0 1) :=
    ⟨fun h ↦ h.congr_set_ae Ioo_ae_eq_Icc.symm, fun h ↦ h.congr_set_ae Ioo_ae_eq_Icc⟩
  exact h1.trans (h2.trans h3)

/-- Equivalence between `IntervalIntegrable (fun x ↦ g x * x) volume 0 1` and
`IntegrableOn (fun x ↦ x * g x) (Set.Icc 0 1)`. -/
theorem intervalIntegrable_mul_iff_integrableOn_Icc {g : ℝ → ℝ} :
    IntervalIntegrable (fun x ↦ g x * x) volume 0 1 ↔
      IntegrableOn (fun x ↦ x * g x) (Set.Icc 0 1) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hswap : IntegrableOn (fun x ↦ g x * x) (Set.Ioc 0 1) ↔
      IntegrableOn (fun x ↦ x * g x) (Set.Ioc 0 1) := by
    simp_rw [mul_comm (g _) _]
  rw [hswap]
  exact ⟨fun h ↦ h.congr_set_ae Ioc_ae_eq_Icc.symm, fun h ↦ h.congr_set_ae Ioc_ae_eq_Icc⟩

/-- Polar integral formula for a real-valued radial function on `Metric.ball 0 1 ⊂ ℝ²`. -/
theorem setIntegral_ball_radial_real {g : ℝ → ℝ}
    (hg : IntervalIntegrable (fun x ↦ g x * x) volume 0 1) :
    ∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, g ‖p‖ =
      2 * π * ∫ x in (0 : ℝ)..1, g x * x := by
  have hg_ball : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ (g ‖p‖ : ℂ))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    integrableOn_radial_ball.mpr (intervalIntegrable_mul_iff_integrableOn_Icc.mp hg)
  have hg_real : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ g ‖p‖)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (Complex.reCLM.integrable_comp hg_ball).congr (Eventually.of_forall fun p ↦ by simp)
  have h := setIntegral_ball_radial_mul_besselJ_exp hg_ball 0 0 0
  simp only [Nat.cast_zero, zero_mul, besselJ_zero_zero, Complex.ofReal_one, mul_one,
    Int.cast_zero, mul_zero, Complex.exp_zero, ite_true] at h
  have hcomp : ∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, (g ‖p‖ : ℂ) =
      ((∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, g ‖p‖ : ℝ) : ℂ) := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.integral_comp_comm hg_real
  rw [hcomp] at h
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_mul] using h)

/-- Polar integral formula for a complexified radial function on `Metric.ball 0 1 ⊂ ℝ²`. -/
theorem setIntegral_ball_radial_complex {g : ℝ → ℝ}
    (hg : IntervalIntegrable (fun x ↦ g x * x) volume 0 1) :
    ∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, (g ‖p‖ : ℂ) =
      ((2 * π * ∫ x in (0 : ℝ)..1, g x * x : ℝ) : ℂ) := by
  have hg_ball : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ (g ‖p‖ : ℂ))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    integrableOn_radial_ball.mpr (intervalIntegrable_mul_iff_integrableOn_Icc.mp hg)
  have hg_real : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ g ‖p‖)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (Complex.reCLM.integrable_comp hg_ball).congr (Eventually.of_forall fun p ↦ by simp)
  have hcomp : ∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, (g ‖p‖ : ℂ) =
      ((∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, g ‖p‖ : ℝ) : ℂ) := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.integral_comp_comm hg_real
  rw [hcomp, setIntegral_ball_radial_real hg]

/-- For a radial function `p ↦ (g ‖p‖ : ℂ)` with
`IntervalIntegrable (fun x ↦ g x * x) volume 0 1`, all 2D Bessel--Fourier coefficients with
nonzero angular index `n ≠ 0` vanish. -/
theorem besselFourierCoeff2D_radial_eq_zero {g : ℝ → ℝ}
    (hg : IntervalIntegrable (fun x ↦ g x * x) volume 0 1) {n : ℤ} (hn : n ≠ 0) (m : ℕ) :
    besselFourierCoeff2D (fun p ↦ (g ‖p‖ : ℂ)) n m = 0 := by
  have hg_ball : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ (g ‖p‖ : ℂ))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    integrableOn_radial_ball.mpr (intervalIntegrable_mul_iff_integrableOn_Icc.mp hg)
  rw [besselFourierCoeff2D_def]
  have hcongr : (fun p : EuclideanSpace ℝ (Fin 2) ↦
        (g ‖p‖ : ℂ) * (besselJ (n.natAbs : ℝ) (besselJNatZero n.natAbs m * ‖p‖) : ℂ) *
          Complex.exp (-Complex.I * (n : ℂ) * (unitDiskPhase p : ℂ))) =
      fun p ↦ (g ‖p‖ : ℂ) *
        (besselJ (n.natAbs : ℝ) (besselJNatZero n.natAbs m * ‖p‖) : ℂ) *
        Complex.exp (Complex.I * ((-n : ℤ) : ℂ) * (unitDiskPhase p : ℂ)) := by
    ext p; congr 1; push_cast; ring_nf
  rw [hcongr, setIntegral_ball_radial_mul_besselJ_exp hg_ball n.natAbs
    (besselJNatZero n.natAbs m) (-n), ite_eq_right (neg_ne_zero.mpr hn), mul_zero]

/-- For a radial function `p ↦ (g ‖p‖ : ℂ)` with
`IntervalIntegrable (fun x ↦ g x * x) volume 0 1`, the `n = 0` 2D Bessel--Fourier coefficient
equals the 1D order-zero coefficient `(besselFourierCoeff g m : ℂ)`. -/
theorem besselFourierCoeff2D_radial_zero_eq {g : ℝ → ℝ}
    (hg : IntervalIntegrable (fun x ↦ g x * x) volume 0 1) (m : ℕ) :
    besselFourierCoeff2D (fun p ↦ (g ‖p‖ : ℂ)) 0 m = (besselFourierCoeff g m : ℂ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hg_ball : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ (g ‖p‖ : ℂ))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    integrableOn_radial_ball.mpr (intervalIntegrable_mul_iff_integrableOn_Icc.mp hg)
  rw [besselFourierCoeff2D_def, besselFourierCoeff_def]
  have hcongr : (fun p : EuclideanSpace ℝ (Fin 2) ↦
        (g ‖p‖ : ℂ) *
          (besselJ ((0 : ℤ).natAbs : ℝ) (besselJNatZero (0 : ℤ).natAbs m * ‖p‖) : ℂ) *
          Complex.exp (-Complex.I * ((0 : ℤ) : ℂ) * (unitDiskPhase p : ℂ))) =
      fun p ↦ (g ‖p‖ : ℂ) *
        (besselJ ((0 : ℤ).natAbs : ℝ) (besselJNatZero (0 : ℤ).natAbs m * ‖p‖) : ℂ) *
        Complex.exp (Complex.I * ((0 : ℤ) : ℂ) * (unitDiskPhase p : ℂ)) := by
    ext p; simp
  rw [hcongr, setIntegral_ball_radial_mul_besselJ_exp hg_ball (0 : ℤ).natAbs
    (besselJNatZero (0 : ℤ).natAbs m) 0, ite_eq_left rfl]
  simp only [Int.natAbs_zero, Nat.zero_add, Nat.cast_one, Nat.cast_zero,
    besselJNatZero_zero_eq_besselJZero]
  have hJ1 : besselJ 1 (besselJZero m) ≠ 0 := besselJ_one_besselJZero_ne_zero hm
  push_cast
  field_simp [pi_ne_zero, hJ1]

/-- For a radial function `p ↦ (g ‖p‖ : ℂ)` with
`IntervalIntegrable (fun x ↦ g x * x) volume 0 1`, the rectangular partial sum `S_{M, N}`
reduces to `∑ m ∈ Finset.Icc 1 M, g_m J_0(j_m ‖p‖)` independently of `N`. -/
theorem besselFourierPartialSum2D_radial_eq {g : ℝ → ℝ}
    (hg : IntervalIntegrable (fun x ↦ g x * x) volume 0 1) (M N : ℕ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    besselFourierPartialSum2D (fun q ↦ (g ‖q‖ : ℂ)) M N p =
      ∑ m ∈ Finset.Icc 1 M,
        (besselFourierCoeff g m : ℂ) * (besselJ 0 (besselJZero m * ‖p‖) : ℂ) := by
  rw [besselFourierPartialSum2D_def]
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) N := by
    simp only [Finset.mem_Icc]; omega
  rw [Finset.sum_eq_single (0 : ℤ)]
  · simp only [Int.natAbs_zero, Nat.cast_zero, Int.cast_zero, mul_zero, zero_mul,
      besselJNatZero_zero_eq_besselJZero, Complex.exp_zero, mul_one]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [besselFourierCoeff2D_radial_zero_eq hg m]
  · intro n _ hn0
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [besselFourierCoeff2D_radial_eq_zero hg hn0 m, zero_mul, zero_mul]
  · intro hnot
    exact absurd h0_mem hnot

/-- Integral of the order-zero radial eigenmode `p ↦ J_0(j_m ‖p‖)` over `ball 0 1`: for
`1 ≤ m`, `∫ p in ball 0 1, J_0(j_m ‖p‖) = 2 π J_1(j_m) / j_m`. -/
theorem setIntegral_ball_besselJ_zero_eq {m : ℕ} (hm : 1 ≤ m) :
    ∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, besselJ 0 (besselJZero m * ‖p‖) =
      2 * π * besselJ 1 (besselJZero m) / besselJZero m := by
  have h0 : Continuous (besselJ 0) := by simpa using continuous_besselJ_natCast 0
  have hcont : Continuous (fun x : ℝ ↦ besselJ 0 (besselJZero m * x) * x) :=
    (h0.comp (continuous_const.mul continuous_id)).mul continuous_id
  rw [setIntegral_ball_radial_real (hcont.intervalIntegrable 0 1),
    integral_mul_besselJ_zero_unit hm]
  ring

end Papers.arxiv_2410_17681

end
