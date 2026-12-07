module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agissilaos Athanassoulis, Theodoros
   Katsaounis, Irene Kyza, "Efficient numerical approximations for a non-conservative Nonlinear
   Schrodinger equation appearing in wind-forced ocean waves", arXiv:2401.16835,
   https://arxiv.org/abs/2401.16835. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16835.ContinuousBalance
public import Papers.arxiv_2401_16835.FiniteElementSpaces
public import Papers.arxiv_2401_16835.ManufacturedSolutions
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples for Source Equation Sign and Factor Discrepancies

This module constructs four concrete, non-degenerate counterexamples on the canonical continuous
and finite-element carriers of the formalization for typographical sign and scaling discrepancies
in `main.tex`:

1. **`errata_continuous_energy_sign_counterexample` (`main.tex`, lines 213, 235, 256)**:
   In Lemma 2.1 (Eq. (2.3)) and Remark 2.2 (Eq. (2.7)), the continuous energy balance is
   printed with `+\frac{1}{4} q(t) \frac{d}{dt}\mathcal{E}_p(t)` instead of
   `-\frac{1}{4} q(t) \frac{d}{dt}\mathcal{E}_p(t)`. On $\Omega = (0, 2\pi)$ with periodic
   boundary conditions, we exhibit an explicit smooth solution of the focusing cubic NLS
   $\mathrm{i} u_t + u_{xx} + 2|u|^2 u = 0$ ($p_0 = 1, q_0 = 2, r_0 = 0$) satisfying the
   corrected conservation identity
   $\frac{1}{2}\mathcal{E}_\kappa'(0) - \frac{1}{4}\cdot 2\,\mathcal{E}_p'(0) = 0$ while
   $\frac{1}{2}\mathcal{E}_\kappa'(0) + \frac{1}{4}\cdot 2\,\mathcal{E}_p'(0) = 20\pi \ne 0$.
2. **`errata_dfp_imaginary_damping_counterexample` (`main.tex`, lines 454, 460, 472)**:
   In Eq. (4.1), the non-conservative term is printed with an imaginary factor
   `+\mathrm{i} r_{n+1/2} U_h^{n+1/2}` instead of `+r_{n+1/2} U_h^{n+1/2}`. On a nontrivial
   complex Dirichlet finite element space, we exhibit a step `(U_curr, U_next)` solving the
   literal Eq. (4.1) equation with $r_{n+1/2} = 1, k_n = 1$ whose discrete mass is
   unchanged (`‖U_next‖ ^ 2 = ‖U_curr‖ ^ 2`), refuting the discrete mass balance Eq. (3.6)
   claimed at line 460.
3. **`errata_rk_stage_rhs_factor_counterexample` (`main.tex`, lines 322, 514)**:
   In Eq. (5.1), the right-hand side of the midpoint stage equation is printed as
   `k U_h^n` rather than `U_h^n`. For $p = q = r = 0$ and $k = 2$, we exhibit a nontrivial step
   solving the literal Eq. (5.1) system with `‖U_next‖ ^ 2 = 9 * ‖U_curr‖ ^ 2`,
   violating the discrete mass conservation of Eq. (3.5).
4. **`errata_soliton_plus_sign_counterexample` (`main.tex`, lines 249, 545, 555)**:
   In Eq. (5.2), the manufactured NCNLS bright soliton is printed with a positive gauge
   exponent $\exp\bigl(+\int_0^t r(s)\,ds\bigr)$ rather than $\exp\bigl(-\int_0^t r(s)\,ds\bigr)$.
   For $r \equiv 1$, $\omega = 0$, and $q(t) = 2\exp(2t)$, the formula with the positive exponent
   has nonzero NCNLS PDE residual `-2 ≠ 0` at `(x, t) = (0, 0)`, whereas `ncnlsSoliton1D 0 r`
   solves the NCNLS identically.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16835

open MeasureTheory Filter Topology
open scoped InnerProductSpace Interval Laplacian

/-! ### 1. Continuous Energy Balance Sign Discrepancy (`main.tex:213, 235, 256`) -/

section ContinuousEnergyErratum

private noncomputable def ceInitial (y : ℝ) : ℂ :=
  ((1 + Real.cos y : ℝ) : ℂ) + Complex.I * (Real.cos (2 * y) : ℂ)

private noncomputable def ceInitialDeriv (y : ℝ) : ℂ :=
  ((-Real.sin y : ℝ) : ℂ) - (2 : ℂ) * Complex.I * (Real.sin (2 * y) : ℂ)

private noncomputable def ceInitialSecondDeriv (y : ℝ) : ℂ :=
  ((-Real.cos y : ℝ) : ℂ) - (4 : ℂ) * Complex.I * (Real.cos (2 * y) : ℂ)

private noncomputable def ceTimeSlope (y : ℝ) : ℂ :=
  Complex.I * (ceInitialSecondDeriv y +
    (2 : ℂ) * ((‖ceInitial y‖ ^ 2 : ℝ) : ℂ) * ceInitial y)

private noncomputable def ceTimeSlopeDeriv (y : ℝ) : ℂ :=
  Complex.I * (((Real.sin y : ℝ) : ℂ) + (8 : ℂ) * Complex.I * (Real.sin (2 * y) : ℂ) +
    (4 : ℂ) * ((ceInitialDeriv y * starRingEnd ℂ (ceInitial y)).re : ℂ) * ceInitial y +
    (2 : ℂ) * ((‖ceInitial y‖ ^ 2 : ℝ) : ℂ) * ceInitialDeriv y)

private noncomputable def ceWave (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℂ :=
  ceInitial (x.ofLp 0) + (t : ℂ) * ceTimeSlope (x.ofLp 0)

private noncomputable def ceWaveTimeDeriv (_t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℂ :=
  ceTimeSlope (x.ofLp 0)

private noncomputable def ceWaveLaplacian (_t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℂ :=
  ceInitialSecondDeriv (x.ofLp 0)

private def ceDomain1D : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x.ofLp 0 ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)}

private noncomputable def ceMeasure1D : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (volume : Measure ℝ).map (EuclideanSpace.single 0)

private lemma measurableSet_ceDomain1D : MeasurableSet ceDomain1D :=
  measurableSet_Ioo.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable

private noncomputable def measurableEquiv_single1D : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

private lemma measurableEquiv_single1D_apply (y : ℝ) :
    measurableEquiv_single1D y = EuclideanSpace.single 0 y := by
  ext i
  fin_cases i
  simp [measurableEquiv_single1D, MeasurableEquiv.funUnique, EuclideanSpace.single]

private lemma setIntegral_ceMeasure1D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin 1) → E) :
    ∫ x in ceDomain1D, f x ∂ceMeasure1D =
      ∫ y in (0 : ℝ)..(2 * Real.pi), f (EuclideanSpace.single 0 y) := by
  have heq : (EuclideanSpace.single (0 : Fin 1) : ℝ → EuclideanSpace ℝ (Fin 1)) =
      measurableEquiv_single1D :=
    funext fun y ↦ (measurableEquiv_single1D_apply y).symm
  rw [ceMeasure1D, heq, measurableEquiv_single1D.measurableEmbedding.setIntegral_map]
  have hpre : (measurableEquiv_single1D ⁻¹' ceDomain1D) = Set.Ioo (0 : ℝ) (2 * Real.pi) := by
    ext y
    simp [ceDomain1D, measurableEquiv_single1D_apply]
  rw [hpre, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]

private lemma integrableOn_ceMeasure1D_of_continuous {E : Type*} [NormedAddCommGroup E]
    (f : EuclideanSpace ℝ (Fin 1) → E)
    (hf : Continuous fun y : ℝ ↦ f (EuclideanSpace.single 0 y)) :
    Integrable f (ceMeasure1D.restrict ceDomain1D) := by
  have heq : (EuclideanSpace.single (0 : Fin 1) : ℝ → EuclideanSpace ℝ (Fin 1)) =
      measurableEquiv_single1D :=
    funext fun y ↦ (measurableEquiv_single1D_apply y).symm
  change IntegrableOn f ceDomain1D ceMeasure1D
  rw [ceMeasure1D, heq, measurableEquiv_single1D.measurableEmbedding.integrableOn_map_iff]
  have hpre : (measurableEquiv_single1D ⁻¹' ceDomain1D) = Set.Ioo (0 : ℝ) (2 * Real.pi) := by
    ext y
    simp [ceDomain1D, measurableEquiv_single1D_apply]
  rw [hpre]
  have hf' : Continuous fun y : ℝ ↦ f (measurableEquiv_single1D y) := by
    simpa only [measurableEquiv_single1D_apply] using hf
  exact (hf'.intervalIntegrable 0 (2 * Real.pi)).1.mono_set Set.Ioo_subset_Ioc_self

private lemma hasDerivAt_ceInitial (y : ℝ) :
    HasDerivAt ceInitial (ceInitialDeriv y) y := by
  have h1 : HasDerivAt (fun z : ℝ ↦ ((1 + Real.cos z : ℝ) : ℂ))
      ((-Real.sin y : ℝ) : ℂ) y := by
    simpa using ((Real.hasDerivAt_cos y).const_add 1).ofReal_comp
  have h2 : HasDerivAt (fun z : ℝ ↦ Complex.I * (Real.cos (2 * z) : ℂ))
      (-(2 : ℂ) * Complex.I * (Real.sin (2 * y) : ℂ)) y := by
    have hmul : HasDerivAt (fun z : ℝ ↦ 2 * z) 2 y := by
      simpa using (hasDerivAt_id y).const_mul 2
    have hcos : HasDerivAt (fun z : ℝ ↦ Real.cos (2 * z)) (-Real.sin (2 * y) * 2) y :=
      (Real.hasDerivAt_cos (2 * y)).comp y hmul
    refine (hcos.ofReal_comp.const_mul Complex.I).congr_deriv ?_
    push_cast
    ring
  exact (h1.add h2).congr_deriv (by simp only [ceInitialDeriv]; ring)

private lemma hasDerivAt_ceInitialDeriv (y : ℝ) :
    HasDerivAt ceInitialDeriv (ceInitialSecondDeriv y) y := by
  have h1 : HasDerivAt (fun z : ℝ ↦ ((-Real.sin z : ℝ) : ℂ))
      ((-Real.cos y : ℝ) : ℂ) y := by
    simpa using (Real.hasDerivAt_sin y).neg.ofReal_comp
  have h2 : HasDerivAt (fun z : ℝ ↦ (2 : ℂ) * Complex.I * (Real.sin (2 * z) : ℂ))
      ((4 : ℂ) * Complex.I * (Real.cos (2 * y) : ℂ)) y := by
    have hmul : HasDerivAt (fun z : ℝ ↦ 2 * z) 2 y := by
      simpa using (hasDerivAt_id y).const_mul 2
    have hsin : HasDerivAt (fun z : ℝ ↦ Real.sin (2 * z)) (Real.cos (2 * y) * 2) y :=
      (Real.hasDerivAt_sin (2 * y)).comp y hmul
    refine (hsin.ofReal_comp.const_mul ((2 : ℂ) * Complex.I)).congr_deriv ?_
    push_cast
    ring
  exact (h1.sub h2).congr_deriv (by simp only [ceInitialSecondDeriv])

private lemma hasDerivAt_ceInitialSecondDeriv (y : ℝ) :
    HasDerivAt ceInitialSecondDeriv
      (((Real.sin y : ℝ) : ℂ) + (8 : ℂ) * Complex.I * (Real.sin (2 * y) : ℂ)) y := by
  have h1 : HasDerivAt (fun z : ℝ ↦ ((-Real.cos z : ℝ) : ℂ))
      ((Real.sin y : ℝ) : ℂ) y := by
    simpa using (Real.hasDerivAt_cos y).neg.ofReal_comp
  have h2 : HasDerivAt (fun z : ℝ ↦ (4 : ℂ) * Complex.I * (Real.cos (2 * z) : ℂ))
      (-(8 : ℂ) * Complex.I * (Real.sin (2 * y) : ℂ)) y := by
    have hmul : HasDerivAt (fun z : ℝ ↦ 2 * z) 2 y := by
      simpa using (hasDerivAt_id y).const_mul 2
    have hcos : HasDerivAt (fun z : ℝ ↦ Real.cos (2 * z)) (-Real.sin (2 * y) * 2) y :=
      (Real.hasDerivAt_cos (2 * y)).comp y hmul
    refine (hcos.ofReal_comp.const_mul ((4 : ℂ) * Complex.I)).congr_deriv ?_
    push_cast
    ring
  exact (h1.sub h2).congr_deriv (by ring)

private lemma hasDerivAt_ceTimeSlope (y : ℝ) :
    HasDerivAt ceTimeSlope (ceTimeSlopeDeriv y) y := by
  have hnorm : HasDerivAt (fun z : ℝ ↦ ‖ceInitial z‖ ^ 2)
      (2 * (ceInitialDeriv y * starRingEnd ℂ (ceInitial y)).re) y :=
    hasDerivAt_norm_sq_complex (hasDerivAt_ceInitial y)
  have hcub : HasDerivAt (fun z : ℝ ↦ (2 : ℂ) * ((‖ceInitial z‖ ^ 2 : ℝ) : ℂ) * ceInitial z)
      ((4 : ℂ) * ((ceInitialDeriv y * starRingEnd ℂ (ceInitial y)).re : ℂ) * ceInitial y +
        (2 : ℂ) * ((‖ceInitial y‖ ^ 2 : ℝ) : ℂ) * ceInitialDeriv y) y := by
    have hp := ((hnorm.ofReal_comp.const_mul (2 : ℂ)).mul (hasDerivAt_ceInitial y))
    refine hp.congr_deriv ?_
    push_cast
    ring
  have hsum := (hasDerivAt_ceInitialSecondDeriv y).add hcub
  refine (hsum.const_mul Complex.I).congr_deriv ?_
  simp only [ceTimeSlopeDeriv]
  ring

private lemma fderiv_ofLp_zero_single {g : ℝ → ℂ} {g' : ℂ} (x : EuclideanSpace ℝ (Fin 1))
    (hg : HasDerivAt g g' (x.ofLp 0)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ g (z.ofLp 0)) x
      (EuclideanSpace.single 0 1) = g' := by
  have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt
  have hcomp := hg.hasFDerivAt.comp x hproj
  change fderiv ℝ (g ∘ fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) x
    (EuclideanSpace.single 0 1) = g'
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply]
  simp

private lemma fderiv_ceWave_zero (x : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (ceWave 0) x (EuclideanSpace.single 0 1) = ceInitialDeriv (x.ofLp 0) := by
  have heq : ceWave 0 = fun z : EuclideanSpace ℝ (Fin 1) ↦ ceInitial (z.ofLp 0) := by
    ext z
    simp [ceWave]
  rw [heq]
  exact fderiv_ofLp_zero_single x (hasDerivAt_ceInitial (x.ofLp 0))

private lemma fderiv_ceWaveTimeDeriv_zero (x : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (ceWaveTimeDeriv 0) x (EuclideanSpace.single 0 1) = ceTimeSlopeDeriv (x.ofLp 0) :=
  fderiv_ofLp_zero_single x (hasDerivAt_ceTimeSlope (x.ofLp 0))

private lemma continuous_ceInitial : Continuous ceInitial := by
  unfold ceInitial
  fun_prop

private lemma continuous_ceInitialDeriv : Continuous ceInitialDeriv := by
  unfold ceInitialDeriv
  fun_prop

private lemma continuous_ceInitialSecondDeriv : Continuous ceInitialSecondDeriv := by
  unfold ceInitialSecondDeriv
  fun_prop

private lemma continuous_ceTimeSlope : Continuous ceTimeSlope := by
  unfold ceTimeSlope
  have h0 := continuous_ceInitial
  have h2 := continuous_ceInitialSecondDeriv
  fun_prop

private lemma continuous_ceTimeSlopeDeriv : Continuous ceTimeSlopeDeriv := by
  unfold ceTimeSlopeDeriv
  have h0 := continuous_ceInitial
  have h1 := continuous_ceInitialDeriv
  fun_prop

private lemma ceIntegrand_identity (y : ℝ) :
    ‖ceInitial y‖ ^ 2 * (ceTimeSlope y * starRingEnd ℂ (ceInitial y)).re =
      ((1 + Real.cos y) ^ 2 + Real.cos (2 * y) ^ 2) *
        (4 * Real.cos (2 * y) + 3 * Real.cos y * Real.cos (2 * y)) := by
  have hnorm : ‖ceInitial y‖ ^ 2 = (1 + Real.cos y) ^ 2 + Real.cos (2 * y) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [ceInitial, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hre : (ceTimeSlope y * starRingEnd ℂ (ceInitial y)).re =
      4 * Real.cos (2 * y) + 3 * Real.cos y * Real.cos (2 * y) := by
    rw [ceTimeSlope, hnorm]
    simp only [ceInitialSecondDeriv, ceInitial, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [hnorm, hre]

private noncomputable def ceAntideriv (y : ℝ) : ℝ :=
  Real.sin y * (592 / 105 + (21 / 2) * Real.cos y + (1031 / 105) * Real.cos y ^ 2 -
    (1 / 3) * Real.cos y ^ 3 - (66 / 35) * Real.cos y ^ 4 +
    (16 / 3) * Real.cos y ^ 5 + (24 / 7) * Real.cos y ^ 6)

private lemma hasDerivAt_ceAntideriv (y : ℝ) :
    HasDerivAt ceAntideriv
      (‖ceInitial y‖ ^ 2 * (ceTimeSlope y * starRingEnd ℂ (ceInitial y)).re - 5 / 2) y := by
  set c : ℝ := Real.cos y
  set s : ℝ := Real.sin y
  have hc : HasDerivAt Real.cos (-s) y := Real.hasDerivAt_cos y
  have hs : HasDerivAt Real.sin c y := Real.hasDerivAt_sin y
  have hpoly : HasDerivAt
      (fun z : ℝ ↦ 592 / 105 + (21 / 2) * Real.cos z + (1031 / 105) * Real.cos z ^ 2 -
        (1 / 3) * Real.cos z ^ 3 - (66 / 35) * Real.cos z ^ 4 +
        (16 / 3) * Real.cos z ^ 5 + (24 / 7) * Real.cos z ^ 6)
      (((21 / 2) + 2 * (1031 / 105) * c - 3 * (1 / 3) * c ^ 2 -
        4 * (66 / 35) * c ^ 3 + 5 * (16 / 3) * c ^ 4 + 6 * (24 / 7) * c ^ 5) * (-s)) y := by
    have h1 := (hc.const_mul (21 / 2)).const_add (592 / 105)
    have h2 := h1.add ((hc.pow 2).const_mul (1031 / 105))
    have h3 := h2.sub ((hc.pow 3).const_mul (1 / 3))
    have h4 := h3.sub ((hc.pow 4).const_mul (66 / 35))
    have h5 := h4.add ((hc.pow 5).const_mul (16 / 3))
    have h6 := h5.add ((hc.pow 6).const_mul (24 / 7))
    refine h6.congr_deriv ?_
    simp only [c, s]
    ring
  refine (hs.mul hpoly).congr_deriv ?_
  rw [ceIntegrand_identity]
  have hcos2 : Real.cos (2 * y) = 2 * c ^ 2 - 1 := Real.cos_two_mul y
  have hsin2 : s ^ 2 = 1 - c ^ 2 := by
    have h := Real.sin_sq_add_cos_sq y
    simp only [s, c] at h ⊢
    linarith
  rw [hcos2]
  change c * (592 / 105 + (21 / 2) * c + (1031 / 105) * c ^ 2 -
      (1 / 3) * c ^ 3 - (66 / 35) * c ^ 4 +
      (16 / 3) * c ^ 5 + (24 / 7) * c ^ 6) +
    s * (((21 / 2) + 2 * (1031 / 105) * c - 3 * (1 / 3) * c ^ 2 -
      4 * (66 / 35) * c ^ 3 + 5 * (16 / 3) * c ^ 4 + 6 * (24 / 7) * c ^ 5) * (-s)) =
    ((1 + c) ^ 2 + (2 * c ^ 2 - 1) ^ 2) * (4 * (2 * c ^ 2 - 1) + 3 * c * (2 * c ^ 2 - 1)) - 5 / 2
  calc
    c * (592 / 105 + (21 / 2) * c + (1031 / 105) * c ^ 2 -
        (1 / 3) * c ^ 3 - (66 / 35) * c ^ 4 +
        (16 / 3) * c ^ 5 + (24 / 7) * c ^ 6) +
      s * (((21 / 2) + 2 * (1031 / 105) * c - 3 * (1 / 3) * c ^ 2 -
        4 * (66 / 35) * c ^ 3 + 5 * (16 / 3) * c ^ 4 + 6 * (24 / 7) * c ^ 5) * (-s))
      = c * (592 / 105 + (21 / 2) * c + (1031 / 105) * c ^ 2 -
          (1 / 3) * c ^ 3 - (66 / 35) * c ^ 4 +
          (16 / 3) * c ^ 5 + (24 / 7) * c ^ 6) -
        s ^ 2 * ((21 / 2) + 2 * (1031 / 105) * c - 3 * (1 / 3) * c ^ 2 -
          4 * (66 / 35) * c ^ 3 + 5 * (16 / 3) * c ^ 4 + 6 * (24 / 7) * c ^ 5) := by ring
    _ = c * (592 / 105 + (21 / 2) * c + (1031 / 105) * c ^ 2 -
          (1 / 3) * c ^ 3 - (66 / 35) * c ^ 4 +
          (16 / 3) * c ^ 5 + (24 / 7) * c ^ 6) -
        (1 - c ^ 2) * ((21 / 2) + 2 * (1031 / 105) * c - 3 * (1 / 3) * c ^ 2 -
          4 * (66 / 35) * c ^ 3 + 5 * (16 / 3) * c ^ 4 + 6 * (24 / 7) * c ^ 5) := by rw [hsin2]
    _ = ((1 + c) ^ 2 + (2 * c ^ 2 - 1) ^ 2) * (4 * (2 * c ^ 2 - 1) + 3 * c * (2 * c ^ 2 - 1)) -
        5 / 2 := by ring

private lemma ceIntegral_value :
    ∫ y in (0 : ℝ)..(2 * Real.pi),
      ‖ceInitial y‖ ^ 2 * (ceTimeSlope y * starRingEnd ℂ (ceInitial y)).re = 5 * Real.pi := by
  have hint1 : IntervalIntegrable
      (fun y ↦ ‖ceInitial y‖ ^ 2 * (ceTimeSlope y * starRingEnd ℂ (ceInitial y)).re)
      volume 0 (2 * Real.pi) :=
    ((continuous_ceInitial.norm.pow 2).mul
      (Complex.continuous_re.comp (continuous_ceTimeSlope.mul
        (Complex.continuous_conj.comp continuous_ceInitial)))).intervalIntegrable 0 (2 * Real.pi)
  have hint2 : IntervalIntegrable (fun _ : ℝ ↦ (5 / 2 : ℝ)) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ hasDerivAt_ceAntideriv y) (hint1.sub hint2)
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul] at hsub
  have hant0 : ceAntideriv (2 * Real.pi) - ceAntideriv 0 = 0 := by
    simp [ceAntideriv, Real.sin_two_pi]
  linarith

private lemma ceMeasure1D_eq_euclideanVolume : ceMeasure1D = euclideanVolume 1 := by
  rw [ceMeasure1D, euclideanVolume_def]
  have hmp : Measure.pi (fun _ : Fin 1 ↦ (volume : Measure ℝ)) =
      (volume : Measure ℝ).map (MeasurableEquiv.funUnique (Fin 1) ℝ).symm :=
    (measurePreserving_funUnique (volume : Measure ℝ) (Fin 1)).symm.map_eq.symm
  have hcoe : (WithLp.toLp 2 : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1)) =
      MeasurableEquiv.toLp 2 (Fin 1 → ℝ) := rfl
  rw [hmp, hcoe, Measure.map_map (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurable
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurable]
  congr 1
  funext y
  exact (measurableEquiv_single1D_apply y).symm

private lemma hasDerivAt_ceWave_time (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    HasDerivAt (fun s ↦ ceWave s x) (ceWaveTimeDeriv t x) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ ceInitial (x.ofLp 0) + (s : ℂ) * ceTimeSlope (x.ofLp 0))
      (ceTimeSlope (x.ofLp 0)) t := by
    have h0 := ((hasDerivAt_id t).ofReal_comp.mul_const (ceTimeSlope (x.ofLp 0))).const_add
      (ceInitial (x.ofLp 0))
    simpa using h0
  exact h1

private lemma hasDerivAt_ceWave_space_second (x : EuclideanSpace ℝ (Fin 1)) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ ceWave 0 (EuclideanSpace.single 0 z)) y)
      (ceWaveLaplacian 0 x) (x.ofLp 0) := by
  have h1 : (fun y ↦ deriv (fun z ↦ ceWave 0 (EuclideanSpace.single 0 z)) y) = ceInitialDeriv := by
    funext y
    have hEq : (fun z ↦ ceWave 0 (EuclideanSpace.single 0 z)) = ceInitial := by
      funext z
      simp [ceWave]
    rw [hEq]
    exact (hasDerivAt_ceInitial y).deriv
  rw [h1]
  exact hasDerivAt_ceInitialDeriv (x.ofLp 0)

private lemma ceWave_laplacian_zero (x : EuclideanSpace ℝ (Fin 1)) :
    ceWaveLaplacian 0 x = Δ (ceWave 0) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (ceWave 0) (EuclideanSpace.basisFun (Fin 1) ℝ)]
  dsimp only
  rw [Fin.sum_univ_one, EuclideanSpace.basisFun_apply,
    ← bilinearIteratedFDerivTwo_eq_iteratedFDeriv, bilinearIteratedFDerivTwo]
  have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt
  have hfderiv_eq : fderiv ℝ (ceWave 0) = fun z : EuclideanSpace ℝ (Fin 1) ↦
      (ContinuousLinearMap.smulRight
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) (ceInitialDeriv (z.ofLp 0))) := by
    funext z
    have heq : ceWave 0 = fun w : EuclideanSpace ℝ (Fin 1) ↦ ceInitial (w.ofLp 0) := by
      ext w
      simp [ceWave]
    rw [heq]
    have hcomp := (hasDerivAt_ceInitial (z.ofLp 0)).hasFDerivAt.comp z
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt
    change HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ ceInitial (w.ofLp 0)) _ z at hcomp
    rw [hcomp.fderiv]
    ext v
    simp
  have h2 : HasFDerivAt (fderiv ℝ (ceWave 0))
      ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 1)) ℂ
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0)).comp
        ((ContinuousLinearMap.toSpanSingleton ℝ (ceInitialSecondDeriv (x.ofLp 0))).comp
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0))) x := by
    rw [hfderiv_eq]
    have hg := (hasDerivAt_ceInitialDeriv (x.ofLp 0)).hasFDerivAt.comp x hproj
    change HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ ceInitialDeriv (z.ofLp 0)) _ x at hg
    have hL : HasFDerivAt
        (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 1)) ℂ
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0))
        (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 1)) ℂ
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0))
        (ceInitialDeriv (x.ofLp 0)) :=
      ContinuousLinearMap.hasFDerivAt _
    exact hL.comp x hg
  change ceWaveLaplacian 0 x =
    (fderiv ℝ (fderiv ℝ (ceWave 0)) x (EuclideanSpace.single 0 1)) (EuclideanSpace.single 0 1)
  rw [h2.fderiv]
  simp [ceWaveLaplacian]

private lemma ceWave_periodic (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    ceWave t (x + EuclideanSpace.single 0 (2 * Real.pi)) = ceWave t x := by
  have harg : (x + EuclideanSpace.single (0 : Fin 1) (2 * Real.pi)).ofLp 0 =
      x.ofLp 0 + 2 * Real.pi := by simp
  have hcos1 : Real.cos (x.ofLp 0 + 2 * Real.pi) = Real.cos (x.ofLp 0) :=
    Real.cos_add_two_pi (x.ofLp 0)
  have hcos2 : Real.cos (2 * (x.ofLp 0 + 2 * Real.pi)) = Real.cos (2 * x.ofLp 0) := by
    have h : 2 * (x.ofLp 0 + 2 * Real.pi) = (2 * x.ofLp 0 + 2 * Real.pi) + 2 * Real.pi := by ring
    rw [h, Real.cos_add_two_pi, Real.cos_add_two_pi]
  have hinit : ceInitial (x.ofLp 0 + 2 * Real.pi) = ceInitial (x.ofLp 0) := by
    simp [ceInitial, hcos1, hcos2]
  have hinit2 :
      ceInitialSecondDeriv (x.ofLp 0 + 2 * Real.pi) = ceInitialSecondDeriv (x.ofLp 0) := by
    simp [ceInitialSecondDeriv, hcos1, hcos2]
  have hslope : ceTimeSlope (x.ofLp 0 + 2 * Real.pi) = ceTimeSlope (x.ofLp 0) := by
    simp [ceTimeSlope, hinit, hinit2]
  simp [ceWave, harg, hinit, hslope]

/-- **Erratum 1 (`main.tex`, lines 213, 235, 256)**:
In Lemma 2.1 (Eq. (2.3)) and Remark 2.2 (Eq. (2.7)), the printed energy balance has a `+`
sign on `\frac{1}{4} q(t) \frac{d}{dt}\mathcal{E}_p(t)` instead of `-`. For the explicit periodic
solution `ceWave` of the classical focusing cubic NLS (`p₀ = 1, q₀ = 2, r₀ = 0`) on `(0, 2π)` at
`t = 0`, the corrected conservation law `\frac{1}{2}\mathcal{E}_\kappa'(0) -
\frac{1}{4}\cdot 2\,\mathcal{E}_p'(0) = 0` holds, whereas the printed left-hand side
evaluates to `20π ≠ 0`. -/
theorem errata_continuous_energy_sign_counterexample :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin 1))) (Ω : Set (EuclideanSpace ℝ (Fin 1)))
      (u u_t lap_u : ℝ → EuclideanSpace ℝ (Fin 1) → ℂ) (dEκ dEp : ℝ),
      μ = euclideanVolume 1 ∧
      Ω = {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)} ∧
      MeasurableSet Ω ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), ∀ t : ℝ, HasDerivAt (fun s ↦ u s x) (u_t t x) t) ∧
      (∀ x : EuclideanSpace ℝ (Fin 1),
        HasDerivAt (fun y ↦ deriv (fun z ↦ u 0 (EuclideanSpace.single 0 z)) y)
          (lap_u 0 x) (x.ofLp 0)) ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), lap_u 0 x = Δ (u 0) x) ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), ∀ t : ℝ,
        u t (x + EuclideanSpace.single 0 (2 * Real.pi)) = u t x) ∧
      (∀ x ∈ Ω, IsNCNLSPDEAt (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ 0) u u_t lap_u x 0) ∧
      HasDerivAt (continuousKineticEnergy μ Ω u) dEκ 0 ∧
      HasDerivAt (continuousPotentialEnergy μ Ω u) dEp 0 ∧
      HasDerivAt
        (fun s ↦ (1 / 2 : ℝ) * 1 * continuousKineticEnergy μ Ω u s -
          (1 / 4 : ℝ) * 2 * continuousPotentialEnergy μ Ω u s) 0 0 ∧
      HasDerivAt
        (fun s ↦ (1 / 2 : ℝ) * 1 * continuousKineticEnergy μ Ω u s +
          (1 / 4 : ℝ) * 2 * continuousPotentialEnergy μ Ω u s) (20 * Real.pi) 0 ∧
      (20 * Real.pi : ℝ) ≠ 0 := by
  let dEκ : ℝ := 2 * ∫ x in ceDomain1D,
    (⟪gradC (ceWaveTimeDeriv 0) x, gradC (ceWave 0) x⟫_ℂ).re ∂ceMeasure1D
  let dEp : ℝ := 4 * ∫ x in ceDomain1D,
    ‖ceWave 0 x‖ ^ 2 * (ceWaveTimeDeriv 0 x * starRingEnd ℂ (ceWave 0 x)).re ∂ceMeasure1D
  have hsingle : ∀ y : ℝ, (EuclideanSpace.single (0 : Fin 1) y).ofLp 0 = y := fun y ↦ by simp
  have hdEκ : HasDerivAt (continuousKineticEnergy ceMeasure1D ceDomain1D ceWave) dEκ 0 := by
    have hfderiv_t : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)),
        fderiv ℝ (ceWave t) x (EuclideanSpace.single 0 1) =
          ceInitialDeriv (x.ofLp 0) + (t : ℂ) * ceTimeSlopeDeriv (x.ofLp 0) := by
      intro t x
      have hd := (hasDerivAt_ceInitial (x.ofLp 0)).add
        ((hasDerivAt_ceTimeSlope (x.ofLp 0)).const_mul (t : ℂ))
      exact fderiv_ofLp_zero_single x hd
    let c0 : ℝ := ∫ x in ceDomain1D, ‖gradC (ceWave 0) x‖ ^ 2 ∂ceMeasure1D
    let c2 : ℝ := ∫ x in ceDomain1D, ‖gradC (ceWaveTimeDeriv 0) x‖ ^ 2 ∂ceMeasure1D
    have hint0 : IntervalIntegrable (fun y : ℝ ↦ ‖ceInitialDeriv y‖ ^ 2) volume 0 (2 * Real.pi) :=
      (continuous_ceInitialDeriv.norm.pow 2).intervalIntegrable 0 (2 * Real.pi)
    have hint1 : IntervalIntegrable
        (fun y : ℝ ↦ 2 * (ceTimeSlopeDeriv y * starRingEnd ℂ (ceInitialDeriv y)).re)
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Complex.continuous_re.comp
        (continuous_ceTimeSlopeDeriv.mul
          (Complex.continuous_conj.comp continuous_ceInitialDeriv)))).intervalIntegrable
        0 (2 * Real.pi)
    have hint2 : IntervalIntegrable (fun y : ℝ ↦ ‖ceTimeSlopeDeriv y‖ ^ 2) volume 0 (2 * Real.pi) :=
      (continuous_ceTimeSlopeDeriv.norm.pow 2).intervalIntegrable 0 (2 * Real.pi)
    have hpoly_eq : ∀ t : ℝ, continuousKineticEnergy ceMeasure1D ceDomain1D ceWave t =
        c0 + t * dEκ + t ^ 2 * c2 := by
      intro t
      simp only [continuousKineticEnergy_apply, c0, dEκ, c2]
      rw [setIntegral_ceMeasure1D, setIntegral_ceMeasure1D, setIntegral_ceMeasure1D,
        setIntegral_ceMeasure1D]
      have h0 : (∫ y in (0 : ℝ)..(2 * Real.pi),
            ‖gradC (ceWave t) (EuclideanSpace.single 0 y)‖ ^ 2) =
          ∫ y in (0 : ℝ)..(2 * Real.pi),
            (‖ceInitialDeriv y‖ ^ 2 +
              t * (2 * (ceTimeSlopeDeriv y * starRingEnd ℂ (ceInitialDeriv y)).re) +
              t ^ 2 * ‖ceTimeSlopeDeriv y‖ ^ 2) := by
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        rw [norm_gradC_sq, Fin.sum_univ_one, hfderiv_t, hsingle]
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.conj_re, Complex.conj_im]
        ring
      rw [h0, intervalIntegral.integral_add
          (hint0.add (hint1.const_mul t)) (hint2.const_mul (t ^ 2)),
        intervalIntegral.integral_add hint0 (hint1.const_mul t),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      congr 1
      · congr 1
        · refine intervalIntegral.integral_congr fun y _ ↦ ?_
          rw [norm_gradC_sq, Fin.sum_univ_one, fderiv_ceWave_zero, hsingle]
        · have h1 : (∫ y in (0 : ℝ)..(2 * Real.pi),
              (⟪gradC (ceWaveTimeDeriv 0) (EuclideanSpace.single 0 y),
                gradC (ceWave 0) (EuclideanSpace.single 0 y)⟫_ℂ).re) =
              ∫ y in (0 : ℝ)..(2 * Real.pi),
                (ceTimeSlopeDeriv y * starRingEnd ℂ (ceInitialDeriv y)).re := by
            refine intervalIntegral.integral_congr fun y _ ↦ ?_
            rw [inner_gradC, Fin.sum_univ_one, fderiv_ceWave_zero, fderiv_ceWaveTimeDeriv_zero,
              hsingle]
            have hstar := congr_arg Complex.re
              (map_mul (starRingEnd ℂ) (ceTimeSlopeDeriv y)
                (starRingEnd ℂ (ceInitialDeriv y)))
            simp only [Complex.conj_re, starRingEnd_self_apply] at hstar
            simpa only [mul_comm] using hstar.symm
          rw [h1, ← intervalIntegral.integral_const_mul]
      · rw [intervalIntegral.integral_const_mul]
        congr 1
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        rw [norm_gradC_sq, Fin.sum_univ_one, fderiv_ceWaveTimeDeriv_zero, hsingle]
    have hderiv_poly : HasDerivAt (fun t : ℝ ↦ c0 + t * dEκ + t ^ 2 * c2) dEκ 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ c0 + t * dEκ) dEκ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const dEκ).const_add c0
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * c2) 0 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const c2
      refine (h1.add h2).congr_deriv (by ring)
    exact hderiv_poly.congr_of_eventuallyEq (Filter.Eventually.of_forall hpoly_eq)
  have hdEp : HasDerivAt (continuousPotentialEnergy ceMeasure1D ceDomain1D ceWave) dEp 0 := by
    let q0 : ℝ := ∫ x in ceDomain1D, ‖ceWave 0 x‖ ^ 4 ∂ceMeasure1D
    let q2 : ℝ := ∫ y in (0 : ℝ)..(2 * Real.pi),
      (2 * ‖ceInitial y‖ ^ 2 * ‖ceTimeSlope y‖ ^ 2 +
        4 * ((ceTimeSlope y * starRingEnd ℂ (ceInitial y)).re) ^ 2)
    let q3 : ℝ := ∫ y in (0 : ℝ)..(2 * Real.pi),
      (4 * (ceTimeSlope y * starRingEnd ℂ (ceInitial y)).re * ‖ceTimeSlope y‖ ^ 2)
    let q4 : ℝ := ∫ y in (0 : ℝ)..(2 * Real.pi), ‖ceTimeSlope y‖ ^ 4
    have hint0 : IntervalIntegrable (fun y : ℝ ↦ ‖ceInitial y‖ ^ 4) volume 0 (2 * Real.pi) :=
      (continuous_ceInitial.norm.pow 4).intervalIntegrable 0 (2 * Real.pi)
    have hint1 : IntervalIntegrable
        (fun y : ℝ ↦ 4 * ‖ceInitial y‖ ^ 2 * (ceTimeSlope y * starRingEnd ℂ (ceInitial y)).re)
        volume 0 (2 * Real.pi) :=
      ((continuous_const.mul (continuous_ceInitial.norm.pow 2)).mul
        (Complex.continuous_re.comp (continuous_ceTimeSlope.mul
          (Complex.continuous_conj.comp continuous_ceInitial)))).intervalIntegrable 0 (2 * Real.pi)
    have hint2 : IntervalIntegrable
        (fun y : ℝ ↦ 2 * ‖ceInitial y‖ ^ 2 * ‖ceTimeSlope y‖ ^ 2 +
          4 * ((ceTimeSlope y * starRingEnd ℂ (ceInitial y)).re) ^ 2)
        volume 0 (2 * Real.pi) :=
      (((continuous_const.mul (continuous_ceInitial.norm.pow 2)).mul
        (continuous_ceTimeSlope.norm.pow 2)).add
        (continuous_const.mul ((Complex.continuous_re.comp (continuous_ceTimeSlope.mul
          (Complex.continuous_conj.comp continuous_ceInitial))).pow 2))).intervalIntegrable
        0 (2 * Real.pi)
    have hint3 : IntervalIntegrable
        (fun y : ℝ ↦ 4 * (ceTimeSlope y * starRingEnd ℂ (ceInitial y)).re * ‖ceTimeSlope y‖ ^ 2)
        volume 0 (2 * Real.pi) :=
      ((continuous_const.mul (Complex.continuous_re.comp (continuous_ceTimeSlope.mul
        (Complex.continuous_conj.comp continuous_ceInitial)))).mul
        (continuous_ceTimeSlope.norm.pow 2)).intervalIntegrable 0 (2 * Real.pi)
    have hint4 : IntervalIntegrable (fun y : ℝ ↦ ‖ceTimeSlope y‖ ^ 4) volume 0 (2 * Real.pi) :=
      (continuous_ceTimeSlope.norm.pow 4).intervalIntegrable 0 (2 * Real.pi)
    have hpoly_eq : ∀ t : ℝ, continuousPotentialEnergy ceMeasure1D ceDomain1D ceWave t =
        q0 + t * dEp + t ^ 2 * q2 + t ^ 3 * q3 + t ^ 4 * q4 := by
      intro t
      simp only [continuousPotentialEnergy_apply, q0, dEp, q2, q3, q4]
      rw [setIntegral_ceMeasure1D, setIntegral_ceMeasure1D, setIntegral_ceMeasure1D]
      have h0 : (∫ y in (0 : ℝ)..(2 * Real.pi), ‖ceWave t (EuclideanSpace.single 0 y)‖ ^ 4) =
          ∫ y in (0 : ℝ)..(2 * Real.pi),
            (‖ceInitial y‖ ^ 4 +
              t * (4 * ‖ceInitial y‖ ^ 2 * (ceTimeSlope y * starRingEnd ℂ (ceInitial y)).re) +
              t ^ 2 * (2 * ‖ceInitial y‖ ^ 2 * ‖ceTimeSlope y‖ ^ 2 +
                4 * ((ceTimeSlope y * starRingEnd ℂ (ceInitial y)).re) ^ 2) +
              t ^ 3 * (4 * (ceTimeSlope y * starRingEnd ℂ (ceInitial y)).re * ‖ceTimeSlope y‖ ^ 2) +
              t ^ 4 * ‖ceTimeSlope y‖ ^ 4) := by
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        have hsq : ‖ceWave t (EuclideanSpace.single 0 y)‖ ^ 2 =
            ‖ceInitial y‖ ^ 2 + 2 * t * (ceTimeSlope y * starRingEnd ℂ (ceInitial y)).re +
              t ^ 2 * ‖ceTimeSlope y‖ ^ 2 := by
          simp only [ceWave, hsingle, Complex.sq_norm, Complex.normSq_apply,
            Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
          ring
        have hpow4 : ‖ceWave t (EuclideanSpace.single 0 y)‖ ^ 4 =
            (‖ceWave t (EuclideanSpace.single 0 y)‖ ^ 2) ^ 2 := by ring
        rw [hpow4, hsq]
        ring
      rw [h0, intervalIntegral.integral_add
          (((hint0.add (hint1.const_mul t)).add (hint2.const_mul (t ^ 2))).add
            (hint3.const_mul (t ^ 3)))
          (hint4.const_mul (t ^ 4)),
        intervalIntegral.integral_add
          ((hint0.add (hint1.const_mul t)).add (hint2.const_mul (t ^ 2)))
          (hint3.const_mul (t ^ 3)),
        intervalIntegral.integral_add
          (hint0.add (hint1.const_mul t))
          (hint2.const_mul (t ^ 2)),
        intervalIntegral.integral_add hint0 (hint1.const_mul t),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      congr 1
      · congr 1
        · congr 1
          · congr 1
            · refine intervalIntegral.integral_congr fun y _ ↦ ?_
              simp [ceWave]
            · simp_rw [mul_assoc]
              rw [intervalIntegral.integral_const_mul (4 : ℝ)]
              refine congrArg (fun x : ℝ ↦ t * (4 * x)) ?_
              refine intervalIntegral.integral_congr fun y _ ↦ ?_
              simp [ceWave, ceWaveTimeDeriv]
    have hderiv_poly : HasDerivAt
        (fun t : ℝ ↦ q0 + t * dEp + t ^ 2 * q2 + t ^ 3 * q3 + t ^ 4 * q4) dEp 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ q0 + t * dEp) dEp 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const dEp).const_add q0
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * q2) 0 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const q2
      have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 3 * q3) 0 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).pow 3).mul_const q3
      have h4 : HasDerivAt (fun t : ℝ ↦ t ^ 4 * q4) 0 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).pow 4).mul_const q4
      refine (((h1.add h2).add h3).add h4).congr_deriv (by ring)
    exact hderiv_poly.congr_of_eventuallyEq (Filter.Eventually.of_forall hpoly_eq)
  have hsin4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
    have h4 : 2 * (2 * Real.pi) = (4 : ℕ) * Real.pi := by push_cast; ring
    rw [h4, Real.sin_nat_mul_pi]
  have hcos4 : Real.cos (2 * (2 * Real.pi)) = 1 := by
    have h4 : 2 * (2 * Real.pi) = (4 : ℕ) * Real.pi := by push_cast; ring
    rw [h4, Real.cos_nat_mul_pi]
    norm_num
  have hGreen_ut :
      ∫ x in ceDomain1D, ceWaveLaplacian 0 x * starRingEnd ℂ (ceWaveTimeDeriv 0 x) ∂ceMeasure1D =
        -∫ x in ceDomain1D,
          ⟪gradC (ceWaveTimeDeriv 0) x, gradC (ceWave 0) x⟫_ℂ ∂ceMeasure1D := by
    rw [setIntegral_ceMeasure1D, setIntegral_ceMeasure1D]
    have hbc : ceInitialDeriv (2 * Real.pi) * starRingEnd ℂ (ceTimeSlope (2 * Real.pi)) =
        ceInitialDeriv 0 * starRingEnd ℂ (ceTimeSlope 0) := by
      simp only [ceInitialDeriv, ceTimeSlope, ceInitialSecondDeriv, ceInitial,
        mul_zero, Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero, hsin4, hcos4]
    have hibp := green_first_identity_Ioo_of_boundary_zero
      (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      (fun y _ ↦ hasDerivAt_ceInitialDeriv y)
      (fun y _ ↦ hasDerivAt_ceTimeSlope y)
      (continuous_ceInitialSecondDeriv.intervalIntegrable 0 (2 * Real.pi))
      (continuous_ceTimeSlopeDeriv.intervalIntegrable 0 (2 * Real.pi))
      hbc
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hibp
    have hlhs : (∫ y in (0 : ℝ)..(2 * Real.pi),
        ceWaveLaplacian 0 (EuclideanSpace.single 0 y) *
          starRingEnd ℂ (ceWaveTimeDeriv 0 (EuclideanSpace.single 0 y))) =
        ∫ y in (0 : ℝ)..(2 * Real.pi),
          ceInitialSecondDeriv y * starRingEnd ℂ (ceTimeSlope y) := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      simp [ceWaveLaplacian, ceWaveTimeDeriv]
    have hrhs : (∫ y in (0 : ℝ)..(2 * Real.pi),
        ⟪gradC (ceWaveTimeDeriv 0) (EuclideanSpace.single 0 y),
          gradC (ceWave 0) (EuclideanSpace.single 0 y)⟫_ℂ) =
        ∫ y in (0 : ℝ)..(2 * Real.pi),
          ceInitialDeriv y * starRingEnd ℂ (ceTimeSlopeDeriv y) := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      rw [inner_gradC, Fin.sum_univ_one, fderiv_ceWave_zero, fderiv_ceWaveTimeDeriv_zero, hsingle]
    rw [hlhs, hrhs, hibp]
  have hGreen_u :
      ∫ x in ceDomain1D, ceWaveLaplacian 0 x * starRingEnd ℂ (ceWave 0 x) ∂ceMeasure1D =
        -∫ x in ceDomain1D, ((‖gradC (ceWave 0) x‖ ^ 2 : ℝ) : ℂ) ∂ceMeasure1D := by
    rw [setIntegral_ceMeasure1D, setIntegral_ceMeasure1D]
    have hbc : ceInitialDeriv (2 * Real.pi) * starRingEnd ℂ (ceInitial (2 * Real.pi)) =
        ceInitialDeriv 0 * starRingEnd ℂ (ceInitial 0) := by
      simp only [ceInitialDeriv, ceInitial, mul_zero, Real.sin_two_pi, Real.cos_two_pi,
        Real.sin_zero, Real.cos_zero, hsin4, hcos4]
    have hibp := green_first_identity_Ioo_of_boundary_zero
      (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      (fun y _ ↦ hasDerivAt_ceInitialDeriv y)
      (fun y _ ↦ hasDerivAt_ceInitial y)
      (continuous_ceInitialSecondDeriv.intervalIntegrable 0 (2 * Real.pi))
      (continuous_ceInitialDeriv.intervalIntegrable 0 (2 * Real.pi))
      hbc
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hibp
    have hlhs : (∫ y in (0 : ℝ)..(2 * Real.pi),
        ceWaveLaplacian 0 (EuclideanSpace.single 0 y) *
          starRingEnd ℂ (ceWave 0 (EuclideanSpace.single 0 y))) =
        ∫ y in (0 : ℝ)..(2 * Real.pi),
          ceInitialSecondDeriv y * starRingEnd ℂ (ceInitial y) := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      simp [ceWaveLaplacian, ceWave]
    have hrhs : (∫ y in (0 : ℝ)..(2 * Real.pi),
        ((‖gradC (ceWave 0) (EuclideanSpace.single 0 y)‖ ^ 2 : ℝ) : ℂ)) =
        ∫ y in (0 : ℝ)..(2 * Real.pi),
          ceInitialDeriv y * starRingEnd ℂ (ceInitialDeriv y) := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      rw [norm_gradC_sq, Fin.sum_univ_one, fderiv_ceWave_zero, hsingle,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hlhs, hrhs, hibp]
  have hpde0 : ∀ x ∈ ceDomain1D,
      IsNCNLSPDEAt (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ 0)
        ceWave ceWaveTimeDeriv ceWaveLaplacian x 0 := by
    intro x _
    rw [isNCNLSPDEAt_iff]
    simp only [ceWave, ceWaveTimeDeriv, ceWaveLaplacian, ceTimeSlope, Complex.ofReal_zero,
      zero_mul, add_zero, Complex.ofReal_one, one_mul, Complex.ofReal_ofNat]
    ring_nf
    simp [Complex.I_sq]
  have hint_ut2 : Integrable (fun x ↦ ‖ceWaveTimeDeriv 0 x‖ ^ 2)
      (ceMeasure1D.restrict ceDomain1D) := by
    refine integrableOn_ceMeasure1D_of_continuous _ ?_
    have hc : Continuous fun y : ℝ ↦ ‖ceTimeSlope y‖ ^ 2 := continuous_ceTimeSlope.norm.pow 2
    simpa [ceWaveTimeDeriv] using hc
  have hint_lap_ut : Integrable (fun x ↦ ceWaveLaplacian 0 x * starRingEnd ℂ (ceWaveTimeDeriv 0 x))
      (ceMeasure1D.restrict ceDomain1D) := by
    refine integrableOn_ceMeasure1D_of_continuous _ ?_
    have hc : Continuous fun y : ℝ ↦ ceInitialSecondDeriv y * starRingEnd ℂ (ceTimeSlope y) :=
      continuous_ceInitialSecondDeriv.mul (Complex.continuous_conj.comp continuous_ceTimeSlope)
    simpa [ceWaveLaplacian, ceWaveTimeDeriv] using hc
  have hint_grad_ut_u : Integrable
      (fun x ↦ ⟪gradC (ceWaveTimeDeriv 0) x, gradC (ceWave 0) x⟫_ℂ)
      (ceMeasure1D.restrict ceDomain1D) := by
    refine integrableOn_ceMeasure1D_of_continuous _ ?_
    have hcont : Continuous fun y : ℝ ↦
        ceInitialDeriv y * starRingEnd ℂ (ceTimeSlopeDeriv y) :=
      continuous_ceInitialDeriv.mul (Complex.continuous_conj.comp continuous_ceTimeSlopeDeriv)
    refine hcont.congr fun y ↦ ?_
    rw [inner_gradC, Fin.sum_univ_one, fderiv_ceWave_zero, fderiv_ceWaveTimeDeriv_zero, hsingle]
  have hint_u2_u_ut : Integrable
      (fun x ↦ ((‖ceWave 0 x‖ ^ 2 : ℝ) : ℂ) * ceWave 0 x * starRingEnd ℂ (ceWaveTimeDeriv 0 x))
      (ceMeasure1D.restrict ceDomain1D) := by
    refine integrableOn_ceMeasure1D_of_continuous _ ?_
    have hc : Continuous fun y : ℝ ↦
        ((‖ceInitial y‖ ^ 2 : ℝ) : ℂ) * ceInitial y * starRingEnd ℂ (ceTimeSlope y) :=
      ((Complex.continuous_ofReal.comp (continuous_ceInitial.norm.pow 2)).mul
        continuous_ceInitial).mul (Complex.continuous_conj.comp continuous_ceTimeSlope)
    simpa [ceWave, ceWaveTimeDeriv] using hc
  have hint_u_ut : Integrable (fun x ↦ ceWave 0 x * starRingEnd ℂ (ceWaveTimeDeriv 0 x))
      (ceMeasure1D.restrict ceDomain1D) := by
    refine integrableOn_ceMeasure1D_of_continuous _ ?_
    have hc : Continuous fun y : ℝ ↦ ceInitial y * starRingEnd ℂ (ceTimeSlope y) :=
      continuous_ceInitial.mul (Complex.continuous_conj.comp continuous_ceTimeSlope)
    simpa [ceWave, ceWaveTimeDeriv] using hc
  have hint_lap_u : Integrable (fun x ↦ ceWaveLaplacian 0 x * starRingEnd ℂ (ceWave 0 x))
      (ceMeasure1D.restrict ceDomain1D) := by
    refine integrableOn_ceMeasure1D_of_continuous _ ?_
    have hc : Continuous fun y : ℝ ↦ ceInitialSecondDeriv y * starRingEnd ℂ (ceInitial y) :=
      continuous_ceInitialSecondDeriv.mul (Complex.continuous_conj.comp continuous_ceInitial)
    simpa [ceWaveLaplacian, ceWave] using hc
  have hint_u4 : Integrable (fun x ↦ ‖ceWave 0 x‖ ^ 4) (ceMeasure1D.restrict ceDomain1D) := by
    refine integrableOn_ceMeasure1D_of_continuous _ ?_
    have hc : Continuous fun y : ℝ ↦ ‖ceInitial y‖ ^ 4 := continuous_ceInitial.norm.pow 4
    simpa [ceWave] using hc
  have hint_u2 : Integrable (fun x ↦ ‖ceWave 0 x‖ ^ 2) (ceMeasure1D.restrict ceDomain1D) := by
    refine integrableOn_ceMeasure1D_of_continuous _ ?_
    have hc : Continuous fun y : ℝ ↦ ‖ceInitial y‖ ^ 2 := continuous_ceInitial.norm.pow 2
    simpa [ceWave] using hc
  have hcons :
      HasDerivAt
        (fun s ↦ (1 / 2 : ℝ) * 1 * continuousKineticEnergy ceMeasure1D ceDomain1D ceWave s -
          (1 / 4 : ℝ) * 2 * continuousPotentialEnergy ceMeasure1D ceDomain1D ceWave s) 0 0 := by
    have hbal := continuous_energy_const_coeff (μ := ceMeasure1D) (Ω := ceDomain1D)
      measurableSet_ceDomain1D (p₀ := 1) (q₀ := 2) (r₀ := 0) (t := 0) hdEκ hdEp rfl rfl hpde0
      hint_ut2 hint_lap_ut hint_grad_ut_u hint_u2_u_ut hint_u_ut hint_lap_u hint_u4 hint_u2
      hGreen_ut hGreen_u
    simpa only [neg_zero, zero_mul] using hbal
  have hdEp_val : dEp = 20 * Real.pi := by
    dsimp only [dEp]
    rw [setIntegral_ceMeasure1D]
    have hint_eq : (∫ y in (0 : ℝ)..(2 * Real.pi),
        ‖ceWave 0 (EuclideanSpace.single 0 y)‖ ^ 2 *
          (ceWaveTimeDeriv 0 (EuclideanSpace.single 0 y) *
            starRingEnd ℂ (ceWave 0 (EuclideanSpace.single 0 y))).re) =
        ∫ y in (0 : ℝ)..(2 * Real.pi),
          ‖ceInitial y‖ ^ 2 * (ceTimeSlope y * starRingEnd ℂ (ceInitial y)).re := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      simp [ceWave, ceWaveTimeDeriv]
    rw [hint_eq, ceIntegral_value]
    ring
  have hdiff_deriv := (hdEκ.const_mul ((1 / 2 : ℝ) * 1)).sub (hdEp.const_mul ((1 / 4 : ℝ) * 2))
  have hdiff_zero : (1 / 2 : ℝ) * 1 * dEκ - (1 / 4 : ℝ) * 2 * dEp = 0 :=
    hdiff_deriv.unique hcons
  have hsum_val : (1 / 2 : ℝ) * 1 * dEκ + (1 / 4 : ℝ) * 2 * dEp = 20 * Real.pi := by
    linarith
  have hsum_deriv :
      HasDerivAt
        (fun s ↦ (1 / 2 : ℝ) * 1 * continuousKineticEnergy ceMeasure1D ceDomain1D ceWave s +
          (1 / 4 : ℝ) * 2 * continuousPotentialEnergy ceMeasure1D ceDomain1D ceWave s)
        (20 * Real.pi) 0 :=
    ((hdEκ.const_mul ((1 / 2 : ℝ) * 1)).add (hdEp.const_mul ((1 / 4 : ℝ) * 2))).congr_deriv
      hsum_val
  exact ⟨ceMeasure1D, ceDomain1D, ceWave, ceWaveTimeDeriv, ceWaveLaplacian, dEκ, dEp,
    ceMeasure1D_eq_euclideanVolume, rfl, measurableSet_ceDomain1D,
    hasDerivAt_ceWave_time, hasDerivAt_ceWave_space_second, ceWave_laplacian_zero,
    ceWave_periodic, hpde0, hdEκ, hdEp, hcons, hsum_deriv, by positivity⟩

end ContinuousEnergyErratum

/-! ### 2. DFP Scheme Imaginary Damping Discrepancy (`main.tex:454, 460, 472`) -/

section DFPErratum

/-- **Erratum 2 (`main.tex`, lines 454, 460, 472)**:
In Eq. (4.1), the non-conservative term is printed with `+\mathrm{i} r_{n+1/2} U_h^{n+1/2}`
instead of `+r_{n+1/2} U_h^{n+1/2}`. On a nontrivial complex Dirichlet finite element space, the
step `U_next = ((3/5 : ℝ) - (4/5 : ℝ) * i) • U_curr` solves the literal Eq. (4.1)
equation with `p_{n+1/2} = q_{n+1/2} = 0`, `r_{n+1/2} = 1`, `k_n = 1`, yet preserves discrete
mass (`‖U_next‖ ^ 2 = ‖U_curr‖ ^ 2`), refuting the discrete mass balance Eq. (3.6) at line 460.
-/
theorem errata_dfp_imaginary_damping_counterexample :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 1)))
      (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 1)) 1))
      (σ Q : ℝ) (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
      (U_curr U_next : ComplexDirichletFESpace (.simplicial hmesh) 2)
      (p_mid q_mid r_mid k_n : ℝ),
      0 < k_n ∧ 0 < r_mid ∧ U_curr ≠ 0 ∧
      let U_half : ComplexDirichletFESpace (.simplicial hmesh) 2 :=
        ((1 / 2 : ℝ) : ℂ) • (U_next + U_curr)
      (k_n⁻¹ : ℂ) • (U_next - U_curr) +
          (Complex.I * (p_mid : ℂ)) • negDiscreteLaplacianOfFE (.simplicial hmesh) 2 U_half -
          (Complex.I * ((q_mid / 2 : ℝ) : ℂ)) •
            l2Projection (.simplicial hmesh) 2
              (fun x ↦ (((‖U_next x‖ ^ 2 + ‖U_curr x‖ ^ 2 : ℝ) : ℂ) * U_half x)) +
          (Complex.I * (r_mid : ℂ)) • U_half = 0 ∧
      ‖U_next‖ ^ 2 = ‖U_curr‖ ^ 2 ∧
      ‖U_next‖ ^ 2 ≠ ‖U_curr‖ ^ 2 - 2 * k_n * r_mid * ‖U_half‖ ^ 2 := by
  obtain ⟨Ω, mesh, σ, Q, hmesh, _, hcomplex⟩ := exists_nonempty_realDirichletFESpace_1d
  obtain ⟨U_curr, U_zero, hne⟩ := hcomplex
  have hU_ne : U_curr - U_zero ≠ 0 := sub_ne_zero.mpr hne
  set U₀ : ComplexDirichletFESpace (.simplicial hmesh) 2 := U_curr - U_zero
  let ζ : ℂ := ((3 / 5 : ℝ) : ℂ) - ((4 / 5 : ℝ) : ℂ) * Complex.I
  let U_next : ComplexDirichletFESpace (.simplicial hmesh) 2 := ζ • U₀
  refine ⟨Ω, mesh, σ, Q, hmesh, U₀, U_next, 0, 0, 1, 1, zero_lt_one, zero_lt_one, hU_ne, ?_⟩
  dsimp only
  set U_half : ComplexDirichletFESpace (.simplicial hmesh) 2 :=
    ((1 / 2 : ℝ) : ℂ) • (U_next + U₀)
  have hU_half_eq : U_half = (((4 / 5 : ℝ) : ℂ) - ((2 / 5 : ℝ) : ℂ) * Complex.I) • U₀ := by
    calc
      U_half = ((1 / 2 : ℝ) : ℂ) • (ζ • U₀ + (1 : ℂ) • U₀) := by
        simp only [U_half, U_next, one_smul]
      _ = (((1 / 2 : ℝ) : ℂ) * (ζ + 1)) • U₀ := by
        rw [← add_smul, smul_smul]
      _ = (((4 / 5 : ℝ) : ℂ) - ((2 / 5 : ℝ) : ℂ) * Complex.I) • U₀ := by
        congr 1
        apply Complex.ext
        · simp [ζ]
          norm_num
        · simp [ζ]
          norm_num
  have hζ_norm : ‖ζ‖ = 1 := by
    have hsq : ‖ζ‖ ^ 2 = 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [ζ]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg ζ) zero_le_one).mp hsq
  have hnext_norm : ‖U_next‖ ^ 2 = ‖U₀‖ ^ 2 := by
    rw [norm_smul, hζ_norm, one_mul]
  have hhalf_norm : ‖U_half‖ ^ 2 = (4 / 5 : ℝ) * ‖U₀‖ ^ 2 := by
    rw [hU_half_eq, norm_smul, mul_pow]
    have hsc : ‖((4 / 5 : ℝ) : ℂ) - ((2 / 5 : ℝ) : ℂ) * Complex.I‖ ^ 2 = 4 / 5 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      norm_num
    rw [hsc]
  have hU₀_norm_pos : 0 < ‖U₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hU_ne)
  refine ⟨?_, hnext_norm, ?_⟩
  · simp only [Complex.ofReal_zero, zero_div, mul_zero, zero_smul, add_zero, sub_zero,
      Complex.ofReal_one, inv_one, one_smul, mul_one]
    calc
      U_next - U₀ + Complex.I • U_half
        = ζ • U₀ - (1 : ℂ) • U₀ +
            (Complex.I * (((4 / 5 : ℝ) : ℂ) - ((2 / 5 : ℝ) : ℂ) * Complex.I)) • U₀ := by
          rw [hU_half_eq, smul_smul]
          simp only [U_next, one_smul]
      _ = (ζ - 1 + Complex.I * (((4 / 5 : ℝ) : ℂ) - ((2 / 5 : ℝ) : ℂ) * Complex.I)) • U₀ := by
          rw [← sub_smul, ← add_smul]
      _ = (0 : ℂ) • U₀ := by
          congr 1
          apply Complex.ext
          · simp [ζ]
            norm_num
          · simp [ζ]
      _ = 0 := zero_smul ℂ U₀
  · rw [hnext_norm, hhalf_norm]
    linarith

end DFPErratum

/-! ### 3. Runge-Kutta Stage Right-Hand Side Factor Discrepancy (`main.tex:322, 514`) -/

section RKStageErratum

/-- **Erratum 3 (`main.tex`, lines 322, 514)**:
In Eq. (5.1), the right-hand side of the midpoint stage equation is printed as `k U_h^n`
rather than `U_h^n`. For `p = q = r = 0` and `k = 2`, the step `U_half = 2 • U_curr`,
`U_next = 3 • U_curr` satisfies the literal Eq. (5.1) system while inflating discrete
mass by a factor of `9`, violating the discrete mass conservation of Eq. (3.5). -/
theorem errata_rk_stage_rhs_factor_counterexample :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 1)))
      (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 1)) 1))
      (σ Q : ℝ) (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
      (U_curr U_half U_next Φ_half : ComplexDirichletFESpace (.simplicial hmesh) 2)
      (p_mid q_mid r_mid k : ℝ),
      0 < k ∧ r_mid = 0 ∧ U_curr ≠ 0 ∧
      ((1 + (k / 2) * r_mid : ℝ) : ℂ) • U_half +
          (Complex.I * (((k / 2) * p_mid : ℝ) : ℂ)) •
            negDiscreteLaplacianOfFE (.simplicial hmesh) 2 U_half -
          (Complex.I * (((k / 2) * q_mid : ℝ) : ℂ)) •
            l2Projection (.simplicial hmesh) 2 (fun x ↦ Φ_half x * U_half x) =
        (k : ℂ) • U_curr ∧
      U_next = (2 : ℂ) • U_half - U_curr ∧
      ‖U_next‖ ^ 2 = 9 * ‖U_curr‖ ^ 2 ∧
      ‖U_next‖ ^ 2 ≠ ‖U_curr‖ ^ 2 := by
  obtain ⟨Ω, mesh, σ, Q, hmesh, _, hcomplex⟩ := exists_nonempty_realDirichletFESpace_1d
  obtain ⟨U_curr, U_zero, hne⟩ := hcomplex
  have hU_ne : U_curr - U_zero ≠ 0 := sub_ne_zero.mpr hne
  set U₀ : ComplexDirichletFESpace (.simplicial hmesh) 2 := U_curr - U_zero
  let U_half : ComplexDirichletFESpace (.simplicial hmesh) 2 := ((2 : ℝ) : ℂ) • U₀
  let U_next : ComplexDirichletFESpace (.simplicial hmesh) 2 := ((3 : ℝ) : ℂ) • U₀
  have hnext_norm : ‖U_next‖ ^ 2 = 9 * ‖U₀‖ ^ 2 := by
    dsimp only [U_next]
    rw [norm_smul, mul_pow]
    norm_num
  have hpos : 0 < ‖U₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hU_ne)
  refine ⟨Ω, mesh, σ, Q, hmesh, U₀, U_half, U_next, 0, 0, 0, 0, 2,
    by norm_num, rfl, hU_ne, ?_, ?_, hnext_norm, by linarith⟩
  · simp [U_half]
    rfl
  · calc
      U_next = (3 : ℂ) • U₀ := by dsimp only [U_next]; norm_num
      _ = ((2 : ℂ) * (2 : ℂ) - 1) • U₀ := by norm_num
      _ = (2 : ℂ) • U_half - U₀ := by
          simp only [U_half, sub_smul, smul_smul, one_smul]
          norm_num

end RKStageErratum

/-! ### 4. Manufactured Soliton Gauge Exponent Sign Discrepancy (`main.tex:249, 545, 555`) -/

section SolitonErratum

/-- **Erratum 4 (`main.tex`, lines 249, 545, 555)**:
In Eq. (5.2), the manufactured NCNLS bright soliton is printed with a positive gauge
exponent `\exp\bigl(+\int_0^t r(s)\,ds\bigr)` rather than `\exp\bigl(-\int_0^t r(s)\,ds\bigr)`.
For `r ≡ 1`, `ω = 0`, and `q(t) = 2 \exp(2t)`, evaluating the 1D NCNLS PDE residual of the
formula with the positive exponent at `(x, t) = (0, 0)` yields `-2 ≠ 0`, whereas `ncnlsSoliton1D`
(with the negative exponent) solves the NCNLS identically. -/
theorem errata_soliton_plus_sign_counterexample :
    (let r : ℝ → ℝ := fun _ ↦ 1
    let q : ℝ → ℝ := ncnlsGaugeNonlinearity 2 r
    let u_lit : ℝ → ℝ → ℂ := fun x t ↦
      classicalNLSSoliton1D 0 x t * Complex.exp ((∫ s in (0 : ℝ)..t, r s : ℝ) : ℂ)
    ∃ u_t u_xx : ℂ,
      HasDerivAt (fun s ↦ u_lit 0 s) u_t 0 ∧
      HasDerivAt (fun y ↦ deriv (fun z ↦ u_lit z 0) y) u_xx 0 ∧
      Complex.I * u_t + u_xx +
        (q 0 : ℂ) * ((‖u_lit 0 0‖ ^ 2 : ℝ) : ℂ) * u_lit 0 0 +
        Complex.I * (r 0 : ℂ) * u_lit 0 0 = (-2 : ℂ) ∧
      Complex.I * u_t + u_xx +
        (q 0 : ℂ) * ((‖u_lit 0 0‖ ^ 2 : ℝ) : ℂ) * u_lit 0 0 +
        Complex.I * (r 0 : ℂ) * u_lit 0 0 ≠ 0) := by
  dsimp only
  obtain ⟨w_t, w_xx, hw_t, hw_xx, hpde⟩ := classicalNLSSoliton1D_solves_nls 0 0 0
  have hint_eq : ∀ s : ℝ, ((∫ τ in (0 : ℝ)..s, (1 : ℝ) : ℝ) : ℂ) = (s : ℂ) := by
    intro s
    simp
  have hexp_deriv :
      HasDerivAt (fun s : ℝ ↦ Complex.exp ((∫ τ in (0 : ℝ)..s, (1 : ℝ) : ℝ) : ℂ)) 1 0 := by
    have heq : (fun s : ℝ ↦ Complex.exp ((∫ τ in (0 : ℝ)..s, (1 : ℝ) : ℝ) : ℂ)) =
        fun s : ℝ ↦ Complex.exp (s : ℂ) := funext fun s ↦ by rw [hint_eq]
    rw [heq]
    have hof : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
    simpa using hof.cexp
  have hu_t : HasDerivAt
      (fun s ↦ classicalNLSSoliton1D 0 0 s *
        Complex.exp ((∫ τ in (0 : ℝ)..s, (1 : ℝ) : ℝ) : ℂ))
      (w_t * 1 + classicalNLSSoliton1D 0 0 0 * 1) 0 := by
    convert hw_t.mul hexp_deriv using 1
    simp
  have hu_xx : HasDerivAt
      (fun y ↦ deriv (fun z ↦ classicalNLSSoliton1D 0 z 0 *
        Complex.exp ((∫ τ in (0 : ℝ)..(0 : ℝ), (1 : ℝ) : ℝ) : ℂ)) y) w_xx 0 := by
    simpa using hw_xx
  have hw00 : classicalNLSSoliton1D 0 0 0 = Complex.I := by
    simp [classicalNLSSoliton1D_apply]
  have hres :
      Complex.I * (w_t * 1 + classicalNLSSoliton1D 0 0 0 * 1) + w_xx +
        (ncnlsGaugeNonlinearity 2 (fun _ ↦ 1) 0 : ℂ) *
          ((‖classicalNLSSoliton1D 0 0 0 *
            Complex.exp ((∫ s in (0 : ℝ)..(0 : ℝ), (1 : ℝ) : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ) *
          (classicalNLSSoliton1D 0 0 0 *
            Complex.exp ((∫ s in (0 : ℝ)..(0 : ℝ), (1 : ℝ) : ℝ) : ℂ)) +
        Complex.I * ((1 : ℝ) : ℂ) *
          (classicalNLSSoliton1D 0 0 0 *
            Complex.exp ((∫ s in (0 : ℝ)..(0 : ℝ), (1 : ℝ) : ℝ) : ℂ)) = (-2 : ℂ) := by
    have hq0 : (ncnlsGaugeNonlinearity 2 (fun _ ↦ 1) 0 : ℂ) = (2 : ℂ) := by
      simp [ncnlsGaugeNonlinearity_apply]
    simp only [intervalIntegral.integral_same, Complex.ofReal_zero, Complex.exp_zero, mul_one, hq0]
    calc
      Complex.I * (w_t + classicalNLSSoliton1D 0 0 0) + w_xx +
          (2 : ℂ) * ((‖classicalNLSSoliton1D 0 0 0‖ ^ 2 : ℝ) : ℂ) *
            classicalNLSSoliton1D 0 0 0 +
          Complex.I * 1 * classicalNLSSoliton1D 0 0 0
        = (Complex.I * w_t + w_xx +
            (2 : ℂ) * ((‖classicalNLSSoliton1D 0 0 0‖ ^ 2 : ℝ) : ℂ) *
              classicalNLSSoliton1D 0 0 0) +
          (2 : ℂ) * Complex.I * classicalNLSSoliton1D 0 0 0 := by ring
      _ = 0 + (2 : ℂ) * Complex.I * Complex.I := by rw [hpde, hw00]
      _ = (-2 : ℂ) := by
          rw [zero_add, mul_assoc, Complex.I_mul_I]
          norm_num
  refine ⟨_, _, hu_t, hu_xx, hres, ?_⟩
  rw [hres]
  norm_num

end SolitonErratum

end Papers.arxiv_2401_16835

end
