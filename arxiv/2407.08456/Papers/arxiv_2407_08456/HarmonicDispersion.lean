module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Touboul, Bruno Lombard, Raphaël
   Assier, Sébastien Guenneau, Richard Craster, "Propagation and non-reciprocity in
   time-modulated diffusion through the lens of high-order homogenization", arXiv:2407.08456
   (v1), https://arxiv.org/abs/2407.08456, DOI: https://doi.org/10.1098/rspa.2024.0513. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2407_08456.FloquetBloch
public import Papers.arxiv_2407_08456.Model1GammaConstant
public import Papers.arxiv_2407_08456.Model2Analysis

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Harmonic Plane-Wave Dispersion Equivalence for Models 1 and 2

Formalizes the harmonic plane-wave dispersion equivalences of Sections 5.3 (`\eqref{eq:DD_order2}`,
Prsa5-HAL.tex L813–L826) and 6.2 (Prsa5-HAL.tex L972) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_08456.planeWaveOrder2`,
  `Papers.arxiv_2407_08456.secondOrderOpDimComplex`,
  `Papers.arxiv_2407_08456.secondOrderOpDimComplex_planeWaveOrder2`,
  `Papers.arxiv_2407_08456.planeWaveOrder2_solves_iff`,
  `Papers.arxiv_2407_08456.realPlaneWaveOrder2_isSecondOrderSolDim`: Section 5.3 Model 1
  harmonic plane-wave equivalence (`\eqref{eq:DD_order2}`) and real $C^3$ solution.
* `Papers.arxiv_2407_08456.advSecondOrderOpDimComplex`,
  `Papers.arxiv_2407_08456.advDispersionOmega`,
  `Papers.arxiv_2407_08456.advSecondOrderOpDimComplex_planeWaveOrder2`,
  `Papers.arxiv_2407_08456.planeWaveOrder2_solves_adv_iff`: Section 6.2 Model 2 harmonic
  plane-wave dispersion equivalence (L972).

## Source correspondence

* `Prsa5-HAL.tex` (`arXiv:2407.08456v1`):
  * Section 5.3 (L813–L826): plane-wave substitution into `\eqref{eq:final_eff_eq_rho1}` yielding
    `\eqref{eq:DD_order2}`.
  * Section 6.2 (L972): plane-wave substitution into `\eqref{eq:final_eff_eq_adv}`.
-/

public section

namespace Papers.arxiv_2407_08456

open Complex

section HarmonicDispersion

/-- Harmonic plane wave $\Theta^{(2)}(X, \tau) = \exp(\mathrm{i}(\Omega \tau - \kappa X))$
(L813 & L972). -/
noncomputable def planeWaveOrder2 (kappa : ℝ) (Omega : ℂ) (X tau : ℝ) : ℂ :=
  Complex.exp (Complex.I * (Omega * tau - kappa * X))

theorem planeWaveOrder2_def (kappa : ℝ) (Omega : ℂ) (X tau : ℝ) :
    planeWaveOrder2 kappa Omega X tau = Complex.exp (Complex.I * (Omega * tau - kappa * X)) := by
  unfold planeWaveOrder2; rfl

private lemma hasDerivAt_cexp_affine (a0 b0 : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (a0 * t + b0))
      (a0 * Complex.exp (a0 * x + b0)) x := by
  have hlin : HasDerivAt (fun z : ℂ ↦ a0 * z + b0) a0 (x : ℂ) := by
    simpa [mul_one] using ((hasDerivAt_id (x : ℂ)).const_mul a0).add_const b0
  simpa [mul_comm] using
    ((Complex.hasDerivAt_exp (a0 * (x : ℂ) + b0)).comp (x : ℂ) hlin).comp_ofReal

private lemma planeWaveOrder2_hasDerivAt_tau (kappa : ℝ) (Omega : ℂ) (X tau : ℝ) :
    HasDerivAt (fun tau' ↦ planeWaveOrder2 kappa Omega X tau')
      ((Complex.I * Omega) * planeWaveOrder2 kappa Omega X tau) tau := by
  have hd := hasDerivAt_cexp_affine (Complex.I * Omega) (-Complex.I * kappa * X) tau
  rw [show (fun t : ℝ ↦ Complex.exp (Complex.I * Omega * t + -Complex.I * kappa * X)) =
    fun tau' ↦ planeWaveOrder2 kappa Omega X tau' by
    ext t; rw [planeWaveOrder2_def]; congr 1; ring] at hd
  convert hd using 1; rw [planeWaveOrder2_def]; congr 2; ring

private lemma planeWaveOrder2_hasDerivAt_X (kappa : ℝ) (Omega : ℂ) (X tau : ℝ) :
    HasDerivAt (fun X' ↦ planeWaveOrder2 kappa Omega X' tau)
      ((-Complex.I * kappa) * planeWaveOrder2 kappa Omega X tau) X := by
  have hd := hasDerivAt_cexp_affine (-Complex.I * kappa) (Complex.I * Omega * tau) X
  rw [show (fun t : ℝ ↦ Complex.exp (-Complex.I * kappa * t + Complex.I * Omega * tau)) =
    fun X' ↦ planeWaveOrder2 kappa Omega X' tau by
    ext t; rw [planeWaveOrder2_def]; congr 1; ring] at hd
  convert hd using 1; rw [planeWaveOrder2_def]; congr 2; ring

private lemma planeWaveOrder2_deriv_X2 (kappa : ℝ) (Omega : ℂ) (X tau : ℝ) :
    deriv (deriv (fun X' ↦ planeWaveOrder2 kappa Omega X' tau)) X =
      (-Complex.I * kappa) ^ 2 * planeWaveOrder2 kappa Omega X tau := by
  rw [show deriv (fun X' ↦ planeWaveOrder2 kappa Omega X' tau) =
    fun X' ↦ (-Complex.I * kappa) * planeWaveOrder2 kappa Omega X' tau from
    funext fun X' ↦ (planeWaveOrder2_hasDerivAt_X kappa Omega X' tau).deriv,
    deriv_const_mul_field, (planeWaveOrder2_hasDerivAt_X kappa Omega X tau).deriv]
  ring

private lemma planeWaveOrder2_deriv_X3 (kappa : ℝ) (Omega : ℂ) (X tau : ℝ) :
    deriv (deriv (deriv (fun X' ↦ planeWaveOrder2 kappa Omega X' tau))) X =
      (-Complex.I * kappa) ^ 3 * planeWaveOrder2 kappa Omega X tau := by
  rw [show deriv (deriv (fun X' ↦ planeWaveOrder2 kappa Omega X' tau)) = _ from
    funext fun X' ↦ planeWaveOrder2_deriv_X2 kappa Omega X' tau, deriv_const_mul_field,
    (planeWaveOrder2_hasDerivAt_X kappa Omega X tau).deriv]
  ring

private lemma planeWaveOrder2_deriv_tauX2 (kappa : ℝ) (Omega : ℂ) (X tau : ℝ) :
    deriv (fun tau' ↦ deriv (deriv (fun X' ↦ planeWaveOrder2 kappa Omega X' tau')) X) tau =
      (-Complex.I * kappa) ^ 2 * (Complex.I * Omega) * planeWaveOrder2 kappa Omega X tau := by
  rw [show (fun tau' ↦ deriv (deriv (fun X' ↦ planeWaveOrder2 kappa Omega X' tau')) X) =
    fun tau' ↦ (-Complex.I * kappa) ^ 2 * planeWaveOrder2 kappa Omega X tau' from
    funext fun s ↦ planeWaveOrder2_deriv_X2 kappa Omega X s, deriv_const_mul_field,
    (planeWaveOrder2_hasDerivAt_tau kappa Omega X tau).deriv]
  ring

/-- Complexified dimensionalized second-order effective differential operator for Model 1
(`\eqref{eq:final_eff_eq_rho1}`, L752 & L813). -/
noncomputable def secondOrderOpDimComplex (sigma0Bar gammaBar h vm b1 b2 : ℝ)
    (Psi : ℝ → ℝ → ℂ) (X tau : ℝ) : ℂ :=
  (gammaBar : ℂ) * deriv (fun tau' ↦ Psi X tau') tau -
    ((sigma0Bar + h ^ 2 * vm ^ 2 * gammaBar ^ 2 * b2 : ℝ) : ℂ) *
      deriv (deriv (fun X' ↦ Psi X' tau)) X -
    2 * h ^ 2 * vm * gammaBar * b1 * deriv (deriv (deriv (fun X' ↦ Psi X' tau))) X -
    h ^ 2 * gammaBar * b1 * deriv (fun tau' ↦ deriv (deriv (fun X' ↦ Psi X' tau')) X) tau

theorem secondOrderOpDimComplex_def (sigma0Bar gammaBar h vm b1 b2 : ℝ)
    (Psi : ℝ → ℝ → ℂ) (X tau : ℝ) :
    secondOrderOpDimComplex sigma0Bar gammaBar h vm b1 b2 Psi X tau =
      (gammaBar : ℂ) * deriv (fun tau' ↦ Psi X tau') tau -
        ((sigma0Bar + h ^ 2 * vm ^ 2 * gammaBar ^ 2 * b2 : ℝ) : ℂ) *
          deriv (deriv (fun X' ↦ Psi X' tau)) X -
        2 * h ^ 2 * vm * gammaBar * b1 * deriv (deriv (deriv (fun X' ↦ Psi X' tau))) X -
        h ^ 2 * gammaBar * b1 *
          deriv (fun tau' ↦ deriv (deriv (fun X' ↦ Psi X' tau')) X) tau := by
  unfold secondOrderOpDimComplex; rfl

/-- Inserting the harmonic plane wave $\exp(\mathrm{i}(\Omega \tau - \kappa X))$ into the
complexified Model 1 operator yields `effectiveDispersionPoly` times the plane wave (L813–L816). -/
theorem secondOrderOpDimComplex_planeWaveOrder2 (sigma0Bar gammaBar h vm b1 b2 kappa : ℝ)
    (Omega : ℂ) (X tau : ℝ) :
    secondOrderOpDimComplex sigma0Bar gammaBar h vm b1 b2 (planeWaveOrder2 kappa Omega) X tau =
      effectiveDispersionPoly sigma0Bar gammaBar h vm b1 b2 kappa Omega *
        Complex.exp (Complex.I * (Omega * tau - kappa * X)) := by
  rw [secondOrderOpDimComplex_def, (planeWaveOrder2_hasDerivAt_tau kappa Omega X tau).deriv,
    planeWaveOrder2_deriv_X2, planeWaveOrder2_deriv_X3, planeWaveOrder2_deriv_tauX2,
    effectiveDispersionPoly_def, planeWaveOrder2_def]
  push_cast
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring, hI2, neg_one_mul]
  linear_combination
    (-(sigma0Bar + h ^ 2 * vm ^ 2 * gammaBar ^ 2 * b2 : ℂ) * kappa ^ 2 *
      Complex.exp (Complex.I * (Omega * tau - kappa * X)) -
      h ^ 2 * gammaBar * b1 * Complex.I * Omega * kappa ^ 2 *
      Complex.exp (Complex.I * (Omega * tau - kappa * X))) * hI2 +
    (2 * h ^ 2 * vm * gammaBar * b1 * kappa ^ 3 *
      Complex.exp (Complex.I * (Omega * tau - kappa * X))) * hI3

/-- Exact dispersion equivalence (`\eqref{eq:DD_order2}`, L813–L826): for $\bar\gamma > 0$ and
$\beta_1 \ge 0$, `planeWaveOrder2 kappa Omega` solves the complexified Model 1 effective PDE
everywhere iff `Omega = effectiveDispersionOmega sigma0Bar gammaBar h vm b1 b2 kappa`. -/
theorem planeWaveOrder2_solves_iff {sigma0Bar gammaBar h vm b1 b2 kappa : ℝ}
    (hγ : 0 < gammaBar) (hb1 : 0 ≤ b1) (Omega : ℂ) :
    (∀ X tau : ℝ,
        secondOrderOpDimComplex sigma0Bar gammaBar h vm b1 b2
          (planeWaveOrder2 kappa Omega) X tau = 0) ↔
      Omega = effectiveDispersionOmega sigma0Bar gammaBar h vm b1 b2 kappa := by
  rw [← effectiveDispersionPoly_eq_zero_iff hγ hb1 Omega]
  refine ⟨fun h0 ↦ ?_, fun h0 X tau ↦ ?_⟩
  · have h00 := h0 0 0
    rw [secondOrderOpDimComplex_planeWaveOrder2] at h00
    exact (mul_eq_zero.mp h00).resolve_right (Complex.exp_ne_zero _)
  · rw [secondOrderOpDimComplex_planeWaveOrder2, h0, zero_mul]

/-- The real part of the dispersed plane wave is a non-trivial classical $C^3$ solution of the
real Model 1 second-order effective PDE `\eqref{eq:final_eff_eq_rho1}`. -/
theorem realPlaneWaveOrder2_isSecondOrderSolDim {sigma0Bar gammaBar h vm b1 b2 kappa : ℝ}
    (hγ : 0 < gammaBar) (hb1 : 0 ≤ b1) :
    let Omega := effectiveDispersionOmega sigma0Bar gammaBar h vm b1 b2 kappa
    IsSecondOrderSolDim sigma0Bar gammaBar h vm b1 b2
      (fun X tau ↦ (planeWaveOrder2 kappa Omega X tau).re) ∧
      (planeWaveOrder2 kappa Omega 0 0).re = 1 := by
  intro Omega
  have hof1 : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ (p.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hof2 : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ (p.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  have hphase_cd : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦
      Complex.I * (Omega * (p.2 : ℂ) - (kappa : ℂ) * (p.1 : ℂ))) :=
    (contDiff_const (c := Complex.I)).mul
      (((contDiff_const (c := Omega)).mul hof2).sub
        ((contDiff_const (c := (kappa : ℂ))).mul hof1))
  have hpsi_cd : ContDiff ℝ 3 (Function.uncurry (planeWaveOrder2 kappa Omega)) := by
    rw [show Function.uncurry (planeWaveOrder2 kappa Omega) = (fun p : ℝ × ℝ ↦
        Complex.exp (Complex.I * (Omega * (p.2 : ℂ) - (kappa : ℂ) * (p.1 : ℂ))))
      from funext fun ⟨X, tau⟩ ↦ by simp [Function.uncurry, planeWaveOrder2_def]]
    exact hphase_cd.cexp
  have hderiv_re : ∀ {f : ℝ → ℂ}, Differentiable ℝ f → ∀ z : ℝ,
      deriv (fun s ↦ (f s).re) z = (deriv f z).re := fun {f} hf z ↦
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt z (hf z).hasDerivAt).deriv
  have hdiff_X : ∀ s : ℝ, Differentiable ℝ (fun X' ↦ planeWaveOrder2 kappa Omega X' s) :=
    fun s X' ↦ (planeWaveOrder2_hasDerivAt_X kappa Omega X' s).differentiableAt
  have hdiff_tau : ∀ X' : ℝ, Differentiable ℝ (fun tau' ↦ planeWaveOrder2 kappa Omega X' tau') :=
    fun X' s ↦ (planeWaveOrder2_hasDerivAt_tau kappa Omega X' s).differentiableAt
  refine ⟨(isSecondOrderSolDim_def _ _ _ _ _ _ _).mpr
    ⟨Complex.reCLM.contDiff.comp hpsi_cd, fun X tau ↦ ?_⟩, by simp [planeWaveOrder2_def]⟩
  have hd_X1 : ∀ s : ℝ, deriv (fun X'' ↦ planeWaveOrder2 kappa Omega X'' s) =
      fun X'' ↦ (-Complex.I * kappa) * planeWaveOrder2 kappa Omega X'' s :=
    fun s ↦ funext fun X' ↦ (planeWaveOrder2_hasDerivAt_X kappa Omega X' s).deriv
  have hd_X2 : ∀ s : ℝ, deriv (deriv (fun X'' ↦ planeWaveOrder2 kappa Omega X'' s)) =
      fun X'' ↦ (-Complex.I * kappa) ^ 2 * planeWaveOrder2 kappa Omega X'' s :=
    fun s ↦ funext fun X' ↦ planeWaveOrder2_deriv_X2 kappa Omega X' s
  have hr_X2 : ∀ s : ℝ, deriv (deriv (fun X' ↦ (planeWaveOrder2 kappa Omega X' s).re)) =
      fun X' ↦ (deriv (deriv (fun X'' ↦ planeWaveOrder2 kappa Omega X'' s)) X').re := fun s ↦ by
    rw [show deriv (fun X' ↦ (planeWaveOrder2 kappa Omega X' s).re) =
      fun X' ↦ (deriv (fun X'' ↦ planeWaveOrder2 kappa Omega X'' s) X').re from
      funext (hderiv_re (hdiff_X s))]
    exact funext (hderiv_re (by rw [hd_X1 s]; exact (hdiff_X s).const_mul _))
  have hr_X3 : deriv (deriv (deriv (fun X' ↦ (planeWaveOrder2 kappa Omega X' tau).re))) X =
      (deriv (deriv (deriv (fun X' ↦ planeWaveOrder2 kappa Omega X' tau))) X).re := by
    rw [hr_X2 tau]; exact hderiv_re (by rw [hd_X2 tau]; exact (hdiff_X tau).const_mul _) X
  have hr_tauX2 :
      deriv (fun tau' ↦ deriv (deriv (fun X' ↦ (planeWaveOrder2 kappa Omega X' tau').re)) X) tau =
        (deriv (fun tau' ↦
          deriv (deriv (fun X' ↦ planeWaveOrder2 kappa Omega X' tau')) X) tau).re := by
    rw [show (fun tau' ↦ deriv (deriv (fun X' ↦ (planeWaveOrder2 kappa Omega X' tau').re)) X) =
      fun tau' ↦ (deriv (deriv (fun X' ↦ planeWaveOrder2 kappa Omega X' tau')) X).re from
      funext fun s ↦ congrFun (hr_X2 s) X]
    exact hderiv_re (by rw [show (fun tau' ↦
      deriv (deriv (fun X' ↦ planeWaveOrder2 kappa Omega X' tau')) X) = _ from
      funext fun s ↦ planeWaveOrder2_deriv_X2 kappa Omega X s]; exact (hdiff_tau X).const_mul _) tau
  have hzero := (planeWaveOrder2_solves_iff (sigma0Bar := sigma0Bar) (h := h) (vm := vm)
    (b2 := b2) (kappa := kappa) hγ hb1 Omega).mpr rfl X tau
  rw [secondOrderOpDim_def, hderiv_re (hdiff_tau X) tau, congrFun (hr_X2 tau) X, hr_X3, hr_tauX2]
  have hre_op : (secondOrderOpDimComplex sigma0Bar gammaBar h vm b1 b2
      (planeWaveOrder2 kappa Omega) X tau).re =
      gammaBar * (deriv (fun tau' ↦ planeWaveOrder2 kappa Omega X tau') tau).re -
        (sigma0Bar + h ^ 2 * vm ^ 2 * gammaBar ^ 2 * b2) *
          (deriv (deriv (fun X' ↦ planeWaveOrder2 kappa Omega X' tau)) X).re -
        2 * h ^ 2 * vm * gammaBar * b1 *
          (deriv (deriv (deriv (fun X' ↦ planeWaveOrder2 kappa Omega X' tau))) X).re -
        h ^ 2 * gammaBar * b1 *
          (deriv (fun tau' ↦
            deriv (deriv (fun X' ↦ planeWaveOrder2 kappa Omega X' tau')) X) tau).re := by
    rw [secondOrderOpDimComplex_def]; simp [← Complex.ofReal_pow, mul_assoc]
  rw [← hre_op, hzero, Complex.zero_re]

/-- Complexified dimensionalized second-order effective PDE operator for Model 2 at constant
$\bar{\sigma}$ (`\eqref{eq:final_eff_eq_adv}`, L958 & L972). -/
noncomputable def advSecondOrderOpDimComplex (cBar sigmaBar rho0Bar h vm b3 : ℝ)
    (Psi : ℝ → ℝ → ℂ) (X tau : ℝ) : ℂ :=
  (cBar * rho0Bar : ℂ) * deriv (fun tau' ↦ Psi X tau') tau -
    ((sigmaBar + h ^ 2 * vm ^ 2 * (cBar ^ 2 / sigmaBar) * b3 : ℝ) : ℂ) *
      deriv (deriv (fun X' ↦ Psi X' tau)) X -
    ((2 * h ^ 2 * vm * (cBar / rho0Bar) * b3 : ℝ) : ℂ) *
      deriv (deriv (deriv (fun X' ↦ Psi X' tau))) X -
    ((h ^ 2 * (cBar / rho0Bar) * b3 : ℝ) : ℂ) *
      deriv (fun tau' ↦ deriv (deriv (fun X' ↦ Psi X' tau')) X) tau

theorem advSecondOrderOpDimComplex_def (cBar sigmaBar rho0Bar h vm b3 : ℝ)
    (Psi : ℝ → ℝ → ℂ) (X tau : ℝ) :
    advSecondOrderOpDimComplex cBar sigmaBar rho0Bar h vm b3 Psi X tau =
      (cBar * rho0Bar : ℂ) * deriv (fun tau' ↦ Psi X tau') tau -
        ((sigmaBar + h ^ 2 * vm ^ 2 * (cBar ^ 2 / sigmaBar) * b3 : ℝ) : ℂ) *
          deriv (deriv (fun X' ↦ Psi X' tau)) X -
        ((2 * h ^ 2 * vm * (cBar / rho0Bar) * b3 : ℝ) : ℂ) *
          deriv (deriv (deriv (fun X' ↦ Psi X' tau))) X -
        ((h ^ 2 * (cBar / rho0Bar) * b3 : ℝ) : ℂ) *
          deriv (fun tau' ↦ deriv (deriv (fun X' ↦ Psi X' tau')) X) tau := by
  unfold advSecondOrderOpDimComplex; rfl

/-- Complex frequency $\Omega(\kappa)$ solving Model 2 dispersion relation
`dispersionAdvSigmaOne` (L972). -/
noncomputable def advDispersionOmega (cBar gamma0Bar sigmaBar rho0Bar vm h b3 kappa : ℝ) : ℂ :=
  ⟨2 * h ^ 2 * vm * (cBar / rho0Bar) * b3 * kappa ^ 3 /
      (gamma0Bar + h ^ 2 * (cBar / rho0Bar) * b3 * kappa ^ 2),
   (sigmaBar + h ^ 2 * vm ^ 2 * (cBar ^ 2 / sigmaBar) * b3) * kappa ^ 2 /
      (gamma0Bar + h ^ 2 * (cBar / rho0Bar) * b3 * kappa ^ 2)⟩

theorem advDispersionOmega_def (cBar gamma0Bar sigmaBar rho0Bar vm h b3 kappa : ℝ) :
    advDispersionOmega cBar gamma0Bar sigmaBar rho0Bar vm h b3 kappa =
      ⟨2 * h ^ 2 * vm * (cBar / rho0Bar) * b3 * kappa ^ 3 /
          (gamma0Bar + h ^ 2 * (cBar / rho0Bar) * b3 * kappa ^ 2),
       (sigmaBar + h ^ 2 * vm ^ 2 * (cBar ^ 2 / sigmaBar) * b3) * kappa ^ 2 /
          (gamma0Bar + h ^ 2 * (cBar / rho0Bar) * b3 * kappa ^ 2)⟩ := by
  unfold advDispersionOmega; rfl

@[simp]
theorem advDispersionOmega_re (cBar gamma0Bar sigmaBar rho0Bar vm h b3 kappa : ℝ) :
    (advDispersionOmega cBar gamma0Bar sigmaBar rho0Bar vm h b3 kappa).re =
      2 * h ^ 2 * vm * (cBar / rho0Bar) * b3 * kappa ^ 3 /
        (gamma0Bar + h ^ 2 * (cBar / rho0Bar) * b3 * kappa ^ 2) := by
  rw [advDispersionOmega_def]

@[simp]
theorem advDispersionOmega_im (cBar gamma0Bar sigmaBar rho0Bar vm h b3 kappa : ℝ) :
    (advDispersionOmega cBar gamma0Bar sigmaBar rho0Bar vm h b3 kappa).im =
      (sigmaBar + h ^ 2 * vm ^ 2 * (cBar ^ 2 / sigmaBar) * b3) * kappa ^ 2 /
        (gamma0Bar + h ^ 2 * (cBar / rho0Bar) * b3 * kappa ^ 2) := by
  rw [advDispersionOmega_def]

/-- Inserting the harmonic plane wave $\exp(\mathrm{i}(\Omega \tau - \kappa X))$ into the
complexified Model 2 operator yields `dispersionAdvSigmaOne` LHS times the plane wave (L972). -/
theorem advSecondOrderOpDimComplex_planeWaveOrder2
    (cBar sigmaBar rho0Bar h vm b3 kappa : ℝ) (Omega : ℂ) (X tau : ℝ) :
    advSecondOrderOpDimComplex cBar sigmaBar rho0Bar h vm b3 (planeWaveOrder2 kappa Omega) X tau =
      (Complex.I * ((cBar * rho0Bar : ℝ) : ℂ) * Omega +
        ((sigmaBar + h ^ 2 * vm ^ 2 * (cBar ^ 2 / sigmaBar) * b3 : ℝ) : ℂ) * (kappa : ℂ) ^ 2 -
        ((2 * h ^ 2 * vm * (cBar / rho0Bar) * b3 : ℝ) : ℂ) * Complex.I * (kappa : ℂ) ^ 3 +
        ((h ^ 2 * (cBar / rho0Bar) * b3 : ℝ) : ℂ) * Complex.I * Omega * (kappa : ℂ) ^ 2) *
        Complex.exp (Complex.I * (Omega * tau - kappa * X)) := by
  rw [advSecondOrderOpDimComplex_def, (planeWaveOrder2_hasDerivAt_tau kappa Omega X tau).deriv,
    planeWaveOrder2_deriv_X2, planeWaveOrder2_deriv_X3, planeWaveOrder2_deriv_tauX2,
    planeWaveOrder2_def]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring, hI2, neg_one_mul]
  push_cast
  linear_combination
    (-(((sigmaBar : ℂ) + (h : ℂ) ^ 2 * (vm : ℂ) ^ 2 * ((cBar : ℂ) ^ 2 / sigmaBar) * b3) *
        (kappa : ℂ) ^ 2 +
      ((h : ℂ) ^ 2 * ((cBar : ℂ) / rho0Bar) * b3) * Complex.I * Omega * (kappa : ℂ) ^ 2) *
      Complex.exp (Complex.I * (Omega * tau - kappa * X))) * hI2 +
    (((2 * (h : ℂ) ^ 2 * vm * ((cBar : ℂ) / rho0Bar) * b3) * (kappa : ℂ) ^ 3 *
      Complex.exp (Complex.I * (Omega * tau - kappa * X)))) * hI3

/-- Exact plane-wave dispersion equivalence for Model 2 (L972). -/
theorem planeWaveOrder2_solves_adv_iff {cBar sigmaBar rho0Bar h vm b3 kappa : ℝ}
    (hdenom : cBar * rho0Bar + h ^ 2 * (cBar / rho0Bar) * b3 * kappa ^ 2 ≠ 0) (Omega : ℂ) :
    (∀ X tau : ℝ,
        advSecondOrderOpDimComplex cBar sigmaBar rho0Bar h vm b3
          (planeWaveOrder2 kappa Omega) X tau = 0) ↔
      Omega = advDispersionOmega cBar (cBar * rho0Bar) sigmaBar rho0Bar vm h b3 kappa := by
  have hdisp : (∀ X tau : ℝ,
      advSecondOrderOpDimComplex cBar sigmaBar rho0Bar h vm b3
        (planeWaveOrder2 kappa Omega) X tau = 0) ↔
      dispersionAdvSigmaOne cBar (cBar * rho0Bar) sigmaBar rho0Bar vm h b3 Omega kappa := by
    rw [dispersionAdvSigmaOne_iff]
    refine ⟨fun h0 ↦ ?_, fun h0 X tau ↦ ?_⟩
    · have h00 := h0 0 0
      rw [advSecondOrderOpDimComplex_planeWaveOrder2] at h00
      simpa [mul_assoc] using (mul_eq_zero.mp h00).resolve_right (Complex.exp_ne_zero _)
    · rw [advSecondOrderOpDimComplex_planeWaveOrder2]
      push_cast at h0 ⊢
      rw [h0, zero_mul]
  rw [hdisp, dispersionAdvSigmaOne_re_im hdenom, advDispersionOmega_def, Complex.ext_iff]

end HarmonicDispersion

end Papers.arxiv_2407_08456
