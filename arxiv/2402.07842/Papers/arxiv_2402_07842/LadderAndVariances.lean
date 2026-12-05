module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yamen Hamdouni, "Exact lower bound of the
   uncertainty principle product for the harmonic oscillator with position-momentum coupling",
   arXiv:2402.07842 (v1), https://arxiv.org/abs/2402.07842v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07842.Wavefunctions

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Ladder Operator Construction, Fock-State Variances, and Coherent States

Formalizes Sections 2 and 3 of Yamen Hamdouni (`arXiv:2402.07842v1`, `main.tex` L84–187):
the construction and uniqueness of the ladder operators $\hat{a}$ and $\hat{a}^\dagger$,
inverse relations for $\hat{p}$ and $\hat{x}$, Fock-state moments, variances, covariance, and
uncertainty products, and coherent states on $\mathcal{S}(\mathbb{R}, \mathbb{C})$ saturating
the Robertson–Schrödinger bound.

## Main declarations

- `Papers.arxiv_2402_07842.thetaParam`, `gammaParam`, `linearLadderOp`, `linearLadderAdjOp`:
  parameterization and linear ladder ansatz on $\mathcal{S}(\mathbb{R}, \mathbb{C})$.
- `Papers.arxiv_2402_07842.pOp_eq_ladder`, `xOp_eq_ladder`: inverse expressions for
  momentum and position in terms of $\hat{a}$ and $\hat{a}^\dagger$.
- `Papers.arxiv_2402_07842.expectationValue_pSqOp_fockState`, `variance_xOp_fockState`,
  `variance_pOp_fockState`, `stdDev_mul_fockState`, `covariance_xOp_pOp_fockState`:
  Fock-state moments, variances, uncertainty product, and covariance.
- `Papers.arxiv_2402_07842.uncoupledCoherentState`, `coherentState`,
  `annihilationOp_coherentState`: Schwartz coherent states $|\alpha\rangle$.
- `Papers.arxiv_2402_07842.variance_xOp_coherentState`, `variance_pOp_coherentState`,
  `stdDev_mul_coherentState`, `covariance_xOp_pOp_coherentState`,
  `robertson_schrodinger_coherentState`, `stdDev_mul_ge_of_abs_covariance`: coherent-state
  variances, saturation, and conditional Robertson–Schrödinger lower bound.

## Source correspondence

- `main.tex` (`arXiv:2402.07842v1`, Sec. 2–3, L84–187):
  - Eq. (16)–(17) (`\label{norm}`, L93, L98): `linearLadderOp`, `linearLadderOp_commutator`,
    `thetaParam_gammaParam_norm`
  - Eq. (18)–(23) (L102–119): `groundState_annihilation_iff`, `gammaParam_thetaParam_unique`,
    `thetaParam_eq`, `gammaParam`, `annihilationOp_eq_linearLadderOp`,
    `creationOp_eq_linearLadderOp_adj`
  - Eq. (24)–(25) (`\label{pp1}`, L123–124): `pOp_eq_ladder`, `xOp_eq_ladder`
  - Eq. (26)–(31) (L127–152): `expectationValue_xOp_fockState`, `expectationValue_pOp_fockState`,
    `expectationValue_pSqOp_fockState`, `expectationValue_xSqOp_fockState`,
    `variance_pOp_fockState`, `variance_xOp_fockState`, `stdDev_mul_fockState`,
    `stdDev_mul_fockState_ge_zero`, `uncertaintyLowerBound_eq`, `stdDev_mul_ge_of_abs_covariance`
  - Eq. (32)–(39) (L157–185): `annihilationOp_coherentState`,
    `expectationValue_pOp_coherentState`, `expectationValue_pSqOp_coherentState`,
    `variance_pOp_coherentState`, `expectationValue_xOp_coherentState`,
    `expectationValue_xSqOp_coherentState`, `variance_xOp_coherentState`,
    `stdDev_mul_coherentState`

## Formalization Notes

- Eq. (19) (`main.tex` L106) carries an extraneous $\hbar$; `groundState_annihilation_iff` states
  the repaired condition without $\hbar$.
- Eq. (25) (`main.tex` L124) misplaces $m$ in the numerator under the square root; `xOp_eq_ladder`
  states the repaired prefactor $\sqrt{\hbar/(2m\Omega)}$.
- Eq. (30)–(31) (`main.tex` L145–152) are verified on Fock and coherent states.
- Eq. (34) (`main.tex` L165) omits an opening parenthesis before $2|\alpha|^2 \sin^2\phi$.
-/

public section

noncomputable section

open MeasureTheory SchwartzMap ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2402_07842

/-! ### 1. Ladder Operator Construction and Inverse Relations -/

/-- Momentum coefficient $\theta = (2 m \hbar \Omega)^{-1/2}$ in the ladder ansatz. -/
def thetaParam (m ω μ ħ : ℝ) : ℝ := (Real.sqrt (2 * m * ħ * effFreq ω μ))⁻¹

theorem thetaParam_def (m ω μ ħ : ℝ) :
    thetaParam m ω μ ħ = (Real.sqrt (2 * m * ħ * effFreq ω μ))⁻¹ := thetaParam.eq_1 m ω μ ħ

/-- Positivity of the ladder parameter $\theta = (2 m \hbar \Omega)^{-1/2}$ under $m, \hbar > 0$ and
$|\mu| < \omega$. -/
theorem thetaParam_pos {m ω μ ħ : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) :
    0 < thetaParam m ω μ ħ := by
  rw [thetaParam_def]; have hΩ : 0 < effFreq ω μ := effFreq_pos hμ; positivity

/-- Equivalent radical form $\theta = (\sqrt{2m\hbar}(\omega^2 - \mu^2)^{1/4})^{-1}$. -/
theorem thetaParam_eq {m ω μ ħ : ℝ} (hm : 0 ≤ m) (hħ : 0 ≤ ħ) (hμ : |μ| ≤ ω) :
    thetaParam m ω μ ħ = (Real.sqrt (2 * m * ħ) * (ω ^ 2 - μ ^ 2) ^ (1 / 4 : ℝ))⁻¹ := by
  rw [thetaParam_def, sqrt_ladder_denom_eq hm hħ hμ]

/-- Position coefficient $\gamma = \theta m (\mu - i\Omega)$ in the ladder ansatz. -/
def gammaParam (m ω μ ħ : ℝ) : ℂ :=
  (thetaParam m ω μ ħ : ℂ) * (m : ℂ) * ((μ : ℂ) - Complex.I * (effFreq ω μ : ℂ))

theorem gammaParam_def (m ω μ ħ : ℝ) :
    gammaParam m ω μ ħ =
      (thetaParam m ω μ ħ : ℂ) * (m : ℂ) * ((μ : ℂ) - Complex.I * (effFreq ω μ : ℂ)) :=
  gammaParam.eq_1 m ω μ ħ

@[simp]
theorem gammaParam_re (m ω μ ħ : ℝ) :
    (gammaParam m ω μ ħ).re = thetaParam m ω μ ħ * m * μ := by
  rw [gammaParam_def]; simp [Complex.mul_re]

@[simp]
theorem gammaParam_im (m ω μ ħ : ℝ) :
    (gammaParam m ω μ ħ).im = -(thetaParam m ω μ ħ * m * effFreq ω μ) := by
  rw [gammaParam_def]; simp [Complex.mul_im]

/-- Linear ladder operator $\hat{a} = i(\gamma \hat{x} + \theta \hat{p})$ on
$\mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
def linearLadderOp (γ θ : ℂ) (ħ : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  Complex.I • (γ • xOp + θ • pOp ħ)

theorem linearLadderOp_def (γ θ : ℂ) (ħ : ℝ) :
    linearLadderOp γ θ ħ = Complex.I • (γ • xOp + θ • pOp ħ) := linearLadderOp.eq_1 γ θ ħ

@[simp]
theorem linearLadderOp_apply_apply (γ θ : ℂ) (ħ : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    linearLadderOp γ θ ħ f x =
      Complex.I * γ * ((x : ℂ) * f x) + θ * (ħ : ℂ) * deriv f x := by
  rw [linearLadderOp_def]
  simp only [smul_apply, add_apply, xOp_apply_apply, pOp_apply_apply, smul_eq_mul]
  linear_combination -(θ * (ħ : ℂ) * deriv f x) * Complex.I_sq

/-- Formal $L^2$-adjoint linear ladder operator
$\hat{a}^\dagger = -i(\gamma^* \hat{x} + \theta^* \hat{p})$ on
$\mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
def linearLadderAdjOp (γ θ : ℂ) (ħ : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  -Complex.I • (starRingEnd ℂ γ • xOp + starRingEnd ℂ θ • pOp ħ)

theorem linearLadderAdjOp_def (γ θ : ℂ) (ħ : ℝ) :
    linearLadderAdjOp γ θ ħ =
      -Complex.I • (starRingEnd ℂ γ • xOp + starRingEnd ℂ θ • pOp ħ) :=
  linearLadderAdjOp.eq_1 γ θ ħ

@[simp]
theorem linearLadderAdjOp_apply_apply (γ θ : ℂ) (ħ : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    linearLadderAdjOp γ θ ħ f x =
      -Complex.I * starRingEnd ℂ γ * ((x : ℂ) * f x) -
        starRingEnd ℂ θ * (ħ : ℂ) * deriv f x := by
  rw [linearLadderAdjOp_def]
  simp only [smul_apply, add_apply, xOp_apply_apply, pOp_apply_apply, smul_eq_mul]
  linear_combination (starRingEnd ℂ θ * (ħ : ℂ) * deriv f x) * Complex.I_sq

/-- Formal adjoint relation between `linearLadderOp` and `linearLadderAdjOp` on `SchwartzL2`. -/
theorem inner_linearLadderOp_toSchwartzL2 (γ θ : ℂ) (ħ : ℝ) (f g : 𝓢(ℝ, ℂ)) :
    ⟪toSchwartzL2 f, toSchwartzL2 (linearLadderOp γ θ ħ g)⟫_ℂ =
      ⟪toSchwartzL2 (linearLadderAdjOp γ θ ħ f), toSchwartzL2 g⟫_ℂ := by
  rw [linearLadderOp_def, linearLadderAdjOp_def]
  simp only [smul_apply, add_apply, toSchwartzL2_smul, toSchwartzL2_add, inner_smul_right,
    inner_smul_left, inner_add_right, inner_add_left, map_neg, Complex.conj_I,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [inner_xOp_toSchwartzL2 f g, inner_pOp_toSchwartzL2 ħ f g]; ring

/-- Commutator identity for the linear ladder ansatz:
$[\hat{a}, \hat{a}^\dagger] = 2\hbar\,\mathrm{Im}(\theta \gamma^*)\,\mathrm{id}$. -/
theorem linearLadderOp_commutator (γ θ : ℂ) (ħ : ℝ) :
    (linearLadderOp γ θ ħ).comp (linearLadderAdjOp γ θ ħ) -
        (linearLadderAdjOp γ θ ħ).comp (linearLadderOp γ θ ħ) =
      ((2 * ħ * (θ * starRingEnd ℂ γ).im : ℝ) : ℂ) •
        ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  have hscalar : (γ * starRingEnd ℂ θ - θ * starRingEnd ℂ γ) * (Complex.I * (ħ : ℂ)) =
      ((2 * ħ * (θ * starRingEnd ℂ γ).im : ℝ) : ℂ) := by
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im] <;>
      ring
  have hI : ∀ a b : ℂ, Complex.I * (a * (-Complex.I * b)) = a * b := fun a b ↦ by
    calc Complex.I * (a * (-Complex.I * b))
      _ = -(Complex.I * Complex.I) * (a * b) := by ring
      _ = a * b := by rw [Complex.I_mul_I]; ring
  have hI' : ∀ a b : ℂ, -Complex.I * (a * (Complex.I * b)) = b * a := fun a b ↦ by
    calc -Complex.I * (a * (Complex.I * b))
      _ = -(Complex.I * Complex.I) * (b * a) := by ring
      _ = b * a := by rw [Complex.I_mul_I]; ring
  apply ContinuousLinearMap.ext
  intro f
  simp only [sub_apply, comp_apply, smul_apply, id_apply, linearLadderOp_def,
    linearLadderAdjOp_def, add_apply]
  have hf_comm : xOp (pOp ħ f) - pOp ħ (xOp f) = (Complex.I * (ħ : ℂ)) • f := by
    simpa [sub_apply, comp_apply, smul_apply, id_apply] using
      congrArg (fun T ↦ T f) (commutator_xOp_pOp ħ)
  calc
    Complex.I • (γ • xOp (-Complex.I • (starRingEnd ℂ γ • xOp f + starRingEnd ℂ θ • pOp ħ f)) +
          θ • pOp ħ (-Complex.I • (starRingEnd ℂ γ • xOp f + starRingEnd ℂ θ • pOp ħ f))) -
        -Complex.I • (starRingEnd ℂ γ • xOp (Complex.I • (γ • xOp f + θ • pOp ħ f)) +
          starRingEnd ℂ θ • pOp ħ (Complex.I • (γ • xOp f + θ • pOp ħ f)))
      = (γ * starRingEnd ℂ θ - θ * starRingEnd ℂ γ) • (xOp (pOp ħ f) - pOp ħ (xOp f)) := by
        simp only [map_smul, map_add, smul_add, smul_smul, hI, hI']; module
    _ = ((γ * starRingEnd ℂ θ - θ * starRingEnd ℂ γ) * (Complex.I * (ħ : ℂ))) • f := by
        rw [hf_comm, smul_smul]
    _ = ((2 * ħ * (θ * starRingEnd ℂ γ).im : ℝ) : ℂ) • f := by rw [hscalar]

/-- Normalization identity $2\hbar\,\mathrm{Im}(\theta \gamma^*) = 1$ for `thetaParam` and
`gammaParam`. -/
theorem thetaParam_gammaParam_norm {m ω μ ħ : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) :
    2 * ħ * ((thetaParam m ω μ ħ : ℂ) * starRingEnd ℂ (gammaParam m ω μ ħ)).im = 1 := by
  have hΩ : 0 < effFreq ω μ := effFreq_pos hμ
  have hsq : thetaParam m ω μ ħ ^ 2 = (2 * m * ħ * effFreq ω μ)⁻¹ := by
    rw [thetaParam_def, inv_pow, Real.sq_sqrt (by positivity)]
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_im, zero_mul, add_zero,
    gammaParam_im]
  calc
    2 * ħ * (thetaParam m ω μ ħ * -(-(thetaParam m ω μ ħ * m * effFreq ω μ)))
      = 2 * m * ħ * effFreq ω μ * thetaParam m ω μ ħ ^ 2 := by ring
    _ = 1 := by rw [hsq]; field_simp [hm.ne', hħ.ne', hΩ.ne']

private lemma hasDerivAt_fockState_zero {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (x : ℝ) :
    HasDerivAt (fockState m ω μ ħ hm hħ hμ 0)
      (-2 * charParam m ω μ ħ * (x : ℂ) * fockState m ω μ ħ hm hħ hμ 0 x) x := by
  rw [funext (fockState_zero_apply hm hħ hμ)]
  have hx : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have hq : HasDerivAt (fun y : ℝ ↦ -charParam m ω μ ħ * (y : ℂ) ^ 2)
      (-2 * charParam m ω μ ħ * (x : ℂ)) x := by
    convert ((hx.pow 2).const_mul (-charParam m ω μ ħ)) using 1; simp; ring
  convert (hq.cexp.const_mul _) using 1; ring

/-- Repaired ground-state annihilation criterion:
$\hat{a}\psi_0 = 0 \iff \gamma + i m \theta (i\mu + \Omega) = 0$. -/
theorem groundState_annihilation_iff {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (γ θ : ℂ) :
    linearLadderOp γ θ ħ (fockState m ω μ ħ hm hħ hμ 0) = 0 ↔
      γ + Complex.I * (m : ℂ) * θ * (Complex.I * (μ : ℂ) + (effFreq ω μ : ℂ)) = 0 := by
  have hpt : ∀ x : ℝ, linearLadderOp γ θ ħ (fockState m ω μ ħ hm hħ hμ 0) x =
      Complex.I * (γ + Complex.I * (m : ℂ) * θ * (Complex.I * (μ : ℂ) + (effFreq ω μ : ℂ))) *
        ((x : ℂ) * fockState m ω μ ħ hm hħ hμ 0 x) := fun x ↦ by
    rw [linearLadderOp_apply_apply, (hasDerivAt_fockState_zero hm hħ hμ x).deriv, charParam_def]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hħ.ne']
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    ring_nf; rw [Complex.I_sq, hI3]; ring
  constructor
  · intro h
    have h1 := congrArg (fun f : 𝓢(ℝ, ℂ) ↦ f 1) h
    rw [hpt 1, zero_apply] at h1
    have hΩ : 0 < effFreq ω μ := effFreq_pos hμ
    have hc_ne : (((m * effFreq ω μ / (Real.pi * ħ)) ^ (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hx_ne : (1 : ℂ) * fockState m ω μ ħ hm hħ hμ 0 1 ≠ 0 := by
      rw [one_mul, fockState_zero_apply]; exact mul_ne_zero hc_ne (Complex.exp_ne_zero _)
    rcases mul_eq_zero.mp h1 with hI | hbad
    · rcases mul_eq_zero.mp hI with hI' | hcoef
      · exact absurd hI' Complex.I_ne_zero
      · exact hcoef
    · exact absurd hbad hx_ne
  · intro hcoef; ext x; rw [hpt x, hcoef, mul_zero, zero_mul]; rfl

/-- `gammaParam` and `thetaParam` satisfy ground-state annihilation, commutator normalization,
and real positivity $\theta > 0$. -/
theorem gammaParam_thetaParam_satisfies {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) :
    linearLadderOp (gammaParam m ω μ ħ) (thetaParam m ω μ ħ : ℂ) ħ
        (fockState m ω μ ħ hm hħ hμ 0) = 0 ∧
      2 * ħ * ((thetaParam m ω μ ħ : ℂ) * starRingEnd ℂ (gammaParam m ω μ ħ)).im = 1 ∧
      (thetaParam m ω μ ħ : ℂ).im = 0 ∧ 0 < (thetaParam m ω μ ħ : ℂ).re := by
  refine ⟨?_, thetaParam_gammaParam_norm hm hħ hμ, Complex.ofReal_im _, ?_⟩
  · rw [groundState_annihilation_iff, gammaParam_def]; ring_nf; rw [Complex.I_sq]; ring
  · simpa using thetaParam_pos hm hħ hμ

/-- Uniqueness of `(gammaParam, thetaParam)` from ground-state annihilation, normalization,
reality of $\theta$, and $\theta > 0$. -/
theorem gammaParam_thetaParam_unique {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) {γ θ : ℂ}
    (hann : linearLadderOp γ θ ħ (fockState m ω μ ħ hm hħ hμ 0) = 0)
    (hnorm : 2 * ħ * (θ * starRingEnd ℂ γ).im = 1) (him : θ.im = 0) (hre : 0 < θ.re) :
    γ = gammaParam m ω μ ħ ∧ θ = (thetaParam m ω μ ħ : ℂ) := by
  have hθ_eq : θ = (θ.re : ℂ) := Complex.ext rfl him
  rw [groundState_annihilation_iff] at hann
  have hγ_eq : γ = (θ.re : ℂ) * (m : ℂ) * ((μ : ℂ) - Complex.I * (effFreq ω μ : ℂ)) := by
    rw [hθ_eq] at hann
    linear_combination hann - (θ.re : ℂ) * (m : ℂ) * (μ : ℂ) * Complex.I_sq
  have him_prod : (θ * starRingEnd ℂ γ).im = θ.re ^ 2 * m * effFreq ω μ := by
    rw [hθ_eq, hγ_eq]; simp [Complex.mul_im, Complex.mul_re]; ring
  rw [him_prod] at hnorm
  have hΩ : 0 < effFreq ω μ := effFreq_pos hμ
  have hsq : θ.re ^ 2 = thetaParam m ω μ ħ ^ 2 := by
    rw [thetaParam_def, inv_pow, Real.sq_sqrt (by positivity)]
    field_simp [hm.ne', hħ.ne', hΩ.ne']; linarith
  have hre_eq : θ.re = thetaParam m ω μ ħ := by
    have h1 := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq hre.le, Real.sqrt_sq (thetaParam_pos hm hħ hμ).le] at h1
  exact ⟨by rw [hγ_eq, hre_eq, gammaParam_def], by rw [hθ_eq, hre_eq]⟩

/-- Identification of `annihilationOp` with `linearLadderOp` at `(gammaParam, thetaParam)`. -/
theorem annihilationOp_eq_linearLadderOp (m ω μ ħ : ℝ) :
    annihilationOp m ω μ ħ =
      linearLadderOp (gammaParam m ω μ ħ) (thetaParam m ω μ ħ : ℂ) ħ := by
  ext f x
  rw [annihilationOp_apply_apply, linearLadderOp_apply_apply, gammaParam_def, thetaParam_def]
  push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- Identification of `creationOp` with `linearLadderAdjOp` at `(gammaParam, thetaParam)`. -/
theorem creationOp_eq_linearLadderOp_adj (m ω μ ħ : ℝ) :
    creationOp m ω μ ħ =
      linearLadderAdjOp (gammaParam m ω μ ħ) (thetaParam m ω μ ħ : ℂ) ħ := by
  ext f x
  rw [creationOp_apply_apply, linearLadderAdjOp_apply_apply, gammaParam_def, thetaParam_def]
  simp only [map_mul, Complex.conj_ofReal, map_sub, Complex.conj_I]
  push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- Inverse relation expressing momentum $\hat{p}$ in terms of $\hat{a}$ and $\hat{a}^\dagger$. -/
theorem pOp_eq_ladder {m ω μ ħ : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) :
    pOp ħ =
      (-Complex.I * ((Real.sqrt (m * ħ / (2 * effFreq ω μ)) : ℝ) : ℂ)) •
        ((effFreq ω μ : ℂ) • (annihilationOp m ω μ ħ - creationOp m ω μ ħ) -
          (Complex.I * (μ : ℂ)) • (annihilationOp m ω μ ħ + creationOp m ω μ ħ)) := by
  have hΩ : 0 < effFreq ω μ := effFreq_pos hμ
  have hsqrt : Real.sqrt (m * ħ / (2 * effFreq ω μ)) *
      (Real.sqrt (2 * m * ħ * effFreq ω μ))⁻¹ = (2 * effFreq ω μ)⁻¹ := by
    have hsq : (Real.sqrt (m * ħ / (2 * effFreq ω μ)) *
        (Real.sqrt (2 * m * ħ * effFreq ω μ))⁻¹) ^ 2 = ((2 * effFreq ω μ)⁻¹) ^ 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hm.ne', hħ.ne', hΩ.ne']
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  have hsqrt_c : ((Real.sqrt (m * ħ / (2 * effFreq ω μ)) : ℝ) : ℂ) *
      ((Real.sqrt (2 * m * ħ * effFreq ω μ) : ℂ)⁻¹) = ((2 * (effFreq ω μ : ℂ))⁻¹) := by
    exact_mod_cast hsqrt
  ext f x
  simp only [pOp_apply_apply, smul_apply, sub_apply, add_apply, annihilationOp_apply_apply,
    creationOp_apply_apply, smul_eq_mul]
  have hΩ_c : (effFreq ω μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩ.ne'
  calc
    -Complex.I * (ħ : ℂ) * deriv f x
      = -Complex.I * ((2 * (effFreq ω μ : ℂ))⁻¹ *
          (2 * (effFreq ω μ : ℂ) * (ħ : ℂ) * deriv f x)) := by field_simp [hΩ_c]
    _ = -Complex.I * (((Real.sqrt (m * ħ / (2 * effFreq ω μ)) : ℝ) : ℂ) *
          ((Real.sqrt (2 * m * ħ * effFreq ω μ) : ℂ)⁻¹) *
          (2 * (effFreq ω μ : ℂ) * (ħ : ℂ) * deriv f x)) := by rw [hsqrt_c]
    _ = _ := by ring

/-- Repaired inverse relation expressing position $\hat{x}$ in terms of $\hat{a}$ and
$\hat{a}^\dagger$. -/
theorem xOp_eq_ladder {m ω μ ħ : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) :
    xOp =
      ((Real.sqrt (ħ / (2 * m * effFreq ω μ)) : ℝ) : ℂ) •
        (annihilationOp m ω μ ħ + creationOp m ω μ ħ) := by
  have hΩ : 0 < effFreq ω μ := effFreq_pos hμ
  have hsqrt : Real.sqrt (ħ / (2 * m * effFreq ω μ)) *
      (Real.sqrt (2 * m * ħ * effFreq ω μ))⁻¹ = (2 * m * effFreq ω μ)⁻¹ := by
    have hsq : (Real.sqrt (ħ / (2 * m * effFreq ω μ)) *
        (Real.sqrt (2 * m * ħ * effFreq ω μ))⁻¹) ^ 2 = ((2 * m * effFreq ω μ)⁻¹) ^ 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hm.ne', hħ.ne', hΩ.ne']
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  have hsqrt_c : ((Real.sqrt (ħ / (2 * m * effFreq ω μ)) : ℝ) : ℂ) *
      ((Real.sqrt (2 * m * ħ * effFreq ω μ) : ℂ)⁻¹) =
      ((2 * (m : ℂ) * (effFreq ω μ : ℂ))⁻¹) := by exact_mod_cast hsqrt
  ext f x
  simp only [xOp_apply_apply, smul_apply, add_apply, annihilationOp_apply_apply,
    creationOp_apply_apply, smul_eq_mul]
  have hm_c : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hΩ_c : (effFreq ω μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩ.ne'
  calc
    (x : ℂ) * f x
      = (2 * (m : ℂ) * (effFreq ω μ : ℂ))⁻¹ *
          (2 * (m : ℂ) * (effFreq ω μ : ℂ) * ((x : ℂ) * f x)) := by field_simp [hm_c, hΩ_c]
    _ = ((Real.sqrt (ħ / (2 * m * effFreq ω μ)) : ℝ) : ℂ) *
          ((Real.sqrt (2 * m * ħ * effFreq ω μ) : ℂ)⁻¹) *
          (2 * (m : ℂ) * (effFreq ω μ : ℂ) * ((x : ℂ) * f x)) := by rw [hsqrt_c]
    _ = _ := by ring

/-! ### 2. Quadratic Ladder Expansions and Fock-State Moments & Variances -/

private lemma pOp_eq_ladder_w {m ω μ ħ : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) :
    pOp ħ =
      (-Complex.I * ((Real.sqrt (m * ħ / (2 * effFreq ω μ)) : ℝ) : ℂ)) •
        (((effFreq ω μ : ℂ) - Complex.I * (μ : ℂ)) • annihilationOp m ω μ ħ -
          ((effFreq ω μ : ℂ) + Complex.I * (μ : ℂ)) • creationOp m ω μ ħ) := by
  rw [pOp_eq_ladder hm hħ hμ]
  congr 1; ext f x; simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]; ring

private lemma sqrt_xp_prod {m ω μ ħ : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) :
    Real.sqrt (ħ / (2 * m * effFreq ω μ)) * Real.sqrt (m * ħ / (2 * effFreq ω μ)) =
      ħ / (2 * effFreq ω μ) := by
  have hΩ : 0 < effFreq ω μ := effFreq_pos hμ
  rw [← Real.sqrt_mul (by positivity)]
  have h1 : (ħ / (2 * m * effFreq ω μ)) * (m * ħ / (2 * effFreq ω μ)) =
      (ħ / (2 * effFreq ω μ)) ^ 2 := by field_simp [hm.ne', hΩ.ne']
  rw [h1, Real.sqrt_sq (by positivity)]

private lemma xSqOp_eq_ladder_apply {m ω μ ħ : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω)
    (f : 𝓢(ℝ, ℂ)) :
    xSqOp f = ((ħ / (2 * m * effFreq ω μ) : ℝ) : ℂ) •
      (annihilationOp m ω μ ħ (annihilationOp m ω μ ħ f) +
        creationOp m ω μ ħ (creationOp m ω μ ħ f) +
        creationOp m ω μ ħ (annihilationOp m ω μ ħ f) +
        annihilationOp m ω μ ħ (creationOp m ω μ ħ f)) := by
  have hΩ : 0 < effFreq ω μ := effFreq_pos hμ
  have hsq : ((Real.sqrt (ħ / (2 * m * effFreq ω μ)) : ℝ) : ℂ) *
      ((Real.sqrt (ħ / (2 * m * effFreq ω μ)) : ℝ) : ℂ) =
      ((ħ / (2 * m * effFreq ω μ) : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by positivity : 0 ≤ ħ / (2 * m * effFreq ω μ))
  rw [xSqOp_def, xOp_eq_ladder hm hħ hμ, comp_smul, smul_comp, smul_smul, hsq]
  simp only [smul_apply, comp_apply, add_apply, map_add]
  congr 1; abel

private lemma pSqOp_eq_ladder_apply {m ω μ ħ : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω)
    (f : 𝓢(ℝ, ℂ)) :
    let w : ℂ := (effFreq ω μ : ℂ) - Complex.I * (μ : ℂ);
    let w' : ℂ := (effFreq ω μ : ℂ) + Complex.I * (μ : ℂ);
    pSqOp ħ f = ((m * ħ / (2 * effFreq ω μ) : ℝ) : ℂ) •
      (-(w ^ 2) • annihilationOp m ω μ ħ (annihilationOp m ω μ ħ f) -
        (w' ^ 2) • creationOp m ω μ ħ (creationOp m ω μ ħ f) +
        ((ω ^ 2 : ℝ) : ℂ) •
          (creationOp m ω μ ħ (annihilationOp m ω μ ħ f) +
            annihilationOp m ω μ ħ (creationOp m ω μ ħ f))) := by
  intro w w'
  have hΩ : 0 < effFreq ω μ := effFreq_pos hμ
  have hsq : ((Real.sqrt (m * ħ / (2 * effFreq ω μ)) : ℝ) : ℂ) *
      ((Real.sqrt (m * ħ / (2 * effFreq ω μ)) : ℝ) : ℂ) =
      ((m * ħ / (2 * effFreq ω μ) : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by positivity : 0 ≤ m * ħ / (2 * effFreq ω μ))
  have hww' : w * w' = ((ω ^ 2 : ℝ) : ℂ) := by
    have hΩ2 : (effFreq ω μ : ℂ) ^ 2 = (ω : ℂ) ^ 2 - (μ : ℂ) ^ 2 := by
      exact_mod_cast effFreq_sq hμ
    dsimp only [w, w']
    calc ((effFreq ω μ : ℂ) - Complex.I * (μ : ℂ)) * ((effFreq ω μ : ℂ) + Complex.I * (μ : ℂ))
      _ = (effFreq ω μ : ℂ) ^ 2 - (Complex.I * Complex.I) * (μ : ℂ) ^ 2 := by ring
      _ = ((ω ^ 2 : ℝ) : ℂ) := by rw [Complex.I_mul_I, hΩ2]; push_cast; ring
  have hcoeff : (-Complex.I * ((Real.sqrt (m * ħ / (2 * effFreq ω μ)) : ℝ) : ℂ)) *
      (-Complex.I * ((Real.sqrt (m * ħ / (2 * effFreq ω μ)) : ℝ) : ℂ)) =
      -((m * ħ / (2 * effFreq ω μ) : ℝ) : ℂ) := by
    calc _ = (Complex.I * Complex.I) * (((Real.sqrt (m * ħ / (2 * effFreq ω μ)) : ℝ) : ℂ) *
          ((Real.sqrt (m * ħ / (2 * effFreq ω μ)) : ℝ) : ℂ)) := by ring
      _ = _ := by rw [Complex.I_mul_I, hsq]; ring
  rw [pSqOp_def, pOp_eq_ladder_w hm hħ hμ, comp_smul, smul_comp, smul_smul, hcoeff]
  simp only [smul_apply, comp_apply, sub_apply, map_sub, map_smul, smul_sub, smul_smul]
  rw [← sq w, ← sq w', mul_comm w' w, hww']
  module

private lemma anticommutator_xOp_pOp_eq_ladder_apply {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (f : 𝓢(ℝ, ℂ)) :
    let w : ℂ := (effFreq ω μ : ℂ) - Complex.I * (μ : ℂ);
    let w' : ℂ := (effFreq ω μ : ℂ) + Complex.I * (μ : ℂ);
    (xOp.comp (pOp ħ) + (pOp ħ).comp xOp) f = ((ħ / (2 * effFreq ω μ) : ℝ) : ℂ) •
      ((-2 * Complex.I * w) • annihilationOp m ω μ ħ (annihilationOp m ω μ ħ f) +
        (2 * Complex.I * w') • creationOp m ω μ ħ (creationOp m ω μ ħ f) -
        (2 * (μ : ℂ)) •
          (creationOp m ω μ ħ (annihilationOp m ω μ ħ f) +
            annihilationOp m ω μ ħ (creationOp m ω μ ħ f))) := by
  intro w w'
  have hc : ((Real.sqrt (ħ / (2 * m * effFreq ω μ)) : ℝ) : ℂ) *
      (-Complex.I * ((Real.sqrt (m * ħ / (2 * effFreq ω μ)) : ℝ) : ℂ)) =
      ((ħ / (2 * effFreq ω μ) : ℝ) : ℂ) * (-Complex.I) := by
    have h1 : ((Real.sqrt (ħ / (2 * m * effFreq ω μ)) : ℝ) : ℂ) *
        ((Real.sqrt (m * ħ / (2 * effFreq ω μ)) : ℝ) : ℂ) =
        ((ħ / (2 * effFreq ω μ) : ℝ) : ℂ) := by exact_mod_cast sqrt_xp_prod hm hħ hμ
    rw [← h1]; ring
  have hc' : (-Complex.I * ((Real.sqrt (m * ħ / (2 * effFreq ω μ)) : ℝ) : ℂ)) *
      ((Real.sqrt (ħ / (2 * m * effFreq ω μ)) : ℝ) : ℂ) =
      ((ħ / (2 * effFreq ω μ) : ℝ) : ℂ) * (-Complex.I) := by rw [mul_comm, hc]
  have hww' : -Complex.I * (w - w') = -(2 * (μ : ℂ)) := by
    dsimp only [w, w']
    calc -Complex.I * ((effFreq ω μ : ℂ) - Complex.I * (μ : ℂ) -
          ((effFreq ω μ : ℂ) + Complex.I * (μ : ℂ)))
      _ = 2 * (Complex.I * Complex.I) * (μ : ℂ) := by ring
      _ = -(2 * (μ : ℂ)) := by rw [Complex.I_mul_I]; ring
  rw [xOp_eq_ladder hm hħ hμ, pOp_eq_ladder_w hm hħ hμ]
  simp only [add_apply, comp_smul, smul_comp, smul_smul, hc, hc', smul_apply, ← smul_add]
  rw [mul_smul]
  congr 1
  simp only [comp_apply, add_apply, sub_apply, smul_apply, map_add, map_sub, map_smul,
    smul_add, smul_sub, smul_smul]
  dsimp only [w, w']
  rw [show (2 * (μ : ℂ)) = Complex.I * (((effFreq ω μ : ℂ) - Complex.I * (μ : ℂ)) -
      ((effFreq ω μ : ℂ) + Complex.I * (μ : ℂ))) from by linear_combination hww']
  module

private lemma inner_fockState_annihilation {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (n : ℕ) :
    ⟪toSchwartzL2 (fockState m ω μ ħ hm hħ hμ n),
        toSchwartzL2 (annihilationOp m ω μ ħ (fockState m ω μ ħ hm hħ hμ n))⟫_ℂ = 0 := by
  rw [annihilationOp_fockState, toSchwartzL2_smul, inner_smul_right, inner_fockState]
  cases n with
  | zero => simp
  | succ k => rw [ite_eq_right_iff.mpr (by omega), mul_zero]

private lemma inner_fockState_creation {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (n : ℕ) :
    ⟪toSchwartzL2 (fockState m ω μ ħ hm hħ hμ n),
        toSchwartzL2 (creationOp m ω μ ħ (fockState m ω μ ħ hm hħ hμ n))⟫_ℂ = 0 := by
  rw [creationOp_fockState, toSchwartzL2_smul, inner_smul_right, inner_fockState,
    ite_eq_right_iff.mpr (by omega), mul_zero]

private lemma inner_fockState_annihilation_sq {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (n : ℕ) :
    ⟪toSchwartzL2 (fockState m ω μ ħ hm hħ hμ n),
        toSchwartzL2 (annihilationOp m ω μ ħ
          (annihilationOp m ω μ ħ (fockState m ω μ ħ hm hħ hμ n)))⟫_ℂ = 0 := by
  rw [inner_annihilationOp_toSchwartzL2, creationOp_fockState, annihilationOp_fockState,
    toSchwartzL2_smul, toSchwartzL2_smul, inner_smul_left, inner_smul_right, inner_fockState,
    ite_eq_right_iff.mpr (by omega), mul_zero, mul_zero]

private lemma inner_fockState_creation_sq {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (n : ℕ) :
    ⟪toSchwartzL2 (fockState m ω μ ħ hm hħ hμ n),
        toSchwartzL2 (creationOp m ω μ ħ
          (creationOp m ω μ ħ (fockState m ω μ ħ hm hħ hμ n)))⟫_ℂ = 0 := by
  rw [inner_creationOp_toSchwartzL2, annihilationOp_fockState, creationOp_fockState,
    toSchwartzL2_smul, toSchwartzL2_smul, inner_smul_left, inner_smul_right, inner_fockState,
    ite_eq_right_iff.mpr (by omega), mul_zero, mul_zero]

private lemma inner_fockState_creation_annihilation {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (n : ℕ) :
    ⟪toSchwartzL2 (fockState m ω μ ħ hm hħ hμ n),
        toSchwartzL2 (creationOp m ω μ ħ
          (annihilationOp m ω μ ħ (fockState m ω μ ħ hm hħ hμ n)))⟫_ℂ = (n : ℂ) := by
  have hnum := numberOp_fockState hm hħ hμ n
  rw [comp_apply] at hnum
  rw [hnum, toSchwartzL2_smul, inner_smul_right,
    (isNormalizedState_fockState hm hħ hμ n).inner_self_eq_one, mul_one]

private lemma inner_fockState_annihilation_creation {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (n : ℕ) :
    ⟪toSchwartzL2 (fockState m ω μ ħ hm hħ hμ n),
        toSchwartzL2 (annihilationOp m ω μ ħ
          (creationOp m ω μ ħ (fockState m ω μ ħ hm hħ hμ n)))⟫_ℂ = ((n : ℂ) + 1) := by
  have hcomm := congrArg (fun T ↦ T (fockState m ω μ ħ hm hħ hμ n))
    (commutator_annihilation_creation hm hħ hμ)
  simp only [sub_apply, comp_apply, id_apply] at hcomm
  rw [eq_add_of_sub_eq hcomm, toSchwartzL2_add, inner_add_right,
    inner_fockState_creation_annihilation,
    (isNormalizedState_fockState hm hħ hμ n).inner_self_eq_one]
  ring

/-- Vanishing Fock-state expectation value of position: $\langle n | \hat{x} | n \rangle = 0$. -/
theorem expectationValue_xOp_fockState {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (n : ℕ) :
    QuantumInformation.expectationValue (schwartzEnd xOp.toLinearMap)
      (toSchwartzL2 (fockState m ω μ ħ hm hħ hμ n)) = 0 := by
  rw [QuantumInformation.expectationValue_apply, schwartzEnd_apply, ContinuousLinearMap.coe_coe]
  have hx := congrArg (fun T ↦ T (fockState m ω μ ħ hm hħ hμ n)) (xOp_eq_ladder hm hħ hμ)
  simp only [smul_apply, add_apply] at hx
  rw [hx, toSchwartzL2_smul, toSchwartzL2_add, inner_smul_right, inner_add_right,
    inner_fockState_annihilation, inner_fockState_creation]
  simp

/-- Vanishing Fock-state expectation value of momentum: $\langle n | \hat{p} | n \rangle = 0$. -/
theorem expectationValue_pOp_fockState {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (n : ℕ) :
    QuantumInformation.expectationValue (schwartzEnd (pOp ħ).toLinearMap)
      (toSchwartzL2 (fockState m ω μ ħ hm hħ hμ n)) = 0 := by
  rw [QuantumInformation.expectationValue_apply, schwartzEnd_apply, ContinuousLinearMap.coe_coe]
  have hp := congrArg (fun T ↦ T (fockState m ω μ ħ hm hħ hμ n)) (pOp_eq_ladder hm hħ hμ)
  simp only [smul_apply, sub_apply, add_apply] at hp
  rw [hp, toSchwartzL2_smul, toSchwartzL2_sub, toSchwartzL2_smul, toSchwartzL2_smul,
    toSchwartzL2_sub, toSchwartzL2_add, inner_smul_right, inner_sub_right, inner_smul_right,
    inner_smul_right, inner_sub_right, inner_add_right,
    inner_fockState_annihilation, inner_fockState_creation]
  simp

/-- Second moment of momentum in a Fock state:
$\langle n | \hat{p}^2 | n \rangle = \frac{\hbar m \omega^2}{2\Omega}(2n + 1)$. -/
theorem expectationValue_pSqOp_fockState {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (n : ℕ) :
    QuantumInformation.expectationValue (schwartzEnd (pSqOp ħ).toLinearMap)
        (toSchwartzL2 (fockState m ω μ ħ hm hħ hμ n)) =
      ħ * m * ω ^ 2 / (2 * effFreq ω μ) * (2 * (n : ℝ) + 1) := by
  rw [QuantumInformation.expectationValue_apply, schwartzEnd_apply, ContinuousLinearMap.coe_coe,
    pSqOp_eq_ladder_apply hm hħ hμ]
  simp only [toSchwartzL2_smul, toSchwartzL2_add, toSchwartzL2_sub, inner_smul_right,
    inner_add_right, inner_sub_right, inner_fockState_annihilation_sq,
    inner_fockState_creation_sq, inner_fockState_creation_annihilation,
    inner_fockState_annihilation_creation]
  simp only [mul_zero, sub_zero, zero_add]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_add,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- Second moment of position in a Fock state:
$\langle n | \hat{x}^2 | n \rangle = \frac{\hbar}{2 m \Omega}(2n + 1)$. -/
theorem expectationValue_xSqOp_fockState {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (n : ℕ) :
    QuantumInformation.expectationValue (schwartzEnd xSqOp.toLinearMap)
        (toSchwartzL2 (fockState m ω μ ħ hm hħ hμ n)) =
      ħ / (2 * m * effFreq ω μ) * (2 * (n : ℝ) + 1) := by
  rw [QuantumInformation.expectationValue_apply, schwartzEnd_apply, ContinuousLinearMap.coe_coe,
    xSqOp_eq_ladder_apply hm hħ hμ]
  simp only [toSchwartzL2_smul, toSchwartzL2_add, inner_smul_right, inner_add_right,
    inner_fockState_annihilation_sq, inner_fockState_creation_sq,
    inner_fockState_creation_annihilation, inner_fockState_annihilation_creation]
  simp only [zero_add]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_add,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- Fock-state momentum variance:
$\Delta_n^2 p = \frac{\hbar m \omega^2}{2\Omega}(2n + 1)$. -/
theorem variance_pOp_fockState {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (n : ℕ) :
    QuantumInformation.variance (schwartzEnd (pOp ħ).toLinearMap)
        (toSchwartzL2 (fockState m ω μ ħ hm hħ hμ n)) =
      ħ * m * ω ^ 2 / (2 * effFreq ω μ) * (2 * (n : ℝ) + 1) := by
  rw [(isNormalizedState_fockState hm hħ hμ n).variance_eq_expectationValue_comp_self_sub_sq
      (isSymmetric_pOp ħ), ← schwartzEnd_comp, ← ContinuousLinearMap.toLinearMap_comp,
    ← pSqOp_def, expectationValue_pSqOp_fockState, expectationValue_pOp_fockState]
  ring

/-- Fock-state position variance:
$\Delta_n^2 x = \frac{\hbar}{2 m \Omega}(2n + 1)$. -/
theorem variance_xOp_fockState {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (n : ℕ) :
    QuantumInformation.variance (schwartzEnd xOp.toLinearMap)
        (toSchwartzL2 (fockState m ω μ ħ hm hħ hμ n)) =
      ħ / (2 * m * effFreq ω μ) * (2 * (n : ℝ) + 1) := by
  rw [(isNormalizedState_fockState hm hħ hμ n).variance_eq_expectationValue_comp_self_sub_sq
      isSymmetric_xOp, ← schwartzEnd_comp, ← ContinuousLinearMap.toLinearMap_comp,
    ← xSqOp_def, expectationValue_xSqOp_fockState, expectationValue_xOp_fockState]
  ring

/-- Fock-state uncertainty product:
$\Delta_n x \, \Delta_n p = \frac{\hbar \omega}{\Omega}(n + \frac{1}{2})$. -/
theorem stdDev_mul_fockState {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (n : ℕ) :
    QuantumInformation.stdDev (schwartzEnd xOp.toLinearMap)
          (toSchwartzL2 (fockState m ω μ ħ hm hħ hμ n)) *
        QuantumInformation.stdDev (schwartzEnd (pOp ħ).toLinearMap)
          (toSchwartzL2 (fockState m ω μ ħ hm hħ hμ n)) =
      ħ * ω / effFreq ω μ * ((n : ℝ) + 1 / 2) := by
  have hΩ : 0 < effFreq ω μ := effFreq_pos hμ
  have hω : 0 < ω := omega_pos_of_abs_lt hμ
  rw [← QuantumInformation.sqrt_variance, ← QuantumInformation.sqrt_variance,
    variance_xOp_fockState, variance_pOp_fockState, ← Real.sqrt_mul (by positivity)]
  have hsq : ħ / (2 * m * effFreq ω μ) * (2 * (n : ℝ) + 1) *
      (ħ * m * ω ^ 2 / (2 * effFreq ω μ) * (2 * (n : ℝ) + 1)) =
      (ħ * ω / effFreq ω μ * ((n : ℝ) + 1 / 2)) ^ 2 := by
    field_simp [hm.ne', hΩ.ne']
  rw [hsq, Real.sqrt_sq (by positivity)]

private lemma anticommutatorOp_schwartzEnd_xOp_pOp (ħ : ℝ) :
    QuantumInformation.anticommutatorOp (schwartzEnd xOp.toLinearMap)
        (schwartzEnd (pOp ħ).toLinearMap) =
      schwartzEnd (xOp.comp (pOp ħ) + (pOp ħ).comp xOp).toLinearMap := by
  rw [QuantumInformation.anticommutatorOp_def, ← schwartzEnd_comp, ← schwartzEnd_comp,
    ← schwartzEnd_add]
  rfl

/-- Fock-state position-momentum covariance:
$\mathrm{Cov}_n(\hat{x}, \hat{p}) = -\frac{\hbar \mu}{2\Omega}(2n + 1)$. -/
theorem covariance_xOp_pOp_fockState {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (n : ℕ) :
    QuantumInformation.covariance (schwartzEnd xOp.toLinearMap)
        (schwartzEnd (pOp ħ).toLinearMap) (toSchwartzL2 (fockState m ω μ ħ hm hħ hμ n)) =
      -(ħ * μ / (2 * effFreq ω μ)) * (2 * (n : ℝ) + 1) := by
  rw [QuantumInformation.covariance_apply, anticommutatorOp_schwartzEnd_xOp_pOp,
    QuantumInformation.expectationValue_apply, schwartzEnd_apply, ContinuousLinearMap.coe_coe,
    anticommutator_xOp_pOp_eq_ladder_apply hm hħ hμ, expectationValue_xOp_fockState,
    expectationValue_pOp_fockState]
  simp only [toSchwartzL2_smul, toSchwartzL2_sub, toSchwartzL2_add, inner_smul_right,
    inner_sub_right, inner_add_right, inner_fockState_annihilation_sq,
    inner_fockState_creation_sq, inner_fockState_creation_annihilation,
    inner_fockState_annihilation_creation]
  simp only [mul_zero, zero_add, zero_sub, sub_zero]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_add,
    ← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- Equivalent normalized-coupling form of the lower bound:
$(\hbar/2)/\sqrt{1 - \mu^2/\omega^2} = \frac{\hbar\omega}{2\Omega}$. -/
theorem uncertaintyLowerBound_eq {ω μ ħ : ℝ} (hμ : |μ| < ω) :
    (ħ / 2) / Real.sqrt (1 - μ ^ 2 / ω ^ 2) = ħ * ω / (2 * effFreq ω μ) := by
  have hω : 0 < ω := omega_pos_of_abs_lt hμ
  have hΩ : 0 < effFreq ω μ := effFreq_pos hμ
  have hdiv : 1 - μ ^ 2 / ω ^ 2 = (ω ^ 2 - μ ^ 2) / ω ^ 2 := by field_simp [hω.ne']
  rw [hdiv, Real.sqrt_div (by nlinarith [abs_lt.mp hμ]), Real.sqrt_sq hω.le, ← effFreq_def]
  field_simp [hω.ne', hΩ.ne']

/-- Fock-state lower bound on the uncertainty product, attained at $n = 0$. -/
theorem stdDev_mul_fockState_ge_zero {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (n : ℕ) :
    ħ * ω / (2 * effFreq ω μ) ≤
      QuantumInformation.stdDev (schwartzEnd xOp.toLinearMap)
          (toSchwartzL2 (fockState m ω μ ħ hm hħ hμ n)) *
        QuantumInformation.stdDev (schwartzEnd (pOp ħ).toLinearMap)
          (toSchwartzL2 (fockState m ω μ ħ hm hħ hμ n)) := by
  have hΩ : 0 < effFreq ω μ := effFreq_pos hμ
  have hω : 0 < ω := omega_pos_of_abs_lt hμ
  rw [stdDev_mul_fockState hm hħ hμ n]
  have hn : (1 / 2 : ℝ) ≤ (n : ℝ) + 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  calc
    ħ * ω / (2 * effFreq ω μ) = ħ * ω / effFreq ω μ * (1 / 2) := by ring
    _ ≤ ħ * ω / effFreq ω μ * ((n : ℝ) + 1 / 2) :=
        mul_le_mul_of_nonneg_left hn (by positivity)

/-! ### 3. Coherent States, Moments, Variances, and Saturation -/

/-- Displaced, modulated Gaussian Schwartz state solving $\hat{a}_{\Omega,0} u_\alpha =
\alpha u_\alpha$ for the uncoupled oscillator of frequency $\Omega = \sqrt{\omega^2 - \mu^2}$. -/
def uncoupledCoherentState (m ω μ ħ : ℝ) (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω)
    (α : ℂ) : 𝓢(ℝ, ℂ) :=
  ((((m * effFreq ω μ / (Real.pi * ħ)) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((α.re : ℂ) * (α.im : ℂ)))) •
    (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ Complex.exp (Complex.I *
      ((Real.sqrt 2 * scaleFactor m ω μ ħ * α.im * x : ℝ) : ℂ))))
      ((SchwartzMap.gaussian (V := ℝ) (b := ((scaleFactor m ω μ ħ ^ 2 / 2 : ℝ) : ℂ)) (by
          have hs : 0 < scaleFactor m ω μ ħ := scaleFactor_pos hm hħ hμ
          simp only [Complex.ofReal_re]; positivity)).compSubConstCLM
        ℂ (Real.sqrt 2 * α.re / scaleFactor m ω μ ħ))

theorem uncoupledCoherentState_def (m ω μ ħ : ℝ) (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω)
    (α : ℂ) :
    uncoupledCoherentState m ω μ ħ hm hħ hμ α =
      ((((m * effFreq ω μ / (Real.pi * ħ)) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((α.re : ℂ) * (α.im : ℂ)))) •
        (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ Complex.exp (Complex.I *
          ((Real.sqrt 2 * scaleFactor m ω μ ħ * α.im * x : ℝ) : ℂ))))
          ((SchwartzMap.gaussian (V := ℝ) (b := ((scaleFactor m ω μ ħ ^ 2 / 2 : ℝ) : ℂ)) (by
              have hs : 0 < scaleFactor m ω μ ħ := scaleFactor_pos hm hħ hμ
              simp only [Complex.ofReal_re]; positivity)).compSubConstCLM
            ℂ (Real.sqrt 2 * α.re / scaleFactor m ω μ ħ)) :=
  uncoupledCoherentState.eq_1 m ω μ ħ hm hħ hμ α

private lemma hasTemperateGrowth_exp_I_mul_const (k : ℝ) :
    (fun x : ℝ ↦ Complex.exp (Complex.I * ((k * x : ℝ) : ℂ))).HasTemperateGrowth := by
  have hfun : (fun x : ℝ ↦ Complex.exp (Complex.I * ((k * x : ℝ) : ℂ))) =
      (fun y : ℝ ↦ Complex.exp ((y : ℂ) * Complex.I)) ∘ (fun x : ℝ ↦ k * x) := by
    ext x; simp [mul_comm]
  rw [hfun]; exact Complex.hasTemperateGrowth_exp_mul_I.comp (by fun_prop)

@[simp]
theorem uncoupledCoherentState_apply {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (α : ℂ) (x : ℝ) :
    uncoupledCoherentState m ω μ ħ hm hħ hμ α x =
      (((m * effFreq ω μ / (Real.pi * ħ)) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((α.re : ℂ) * (α.im : ℂ))) *
        Complex.exp (Complex.I *
          ((Real.sqrt 2 : ℂ) * (scaleFactor m ω μ ħ : ℂ) * (α.im : ℂ) * (x : ℂ))) *
        Complex.exp (-((scaleFactor m ω μ ħ : ℂ) ^ 2 / 2) *
          ((x : ℂ) - (Real.sqrt 2 : ℂ) * (α.re : ℂ) / (scaleFactor m ω μ ħ : ℂ)) ^ 2) := by
  rw [uncoupledCoherentState_def]
  simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply
      (hasTemperateGrowth_exp_I_mul_const _), SchwartzMap.compSubConstCLM_apply,
    SchwartzMap.gaussian_apply, smul_eq_mul, Real.norm_eq_abs]
  rw [← Complex.ofReal_pow, sq_abs]
  push_cast
  ring

/-- Coherent state $|\alpha\rangle \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ of the coupled
harmonic oscillator, obtained by applying the quadratic phase chirp. -/
def coherentState (m ω μ ħ : ℝ) (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (α : ℂ) :
    𝓢(ℝ, ℂ) :=
  phaseChirpCLM (-(m * μ / (2 * ħ))) (uncoupledCoherentState m ω μ ħ hm hħ hμ α)

theorem coherentState_def (m ω μ ħ : ℝ) (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (α : ℂ) :
    coherentState m ω μ ħ hm hħ hμ α =
      phaseChirpCLM (-(m * μ / (2 * ħ))) (uncoupledCoherentState m ω μ ħ hm hħ hμ α) :=
  coherentState.eq_1 m ω μ ħ hm hħ hμ α

@[simp]
theorem coherentState_apply {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (α : ℂ) (x : ℝ) :
    coherentState m ω μ ħ hm hħ hμ α x =
      (((m * effFreq ω μ / (Real.pi * ħ)) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((α.re : ℂ) * (α.im : ℂ))) *
        Complex.exp (Complex.I *
          ((Real.sqrt 2 : ℂ) * (scaleFactor m ω μ ħ : ℂ) * (α.im : ℂ) * (x : ℂ))) *
        phaseChirpFun (-(m * μ / (2 * ħ))) x *
        Complex.exp (-((scaleFactor m ω μ ħ : ℂ) ^ 2 / 2) *
          ((x : ℂ) - (Real.sqrt 2 : ℂ) * (α.re : ℂ) / (scaleFactor m ω μ ħ : ℂ)) ^ 2) := by
  rw [coherentState_def, phaseChirpCLM_apply, uncoupledCoherentState_apply]; ring

/-- At $\alpha = 0$, the coherent state coincides with the ground Fock state $\psi_0$. -/
theorem coherentState_zero_eq_fockState_zero {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) :
    coherentState m ω μ ħ hm hħ hμ 0 = fockState m ω μ ħ hm hħ hμ 0 := by
  ext x
  rw [coherentState_apply, fockState_zero_apply]
  simp only [Complex.zero_re, Complex.zero_im, Complex.ofReal_zero, mul_zero, zero_mul, zero_div,
    sub_zero, Complex.exp_zero, mul_one]
  rw [phaseChirpFun_def, mul_assoc, ← Complex.exp_add]
  congr 2
  have hs2 : (scaleFactor m ω μ ħ : ℂ) ^ 2 = (m : ℂ) * (effFreq ω μ : ℂ) / (ħ : ℂ) := by
    exact_mod_cast scaleFactor_sq hm.le hħ.le
  rw [charParam_def, hs2]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hħ.ne']; ring

/-- Unit $L^2$-norm and `IsNormalizedState` for every coherent state $|\alpha\rangle$. -/
theorem isNormalizedState_coherentState {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (α : ℂ) :
    ‖toSchwartzL2 (coherentState m ω μ ħ hm hħ hμ α)‖ ^ 2 = 1 ∧
      QuantumInformation.IsNormalizedState (toSchwartzL2 (coherentState m ω μ ħ hm hħ hμ α)) := by
  have hΩ : 0 < effFreq ω μ := effFreq_pos hμ
  let s : ℝ := scaleFactor m ω μ ħ
  have hs : 0 < s := scaleFactor_pos hm hħ hμ
  let x₀ : ℝ := Real.sqrt 2 * α.re / s
  have hnorm_eq : ‖toSchwartzL2 (coherentState m ω μ ħ hm hħ hμ α)‖ ^ 2 =
      ‖toSchwartzL2 (uncoupledCoherentState m ω μ ħ hm hħ hμ α)‖ ^ 2 := by
    have h1 : ⟪toSchwartzL2 (coherentState m ω μ ħ hm hħ hμ α),
        toSchwartzL2 (coherentState m ω μ ħ hm hħ hμ α)⟫_ℂ =
        ⟪toSchwartzL2 (uncoupledCoherentState m ω μ ħ hm hħ hμ α),
          toSchwartzL2 (uncoupledCoherentState m ω μ ħ hm hħ hμ α)⟫_ℂ := by
      rw [coherentState_def, inner_phaseChirpCLM]
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), h1]
  have hpt : ∀ x : ℝ, ‖uncoupledCoherentState m ω μ ħ hm hħ hμ α x‖ ^ 2 =
      (m * effFreq ω μ / (Real.pi * ħ)) ^ (1 / 2 : ℝ) * Real.exp (-s ^ 2 * (x - x₀) ^ 2) :=
    fun x ↦ by
    rw [uncoupledCoherentState_apply]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
    have hn1 : ‖Complex.exp (-Complex.I * ((α.re : ℂ) * (α.im : ℂ)))‖ = 1 := by
      rw [show -Complex.I * ((α.re : ℂ) * (α.im : ℂ)) =
        Complex.I * ((-(α.re * α.im) : ℝ) : ℂ) by push_cast; ring]
      exact Complex.norm_exp_I_mul_ofReal _
    have hn2 : ‖Complex.exp (Complex.I *
        ((Real.sqrt 2 : ℂ) * (s : ℂ) * (α.im : ℂ) * (x : ℂ)))‖ = 1 := by
      rw [show Complex.I * ((Real.sqrt 2 : ℂ) * (s : ℂ) * (α.im : ℂ) * (x : ℂ)) =
        Complex.I * ((Real.sqrt 2 * s * α.im * x : ℝ) : ℂ) by push_cast; ring]
      exact Complex.norm_exp_I_mul_ofReal _
    have hn3 : ‖Complex.exp (-((s : ℂ) ^ 2 / 2) *
        ((x : ℂ) - (Real.sqrt 2 : ℂ) * (α.re : ℂ) / (s : ℂ)) ^ 2)‖ =
        Real.exp (-(s ^ 2 / 2) * (x - x₀) ^ 2) := by
      rw [show -((s : ℂ) ^ 2 / 2) * ((x : ℂ) - (Real.sqrt 2 : ℂ) * (α.re : ℂ) / (s : ℂ)) ^ 2 =
        ((-(s ^ 2 / 2) * (x - x₀) ^ 2 : ℝ) : ℂ) by dsimp only [x₀]; push_cast; ring]
      exact Complex.norm_exp_ofReal _
    rw [show scaleFactor m ω μ ħ = s from rfl, hn1, hn2, hn3, mul_one, mul_one, mul_pow,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), sq (Real.exp _), ← Real.exp_add]
    congr 1
    · congr 1; norm_num
    · congr 1; ring
  have hsq : ‖toSchwartzL2 (coherentState m ω μ ħ hm hħ hμ α)‖ ^ 2 = 1 := by
    rw [hnorm_eq, norm_sq_toSchwartzL2]
    simp_rw [hpt, integral_const_mul]
    rw [MeasureTheory.integral_sub_right_eq_self (fun y : ℝ ↦ Real.exp (-s ^ 2 * y ^ 2)) x₀,
      integral_gaussian, scaleFactor_sq hm.le hħ.le,
      show Real.pi / (m * effFreq ω μ / ħ) = (m * effFreq ω μ / (Real.pi * ħ))⁻¹ by
        field_simp [hm.ne', hΩ.ne', Real.pi_ne_zero],
      Real.sqrt_eq_rpow, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
      ← Real.rpow_add (by positivity)]
    norm_num
  refine ⟨hsq, ?_⟩
  rw [QuantumInformation.isNormalizedState_iff, ← Real.sqrt_sq (norm_nonneg _), hsq,
    Real.sqrt_one]

private lemma effFreq_effFreq_zero (ω μ : ℝ) : effFreq (effFreq ω μ) 0 = effFreq ω μ := by
  simp [effFreq_def]

private lemma uncoupledCoherentState_eigen {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (α : ℂ) :
    annihilationOp m (effFreq ω μ) 0 ħ (uncoupledCoherentState m ω μ ħ hm hħ hμ α) =
      α • uncoupledCoherentState m ω μ ħ hm hħ hμ α := by
  let s : ℝ := scaleFactor m ω μ ħ
  have hs : 0 < s := scaleFactor_pos hm hħ hμ
  have hderiv : ∀ x : ℝ, deriv (uncoupledCoherentState m ω μ ħ hm hħ hμ α) x =
      (Complex.I * ((Real.sqrt 2 : ℂ) * (s : ℂ) * (α.im : ℂ)) -
        (s : ℂ) ^ 2 * ((x : ℂ) - (Real.sqrt 2 : ℂ) * (α.re : ℂ) / (s : ℂ))) *
        uncoupledCoherentState m ω μ ħ hm hħ hμ α x := fun x ↦ by
    have hfun : ⇑(uncoupledCoherentState m ω μ ħ hm hħ hμ α) = fun y : ℝ ↦
        ((((m * effFreq ω μ / (Real.pi * ħ)) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((α.re : ℂ) * (α.im : ℂ)))) *
          Complex.exp (Complex.I * ((Real.sqrt 2 : ℂ) * (s : ℂ) * (α.im : ℂ) * (y : ℂ)) -
            ((s : ℂ) ^ 2 / 2) *
              ((y : ℂ) - (Real.sqrt 2 : ℂ) * (α.re : ℂ) / (s : ℂ)) ^ 2) := by
      ext y
      rw [uncoupledCoherentState_apply, mul_assoc, ← Complex.exp_add]
      congr 2
      dsimp only [s]
      ring
    conv_lhs => rw [hfun]
    have hx : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have h1 : HasDerivAt
        (fun y : ℝ ↦ Complex.I * ((Real.sqrt 2 : ℂ) * (s : ℂ) * (α.im : ℂ) * (y : ℂ)))
        (Complex.I * ((Real.sqrt 2 : ℂ) * (s : ℂ) * (α.im : ℂ))) x := by
      convert (hx.const_mul (Complex.I * ((Real.sqrt 2 : ℂ) * (s : ℂ) * (α.im : ℂ)))) using 1
      · ext y; ring
      · simp
    have h2 : HasDerivAt (fun y : ℝ ↦ ((s : ℂ) ^ 2 / 2) *
          ((y : ℂ) - (Real.sqrt 2 : ℂ) * (α.re : ℂ) / (s : ℂ)) ^ 2)
        ((s : ℂ) ^ 2 * ((x : ℂ) - (Real.sqrt 2 : ℂ) * (α.re : ℂ) / (s : ℂ))) x := by
      convert (((hx.sub_const _).pow 2).const_mul ((s : ℂ) ^ 2 / 2)) using 1; simp; ring
    have h12 : HasDerivAt
        (fun y : ℝ ↦ Complex.I * ((Real.sqrt 2 : ℂ) * (s : ℂ) * (α.im : ℂ) * (y : ℂ)) -
          ((s : ℂ) ^ 2 / 2) * ((y : ℂ) - (Real.sqrt 2 : ℂ) * (α.re : ℂ) / (s : ℂ)) ^ 2)
        (Complex.I * ((Real.sqrt 2 : ℂ) * (s : ℂ) * (α.im : ℂ)) -
          (s : ℂ) ^ 2 * ((x : ℂ) - (Real.sqrt 2 : ℂ) * (α.re : ℂ) / (s : ℂ))) x :=
      h1.sub h2
    rw [(h12.cexp.const_mul _).deriv, uncoupledCoherentState_apply]
    dsimp only [s]
    rw [mul_assoc ((((m * effFreq ω μ / (Real.pi * ħ)) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * _),
      ← Complex.exp_add]
    have hexp :
        Complex.I * ((Real.sqrt 2 : ℂ) * (scaleFactor m ω μ ħ : ℂ) * (α.im : ℂ) * (x : ℂ)) -
          ((scaleFactor m ω μ ħ : ℂ) ^ 2 / 2) *
            ((x : ℂ) - (Real.sqrt 2 : ℂ) * (α.re : ℂ) / (scaleFactor m ω μ ħ : ℂ)) ^ 2 =
          Complex.I * ((Real.sqrt 2 : ℂ) * (scaleFactor m ω μ ħ : ℂ) * (α.im : ℂ) * (x : ℂ)) +
            -((scaleFactor m ω μ ħ : ℂ) ^ 2 / 2) *
              ((x : ℂ) - (Real.sqrt 2 : ℂ) * (α.re : ℂ) / (scaleFactor m ω μ ħ : ℂ)) ^ 2 := by
      ring
    rw [hexp]
    ring
  ext x
  simp only [annihilationOp_apply_apply, effFreq_effFreq_zero, smul_apply, smul_eq_mul,
    Complex.ofReal_zero, mul_zero, zero_add, hderiv]
  have hden : Real.sqrt (2 * m * ħ * effFreq ω μ) = Real.sqrt 2 * ħ * s := by
    have hsq : ħ * s ^ 2 = m * effFreq ω μ := by
      rw [show s = scaleFactor m ω μ ħ from rfl, scaleFactor_sq hm.le hħ.le]; field_simp [hħ.ne']
    rw [show 2 * m * ħ * effFreq ω μ = 2 * ħ * (m * effFreq ω μ) by ring, ← hsq,
      show 2 * ħ * (ħ * s ^ 2) = 2 * (ħ * s) ^ 2 by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity), mul_assoc]
  have hmΩ : (m : ℂ) * (effFreq ω μ : ℂ) = (ħ : ℂ) * (s : ℂ) ^ 2 := by
    exact_mod_cast by
      rw [show s = scaleFactor m ω μ ħ from rfl, scaleFactor_sq hm.le hħ.le]; field_simp [hħ.ne']
  rw [hden, hmΩ]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hs.ne', Complex.ofReal_ne_zero.mpr hħ.ne',
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne']
  linear_combination
    (uncoupledCoherentState m ω μ ħ hm hħ hμ α x * (Real.sqrt 2 : ℂ)) * Complex.re_add_im α

/-- Coherent-state eigenvalue equation: $\hat{a}|\alpha\rangle = \alpha|\alpha\rangle$. -/
@[simp]
theorem annihilationOp_coherentState {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (α : ℂ) :
    annihilationOp m ω μ ħ (coherentState m ω μ ħ hm hħ hμ α) =
      α • coherentState m ω μ ħ hm hħ hμ α := by
  rw [coherentState_def, annihilationOp_phaseChirpCLM hħ.ne',
    uncoupledCoherentState_eigen hm hħ hμ α, map_smul]

/-- Expectation matrix element $\langle \alpha | \hat{a} | \alpha \rangle = \alpha$. -/
theorem inner_coherentState_annihilation {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (α : ℂ) :
    ⟪toSchwartzL2 (coherentState m ω μ ħ hm hħ hμ α),
        toSchwartzL2 (annihilationOp m ω μ ħ (coherentState m ω μ ħ hm hħ hμ α))⟫_ℂ = α := by
  rw [annihilationOp_coherentState, toSchwartzL2_smul, inner_smul_right,
    (isNormalizedState_coherentState hm hħ hμ α).2.inner_self_eq_one, mul_one]

/-- Expectation matrix element $\langle \alpha | \hat{a}^\dagger | \alpha \rangle = \alpha^*$. -/
theorem inner_coherentState_creation {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (α : ℂ) :
    ⟪toSchwartzL2 (coherentState m ω μ ħ hm hħ hμ α),
        toSchwartzL2 (creationOp m ω μ ħ (coherentState m ω μ ħ hm hħ hμ α))⟫_ℂ =
      starRingEnd ℂ α := by
  rw [inner_creationOp_toSchwartzL2, annihilationOp_coherentState, toSchwartzL2_smul,
    inner_smul_left, (isNormalizedState_coherentState hm hħ hμ α).2.inner_self_eq_one, mul_one]

/-- Number-operator matrix element
$\langle \alpha | \hat{a}^\dagger \hat{a} | \alpha \rangle = \|\alpha\|^2$. -/
theorem inner_coherentState_creation_annihilation {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (α : ℂ) :
    ⟪toSchwartzL2 (coherentState m ω μ ħ hm hħ hμ α),
        toSchwartzL2 (creationOp m ω μ ħ
          (annihilationOp m ω μ ħ (coherentState m ω μ ħ hm hħ hμ α)))⟫_ℂ =
      ((‖α‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_creationOp_toSchwartzL2, annihilationOp_coherentState, toSchwartzL2_smul,
    inner_smul_left, inner_smul_right,
    (isNormalizedState_coherentState hm hħ hμ α).2.inner_self_eq_one, mul_one, mul_comm,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Antinormal-ordered matrix element
$\langle \alpha | \hat{a} \hat{a}^\dagger | \alpha \rangle = \|\alpha\|^2 + 1$. -/
theorem inner_coherentState_annihilation_creation {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (α : ℂ) :
    ⟪toSchwartzL2 (coherentState m ω μ ħ hm hħ hμ α),
        toSchwartzL2 (annihilationOp m ω μ ħ
          (creationOp m ω μ ħ (coherentState m ω μ ħ hm hħ hμ α)))⟫_ℂ =
      ((‖α‖ ^ 2 + 1 : ℝ) : ℂ) := by
  have hcomm := congrArg (fun T ↦ T (coherentState m ω μ ħ hm hħ hμ α))
    (commutator_annihilation_creation hm hħ hμ)
  simp only [sub_apply, comp_apply, id_apply] at hcomm
  rw [eq_add_of_sub_eq hcomm, toSchwartzL2_add, inner_add_right,
    inner_coherentState_creation_annihilation,
    (isNormalizedState_coherentState hm hħ hμ α).2.inner_self_eq_one]
  push_cast; ring

/-- Quadratic annihilation matrix element
$\langle \alpha | \hat{a}^2 | \alpha \rangle = \alpha^2$. -/
theorem inner_coherentState_annihilation_sq {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (α : ℂ) :
    ⟪toSchwartzL2 (coherentState m ω μ ħ hm hħ hμ α),
        toSchwartzL2 (annihilationOp m ω μ ħ
          (annihilationOp m ω μ ħ (coherentState m ω μ ħ hm hħ hμ α)))⟫_ℂ = α ^ 2 := by
  rw [annihilationOp_coherentState, map_smul, annihilationOp_coherentState, smul_smul,
    toSchwartzL2_smul, inner_smul_right,
    (isNormalizedState_coherentState hm hħ hμ α).2.inner_self_eq_one, mul_one, sq]

/-- Quadratic creation matrix element
$\langle \alpha | (\hat{a}^\dagger)^2 | \alpha \rangle = (\alpha^*)^2$. -/
theorem inner_coherentState_creation_sq {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (α : ℂ) :
    ⟪toSchwartzL2 (coherentState m ω μ ħ hm hħ hμ α),
        toSchwartzL2 (creationOp m ω μ ħ
          (creationOp m ω μ ħ (coherentState m ω μ ħ hm hħ hμ α)))⟫_ℂ =
      starRingEnd ℂ α ^ 2 := by
  rw [inner_creationOp_toSchwartzL2, inner_creationOp_toSchwartzL2, annihilationOp_coherentState,
    map_smul, annihilationOp_coherentState, smul_smul, toSchwartzL2_smul, inner_smul_left,
    (isNormalizedState_coherentState hm hħ hμ α).2.inner_self_eq_one, mul_one, map_mul, sq]

private lemma re_im_of_polar {α : ℂ} {φ : ℝ}
    (hα : α = (‖α‖ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) :
    α.re = ‖α‖ * Real.cos φ ∧ α.im = ‖α‖ * Real.sin φ := by
  have hα1 : α = ((‖α‖ * Real.cos φ : ℝ) : ℂ) + ((‖α‖ * Real.sin φ : ℝ) : ℂ) * Complex.I := by
    conv_lhs =>
      rw [hα, mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
    rw [Complex.ofReal_mul, Complex.ofReal_mul]
    ring
  exact ⟨by simpa [-Complex.ofReal_cos, -Complex.ofReal_sin] using congrArg Complex.re hα1,
    by simpa [-Complex.ofReal_cos, -Complex.ofReal_sin] using congrArg Complex.im hα1⟩

private lemma expectationValue_pOp_coherentState_eq {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (α : ℂ) :
    QuantumInformation.expectationValue (schwartzEnd (pOp ħ).toLinearMap)
        (toSchwartzL2 (coherentState m ω μ ħ hm hħ hμ α)) =
      2 * Real.sqrt (m * ħ / (2 * effFreq ω μ)) * (effFreq ω μ * α.im - μ * α.re) := by
  rw [QuantumInformation.expectationValue_apply, schwartzEnd_apply, ContinuousLinearMap.coe_coe]
  have hp := congrArg (fun T ↦ T (coherentState m ω μ ħ hm hħ hμ α)) (pOp_eq_ladder hm hħ hμ)
  simp only [smul_apply, sub_apply, add_apply] at hp
  rw [hp, toSchwartzL2_smul, toSchwartzL2_sub, toSchwartzL2_smul, toSchwartzL2_smul,
    toSchwartzL2_sub, toSchwartzL2_add, inner_smul_right, inner_sub_right, inner_smul_right,
    inner_smul_right, inner_sub_right, inner_add_right,
    inner_coherentState_annihilation, inner_coherentState_creation]
  simp [Complex.mul_re, Complex.mul_im]; ring

/-- Coherent-state expectation value of momentum for $\alpha = |\alpha| e^{i\phi}$. -/
theorem expectationValue_pOp_coherentState {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) {α : ℂ} {φ : ℝ}
    (hα : α = (‖α‖ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) :
    QuantumInformation.expectationValue (schwartzEnd (pOp ħ).toLinearMap)
        (toSchwartzL2 (coherentState m ω μ ħ hm hħ hμ α)) =
      2 * Real.sqrt (m * ħ / (2 * effFreq ω μ)) * ‖α‖ *
        (effFreq ω μ * Real.sin φ - μ * Real.cos φ) := by
  obtain ⟨hre, him⟩ := re_im_of_polar hα
  rw [expectationValue_pOp_coherentState_eq, hre, him]; ring

private lemma expectationValue_pSqOp_coherentState_eq {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (α : ℂ) :
    QuantumInformation.expectationValue (schwartzEnd (pSqOp ħ).toLinearMap)
        (toSchwartzL2 (coherentState m ω μ ħ hm hħ hμ α)) =
      (2 * Real.sqrt (m * ħ / (2 * effFreq ω μ)) * (effFreq ω μ * α.im - μ * α.re)) ^ 2 +
        ħ * ω ^ 2 * m / (2 * effFreq ω μ) := by
  have hΩ : 0 < effFreq ω μ := effFreq_pos hμ
  rw [QuantumInformation.expectationValue_apply, schwartzEnd_apply, ContinuousLinearMap.coe_coe,
    pSqOp_eq_ladder_apply hm hħ hμ]
  simp only [toSchwartzL2_smul, toSchwartzL2_sub, toSchwartzL2_add, inner_smul_right,
    inner_sub_right, inner_add_right, inner_coherentState_annihilation_sq,
    inner_coherentState_creation_sq, inner_coherentState_creation_annihilation,
    inner_coherentState_annihilation_creation]
  have hsq : Real.sqrt (m * ħ / (2 * effFreq ω μ)) ^ 2 = m * ħ / (2 * effFreq ω μ) :=
    Real.sq_sqrt (by positivity)
  have hre : (-((effFreq ω μ : ℂ) - Complex.I * (μ : ℂ)) ^ 2 * α ^ 2 -
      ((effFreq ω μ : ℂ) + Complex.I * (μ : ℂ)) ^ 2 * starRingEnd ℂ α ^ 2 +
      ((ω ^ 2 : ℝ) : ℂ) * (((‖α‖ ^ 2 : ℝ) : ℂ) + ((‖α‖ ^ 2 + 1 : ℝ) : ℂ))).re =
      4 * (effFreq ω μ * α.im - μ * α.re) ^ 2 + ω ^ 2 := by
    rw [sq α, sq (starRingEnd ℂ α), Complex.sq_norm, Complex.normSq_apply,
      sq ((effFreq ω μ : ℂ) - Complex.I * (μ : ℂ)),
      sq ((effFreq ω μ : ℂ) + Complex.I * (μ : ℂ))]
    have hΩ2 : effFreq ω μ ^ 2 = ω ^ 2 - μ ^ 2 := effFreq_sq hμ
    simp [-Complex.ofReal_pow, Complex.mul_re, Complex.mul_im]
    linear_combination -(2 * α.re ^ 2 + 2 * α.im ^ 2) * hΩ2
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre,
    mul_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, hsq]
  ring

/-- Coherent-state second moment of momentum in polar coordinates $\alpha = |\alpha| e^{i\phi}$.
-/
theorem expectationValue_pSqOp_coherentState {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) {α : ℂ} {φ : ℝ}
    (hα : α = (‖α‖ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) :
    QuantumInformation.expectationValue (schwartzEnd (pSqOp ħ).toLinearMap)
        (toSchwartzL2 (coherentState m ω μ ħ hm hħ hμ α)) =
      m * ħ / effFreq ω μ *
        ((ω ^ 2 - μ ^ 2) * (2 * ‖α‖ ^ 2 * Real.sin φ ^ 2 + 1 / 2) +
          μ ^ 2 * (2 * ‖α‖ ^ 2 * Real.cos φ ^ 2 + 1 / 2) -
          2 * ‖α‖ ^ 2 * μ * effFreq ω μ * Real.sin (2 * φ)) := by
  have hΩ : 0 < effFreq ω μ := effFreq_pos hμ
  obtain ⟨hre, him⟩ := re_im_of_polar hα
  rw [expectationValue_pSqOp_coherentState_eq, hre, him]
  have hsq : Real.sqrt (m * ħ / (2 * effFreq ω μ)) ^ 2 = m * ħ / (2 * effFreq ω μ) :=
    Real.sq_sqrt (by positivity)
  have hΩ2 : effFreq ω μ ^ 2 = ω ^ 2 - μ ^ 2 := effFreq_sq hμ
  rw [mul_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, hsq, Real.sin_two_mul, ← hΩ2]
  linear_combination -(m * ħ / (2 * effFreq ω μ)) * hΩ2

/-- Coherent-state momentum variance:
$\Delta_\alpha^2 p = \frac{\hbar \omega^2 m}{2\Omega}$. -/
theorem variance_pOp_coherentState {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (α : ℂ) :
    QuantumInformation.variance (schwartzEnd (pOp ħ).toLinearMap)
        (toSchwartzL2 (coherentState m ω μ ħ hm hħ hμ α)) =
      ħ * ω ^ 2 * m / (2 * effFreq ω μ) := by
  rw [(isNormalizedState_coherentState hm hħ hμ α).2.variance_eq_expectationValue_comp_self_sub_sq
      (isSymmetric_pOp ħ), ← schwartzEnd_comp, ← ContinuousLinearMap.toLinearMap_comp,
    ← pSqOp_def, expectationValue_pSqOp_coherentState_eq, expectationValue_pOp_coherentState_eq]
  ring

private lemma expectationValue_xOp_coherentState_eq {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (α : ℂ) :
    QuantumInformation.expectationValue (schwartzEnd xOp.toLinearMap)
        (toSchwartzL2 (coherentState m ω μ ħ hm hħ hμ α)) =
      2 * Real.sqrt (ħ / (2 * m * effFreq ω μ)) * α.re := by
  rw [QuantumInformation.expectationValue_apply, schwartzEnd_apply, ContinuousLinearMap.coe_coe]
  have hx := congrArg (fun T ↦ T (coherentState m ω μ ħ hm hħ hμ α)) (xOp_eq_ladder hm hħ hμ)
  simp only [smul_apply, add_apply] at hx
  rw [hx, toSchwartzL2_smul, toSchwartzL2_add, inner_smul_right, inner_add_right,
    inner_coherentState_annihilation, inner_coherentState_creation]
  simp [Complex.mul_re]; ring

/-- Coherent-state expectation value of position for $\alpha = |\alpha| e^{i\phi}$. -/
theorem expectationValue_xOp_coherentState {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) {α : ℂ} {φ : ℝ}
    (hα : α = (‖α‖ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) :
    QuantumInformation.expectationValue (schwartzEnd xOp.toLinearMap)
        (toSchwartzL2 (coherentState m ω μ ħ hm hħ hμ α)) =
      2 * Real.sqrt (ħ / (2 * m * effFreq ω μ)) * ‖α‖ * Real.cos φ := by
  obtain ⟨hre, -⟩ := re_im_of_polar hα
  rw [expectationValue_xOp_coherentState_eq, hre]; ring

private lemma expectationValue_xSqOp_coherentState_eq {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (α : ℂ) :
    QuantumInformation.expectationValue (schwartzEnd xSqOp.toLinearMap)
        (toSchwartzL2 (coherentState m ω μ ħ hm hħ hμ α)) =
      (2 * Real.sqrt (ħ / (2 * m * effFreq ω μ)) * α.re) ^ 2 + ħ / (2 * m * effFreq ω μ) := by
  have hΩ : 0 < effFreq ω μ := effFreq_pos hμ
  rw [QuantumInformation.expectationValue_apply, schwartzEnd_apply, ContinuousLinearMap.coe_coe,
    xSqOp_eq_ladder_apply hm hħ hμ]
  simp only [toSchwartzL2_smul, toSchwartzL2_add, inner_smul_right, inner_add_right,
    inner_coherentState_annihilation_sq, inner_coherentState_creation_sq,
    inner_coherentState_creation_annihilation, inner_coherentState_annihilation_creation]
  have hsq : Real.sqrt (ħ / (2 * m * effFreq ω μ)) ^ 2 = ħ / (2 * m * effFreq ω μ) :=
    Real.sq_sqrt (by positivity)
  have hre : (α ^ 2 + starRingEnd ℂ α ^ 2 + ((‖α‖ ^ 2 : ℝ) : ℂ) +
      ((‖α‖ ^ 2 + 1 : ℝ) : ℂ)).re = 4 * α.re ^ 2 + 1 := by
    rw [sq α, sq (starRingEnd ℂ α), Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.mul_re]; ring
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre,
    mul_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, hsq]
  ring

/-- Coherent-state second moment of position in polar coordinates $\alpha = |\alpha| e^{i\phi}$.
-/
theorem expectationValue_xSqOp_coherentState {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) {α : ℂ} {φ : ℝ}
    (hα : α = (‖α‖ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) :
    QuantumInformation.expectationValue (schwartzEnd xSqOp.toLinearMap)
        (toSchwartzL2 (coherentState m ω μ ħ hm hħ hμ α)) =
      ħ / (2 * m * effFreq ω μ) * (2 * ‖α‖ ^ 2 * Real.cos (2 * φ) + 2 * ‖α‖ ^ 2 + 1) := by
  have hΩ : 0 < effFreq ω μ := effFreq_pos hμ
  obtain ⟨hre, -⟩ := re_im_of_polar hα
  rw [expectationValue_xSqOp_coherentState_eq, hre]
  have hsq : Real.sqrt (ħ / (2 * m * effFreq ω μ)) ^ 2 = ħ / (2 * m * effFreq ω μ) :=
    Real.sq_sqrt (by positivity)
  rw [mul_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, hsq, Real.cos_two_mul]; ring

/-- Coherent-state position variance:
$\Delta_\alpha^2 x = \frac{\hbar}{2 m \Omega}$. -/
theorem variance_xOp_coherentState {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (α : ℂ) :
    QuantumInformation.variance (schwartzEnd xOp.toLinearMap)
        (toSchwartzL2 (coherentState m ω μ ħ hm hħ hμ α)) =
      ħ / (2 * m * effFreq ω μ) := by
  rw [(isNormalizedState_coherentState hm hħ hμ α).2.variance_eq_expectationValue_comp_self_sub_sq
      isSymmetric_xOp, ← schwartzEnd_comp, ← ContinuousLinearMap.toLinearMap_comp,
    ← xSqOp_def, expectationValue_xSqOp_coherentState_eq, expectationValue_xOp_coherentState_eq]
  ring

/-- Coherent states attain the minimum uncertainty product:
$\Delta_\alpha x \, \Delta_\alpha p = \frac{\hbar\omega}{2\Omega}$. -/
theorem stdDev_mul_coherentState {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (α : ℂ) :
    QuantumInformation.stdDev (schwartzEnd xOp.toLinearMap)
          (toSchwartzL2 (coherentState m ω μ ħ hm hħ hμ α)) *
        QuantumInformation.stdDev (schwartzEnd (pOp ħ).toLinearMap)
          (toSchwartzL2 (coherentState m ω μ ħ hm hħ hμ α)) =
      ħ * ω / (2 * effFreq ω μ) := by
  have hΩ : 0 < effFreq ω μ := effFreq_pos hμ
  have hω : 0 < ω := omega_pos_of_abs_lt hμ
  rw [← QuantumInformation.sqrt_variance, ← QuantumInformation.sqrt_variance,
    variance_xOp_coherentState, variance_pOp_coherentState, ← Real.sqrt_mul (by positivity)]
  have hsq : ħ / (2 * m * effFreq ω μ) * (ħ * ω ^ 2 * m / (2 * effFreq ω μ)) =
      (ħ * ω / (2 * effFreq ω μ)) ^ 2 := by field_simp [hm.ne', hΩ.ne']
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- Normalized-coupling form of the coherent-state uncertainty product:
$\Delta_\alpha x \, \Delta_\alpha p = (\hbar/2)/\sqrt{1 - \mu^2/\omega^2}$. -/
theorem stdDev_mul_coherentState_eq_div_sqrt {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (α : ℂ) :
    QuantumInformation.stdDev (schwartzEnd xOp.toLinearMap)
          (toSchwartzL2 (coherentState m ω μ ħ hm hħ hμ α)) *
        QuantumInformation.stdDev (schwartzEnd (pOp ħ).toLinearMap)
          (toSchwartzL2 (coherentState m ω μ ħ hm hħ hμ α)) =
      (ħ / 2) / Real.sqrt (1 - μ ^ 2 / ω ^ 2) := by
  rw [stdDev_mul_coherentState, uncertaintyLowerBound_eq hμ]

/-- Coherent-state position-momentum covariance:
$\mathrm{Cov}_\alpha(\hat{x}, \hat{p}) = -\frac{\hbar \mu}{2\Omega}$. -/
theorem covariance_xOp_pOp_coherentState {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (α : ℂ) :
    QuantumInformation.covariance (schwartzEnd xOp.toLinearMap)
        (schwartzEnd (pOp ħ).toLinearMap) (toSchwartzL2 (coherentState m ω μ ħ hm hħ hμ α)) =
      -(ħ * μ / (2 * effFreq ω μ)) := by
  rw [QuantumInformation.covariance_apply, anticommutatorOp_schwartzEnd_xOp_pOp,
    QuantumInformation.expectationValue_apply, schwartzEnd_apply, ContinuousLinearMap.coe_coe,
    anticommutator_xOp_pOp_eq_ladder_apply hm hħ hμ,
    expectationValue_xOp_coherentState_eq, expectationValue_pOp_coherentState_eq]
  simp only [toSchwartzL2_smul, toSchwartzL2_sub, toSchwartzL2_add, inner_smul_right,
    inner_sub_right, inner_add_right, inner_coherentState_annihilation_sq,
    inner_coherentState_creation_sq, inner_coherentState_creation_annihilation,
    inner_coherentState_annihilation_creation]
  have hre : ((-2 * Complex.I * ((effFreq ω μ : ℂ) - Complex.I * (μ : ℂ))) * α ^ 2 +
      (2 * Complex.I * ((effFreq ω μ : ℂ) + Complex.I * (μ : ℂ))) * starRingEnd ℂ α ^ 2 -
      2 * (μ : ℂ) * (((‖α‖ ^ 2 : ℝ) : ℂ) + ((‖α‖ ^ 2 + 1 : ℝ) : ℂ))).re =
      8 * α.re * (effFreq ω μ * α.im - μ * α.re) - 2 * μ := by
    rw [sq α, sq (starRingEnd ℂ α), Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.mul_re, Complex.mul_im]; ring
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre]
  calc
    (1 / 2 : ℝ) * ((ħ / (2 * effFreq ω μ)) *
          (8 * α.re * (effFreq ω μ * α.im - μ * α.re) - 2 * μ)) -
        2 * Real.sqrt (ħ / (2 * m * effFreq ω μ)) * α.re *
          (2 * Real.sqrt (m * ħ / (2 * effFreq ω μ)) * (effFreq ω μ * α.im - μ * α.re))
      = (1 / 2 : ℝ) * ((ħ / (2 * effFreq ω μ)) *
          (8 * α.re * (effFreq ω μ * α.im - μ * α.re) - 2 * μ)) -
        4 * (Real.sqrt (ħ / (2 * m * effFreq ω μ)) *
          Real.sqrt (m * ħ / (2 * effFreq ω μ))) *
          α.re * (effFreq ω μ * α.im - μ * α.re) := by ring
    _ = _ := by rw [sqrt_xp_prod hm hħ hμ]; ring

/-- Every coherent state saturates the Robertson–Schrödinger uncertainty equality:
$\mathrm{Cov}_\alpha(\hat{x}, \hat{p})^2 + \frac{\hbar^2}{4} =
\mathrm{Var}_\alpha(\hat{x})\,\mathrm{Var}_\alpha(\hat{p})$. -/
theorem robertson_schrodinger_coherentState {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (α : ℂ) :
    QuantumInformation.covariance (schwartzEnd xOp.toLinearMap)
            (schwartzEnd (pOp ħ).toLinearMap)
            (toSchwartzL2 (coherentState m ω μ ħ hm hħ hμ α)) ^ 2 +
        ħ ^ 2 / 4 =
      QuantumInformation.variance (schwartzEnd xOp.toLinearMap)
          (toSchwartzL2 (coherentState m ω μ ħ hm hħ hμ α)) *
        QuantumInformation.variance (schwartzEnd (pOp ħ).toLinearMap)
          (toSchwartzL2 (coherentState m ω μ ħ hm hħ hμ α)) := by
  have hΩ : 0 < effFreq ω μ := effFreq_pos hμ
  have hΩ2 : effFreq ω μ ^ 2 = ω ^ 2 - μ ^ 2 := effFreq_sq hμ
  rw [covariance_xOp_pOp_coherentState, variance_xOp_coherentState, variance_pOp_coherentState]
  field_simp [hm.ne', hΩ.ne']; rw [hΩ2]; ring

/-- Conditional Robertson–Schrödinger lower bound for general normalized Schwartz states:
whenever $\frac{\hbar |\mu|}{2\Omega} \le |\mathrm{Cov}_\psi(\hat{x}, \hat{p})|$, we have
$\frac{\hbar \omega}{2\Omega} \le \Delta_\psi x \, \Delta_\psi p$. -/
theorem stdDev_mul_ge_of_abs_covariance {ω μ ħ : ℝ}
    (hħ : 0 ≤ ħ) (hμ : |μ| < ω) {f : 𝓢(ℝ, ℂ)}
    (hf : QuantumInformation.IsNormalizedState (toSchwartzL2 f))
    (hcov : ħ * |μ| / (2 * effFreq ω μ) ≤
      |QuantumInformation.covariance (schwartzEnd xOp.toLinearMap)
        (schwartzEnd (pOp ħ).toLinearMap) (toSchwartzL2 f)|) :
    ħ * ω / (2 * effFreq ω μ) ≤
      QuantumInformation.stdDev (schwartzEnd xOp.toLinearMap) (toSchwartzL2 f) *
        QuantumInformation.stdDev (schwartzEnd (pOp ħ).toLinearMap) (toSchwartzL2 f) := by
  have hΩ : 0 < effFreq ω μ := effFreq_pos hμ
  have hΩsq : effFreq ω μ ^ 2 = ω ^ 2 - μ ^ 2 := effFreq_sq hμ
  have hrs := robertson_schrodinger_xOp_pOp (ħ := ħ) hf
  have hcov_sq : (ħ * |μ| / (2 * effFreq ω μ)) ^ 2 ≤
      QuantumInformation.covariance (schwartzEnd xOp.toLinearMap)
        (schwartzEnd (pOp ħ).toLinearMap) (toSchwartzL2 f) ^ 2 := by
    rw [← sq_abs (QuantumInformation.covariance _ _ _)]
    exact pow_le_pow_left₀ (by positivity) hcov 2
  have hlhs : (ħ * ω / (2 * effFreq ω μ)) ^ 2 =
      (ħ * |μ| / (2 * effFreq ω μ)) ^ 2 + ħ ^ 2 / 4 := by
    have hΩne : effFreq ω μ ≠ 0 := hΩ.ne'
    field_simp [hΩne]; rw [sq_abs μ, hΩsq]; ring
  have hvar : (ħ * ω / (2 * effFreq ω μ)) ^ 2 ≤
      (QuantumInformation.stdDev (schwartzEnd xOp.toLinearMap) (toSchwartzL2 f) *
        QuantumInformation.stdDev (schwartzEnd (pOp ħ).toLinearMap) (toSchwartzL2 f)) ^ 2 := by
    rw [mul_pow, QuantumInformation.stdDev_sq, QuantumInformation.stdDev_sq]
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (QuantumInformation.stdDev_nonneg _ _) (QuantumInformation.stdDev_nonneg _ _))
    hvar

/-! ### 4. Joint Non-Vacuity Check on Canonical Coherent States -/

/-- Non-vacuity check: at `(m = 2, ω = 5, μ = 3, ħ = 1, α = 1 + i)`, the coherent state is
normalized, solves $\hat{a}|\alpha\rangle = \alpha|\alpha\rangle$, attains $\Delta x \Delta p =
5/8$, and saturates the Robertson–Schrödinger equality. -/
theorem nonvacuity_coherent_state :
    ∃ (hm : (0 : ℝ) < 2) (hħ : (0 : ℝ) < 1) (hμ : |(3 : ℝ)| < (5 : ℝ)),
      let ψ := coherentState 2 5 3 1 hm hħ hμ (1 + Complex.I);
      QuantumInformation.IsNormalizedState (toSchwartzL2 ψ) ∧
        annihilationOp 2 5 3 1 ψ = (1 + Complex.I) • ψ ∧
        QuantumInformation.stdDev (schwartzEnd xOp.toLinearMap) (toSchwartzL2 ψ) *
          QuantumInformation.stdDev (schwartzEnd (pOp 1).toLinearMap) (toSchwartzL2 ψ) =
            5 / 8 ∧
        QuantumInformation.covariance (schwartzEnd xOp.toLinearMap)
            (schwartzEnd (pOp 1).toLinearMap) (toSchwartzL2 ψ) ^ 2 + 1 ^ 2 / 4 =
          QuantumInformation.variance (schwartzEnd xOp.toLinearMap) (toSchwartzL2 ψ) *
            QuantumInformation.variance (schwartzEnd (pOp 1).toLinearMap) (toSchwartzL2 ψ) := by
  have hm : (0 : ℝ) < 2 := by norm_num
  have hħ : (0 : ℝ) < 1 := by norm_num
  have hμ : |(3 : ℝ)| < (5 : ℝ) := by norm_num
  have hΩ : effFreq 5 3 = 4 := by
    rw [effFreq_def, show (5 : ℝ) ^ 2 - 3 ^ 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hm, hħ, hμ, (isNormalizedState_coherentState hm hħ hμ (1 + Complex.I)).2,
    annihilationOp_coherentState hm hħ hμ (1 + Complex.I), ?_,
    robertson_schrodinger_coherentState hm hħ hμ (1 + Complex.I)⟩
  rw [stdDev_mul_coherentState, hΩ]; norm_num

end Papers.arxiv_2402_07842
