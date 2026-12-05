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

public import Papers.arxiv_2402_07842.LadderAndVariances

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Time-Evolved Coherent States and Classical Equations of Motion

Formalizes Section 3 (time-evolved coherent states $|\alpha(t)\rangle$, `main.tex` L189–200,
Eqs. (40)–(42)) and Concluding remarks (`main.tex` L202) of Yamen Hamdouni (`arXiv:2402.07842v1`),
establishing the time-dependent Schrödinger PDE, time-dependent position and momentum expectation
values, persistence of minimum uncertainty and Robertson–Schrödinger saturation, the classical
Hamilton equations of motion, and the effective harmonic oscillator equation $\ddot{x}(t) =
-(\omega^2 - \mu^2) x(t)$.

## Main declarations

- `Papers.arxiv_2402_07842.timeEvolvedCoherentState`: time-evolved Schwartz coherent state
  $|\alpha(t)\rangle = e^{-i\Omega t/2} |\alpha e^{-i\Omega t}\rangle$.
- `Papers.arxiv_2402_07842.isNormalizedState_timeEvolvedCoherentState`,
  `Papers.arxiv_2402_07842.annihilationOp_timeEvolvedCoherentState`: $L^2$ normalization and
  instantaneous annihilation eigenvalue $\hat{a}|\alpha(t)\rangle = \alpha e^{-i\Omega t}
  |\alpha(t)\rangle$.
- `Papers.arxiv_2402_07842.creationOp_uncoupledCoherentState_apply`,
  `Papers.arxiv_2402_07842.hamiltonianOp_coherentState_apply`,
  `Papers.arxiv_2402_07842.hasDerivAt_timeEvolvedCoherentState`,
  `Papers.arxiv_2402_07842.schrodinger_pde_timeEvolvedCoherentState`: pointwise time-dependent
  Schrödinger equation $i\hbar \partial_t |\alpha(t)\rangle = \hat{H} |\alpha(t)\rangle$.
- `Papers.arxiv_2402_07842.expectationValue_xOp_timeEvolvedCoherentState_eq_unsimplified`,
  `Papers.arxiv_2402_07842.expectationValue_xOp_timeEvolvedCoherentState`,
  `Papers.arxiv_2402_07842.expectationValue_pOp_timeEvolvedCoherentState`: time-dependent
  position and momentum expectation values (Eqs. (40)–(42)).
- `Papers.arxiv_2402_07842.variance_xOp_timeEvolvedCoherentState`,
  `Papers.arxiv_2402_07842.variance_pOp_timeEvolvedCoherentState`,
  `Papers.arxiv_2402_07842.stdDev_mul_timeEvolvedCoherentState`,
  `Papers.arxiv_2402_07842.covariance_xOp_pOp_timeEvolvedCoherentState`,
  `Papers.arxiv_2402_07842.robertson_schrodinger_timeEvolvedCoherentState`: time-invariant
  variances, covariance, and Robertson–Schrödinger saturation.
- `Papers.arxiv_2402_07842.hasDerivAt_expectationValue_xOp_timeEvolvedCoherentState`,
  `Papers.arxiv_2402_07842.hasDerivAt_expectationValue_pOp_timeEvolvedCoherentState`,
  `Papers.arxiv_2402_07842.secondDeriv_expectationValue_xOp_timeEvolvedCoherentState`: classical
  Hamilton equations and second-order harmonic oscillator ODE.

## Source correspondence

- `main.tex` (`arXiv:2402.07842v1`, Sec. 3–4, L189–202):
  - Eq. (40) (L191): `expectationValue_xOp_timeEvolvedCoherentState_eq_unsimplified`
  - Eq. (41) (L195, repaired): `expectationValue_xOp_timeEvolvedCoherentState`
  - Eq. (42) (L199): `expectationValue_pOp_timeEvolvedCoherentState`
  - Concluding remarks (L202): `hasDerivAt_expectationValue_xOp_timeEvolvedCoherentState`,
    `hasDerivAt_expectationValue_pOp_timeEvolvedCoherentState`,
    `secondDeriv_expectationValue_xOp_timeEvolvedCoherentState`

## Formalization Notes

- Eq. (41) (`main.tex` L195) omits the cancellation of the $(\mu/\Omega)\cos\phi\sin(t\Omega)$
  terms when simplifying Eq. (40) (`main.tex` L191), retaining an erroneous
  $+(\mu/\Omega)\sin(t\Omega - \phi)$ term; `expectationValue_xOp_timeEvolvedCoherentState`
  states the repaired expression with $\cos(t\Omega - \phi)$ alone, and
  `eq41_paper_counterexample` exhibits a concrete mismatch.
-/

public section

noncomputable section

open MeasureTheory SchwartzMap ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2402_07842

/-! ### 1. Time-Evolved Coherent States and Normalization -/

/-- Time-evolved coherent state
$|\alpha(t)\rangle = e^{-i\Omega t/2} |\alpha e^{-i\Omega t}\rangle$
in $\mathcal{S}(\mathbb{R}, \mathbb{C})$, where $\Omega = \sqrt{\omega^2 - \mu^2}$. -/
def timeEvolvedCoherentState (m ω μ ħ : ℝ) (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω)
    (α : ℂ) (t : ℝ) : 𝓢(ℝ, ℂ) :=
  Complex.exp (-Complex.I * ((effFreq ω μ * t / 2 : ℝ) : ℂ)) •
    coherentState m ω μ ħ hm hħ hμ
      (α * Complex.exp (-Complex.I * ((effFreq ω μ * t : ℝ) : ℂ)))

theorem timeEvolvedCoherentState_def (m ω μ ħ : ℝ) (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω)
    (α : ℂ) (t : ℝ) :
    timeEvolvedCoherentState m ω μ ħ hm hħ hμ α t =
      Complex.exp (-Complex.I * ((effFreq ω μ * t / 2 : ℝ) : ℂ)) •
        coherentState m ω μ ħ hm hħ hμ
          (α * Complex.exp (-Complex.I * ((effFreq ω μ * t : ℝ) : ℂ))) :=
  timeEvolvedCoherentState.eq_1 m ω μ ħ hm hħ hμ α t

@[simp]
theorem timeEvolvedCoherentState_apply {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (α : ℂ) (t x : ℝ) :
    timeEvolvedCoherentState m ω μ ħ hm hħ hμ α t x =
      Complex.exp (-Complex.I * ((effFreq ω μ * t / 2 : ℝ) : ℂ)) *
        coherentState m ω μ ħ hm hħ hμ
          (α * Complex.exp (-Complex.I * ((effFreq ω μ * t : ℝ) : ℂ))) x := by
  rw [timeEvolvedCoherentState_def, smul_apply, smul_eq_mul]

@[simp]
theorem timeEvolvedCoherentState_zero {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (α : ℂ) :
    timeEvolvedCoherentState m ω μ ħ hm hħ hμ α 0 =
      coherentState m ω μ ħ hm hħ hμ α := by
  rw [timeEvolvedCoherentState_def]
  simp

private lemma norm_exp_neg_I_mul_ofReal (r : ℝ) :
    ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  rw [show -Complex.I * (r : ℂ) = Complex.I * ((-r : ℝ) : ℂ) by push_cast; ring]
  exact Complex.norm_exp_I_mul_ofReal (-r)

/-- Every time-evolved coherent state $|\alpha(t)\rangle$ has unit $L^2$-norm and satisfies
`IsNormalizedState`. -/
theorem isNormalizedState_timeEvolvedCoherentState {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (α : ℂ) (t : ℝ) :
    ‖toSchwartzL2 (timeEvolvedCoherentState m ω μ ħ hm hħ hμ α t)‖ ^ 2 = 1 ∧
      QuantumInformation.IsNormalizedState
        (toSchwartzL2 (timeEvolvedCoherentState m ω μ ħ hm hħ hμ α t)) := by
  let β := α * Complex.exp (-Complex.I * ((effFreq ω μ * t : ℝ) : ℂ))
  let c := Complex.exp (-Complex.I * ((effFreq ω μ * t / 2 : ℝ) : ℂ))
  have hc : ‖c‖ = 1 := norm_exp_neg_I_mul_ofReal (effFreq ω μ * t / 2)
  have hnorm : ‖toSchwartzL2 (timeEvolvedCoherentState m ω μ ħ hm hħ hμ α t)‖ =
      ‖toSchwartzL2 (coherentState m ω μ ħ hm hħ hμ β)‖ := by
    rw [timeEvolvedCoherentState_def, toSchwartzL2_smul, norm_smul, hc, one_mul]
  obtain ⟨hsq, _⟩ := isNormalizedState_coherentState hm hħ hμ β
  have hsq' : ‖toSchwartzL2 (timeEvolvedCoherentState m ω μ ħ hm hħ hμ α t)‖ ^ 2 = 1 := by
    rw [hnorm, hsq]
  refine ⟨hsq', ?_⟩
  rw [QuantumInformation.isNormalizedState_iff, ← Real.sqrt_sq (norm_nonneg _), hsq',
    Real.sqrt_one]

/-- Instantaneous annihilation eigenstate identity:
$\hat{a}|\alpha(t)\rangle = \alpha e^{-i\Omega t}|\alpha(t)\rangle$. -/
theorem annihilationOp_timeEvolvedCoherentState {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (α : ℂ) (t : ℝ) :
    annihilationOp m ω μ ħ (timeEvolvedCoherentState m ω μ ħ hm hħ hμ α t) =
      (α * Complex.exp (-Complex.I * ((effFreq ω μ * t : ℝ) : ℂ))) •
        timeEvolvedCoherentState m ω μ ħ hm hħ hμ α t := by
  rw [timeEvolvedCoherentState_def, map_smul, annihilationOp_coherentState, smul_comm]

/-! ### 2. Time-Dependent Schrödinger Equation -/

private lemma effFreq_effFreq_zero (ω μ : ℝ) : effFreq (effFreq ω μ) 0 = effFreq ω μ := by
  simp [effFreq_def]

private lemma annihilationOp_uncoupledCoherentState {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (β : ℂ) :
    annihilationOp m (effFreq ω μ) 0 ħ (uncoupledCoherentState m ω μ ħ hm hħ hμ β) =
      β • uncoupledCoherentState m ω μ ħ hm hħ hμ β := by
  have h1 := annihilationOp_coherentState hm hħ hμ β
  rw [coherentState_def, annihilationOp_phaseChirpCLM hħ.ne'] at h1
  ext x
  simp only [smul_apply, smul_eq_mul]
  have h2 := congrArg (fun f : 𝓢(ℝ, ℂ) ↦ f x) h1
  simp only [phaseChirpCLM_apply, smul_apply, smul_eq_mul] at h2
  have hne : phaseChirpFun (-(m * μ / (2 * ħ))) x ≠ 0 := by
    rw [phaseChirpFun_def]
    exact Complex.exp_ne_zero _
  exact mul_left_cancel₀ hne (by linear_combination h2)

/-- Pointwise action of the uncoupled creation operator on `uncoupledCoherentState`. -/
theorem creationOp_uncoupledCoherentState_apply {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (β : ℂ) (x : ℝ) :
    creationOp m (effFreq ω μ) 0 ħ (uncoupledCoherentState m ω μ ħ hm hħ hμ β) x =
      ((Real.sqrt 2 : ℂ) * (scaleFactor m ω μ ħ : ℂ) * (x : ℂ) - β) *
        uncoupledCoherentState m ω μ ħ hm hħ hμ β x := by
  have hΩ : 0 < effFreq ω μ := effFreq_pos hμ
  have hΩ0 : |(0 : ℝ)| < effFreq ω μ := by simpa using hΩ
  have hx := congrArg (fun T ↦ T (uncoupledCoherentState m ω μ ħ hm hħ hμ β) x)
    (xOp_eq_ladder hm hħ hΩ0)
  simp only [xOp_apply_apply, smul_apply, add_apply, effFreq_effFreq_zero,
    annihilationOp_uncoupledCoherentState hm hħ hμ β, smul_eq_mul] at hx
  have hc_pos : 0 < Real.sqrt (ħ / (2 * m * effFreq ω μ)) := Real.sqrt_pos.mpr (by positivity)
  have hc_inv : Real.sqrt (ħ / (2 * m * effFreq ω μ)) *
      (Real.sqrt 2 * scaleFactor m ω μ ħ) = 1 := by
    have hs : 0 < scaleFactor m ω μ ħ := scaleFactor_pos hm hħ hμ
    have hsq : (Real.sqrt (ħ / (2 * m * effFreq ω μ)) *
        (Real.sqrt 2 * scaleFactor m ω μ ħ)) ^ 2 = 1 ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt zero_le_two,
        scaleFactor_sq hm.le hħ.le]
      field_simp [hm.ne', hħ.ne', hΩ.ne']
    exact (sq_eq_sq₀ (by positivity) zero_le_one).mp hsq
  have hc_inv_c : ((Real.sqrt 2 : ℂ) * (scaleFactor m ω μ ħ : ℂ)) *
      ((Real.sqrt (ħ / (2 * m * effFreq ω μ)) : ℝ) : ℂ) = 1 := by
    rw [mul_comm]
    exact_mod_cast hc_inv
  have hmul := congrArg (fun z : ℂ ↦ ((Real.sqrt 2 : ℂ) * (scaleFactor m ω μ ħ : ℂ)) * z) hx
  rw [← mul_assoc ((Real.sqrt 2 : ℂ) * (scaleFactor m ω μ ħ : ℂ))
    ((Real.sqrt (ħ / (2 * m * effFreq ω μ)) : ℝ) : ℂ), hc_inv_c, one_mul] at hmul
  linear_combination -hmul

/-- Pointwise action of the coupled Hamiltonian $\hat{H}$ on a coherent state $|\beta\rangle$:
$(\hat{H}|\beta\rangle)(x) =
\hbar\Omega(\beta(\sqrt{2}s x - \beta) + \frac{1}{2})|\beta\rangle(x)$. -/
theorem hamiltonianOp_coherentState_apply {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (β : ℂ) (x : ℝ) :
    hamiltonianOp m ω μ ħ (coherentState m ω μ ħ hm hħ hμ β) x =
      ((ħ * effFreq ω μ : ℝ) : ℂ) *
        (β * ((Real.sqrt 2 : ℂ) * (scaleFactor m ω μ ħ : ℂ) * (x : ℂ) - β) + 1 / 2) *
        coherentState m ω μ ħ hm hħ hμ β x := by
  have hH := congrArg (fun T ↦ T (coherentState m ω μ ħ hm hħ hμ β) x)
    (hamiltonianOp_eq_ladder hm hħ hμ)
  simp only [smul_apply, add_apply, comp_apply, id_apply,
    annihilationOp_coherentState hm hħ hμ β, map_smul, smul_eq_mul] at hH
  have hcr : creationOp m ω μ ħ (coherentState m ω μ ħ hm hħ hμ β) x =
      ((Real.sqrt 2 : ℂ) * (scaleFactor m ω μ ħ : ℂ) * (x : ℂ) - β) *
        coherentState m ω μ ħ hm hħ hμ β x := by
    rw [coherentState_def, creationOp_phaseChirpCLM hħ.ne', phaseChirpCLM_apply,
      creationOp_uncoupledCoherentState_apply hm hħ hμ β x,
      ← mul_assoc, mul_comm (phaseChirpFun _ x), mul_assoc, ← phaseChirpCLM_apply]
  rw [← hH, hcr]
  ring

private lemma uncoupledCoherentState_apply_holomorphic {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (β : ℂ) (x : ℝ) :
    uncoupledCoherentState m ω μ ħ hm hħ hμ β x =
      (((m * effFreq ω μ / (Real.pi * ħ)) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        Complex.exp (-((scaleFactor m ω μ ħ : ℂ) ^ 2 / 2) * (x : ℂ) ^ 2) *
        Complex.exp (-((‖β‖ ^ 2 / 2 : ℝ) : ℂ)) *
        Complex.exp
          ((Real.sqrt 2 : ℂ) * (scaleFactor m ω μ ħ : ℂ) * (x : ℂ) * β - β ^ 2 / 2) := by
  have hs : (scaleFactor m ω μ ħ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (scaleFactor_pos hm hħ hμ).ne'
  rw [uncoupledCoherentState_apply]
  simp only [mul_assoc, ← Complex.exp_add]
  congr 2
  have hnorm : ((‖β‖ ^ 2 : ℝ) : ℂ) = (β.re : ℂ) ^ 2 + (β.im : ℂ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; push_cast; ring
  have hsub : (Real.sqrt 2 : ℂ) * ((scaleFactor m ω μ ħ : ℂ) * ((x : ℂ) * β)) - β ^ 2 / 2 =
      (Real.sqrt 2 : ℂ) *
          ((scaleFactor m ω μ ħ : ℂ) * ((x : ℂ) * ((β.re : ℂ) + (β.im : ℂ) * Complex.I))) -
        ((β.re : ℂ) + (β.im : ℂ) * Complex.I) ^ 2 / 2 := by
    conv_lhs => rw [← Complex.re_add_im β]
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
  rw [Complex.ofReal_div, hnorm, hsub]
  push_cast
  field_simp [hs]
  ring_nf
  rw [h2, Complex.I_sq]
  ring

private lemma coherentState_apply_holomorphic {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (β : ℂ) (x : ℝ) :
    coherentState m ω μ ħ hm hħ hμ β x =
      phaseChirpFun (-(m * μ / (2 * ħ))) x *
        (((m * effFreq ω μ / (Real.pi * ħ)) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        Complex.exp (-((scaleFactor m ω μ ħ : ℂ) ^ 2 / 2) * (x : ℂ) ^ 2) *
        Complex.exp (-((‖β‖ ^ 2 / 2 : ℝ) : ℂ)) *
        Complex.exp
          ((Real.sqrt 2 : ℂ) * (scaleFactor m ω μ ħ : ℂ) * (x : ℂ) * β - β ^ 2 / 2) := by
  rw [coherentState_def, phaseChirpCLM_apply,
    uncoupledCoherentState_apply_holomorphic hm hħ hμ β x]
  ring

/-- Pointwise time derivative of $|\alpha(t)\rangle$:
$\partial_t \langle x|\alpha(t)\rangle = (i\hbar)^{-1} (\hat{H}|\alpha(t)\rangle)(x)$. -/
theorem hasDerivAt_timeEvolvedCoherentState {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (α : ℂ) (t x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ timeEvolvedCoherentState m ω μ ħ hm hħ hμ α s x)
      ((Complex.I * (ħ : ℂ))⁻¹ *
        hamiltonianOp m ω μ ħ (timeEvolvedCoherentState m ω μ ħ hm hħ hμ α t) x) t := by
  let Ω : ℝ := effFreq ω μ
  let s₀ : ℝ := scaleFactor m ω μ ħ
  let β : ℝ → ℂ := fun s ↦ α * Complex.exp (-Complex.I * ((Ω * s : ℝ) : ℂ))
  let K : ℂ := phaseChirpFun (-(m * μ / (2 * ħ))) x *
    (((m * Ω / (Real.pi * ħ)) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
    Complex.exp (-((s₀ : ℂ) ^ 2 / 2) * (x : ℂ) ^ 2) *
    Complex.exp (-((‖α‖ ^ 2 / 2 : ℝ) : ℂ))
  have hfun : (fun s : ℝ ↦ timeEvolvedCoherentState m ω μ ħ hm hħ hμ α s x) =
      fun s : ℝ ↦ K * Complex.exp (-Complex.I * ((Ω * s / 2 : ℝ) : ℂ) +
        ((Real.sqrt 2 : ℂ) * (s₀ : ℂ) * (x : ℂ) * β s - β s ^ 2 / 2)) := by
    ext s
    have hnorm : ‖β s‖ = ‖α‖ := by
      simp only [β, norm_mul, norm_exp_neg_I_mul_ofReal, mul_one]
    rw [timeEvolvedCoherentState_apply, coherentState_apply_holomorphic hm hħ hμ, hnorm]
    calc
      Complex.exp (-Complex.I * ((Ω * s / 2 : ℝ) : ℂ)) *
          (phaseChirpFun (-(m * μ / (2 * ħ))) x *
            (((m * Ω / (Real.pi * ħ)) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
            Complex.exp (-((s₀ : ℂ) ^ 2 / 2) * (x : ℂ) ^ 2) *
            Complex.exp (-((‖α‖ ^ 2 / 2 : ℝ) : ℂ)) *
            Complex.exp
              ((Real.sqrt 2 : ℂ) * (s₀ : ℂ) * (x : ℂ) * β s - β s ^ 2 / 2))
        = K * (Complex.exp (-Complex.I * ((Ω * s / 2 : ℝ) : ℂ)) *
            Complex.exp
              ((Real.sqrt 2 : ℂ) * (s₀ : ℂ) * (x : ℂ) * β s - β s ^ 2 / 2)) := by
          dsimp only [K, Ω, s₀, β]; ring
      _ = K * Complex.exp (-Complex.I * ((Ω * s / 2 : ℝ) : ℂ) +
            ((Real.sqrt 2 : ℂ) * (s₀ : ℂ) * (x : ℂ) * β s - β s ^ 2 / 2)) := by
          rw [← Complex.exp_add]
  have hphase : HasDerivAt (fun s : ℝ ↦ -Complex.I * ((Ω * s / 2 : ℝ) : ℂ))
      (-Complex.I * (Ω : ℂ) / 2) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ ((Ω * s / 2 : ℝ) : ℂ)) (((Ω / 2 : ℝ) : ℂ)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ Ω * s / 2) (Ω / 2) t := by
        simpa using ((hasDerivAt_id' t).const_mul Ω).div_const 2
      simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1
    convert hlin.const_mul (-Complex.I) using 1
    push_cast; ring
  have hβ : HasDerivAt β (-Complex.I * (Ω : ℂ) * β t) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -Complex.I * ((Ω * s : ℝ) : ℂ))
        (-Complex.I * (Ω : ℂ)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ Ω * s) Ω t := by
        simpa using (hasDerivAt_id' t).const_mul Ω
      have h2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1
      simp only [Function.comp_def, Complex.ofRealCLM_apply] at h2
      exact h2.const_mul (-Complex.I)
    convert hlin.cexp.const_mul α using 1
    dsimp only [β]; ring
  have hexp_arg : HasDerivAt
      (fun s : ℝ ↦ -Complex.I * ((Ω * s / 2 : ℝ) : ℂ) +
        ((Real.sqrt 2 : ℂ) * (s₀ : ℂ) * (x : ℂ) * β s - β s ^ 2 / 2))
      (-Complex.I * (Ω : ℂ) *
        (β t * ((Real.sqrt 2 : ℂ) * (s₀ : ℂ) * (x : ℂ) - β t) + 1 / 2)) t := by
    have h1 := hβ.const_mul ((Real.sqrt 2 : ℂ) * (s₀ : ℂ) * (x : ℂ))
    have h2 := (hβ.pow 2).div_const 2
    convert hphase.add (h1.sub h2) using 1
    simp only [Nat.cast_ofNat]
    ring
  have hd := (hexp_arg.cexp.const_mul K).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun s ↦ congrFun hfun s))
  have hrhs : (Complex.I * (ħ : ℂ))⁻¹ *
      hamiltonianOp m ω μ ħ (timeEvolvedCoherentState m ω μ ħ hm hħ hμ α t) x =
      K * (Complex.exp (-Complex.I * ((Ω * t / 2 : ℝ) : ℂ) +
          ((Real.sqrt 2 : ℂ) * (s₀ : ℂ) * (x : ℂ) * β t - β t ^ 2 / 2)) *
        (-Complex.I * (Ω : ℂ) *
          (β t * ((Real.sqrt 2 : ℂ) * (s₀ : ℂ) * (x : ℂ) - β t) + 1 / 2))) := by
    have hH : hamiltonianOp m ω μ ħ (timeEvolvedCoherentState m ω μ ħ hm hħ hμ α t) x =
        ((ħ * Ω : ℝ) : ℂ) *
          (β t * ((Real.sqrt 2 : ℂ) * (s₀ : ℂ) * (x : ℂ) - β t) + 1 / 2) *
          timeEvolvedCoherentState m ω μ ħ hm hħ hμ α t x := by
      rw [timeEvolvedCoherentState_def, map_smul, smul_apply, smul_eq_mul,
        hamiltonianOp_coherentState_apply hm hħ hμ]
      conv_rhs => rw [smul_apply, smul_eq_mul]
      ring
    have hinv : (Complex.I * (ħ : ℂ))⁻¹ * ((ħ * Ω : ℝ) : ℂ) = -Complex.I * (Ω : ℂ) := by
      have hħ_c : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
      push_cast
      field_simp [Complex.I_ne_zero, hħ_c]
      rw [Complex.I_sq]; ring
    rw [hH, ← mul_assoc (Complex.I * (ħ : ℂ))⁻¹, ← mul_assoc _ ((ħ * Ω : ℝ) : ℂ), hinv,
      congrFun hfun t]
    ring
  rwa [← hrhs] at hd

/-- **Time-dependent Schrödinger PDE** for $|\alpha(t)\rangle$:
$i\hbar \partial_t \langle x|\alpha(t)\rangle = (\hat{H}|\alpha(t)\rangle)(x)$. -/
theorem schrodinger_pde_timeEvolvedCoherentState {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (α : ℂ) (t x : ℝ) :
    Complex.I * (ħ : ℂ) *
        deriv (fun s : ℝ ↦ timeEvolvedCoherentState m ω μ ħ hm hħ hμ α s x) t =
      hamiltonianOp m ω μ ħ (timeEvolvedCoherentState m ω μ ħ hm hħ hμ α t) x := by
  have hħ_c : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
  rw [(hasDerivAt_timeEvolvedCoherentState hm hħ hμ α t x).deriv, ← mul_assoc,
    mul_inv_cancel₀ (mul_ne_zero Complex.I_ne_zero hħ_c), one_mul]

/-! ### 3. Phase Invariance, Time-Dependent Expectations, and Saturation -/

section PhaseInvariance

private lemma expectationValue_unit_smul {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →ₗ[ℂ] H) {c : ℂ} (hc : ‖c‖ = 1) (ψ : H) :
    QuantumInformation.expectationValue A (c • ψ) =
      QuantumInformation.expectationValue A ψ := by
  have hc2 : starRingEnd ℂ c * c = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc, one_pow, Complex.ofReal_one]
  rw [QuantumInformation.expectationValue_apply, map_smul, inner_smul_left, inner_smul_right,
    ← mul_assoc, hc2, one_mul, QuantumInformation.expectationValue_apply]

private lemma stdDev_unit_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →ₗ[ℂ] H) {c : ℂ} (hc : ‖c‖ = 1) (ψ : H) :
    QuantumInformation.stdDev A (c • ψ) = QuantumInformation.stdDev A ψ := by
  rw [QuantumInformation.stdDev_apply, QuantumInformation.deviationOp_apply,
    expectationValue_unit_smul A hc ψ, map_smul, smul_comm _ c, ← smul_sub, norm_smul, hc,
    one_mul, ← QuantumInformation.deviationOp_apply, ← QuantumInformation.stdDev_apply]

private lemma variance_unit_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →ₗ[ℂ] H) {c : ℂ} (hc : ‖c‖ = 1) (ψ : H) :
    QuantumInformation.variance A (c • ψ) = QuantumInformation.variance A ψ := by
  rw [← QuantumInformation.stdDev_sq, stdDev_unit_smul A hc ψ, QuantumInformation.stdDev_sq]

private lemma covariance_unit_smul {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A B : H →ₗ[ℂ] H) {c : ℂ} (hc : ‖c‖ = 1) (ψ : H) :
    QuantumInformation.covariance A B (c • ψ) = QuantumInformation.covariance A B ψ := by
  simp only [QuantumInformation.covariance_apply,
    expectationValue_unit_smul (QuantumInformation.anticommutatorOp A B) hc ψ,
    expectationValue_unit_smul A hc ψ, expectationValue_unit_smul B hc ψ]

end PhaseInvariance

private lemma polar_evolve {α : ℂ} {φ : ℝ}
    (hα : α = (‖α‖ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) (θ : ℝ) :
    let β := α * Complex.exp (-Complex.I * (θ : ℂ));
    ‖β‖ = ‖α‖ ∧ β = (‖β‖ : ℂ) * Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ)) := by
  intro β
  have hnorm : ‖β‖ = ‖α‖ := by
    simp only [β, norm_mul, norm_exp_neg_I_mul_ofReal, mul_one]
  refine ⟨hnorm, ?_⟩
  rw [hnorm]
  dsimp only [β]
  conv_lhs => rw [hα]
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private lemma polar_arg (α : ℂ) :
    α = (‖α‖ : ℂ) * Complex.exp (Complex.I * (α.arg : ℂ)) := by
  simp [mul_comm Complex.I]

/-- Repaired time-dependent position expectation value
$x(t) = 2\sqrt{\frac{\hbar}{2m\Omega}} |\alpha| \cos(t\Omega - \phi)$. -/
theorem expectationValue_xOp_timeEvolvedCoherentState {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) {α : ℂ} {φ : ℝ}
    (hα : α = (‖α‖ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) (t : ℝ) :
    QuantumInformation.expectationValue (schwartzEnd xOp.toLinearMap)
        (toSchwartzL2 (timeEvolvedCoherentState m ω μ ħ hm hħ hμ α t)) =
      2 * Real.sqrt (ħ / (2 * m * effFreq ω μ)) * ‖α‖ * Real.cos (t * effFreq ω μ - φ) := by
  obtain ⟨hnorm, hβ⟩ := polar_evolve hα (effFreq ω μ * t)
  rw [timeEvolvedCoherentState_def, toSchwartzL2_smul,
    expectationValue_unit_smul _ (norm_exp_neg_I_mul_ofReal _),
    expectationValue_xOp_coherentState hm hħ hμ hβ, hnorm,
    show φ - effFreq ω μ * t = -(t * effFreq ω μ - φ) by ring, Real.cos_neg]

/-- Unsimplified form of the time-dependent position expectation value $x(t)$ prior to
cancelling the $(\mu/\Omega)\cos\phi\sin(t\Omega)$ terms. -/
theorem expectationValue_xOp_timeEvolvedCoherentState_eq_unsimplified {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) {α : ℂ} {φ : ℝ}
    (hα : α = (‖α‖ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) (t : ℝ) :
    QuantumInformation.expectationValue (schwartzEnd xOp.toLinearMap)
        (toSchwartzL2 (timeEvolvedCoherentState m ω μ ħ hm hħ hμ α t)) =
      2 * Real.sqrt (ħ / (2 * m * effFreq ω μ)) * ‖α‖ *
        (Real.cos φ *
            (Real.cos (t * effFreq ω μ) + (μ / effFreq ω μ) * Real.sin (t * effFreq ω μ)) +
          ((effFreq ω μ * Real.sin φ - μ * Real.cos φ) / effFreq ω μ) *
            Real.sin (t * effFreq ω μ)) := by
  rw [expectationValue_xOp_timeEvolvedCoherentState hm hħ hμ hα t]
  congr 1
  rw [Real.cos_sub]
  field_simp [effFreq_ne_zero hμ]
  ring

/-- Concrete counterexample showing the uncancelled $+(\mu/\Omega)\sin(t\Omega - \phi)$
expression differs from the true position expectation value at
`(m = 2, ω = 5, μ = 3, ħ = 1, α = 1, φ = 0, t = π/8)`. -/
theorem eq41_paper_counterexample :
    ∃ (hm : (0 : ℝ) < 2) (hħ : (0 : ℝ) < 1) (hμ : |(3 : ℝ)| < (5 : ℝ)),
      let t : ℝ := Real.pi / 8;
      let paperRHS : ℝ :=
        2 * Real.sqrt (1 / (2 * 2 * effFreq 5 3)) * ‖(1 : ℂ)‖ *
          (Real.cos (t * effFreq 5 3 - 0) +
            (3 / effFreq 5 3) * Real.sin (t * effFreq 5 3 - 0));
      QuantumInformation.expectationValue (schwartzEnd xOp.toLinearMap)
          (toSchwartzL2 (timeEvolvedCoherentState 2 5 3 1 hm hħ hμ 1 t)) ≠ paperRHS := by
  have hm : (0 : ℝ) < 2 := by norm_num
  have hħ : (0 : ℝ) < 1 := by norm_num
  have hμ : |(3 : ℝ)| < (5 : ℝ) := by norm_num
  have hΩ : effFreq 5 3 = 4 := by
    rw [effFreq_def, show (5 : ℝ) ^ 2 - 3 ^ 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : (1 : ℂ) = (‖(1 : ℂ)‖ : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) := by simp
  refine ⟨hm, hħ, hμ, ?_⟩
  dsimp only
  rw [expectationValue_xOp_timeEvolvedCoherentState hm hħ hμ h1, hΩ,
    show Real.pi / 8 * 4 - 0 = Real.pi / 2 by ring, Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num

/-- Time-dependent momentum expectation value
$p(t) = -2\sqrt{\frac{m\hbar}{2\Omega}} |\alpha| (\mu \cos(t\Omega - \phi) +
\Omega \sin(t\Omega - \phi))$. -/
theorem expectationValue_pOp_timeEvolvedCoherentState {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) {α : ℂ} {φ : ℝ}
    (hα : α = (‖α‖ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) (t : ℝ) :
    QuantumInformation.expectationValue (schwartzEnd (pOp ħ).toLinearMap)
        (toSchwartzL2 (timeEvolvedCoherentState m ω μ ħ hm hħ hμ α t)) =
      -2 * Real.sqrt (m * ħ / (2 * effFreq ω μ)) * ‖α‖ *
        (μ * Real.cos (t * effFreq ω μ - φ) + effFreq ω μ * Real.sin (t * effFreq ω μ - φ)) := by
  obtain ⟨hnorm, hβ⟩ := polar_evolve hα (effFreq ω μ * t)
  rw [timeEvolvedCoherentState_def, toSchwartzL2_smul,
    expectationValue_unit_smul _ (norm_exp_neg_I_mul_ofReal _),
    expectationValue_pOp_coherentState hm hħ hμ hβ, hnorm,
    show φ - effFreq ω μ * t = -(t * effFreq ω μ - φ) by ring, Real.sin_neg, Real.cos_neg]
  ring

/-- Time-invariant position variance of $|\alpha(t)\rangle$:
$\Delta_{\alpha(t)}^2 x = \frac{\hbar}{2m\Omega}$. -/
theorem variance_xOp_timeEvolvedCoherentState {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (α : ℂ) (t : ℝ) :
    QuantumInformation.variance (schwartzEnd xOp.toLinearMap)
        (toSchwartzL2 (timeEvolvedCoherentState m ω μ ħ hm hħ hμ α t)) =
      ħ / (2 * m * effFreq ω μ) := by
  rw [timeEvolvedCoherentState_def, toSchwartzL2_smul,
    variance_unit_smul _ (norm_exp_neg_I_mul_ofReal _), variance_xOp_coherentState]

/-- Time-invariant momentum variance of $|\alpha(t)\rangle$:
$\Delta_{\alpha(t)}^2 p = \frac{\hbar \omega^2 m}{2\Omega}$. -/
theorem variance_pOp_timeEvolvedCoherentState {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (α : ℂ) (t : ℝ) :
    QuantumInformation.variance (schwartzEnd (pOp ħ).toLinearMap)
        (toSchwartzL2 (timeEvolvedCoherentState m ω μ ħ hm hħ hμ α t)) =
      ħ * ω ^ 2 * m / (2 * effFreq ω μ) := by
  rw [timeEvolvedCoherentState_def, toSchwartzL2_smul,
    variance_unit_smul _ (norm_exp_neg_I_mul_ofReal _), variance_pOp_coherentState]

/-- Persistence of minimum uncertainty along time evolution:
$\Delta_{\alpha(t)} x \, \Delta_{\alpha(t)} p = \frac{\hbar\omega}{2\Omega}$. -/
theorem stdDev_mul_timeEvolvedCoherentState {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (α : ℂ) (t : ℝ) :
    QuantumInformation.stdDev (schwartzEnd xOp.toLinearMap)
          (toSchwartzL2 (timeEvolvedCoherentState m ω μ ħ hm hħ hμ α t)) *
        QuantumInformation.stdDev (schwartzEnd (pOp ħ).toLinearMap)
          (toSchwartzL2 (timeEvolvedCoherentState m ω μ ħ hm hħ hμ α t)) =
      ħ * ω / (2 * effFreq ω μ) := by
  rw [timeEvolvedCoherentState_def, toSchwartzL2_smul,
    stdDev_unit_smul _ (norm_exp_neg_I_mul_ofReal _),
    stdDev_unit_smul _ (norm_exp_neg_I_mul_ofReal _), stdDev_mul_coherentState]

/-- Normalized-coupling form of the time-evolved coherent-state uncertainty product:
$\Delta_{\alpha(t)} x \, \Delta_{\alpha(t)} p = (\hbar/2)/\sqrt{1 - \mu^2/\omega^2}$. -/
theorem stdDev_mul_timeEvolvedCoherentState_eq_div_sqrt {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (α : ℂ) (t : ℝ) :
    QuantumInformation.stdDev (schwartzEnd xOp.toLinearMap)
          (toSchwartzL2 (timeEvolvedCoherentState m ω μ ħ hm hħ hμ α t)) *
        QuantumInformation.stdDev (schwartzEnd (pOp ħ).toLinearMap)
          (toSchwartzL2 (timeEvolvedCoherentState m ω μ ħ hm hħ hμ α t)) =
      (ħ / 2) / Real.sqrt (1 - μ ^ 2 / ω ^ 2) := by
  rw [stdDev_mul_timeEvolvedCoherentState, uncertaintyLowerBound_eq hμ]

/-- Time-invariant position-momentum covariance of $|\alpha(t)\rangle$:
$\mathrm{Cov}_{\alpha(t)}(\hat{x}, \hat{p}) = -\frac{\hbar \mu}{2\Omega}$. -/
theorem covariance_xOp_pOp_timeEvolvedCoherentState {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (α : ℂ) (t : ℝ) :
    QuantumInformation.covariance (schwartzEnd xOp.toLinearMap)
        (schwartzEnd (pOp ħ).toLinearMap)
        (toSchwartzL2 (timeEvolvedCoherentState m ω μ ħ hm hħ hμ α t)) =
      -(ħ * μ / (2 * effFreq ω μ)) := by
  rw [timeEvolvedCoherentState_def, toSchwartzL2_smul,
    covariance_unit_smul _ _ (norm_exp_neg_I_mul_ofReal _), covariance_xOp_pOp_coherentState]

/-- Persistence of Robertson–Schrödinger saturation along coherent-state time evolution. -/
theorem robertson_schrodinger_timeEvolvedCoherentState {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (α : ℂ) (t : ℝ) :
    QuantumInformation.covariance (schwartzEnd xOp.toLinearMap)
            (schwartzEnd (pOp ħ).toLinearMap)
            (toSchwartzL2 (timeEvolvedCoherentState m ω μ ħ hm hħ hμ α t)) ^ 2 +
        ħ ^ 2 / 4 =
      QuantumInformation.variance (schwartzEnd xOp.toLinearMap)
          (toSchwartzL2 (timeEvolvedCoherentState m ω μ ħ hm hħ hμ α t)) *
        QuantumInformation.variance (schwartzEnd (pOp ħ).toLinearMap)
          (toSchwartzL2 (timeEvolvedCoherentState m ω μ ħ hm hħ hμ α t)) := by
  rw [timeEvolvedCoherentState_def, toSchwartzL2_smul,
    covariance_unit_smul _ _ (norm_exp_neg_I_mul_ofReal _),
    variance_unit_smul _ (norm_exp_neg_I_mul_ofReal _),
    variance_unit_smul _ (norm_exp_neg_I_mul_ofReal _),
    robertson_schrodinger_coherentState]

/-! ### 4. Classical Hamilton Equations and Ehrenfest Verification -/

private lemma mul_sqrt_div_m {m ω μ ħ : ℝ} (hm : 0 < m) :
    m * Real.sqrt (ħ / (2 * m * effFreq ω μ)) = Real.sqrt (m * ħ / (2 * effFreq ω μ)) := by
  conv_lhs =>
    arg 1
    rw [← Real.sqrt_sq hm.le]
  rw [← Real.sqrt_mul (sq_nonneg m)]
  congr 1
  field_simp [hm.ne']

/-- First Hamilton equation for coherent-state expectation values:
$\frac{d}{dt} x(t) = \frac{p(t)}{m} + \mu x(t)$. -/
theorem hasDerivAt_expectationValue_xOp_timeEvolvedCoherentState {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (α : ℂ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        QuantumInformation.expectationValue (schwartzEnd xOp.toLinearMap)
          (toSchwartzL2 (timeEvolvedCoherentState m ω μ ħ hm hħ hμ α s)))
      (QuantumInformation.expectationValue (schwartzEnd (pOp ħ).toLinearMap)
          (toSchwartzL2 (timeEvolvedCoherentState m ω μ ħ hm hħ hμ α t)) / m +
        μ * QuantumInformation.expectationValue (schwartzEnd xOp.toLinearMap)
          (toSchwartzL2 (timeEvolvedCoherentState m ω μ ħ hm hħ hμ α t))) t := by
  have hα := polar_arg α
  have hfun : (fun s : ℝ ↦
      QuantumInformation.expectationValue (schwartzEnd xOp.toLinearMap)
        (toSchwartzL2 (timeEvolvedCoherentState m ω μ ħ hm hħ hμ α s))) =
      fun s : ℝ ↦ 2 * Real.sqrt (ħ / (2 * m * effFreq ω μ)) * ‖α‖ *
        Real.cos (s * effFreq ω μ - α.arg) :=
    funext (expectationValue_xOp_timeEvolvedCoherentState hm hħ hμ hα)
  have hlin : HasDerivAt (fun s : ℝ ↦ s * effFreq ω μ - α.arg) (effFreq ω μ) t := by
    simpa using ((hasDerivAt_id' t).mul_const (effFreq ω μ)).sub_const α.arg
  have hcos : HasDerivAt
      (fun s : ℝ ↦ 2 * Real.sqrt (ħ / (2 * m * effFreq ω μ)) * ‖α‖ *
        Real.cos (s * effFreq ω μ - α.arg))
      (2 * Real.sqrt (ħ / (2 * m * effFreq ω μ)) * ‖α‖ *
        (-Real.sin (t * effFreq ω μ - α.arg) * effFreq ω μ)) t :=
    ((Real.hasDerivAt_cos _).comp t hlin).const_mul _
  have hd := hcos.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun s ↦ congrFun hfun s))
  rw [expectationValue_pOp_timeEvolvedCoherentState hm hħ hμ hα t,
    expectationValue_xOp_timeEvolvedCoherentState hm hħ hμ hα t,
    ← mul_sqrt_div_m (ω := ω) (μ := μ) (ħ := ħ) hm]
  convert hd using 1
  field_simp [hm.ne']
  ring

/-- Second Hamilton equation for coherent-state expectation values:
$\frac{d}{dt} p(t) = -m\omega^2 x(t) - \mu p(t)$. -/
theorem hasDerivAt_expectationValue_pOp_timeEvolvedCoherentState {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (α : ℂ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        QuantumInformation.expectationValue (schwartzEnd (pOp ħ).toLinearMap)
          (toSchwartzL2 (timeEvolvedCoherentState m ω μ ħ hm hħ hμ α s)))
      (-m * ω ^ 2 * QuantumInformation.expectationValue (schwartzEnd xOp.toLinearMap)
          (toSchwartzL2 (timeEvolvedCoherentState m ω μ ħ hm hħ hμ α t)) -
        μ * QuantumInformation.expectationValue (schwartzEnd (pOp ħ).toLinearMap)
          (toSchwartzL2 (timeEvolvedCoherentState m ω μ ħ hm hħ hμ α t))) t := by
  have hα := polar_arg α
  have hfun : (fun s : ℝ ↦
      QuantumInformation.expectationValue (schwartzEnd (pOp ħ).toLinearMap)
        (toSchwartzL2 (timeEvolvedCoherentState m ω μ ħ hm hħ hμ α s))) =
      fun s : ℝ ↦ -2 * Real.sqrt (m * ħ / (2 * effFreq ω μ)) * ‖α‖ *
        (μ * Real.cos (s * effFreq ω μ - α.arg) +
          effFreq ω μ * Real.sin (s * effFreq ω μ - α.arg)) :=
    funext (expectationValue_pOp_timeEvolvedCoherentState hm hħ hμ hα)
  have hlin : HasDerivAt (fun s : ℝ ↦ s * effFreq ω μ - α.arg) (effFreq ω μ) t := by
    simpa using ((hasDerivAt_id' t).mul_const (effFreq ω μ)).sub_const α.arg
  have hcos : HasDerivAt (fun s : ℝ ↦ μ * Real.cos (s * effFreq ω μ - α.arg))
      (μ * (-Real.sin (t * effFreq ω μ - α.arg) * effFreq ω μ)) t :=
    ((Real.hasDerivAt_cos _).comp t hlin).const_mul μ
  have hsin : HasDerivAt (fun s : ℝ ↦ effFreq ω μ * Real.sin (s * effFreq ω μ - α.arg))
      (effFreq ω μ * (Real.cos (t * effFreq ω μ - α.arg) * effFreq ω μ)) t :=
    ((Real.hasDerivAt_sin _).comp t hlin).const_mul (effFreq ω μ)
  have hd := ((hcos.add hsin).const_mul
    (-2 * Real.sqrt (m * ħ / (2 * effFreq ω μ)) * ‖α‖)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun s ↦ congrFun hfun s))
  rw [expectationValue_xOp_timeEvolvedCoherentState hm hħ hμ hα t,
    expectationValue_pOp_timeEvolvedCoherentState hm hħ hμ hα t,
    show -m * ω ^ 2 * (2 * Real.sqrt (ħ / (2 * m * effFreq ω μ)) * ‖α‖ *
        Real.cos (t * effFreq ω μ - α.arg)) =
      -(ω ^ 2 * (2 * (m * Real.sqrt (ħ / (2 * m * effFreq ω μ))) * ‖α‖ *
        Real.cos (t * effFreq ω μ - α.arg))) by ring,
    mul_sqrt_div_m (ω := ω) (μ := μ) (ħ := ħ) hm]
  convert hd using 1
  have hΩ2 : effFreq ω μ ^ 2 = ω ^ 2 - μ ^ 2 := effFreq_sq hμ
  linear_combination
    2 * Real.sqrt (m * ħ / (2 * effFreq ω μ)) * ‖α‖ * Real.cos (t * effFreq ω μ - α.arg) * hΩ2

/-- Effective classical harmonic oscillator equation of motion:
$\ddot{x}(t) = -(\omega^2 - \mu^2) x(t)$. -/
theorem secondDeriv_expectationValue_xOp_timeEvolvedCoherentState {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) (α : ℂ) (t : ℝ) :
    deriv (deriv (fun s : ℝ ↦
      QuantumInformation.expectationValue (schwartzEnd xOp.toLinearMap)
        (toSchwartzL2 (timeEvolvedCoherentState m ω μ ħ hm hħ hμ α s)))) t =
      -(ω ^ 2 - μ ^ 2) * QuantumInformation.expectationValue (schwartzEnd xOp.toLinearMap)
        (toSchwartzL2 (timeEvolvedCoherentState m ω μ ħ hm hħ hμ α t)) := by
  let xExp : ℝ → ℝ := fun s ↦
    QuantumInformation.expectationValue (schwartzEnd xOp.toLinearMap)
      (toSchwartzL2 (timeEvolvedCoherentState m ω μ ħ hm hħ hμ α s))
  let pExp : ℝ → ℝ := fun s ↦
    QuantumInformation.expectationValue (schwartzEnd (pOp ħ).toLinearMap)
      (toSchwartzL2 (timeEvolvedCoherentState m ω μ ħ hm hħ hμ α s))
  have hx1 : deriv xExp = fun s ↦ pExp s / m + μ * xExp s :=
    funext fun s ↦ (hasDerivAt_expectationValue_xOp_timeEvolvedCoherentState hm hħ hμ α s).deriv
  have hd : HasDerivAt (fun s ↦ pExp s / m + μ * xExp s)
      ((-m * ω ^ 2 * xExp t - μ * pExp t) / m + μ * (pExp t / m + μ * xExp t)) t :=
    ((hasDerivAt_expectationValue_pOp_timeEvolvedCoherentState hm hħ hμ α t).div_const m).add
      ((hasDerivAt_expectationValue_xOp_timeEvolvedCoherentState hm hħ hμ α t).const_mul μ)
  dsimp only [xExp, pExp] at hx1 hd ⊢
  rw [hx1, hd.deriv]
  field_simp [hm.ne']
  ring

/-! ### 5. Joint Non-Vacuity Check on Canonical Time-Evolved Coherent States -/

/-- Non-vacuity check: at `(m = 2, ω = 5, μ = 3, ħ = 1, α = 1 + i, t = 1)`, the time-evolved
coherent state is normalized, solves the instantaneous annihilation eigenvalue equation and
time-dependent Schrödinger PDE, preserves $\Delta x \Delta p = 5/8$ and Robertson–Schrödinger
saturation, and satisfies $\ddot{x}(1) = -16 x(1)$. -/
theorem nonvacuity_coherent_dynamics :
    ∃ (hm : (0 : ℝ) < 2) (hħ : (0 : ℝ) < 1) (hμ : |(3 : ℝ)| < (5 : ℝ)),
      let ψ := timeEvolvedCoherentState 2 5 3 1 hm hħ hμ (1 + Complex.I) 1;
      QuantumInformation.IsNormalizedState (toSchwartzL2 ψ) ∧
        annihilationOp 2 5 3 1 ψ =
          ((1 + Complex.I) * Complex.exp (-Complex.I * ((effFreq 5 3 * 1 : ℝ) : ℂ))) • ψ ∧
        Complex.I * (1 : ℂ) *
            deriv (fun s : ℝ ↦
              timeEvolvedCoherentState 2 5 3 1 hm hħ hμ (1 + Complex.I) s 0) 1 =
          hamiltonianOp 2 5 3 1 ψ 0 ∧
        QuantumInformation.stdDev (schwartzEnd xOp.toLinearMap) (toSchwartzL2 ψ) *
            QuantumInformation.stdDev (schwartzEnd (pOp 1).toLinearMap) (toSchwartzL2 ψ) =
          5 / 8 ∧
        QuantumInformation.covariance (schwartzEnd xOp.toLinearMap)
              (schwartzEnd (pOp 1).toLinearMap) (toSchwartzL2 ψ) ^ 2 + 1 ^ 2 / 4 =
            QuantumInformation.variance (schwartzEnd xOp.toLinearMap) (toSchwartzL2 ψ) *
              QuantumInformation.variance (schwartzEnd (pOp 1).toLinearMap) (toSchwartzL2 ψ) ∧
        deriv (deriv (fun s : ℝ ↦
          QuantumInformation.expectationValue (schwartzEnd xOp.toLinearMap)
            (toSchwartzL2 (timeEvolvedCoherentState 2 5 3 1 hm hħ hμ (1 + Complex.I) s)))) 1 =
          -(5 ^ 2 - 3 ^ 2) *
            QuantumInformation.expectationValue (schwartzEnd xOp.toLinearMap)
              (toSchwartzL2 ψ) := by
  have hm : (0 : ℝ) < 2 := by norm_num
  have hħ : (0 : ℝ) < 1 := by norm_num
  have hμ : |(3 : ℝ)| < (5 : ℝ) := by norm_num
  have hΩ : effFreq 5 3 = 4 := by
    rw [effFreq_def, show (5 : ℝ) ^ 2 - 3 ^ 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hm, hħ, hμ, (isNormalizedState_timeEvolvedCoherentState hm hħ hμ (1 + Complex.I) 1).2,
    annihilationOp_timeEvolvedCoherentState hm hħ hμ (1 + Complex.I) 1,
    schrodinger_pde_timeEvolvedCoherentState hm hħ hμ (1 + Complex.I) 1 0, ?_,
    robertson_schrodinger_timeEvolvedCoherentState hm hħ hμ (1 + Complex.I) 1,
    secondDeriv_expectationValue_xOp_timeEvolvedCoherentState hm hħ hμ (1 + Complex.I) 1⟩
  rw [stdDev_mul_timeEvolvedCoherentState, hΩ]
  norm_num

end Papers.arxiv_2402_07842
