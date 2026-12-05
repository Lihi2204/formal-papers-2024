module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alviu Rey Nasir, José Luís Da Silva, Jingle
   Magallanes, Herry Pribawanto Suryawan, Roshin Marielle Nasir-Britos, "A Kuramoto Model for
   the Bound State Aharonov-Bohm Effect", arXiv:2408.06162 (v1),
   https://arxiv.org/abs/2408.06162v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.CoupledOscillator.Kuramoto
public import TauCeti.Analysis.Complex.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Aharonov-Bohm Kuramoto Model: Definitions, Wavefunctions, and ODE Setup

Core mathematical definitions and Section 2 model setup for Nasir et al., *A Kuramoto Model for
the Bound State Aharonov-Bohm Effect* (`arXiv:2408.06162v1`), built on the canonical
`Dynamics.kuramotoVectorField` and `Dynamics.IsKuramotoSolution` carriers from
`PaperLib.Dynamics.CoupledOscillator.Kuramoto`.

## Main declarations
- `Papers.arxiv_2408_06162.kuramotoField_completeGraph_eq`: identification of the complete-graph
  Kuramoto vector field with uniform coupling $K / N$.
- `Papers.arxiv_2408_06162.isKuramotoSolution_two_iff`: specialization to two oscillators.
- `Papers.arxiv_2408_06162.fluxQuantum`, `Papers.arxiv_2408_06162.fluxParameter`: Aharonov-Bohm
  flux quantum $\phi_0$ and flux parameter $\alpha = l/n$ with fractional-part detectability.
- `Papers.arxiv_2408_06162.psiInc`, `Papers.arxiv_2408_06162.psiScatt`,
  `Papers.arxiv_2408_06162.omegaInc`, `Papers.arxiv_2408_06162.couplingAB`: incident/scattered
  wavefunctions, phase frequencies, and phase-integral/amplitude decompositions.
- `Papers.arxiv_2408_06162.IsABKuramotoModel`, `Papers.arxiv_2408_06162.abVelocityRatio`,
  `Papers.arxiv_2408_06162.limitVelocityRatio`: coupled bound-state AB-Kuramoto ODE system and
  reduced velocity ratio.
- `Papers.arxiv_2408_06162.erratum_eq_int_of_omega_false_at_zero`,
  `Papers.arxiv_2408_06162.erratum_eq3_eq4_coupling_factor_mismatch`: formal refutations of the
  missing integration constant in the incident phase integral and the factor-of-two coupling
  discrepancy between the two-oscillator Kuramoto substitution and the posited AB-Kuramoto ODEs.

## Source correspondence (`Nasir_et_al_...tex`, `arXiv:2408.06162v1`)
- `\label{km}` (L71): `kuramotoField_completeGraph_eq`.
- `\label{phase}` (L88, L91): `fluxQuantum`, `fluxParameter`, `fluxParameter_eq_div`,
  `fract_electronFluxParameter_eq_zero_iff`.
- `\label{eq:km-ab}`, `\label{eq:km-ab2}` (L95-100): `isKuramotoSolution_two_iff`.
- `\label{eq:psi_inc2}`, `\label{eq:psi_scattered}` (L122-126): `psiInc`, `psiScatt`.
- `\label{eq:int_of_omega}` (L140): `integral_omegaInc_eq`,
  `erratum_eq_int_of_omega_false_at_zero`.
- `\label{eq:omega}`, `\label{eq:k/2}` (L145, L150): `omegaInc`, `couplingAB`,
  `hasDerivAt_incPhase`, `hasDerivAt_scattPhase`.
- `\label{eq:thetadot1}`, `\label{eq:thetadot2}` (L156-160): `IsABKuramotoModel`,
  `erratum_eq3_eq4_coupling_factor_mismatch`.

## Formalization Notes
1. Line 140 omits the initial-value term $-R k$ from $\int_0^t \omega_{\mathrm{inc}}(s)\,ds$
   when $\theta(0) = 0$; consequently the prefactor $A = e^{-i R k}$ is generally non-real.
2. Substituting $K = \dot{\theta}/2$ into the $N=2$ Kuramoto equations $\pm (K/2)\sin(\Theta_2 -
   \Theta_1)$ yields $\pm \dot{\theta}/4$, whereas lines 156-160 write $\pm \dot{\theta}/2$ and
   use the signed angular velocity $\dot{\theta}_2 = -\dot{\theta}_1$ on Path 2.
-/

public section

namespace Papers.arxiv_2408_06162

open Complex Real MeasureTheory PaperLib

/-! ### Complete-graph Kuramoto equations and two-oscillator reduction -/

section KuramotoSetup

/-- On the complete graph over `Fin N`, `Dynamics.kuramotoVectorField` with coupling `K / N` equals
the standard all-to-all Kuramoto right-hand side $\omega_i + \frac{K}{N} \sum_j \sin(\theta_j -
\theta_i)$. -/
theorem kuramotoField_completeGraph_eq (N : ℕ) (K : ℝ) (ω θ : Fin N → ℝ) (i : Fin N) :
    Dynamics.kuramotoVectorField (⊤ : SimpleGraph (Fin N)) (K / (N : ℝ)) ω θ i =
      ω i + (K / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j - θ i) := by
  classical
  rw [Dynamics.kuramotoVectorField_apply, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- For two oscillators (`Fin 2`), solving the complete-graph Kuramoto ODE with uniform coupling
`K / 2` is equivalent to the pair of coupled scalar ODEs
$\dot{\Theta}_1 = \omega_1 + \frac{K}{2}\sin(\Theta_2 - \Theta_1)$ and
$\dot{\Theta}_2 = \omega_2 - \frac{K}{2}\sin(\Theta_2 - \Theta_1)$. -/
theorem isKuramotoSolution_two_iff (K : ℝ) (ω : Fin 2 → ℝ) (Θ : ℝ → Fin 2 → ℝ) :
    Dynamics.IsKuramotoSolution (⊤ : SimpleGraph (Fin 2)) (K / 2) ω Θ ↔
      (∀ t : ℝ, HasDerivAt (fun s ↦ Θ s 0)
        (ω 0 + (K / 2) * Real.sin (Θ t 1 - Θ t 0)) t) ∧
      (∀ t : ℝ, HasDerivAt (fun s ↦ Θ s 1)
        (ω 1 - (K / 2) * Real.sin (Θ t 1 - Θ t 0)) t) := by
  have hvec : ∀ (t : ℝ),
      Dynamics.kuramotoVectorField (⊤ : SimpleGraph (Fin 2)) (K / 2) ω (Θ t) 0 =
        ω 0 + (K / 2) * Real.sin (Θ t 1 - Θ t 0) ∧
      Dynamics.kuramotoVectorField (⊤ : SimpleGraph (Fin 2)) (K / 2) ω (Θ t) 1 =
        ω 1 - (K / 2) * Real.sin (Θ t 1 - Θ t 0) := by
    intro t
    have h0 := kuramotoField_completeGraph_eq 2 K ω (Θ t) 0
    have h1 := kuramotoField_completeGraph_eq 2 K ω (Θ t) 1
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, Fin.sum_univ_two, sub_self, Real.sin_zero,
      zero_add] at h0
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, Fin.sum_univ_two, sub_self, Real.sin_zero,
      add_zero, show Θ t 0 - Θ t 1 = -(Θ t 1 - Θ t 0) by ring, Real.sin_neg] at h1
    exact ⟨h0, by linarith⟩
  constructor
  · intro h
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [← (hvec t).1]
      exact h t 0
    · rw [← (hvec t).2]
      exact h t 1
  · rintro ⟨h0, h1⟩ t i
    fin_cases i <;> dsimp
    · rw [(hvec t).1]
      exact h0 t
    · rw [(hvec t).2]
      exact h1 t

end KuramotoSetup

/-! ### Aharonov-Bohm flux quantum and flux parameter -/

section FluxParameter

/-- The magnetic flux quantum $\phi_0 = 2 \pi \hbar c / e$. -/
noncomputable def fluxQuantum (hbar c e : ℝ) : ℝ :=
  2 * Real.pi * hbar * c / e

/-- Definitional unfolding of `fluxQuantum`. -/
theorem fluxQuantum_def (hbar c e : ℝ) :
    fluxQuantum hbar c e = 2 * Real.pi * hbar * c / e := by
  rfl

/-- The dimensionless Aharonov-Bohm flux parameter $\alpha = l e \phi / (2 \pi \hbar c)$. -/
noncomputable def fluxParameter (l : ℤ) (e phi hbar c : ℝ) : ℝ :=
  (l : ℝ) * e * phi / (2 * Real.pi * hbar * c)

/-- Definitional unfolding of `fluxParameter`. -/
theorem fluxParameter_def (l : ℤ) (e phi hbar c : ℝ) :
    fluxParameter l e phi hbar c = (l : ℝ) * e * phi / (2 * Real.pi * hbar * c) := by
  rfl

/-- When the solenoid flux is $\phi = \phi_0 / n$ with $\hbar, c, e, n \neq 0$, the flux parameter
reduces to $\alpha = l / n$. -/
theorem fluxParameter_eq_div {l n : ℤ} {e hbar c : ℝ}
    (hn : n ≠ 0) (hhbar : hbar ≠ 0) (hc : c ≠ 0) (he : e ≠ 0) :
    fluxParameter l e (fluxQuantum hbar c e / (n : ℝ)) hbar c = (l : ℝ) / (n : ℝ) := by
  rw [fluxParameter_def, fluxQuantum_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  field_simp

/-- For an electron ($l = -1$) and source charge $n e$ ($n \in \mathbb{Z} \setminus \{0\}$), the
fractional part of $\alpha = -1 / n$ vanishes if and only if $|n| = 1$. -/
theorem fract_electronFluxParameter_eq_zero_iff {n : ℤ} (hn : n ≠ 0) :
    Int.fract ((-1 : ℝ) / (n : ℝ)) = 0 ↔ |n| = 1 := by
  rw [Int.fract_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hmul : (k : ℝ) * (n : ℝ) = -1 := by
      have h := congrArg (· * (n : ℝ)) hk
      simpa [div_mul_cancel₀ _ hnR] using h
    have hk_int : k * n = -1 := by exact_mod_cast hmul
    have h_abs : |k| * |n| = 1 := by
      rw [← abs_mul, hk_int]
      norm_num
    have hkn : |n| ≤ 1 := by
      have hkpos : 0 < |k| := abs_pos.mpr fun hk0 ↦ by simp [hk0] at hk_int
      nlinarith [abs_nonneg n]
    have hnpos : 1 ≤ |n| := Int.one_le_abs hn
    omega
  · intro hn1
    rcases abs_eq (by omega : (0 : ℤ) ≤ 1) |>.mp hn1 with rfl | rfl
    · exact ⟨-1, by norm_num⟩
    · exact ⟨1, by norm_num⟩

end FluxParameter

/-! ### Incident and scattered wavefunctions and phase frequencies -/

section Wavefunctions

/-- Incident Aharonov-Bohm wavefunction
$\psi_{\mathrm{inc}}(t) = \exp(-i(\alpha \theta(t) + R k \cos(\theta(t))))$. -/
noncomputable def psiInc (α R k : ℝ) (θ : ℝ → ℝ) (t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((α * θ t + R * k * Real.cos (θ t) : ℝ) : ℂ))

/-- Definitional unfolding of `psiInc`. -/
theorem psiInc_def (α R k : ℝ) (θ : ℝ → ℝ) (t : ℝ) :
    psiInc α R k θ t =
      Complex.exp (-Complex.I * ((α * θ t + R * k * Real.cos (θ t) : ℝ) : ℂ)) := by
  rfl

/-- Scattered Aharonov-Bohm wavefunction
$\psi_{\mathrm{scatt}}(t) = \frac{\sin(\pi\alpha)}{\sqrt{2\pi i R k}\cos(\theta(t)/2)}
\exp(-i(\theta(t)/2 - R k))$. -/
noncomputable def psiScatt (α R k : ℝ) (θ : ℝ → ℝ) (t : ℝ) : ℂ :=
  ((Real.sin (Real.pi * α) : ℝ) : ℂ) /
      (Complex.sqrt (2 * (Real.pi : ℂ) * Complex.I * (R : ℂ) * (k : ℂ)) *
        ((Real.cos (θ t / 2) : ℝ) : ℂ)) *
    Complex.exp (-Complex.I * ((θ t / 2 - R * k : ℝ) : ℂ))

/-- Definitional unfolding of `psiScatt`. -/
theorem psiScatt_def (α R k : ℝ) (θ : ℝ → ℝ) (t : ℝ) :
    psiScatt α R k θ t =
      ((Real.sin (Real.pi * α) : ℝ) : ℂ) /
          (Complex.sqrt (2 * (Real.pi : ℂ) * Complex.I * (R : ℂ) * (k : ℂ)) *
            ((Real.cos (θ t / 2) : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((θ t / 2 - R * k : ℝ) : ℂ)) := by
  rfl

/-- Incident phase frequency
$\omega_{\mathrm{inc}}(t) = (\alpha - R k \sin(\theta(t))) \dot{\theta}(t)$. -/
noncomputable def omegaInc (α R k : ℝ) (θ θ' : ℝ → ℝ) (t : ℝ) : ℝ :=
  (α - R * k * Real.sin (θ t)) * θ' t

/-- Definitional unfolding of `omegaInc`. -/
theorem omegaInc_def (α R k : ℝ) (θ θ' : ℝ → ℝ) (t : ℝ) :
    omegaInc α R k θ θ' t = (α - R * k * Real.sin (θ t)) * θ' t := by
  rfl

/-- Kuramoto coupling coefficient $K = \dot{\theta}(t) / 2$ extracted from the scattered-wave
phase. -/
noncomputable def couplingAB (θ' : ℝ → ℝ) (t : ℝ) : ℝ :=
  θ' t / 2

/-- Definitional unfolding of `couplingAB`. -/
theorem couplingAB_def (θ' : ℝ → ℝ) (t : ℝ) :
    couplingAB θ' t = θ' t / 2 := by
  rfl

/-- Time derivative of the incident phase $\alpha \theta(t) + R k \cos(\theta(t))$ equals
$\omega_{\mathrm{inc}}(t)$. -/
theorem hasDerivAt_incPhase (α R k : ℝ) {θ θ' : ℝ → ℝ} {t : ℝ}
    (hθ : HasDerivAt θ (θ' t) t) :
    HasDerivAt (fun s ↦ α * θ s + R * k * Real.cos (θ s)) (omegaInc α R k θ θ' t) t := by
  have h1 : HasDerivAt (fun s ↦ α * θ s) (α * θ' t) t := hθ.const_mul α
  have h2 : HasDerivAt (fun s ↦ R * k * Real.cos (θ s))
      (R * k * (-Real.sin (θ t) * θ' t)) t :=
    (hθ.cos).const_mul (R * k)
  convert h1.add h2 using 1
  rw [omegaInc_def]
  ring

/-- Time derivative of the scattered phase $\theta(t)/2 - R k + \pi/4$ equals `couplingAB`. -/
theorem hasDerivAt_scattPhase (R k : ℝ) {θ θ' : ℝ → ℝ} {t : ℝ}
    (hθ : HasDerivAt θ (θ' t) t) :
    HasDerivAt (fun s ↦ θ s / 2 - R * k + Real.pi / 4) (couplingAB θ' t) t := by
  have h1 : HasDerivAt (fun s ↦ θ s / 2) (θ' t / 2) t := hθ.div_const 2
  rw [couplingAB_def]
  convert (h1.sub_const (R * k)).add_const (Real.pi / 4) using 1

/-- Repaired phase-integral identity: when $\theta$ has continuous derivative $\theta'$ on $[0, t]$
(or $[t, 0]$) and $\theta(0) = 0$, the integral $\int_0^t \omega_{\mathrm{inc}}(s)\,ds$ equals
$\alpha \theta(t) + R k \cos(\theta(t)) - R k$, giving the constant-phase factorization of
`psiInc`. -/
theorem integral_omegaInc_eq (α R k : ℝ) {θ θ' : ℝ → ℝ} {t : ℝ}
    (hθ0 : θ 0 = 0) (hderiv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt θ (θ' s) s)
    (hcont : ContinuousOn θ' (Set.uIcc 0 t)) :
    ∫ s in (0 : ℝ)..t, omegaInc α R k θ θ' s =
      α * θ t + R * k * Real.cos (θ t) - R * k := by
  have hderiv' : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt (fun u ↦ α * θ u + R * k * Real.cos (θ u)) (omegaInc α R k θ θ' s) s :=
    fun s hs ↦ hasDerivAt_incPhase α R k (hderiv s hs)
  have hcont_θ : ContinuousOn θ (Set.uIcc 0 t) :=
    fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (omegaInc α R k θ θ') volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    have hsin : ContinuousOn (fun s ↦ α - R * k * Real.sin (θ s)) (Set.uIcc 0 t) :=
      continuousOn_const.sub
        (continuousOn_const.mul (Real.continuous_sin.comp_continuousOn hcont_θ))
    exact hsin.mul hcont
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv' hint, hθ0, mul_zero,
    Real.cos_zero, mul_one, zero_add]

/-- Factorization of `psiInc` into the constant unit phase factor $e^{-i R k}$ and
$\exp(-i \int_0^t \omega_{\mathrm{inc}}(s)\,ds)$ under $\theta(0) = 0$. -/
theorem psiInc_eq_exp_integral (α R k : ℝ) {θ θ' : ℝ → ℝ} {t : ℝ}
    (hθ0 : θ 0 = 0) (hderiv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt θ (θ' s) s)
    (hcont : ContinuousOn θ' (Set.uIcc 0 t)) :
    psiInc α R k θ t =
      Complex.exp (-Complex.I * ((R * k : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((∫ s in (0 : ℝ)..t, omegaInc α R k θ θ' s : ℝ) : ℂ)) := by
  rw [integral_omegaInc_eq α R k hθ0 hderiv hcont, psiInc_def, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Under the standing assumptions $\theta(0) = 0$, $R > 0$, and $k > 0$, the identity
$\int_0^t \omega_{\mathrm{inc}}(s)\,ds = \alpha \theta(t) + R k \cos(\theta(t))$ fails at
$t = 0$. -/
theorem erratum_eq_int_of_omega_false_at_zero {α R k : ℝ} (hR : 0 < R) (hk : 0 < k)
    {θ θ' : ℝ → ℝ} (hθ0 : θ 0 = 0) :
    ¬ (∀ t : ℝ, ∫ s in (0 : ℝ)..t, omegaInc α R k θ θ' s =
      α * θ t + R * k * Real.cos (θ t)) := by
  intro h
  have h0 := h 0
  rw [intervalIntegral.integral_same, hθ0, mul_zero, Real.cos_zero, zero_add, mul_one] at h0
  nlinarith

private lemma complex_sqrt_pos_mul_I {a : ℝ} (ha : 0 < a) :
    Complex.sqrt ((a : ℂ) * Complex.I) =
      ((Real.sqrt a : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) := by
  set z : ℂ := (a : ℂ) * Complex.I
  set w : ℂ := ((Real.sqrt a : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))
  have hsq_z : Complex.sqrt z ^ 2 = z := Complex.sq_sqrt z
  have hpi4 : Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) ^ 2 = Complex.I := by
    rw [← Complex.exp_nat_mul]
    have hmul : ((2 : ℕ) : ℂ) * (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hmul, Complex.exp_mul_I]
    simp
  have hsq_w : w ^ 2 = z := by
    dsimp [w, z]
    rw [mul_pow, hpi4, ← Complex.ofReal_pow, Real.sq_sqrt ha.le]
  have hdiff : (Complex.sqrt z - w) * (Complex.sqrt z + w) = 0 := by
    linear_combination hsq_z - hsq_w
  have hre_sqrt : 0 < (Complex.sqrt z).re := by
    rw [Complex.sqrt_re_pos_iff, Complex.mem_slitPlane_iff]
    right
    simp [z, ha.ne']
  have hre_w : 0 < w.re := by
    have hexp : Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
        ((Real.cos (Real.pi / 4) : ℝ) : ℂ) + ((Real.sin (Real.pi / 4) : ℝ) : ℂ) * Complex.I := by
      rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    dsimp [w]
    rw [hexp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, Real.cos_pi_div_four]
    exact mul_pos (Real.sqrt_pos.mpr ha) (by positivity)
  have hsum_ne : Complex.sqrt z + w ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.zero_re] at this
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hsum_ne)

/-- Exact amplitude-phase decomposition of `psiScatt` for $R > 0$, $k > 0$, making explicit the
$\pi / 4$ phase shift coming from $1 / \sqrt{i} = e^{-i\pi/4}$. -/
theorem psiScatt_eq_amp_exp (α R k : ℝ) (hR : 0 < R) (hk : 0 < k) (θ : ℝ → ℝ) (t : ℝ) :
    psiScatt α R k θ t =
      ((Real.sin (Real.pi * α) / (Real.sqrt (2 * Real.pi * R * k) * Real.cos (θ t / 2)) : ℝ) :
          ℂ) *
        Complex.exp (-Complex.I * ((θ t / 2 - R * k + Real.pi / 4 : ℝ) : ℂ)) := by
  rw [psiScatt_def]
  have ha : 0 < 2 * Real.pi * R * k := by positivity
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (R : ℂ) * (k : ℂ) =
      ((2 * Real.pi * R * k : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, complex_sqrt_pos_mul_I ha]
  set r : ℂ := ((Real.sqrt (2 * Real.pi * R * k) : ℝ) : ℂ)
  set c : ℂ := ((Real.cos (θ t / 2) : ℝ) : ℂ)
  set s : ℂ := ((Real.sin (Real.pi * α) : ℝ) : ℂ)
  set e1 : ℂ := Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))
  have hinv_e1 : e1⁻¹ = Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) := by
    dsimp [e1]
    rw [← Complex.exp_neg]
    congr 1
    ring
  have hexp : Complex.exp (-Complex.I * ((θ t / 2 - R * k + Real.pi / 4 : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((θ t / 2 - R * k : ℝ) : ℂ)) * e1⁻¹ := by
    rw [hinv_e1, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp]
  have hr_eq : ((Real.sin (Real.pi * α) /
      (Real.sqrt (2 * Real.pi * R * k) * Real.cos (θ t / 2)) : ℝ) : ℂ) = s / (r * c) := by
    simp only [Complex.ofReal_div, Complex.ofReal_mul, s, r, c]
  rw [hr_eq, inv_eq_one_div]
  ring

end Wavefunctions

/-! ### Coupled bound-state Aharonov-Bohm Kuramoto ODE system -/

section ABModel

/-- The coupled bound-state Aharonov-Bohm Kuramoto ODE system for Path 1 ($\theta_1 = \theta$)
and Path 2 ($\theta_2 = -\theta$):
$\dot{\Theta}_1 = [\alpha - R k \sin(\theta) + \frac{1}{2}\sin(\Theta_2 - \Theta_1)]\dot{\theta}$
and
$\dot{\Theta}_2 = [\alpha - R k \sin(-\theta) - \frac{1}{2}\sin(\Theta_2 - \Theta_1)]
(-\dot{\theta})$. -/
def IsABKuramotoModel (α R k : ℝ) (θ θ' Θ₁ Θ₂ : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, HasDerivAt Θ₁
    ((α - R * k * Real.sin (θ t) + (1 / 2 : ℝ) * Real.sin (Θ₂ t - Θ₁ t)) * θ' t) t) ∧
  (∀ t : ℝ, HasDerivAt Θ₂
    ((α - R * k * Real.sin (-θ t) - (1 / 2 : ℝ) * Real.sin (Θ₂ t - Θ₁ t)) * (-θ' t)) t)

/-- Equivalence unfolding of `IsABKuramotoModel`. -/
theorem isABKuramotoModel_iff (α R k : ℝ) (θ θ' Θ₁ Θ₂ : ℝ → ℝ) :
    IsABKuramotoModel α R k θ θ' Θ₁ Θ₂ ↔
      (∀ t : ℝ, HasDerivAt Θ₁
        ((α - R * k * Real.sin (θ t) + (1 / 2 : ℝ) * Real.sin (Θ₂ t - Θ₁ t)) * θ' t) t) ∧
      (∀ t : ℝ, HasDerivAt Θ₂
        ((α - R * k * Real.sin (-θ t) - (1 / 2 : ℝ) * Real.sin (Θ₂ t - Θ₁ t)) * (-θ' t)) t) := by
  rfl

/-- Reduced angular-phase velocity ratio
$\dot{\Theta}_1 / \dot{\theta} = \alpha - R k \sin\theta + \frac{1}{2}\sin(-2\theta\alpha)$. -/
noncomputable def abVelocityRatio (α R k θ : ℝ) : ℝ :=
  α - R * k * Real.sin θ + (1 / 2 : ℝ) * Real.sin (-2 * θ * α)

/-- Definitional unfolding of `abVelocityRatio`. -/
theorem abVelocityRatio_def (α R k θ : ℝ) :
    abVelocityRatio α R k θ =
      α - R * k * Real.sin θ + (1 / 2 : ℝ) * Real.sin (-2 * θ * α) := by
  rfl

/-- Limiting velocity ratio as $\theta \to \pi$: $\alpha - \frac{1}{2}\sin(2\pi\alpha)$. -/
noncomputable def limitVelocityRatio (α : ℝ) : ℝ :=
  α - (1 / 2 : ℝ) * Real.sin (2 * Real.pi * α)

/-- Definitional unfolding of `limitVelocityRatio`. -/
theorem limitVelocityRatio_def (α : ℝ) :
    limitVelocityRatio α = α - (1 / 2 : ℝ) * Real.sin (2 * Real.pi * α) := by
  rfl

/-- Substituting `omegaInc` and $K = \mathrm{couplingAB}\,\theta'\,t = \dot{\theta}(t) / 2$
into the two-oscillator Kuramoto equation with coupling $(K / 2)\sin(\Theta_2 - \Theta_1)$
yields a coupling coefficient of $\dot{\theta}(t) / 4$, differing from $\dot{\theta}(t) / 2$
whenever $\dot{\theta}(t) \neq 0$ and $\sin(\Theta_2(t) - \Theta_1(t)) \neq 0$. -/
theorem erratum_eq3_eq4_coupling_factor_mismatch {α R k : ℝ}
    (θ θ' Θ₁ Θ₂ : ℝ → ℝ) (t : ℝ)
    (hθ' : θ' t ≠ 0) (hsin : Real.sin (Θ₂ t - Θ₁ t) ≠ 0) :
    omegaInc α R k θ θ' t + (couplingAB θ' t / 2) * Real.sin (Θ₂ t - Θ₁ t) ≠
      (α - R * k * Real.sin (θ t) + (1 / 2 : ℝ) * Real.sin (Θ₂ t - Θ₁ t)) * θ' t := by
  rw [omegaInc_def, couplingAB_def]
  intro h
  have hdiff : (1 / 4 : ℝ) * Real.sin (Θ₂ t - Θ₁ t) * θ' t = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with h1 | h2
  · rcases mul_eq_zero.mp h1 with hnum | hsin0
    · norm_num at hnum
    · exact hsin hsin0
  · exact hθ' h2

/-- Under the uniform-coupling two-oscillator Kuramoto ODE with frequencies $\omega_1(t),
\omega_2(t)$ and uniform $K(t) = \dot{\theta}(t)$, $\Theta_2 - \Theta_1 = -2\alpha\theta$
fails whenever $\sin(2\alpha\theta(t)) \neq 0$ and $\dot{\theta}(t) \neq 0$. -/
theorem erratum_uniform_coupling_refutes_linear_phase_diff {α R k : ℝ}
    {θ θ' Θ₁ Θ₂ : ℝ → ℝ} {t : ℝ}
    (h1 : HasDerivAt Θ₁ (omegaInc α R k θ θ' t + (θ' t / 2) * Real.sin (Θ₂ t - Θ₁ t)) t)
    (h2 : HasDerivAt Θ₂
      (omegaInc α R k (fun s ↦ -θ s) (fun s ↦ -θ' s) t -
        (θ' t / 2) * Real.sin (Θ₂ t - Θ₁ t)) t)
    (hθ' : θ' t ≠ 0) (hsin : Real.sin (2 * α * θ t) ≠ 0) :
    ¬ (∀ s : ℝ, Θ₂ s - Θ₁ s = -2 * α * θ s) ∨ ¬ HasDerivAt θ (θ' t) t := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hdiff, hθ⟩
  have hsub := h2.fun_sub h1
  have hlin : HasDerivAt (fun s ↦ -2 * α * θ s) (-2 * α * θ' t) t := hθ.const_mul (-2 * α)
  have hcongr : (fun s ↦ Θ₂ s - Θ₁ s) = (fun s ↦ -2 * α * θ s) := funext hdiff
  rw [hcongr] at hsub
  have heq := hsub.unique hlin
  rw [omegaInc_def, omegaInc_def, Real.sin_neg] at heq
  have hsin_eq : Real.sin (Θ₂ t - Θ₁ t) = -Real.sin (2 * α * θ t) := by
    rw [hdiff t, show -2 * α * θ t = -(2 * α * θ t) by ring, Real.sin_neg]
  rw [hsin_eq] at heq
  have hprod : θ' t * Real.sin (2 * α * θ t) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with h0 | h0
  · exact hθ' h0
  · exact hsin h0

/-- Non-vacuity witness: `IsABKuramotoModel` with $\theta(0) = 0$, $\Theta_1(0) = \Theta_2(0) = 0$,
and $0 \le \theta(t) < \pi$ for all $t \ge 0$ is inhabited on a genuine nontrivial $C^1$ trajectory
with $\alpha = -1/2$, $R = 1$, $k = 1$. -/
theorem isABKuramotoModel_nonvacuous :
    ∃ (θ θ' Θ₁ Θ₂ : ℝ → ℝ),
      (∀ t, HasDerivAt θ (θ' t) t) ∧
      θ 0 = 0 ∧ Θ₁ 0 = 0 ∧ Θ₂ 0 = 0 ∧
      (∀ t, θ' t ≠ 0) ∧
      (∀ t ≥ 0, 0 ≤ θ t ∧ θ t < Real.pi) ∧
      IsABKuramotoModel (-1 / 2) 1 1 θ θ' Θ₁ Θ₂ := by
  let θ : ℝ → ℝ := fun t ↦ 2 * Real.arctan t
  let θ' : ℝ → ℝ := fun t ↦ 2 / (1 + t ^ 2)
  let Θ₁ : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * θ t - (1 / 2 : ℝ) * (1 - Real.cos (θ t))
  let Θ₂ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * θ t - (1 / 2 : ℝ) * (1 - Real.cos (θ t))
  have hθ : ∀ t : ℝ, HasDerivAt θ (θ' t) t := fun t ↦
    ((Real.hasDerivAt_arctan t).const_mul (2 : ℝ)).congr_deriv (by dsimp [θ']; ring)
  refine ⟨θ, θ', Θ₁, Θ₂, hθ, by simp [θ], by simp [Θ₁, θ], by simp [Θ₂, θ],
    fun t ↦ div_ne_zero two_ne_zero (by positivity), fun t ht ↦ ?_, ?_⟩
  · refine ⟨mul_nonneg two_pos.le (Real.arctan_nonneg.mpr ht), ?_⟩
    linarith [Real.arctan_lt_pi_div_two t]
  · rw [isABKuramotoModel_iff]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · have hc : HasDerivAt (fun s ↦ 1 - Real.cos (θ s)) (Real.sin (θ t) * θ' t) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub ((Real.hasDerivAt_cos (θ t)).comp t (hθ t))
      have h1 :
          HasDerivAt Θ₁ (-(1 / 2 : ℝ) * θ' t - (1 / 2 : ℝ) * (Real.sin (θ t) * θ' t)) t :=
        ((hθ t).const_mul (-(1 / 2 : ℝ))).fun_sub (hc.const_mul (1 / 2 : ℝ))
      refine h1.congr_deriv ?_
      have hdiff : Θ₂ t - Θ₁ t = θ t := by dsimp [Θ₁, Θ₂]; ring
      rw [hdiff]
      ring
    · have hc : HasDerivAt (fun s ↦ 1 - Real.cos (θ s)) (Real.sin (θ t) * θ' t) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub ((Real.hasDerivAt_cos (θ t)).comp t (hθ t))
      have h2 :
          HasDerivAt Θ₂ ((1 / 2 : ℝ) * θ' t - (1 / 2 : ℝ) * (Real.sin (θ t) * θ' t)) t :=
        ((hθ t).const_mul (1 / 2 : ℝ)).fun_sub (hc.const_mul (1 / 2 : ℝ))
      refine h2.congr_deriv ?_
      have hdiff : Θ₂ t - Θ₁ t = θ t := by dsimp [Θ₁, Θ₂]; ring
      rw [hdiff, Real.sin_neg]
      ring

end ABModel

end Papers.arxiv_2408_06162
