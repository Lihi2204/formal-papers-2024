module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prabal S. Negi, "Asymptotic
   Center--Manifold for the Navier--Stokes", arXiv:2411.03727 (v1),
   https://arxiv.org/abs/2411.03727v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Cycle-Averaged Stuart--Landau Reduction and Scale Invariance

This module formalizes the cycle-averaged Hopf amplitude and Stuart--Landau reduction of
Sections 4.3 (`cyl.tex`, Eqs. (33)--(35)) and 5.2 (`cavity.tex`, Eqs. (38)--(40)), eigenvector
normalization invariance (`cyl.tex` line 140), and inverse-Reynolds parameter rescaling of
Prabal S. Negi, *Asymptotic Center--Manifold for the Navier--Stokes* (`arXiv:2411.03727v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_03727.hopfCenterAmplitudeRHS`: the general cubic Hopf center-manifold
  amplitude ODE $\dot{x} = i\omega_c x + \sum_{2 \le j+k+l \le 3} c_{j,k,l}\eta^j x^k (x^*)^l$.
- `Papers.arxiv_2411_03727.hasDerivAt_conj_mul_self`,
  `Papers.arxiv_2411_03727.hasDerivAt_normSq_real`,
  `Papers.arxiv_2411_03727.hasDerivAt_polarPhase`: exact `HasDerivAt` identities for
  $d(|x|^2)/dt = x^*\dot{x} + x\dot{x}^*$ and the slow phase drift $d\phi/dt$ in polar form
  $x(t) = r(t)e^{i(\omega_c t + \phi(t))}$.
- `Papers.arxiv_2411_03727.cycleAverage`, `Papers.arxiv_2411_03727.cycleAverage_exp_eq_zero`:
  period-$T = 2\pi/\omega_c$ cycle average via `intervalIntegral` and exact vanishing of all
  oscillatory harmonics $e^{ik\omega_c t}$ ($k \in \mathbb{Z} \setminus \{0\}$).
- `Papers.arxiv_2411_03727.landauModulusAndPhase_of_hopfCenterAmplitude`,
  `Papers.arxiv_2411_03727.stuartLandau_of_modulusSq_phase`: cycle-averaged Landau modulus and
  slow phase drift equations (Eqs. (33)--(34), (38)--(39)) and combined complex Stuart--Landau
  equation $\dot{A} = (\sigma_r + i\sigma_i)A - \frac{1}{2}(l_r + il_i)|A|^2 A$
  (Eqs. (35), (40)).
- `Papers.arxiv_2411_03727.landauRatio_scale_invariant`,
  `Papers.arxiv_2411_03727.sigmaRe_linear_rescaling`,
  `Papers.arxiv_2411_03727.paperExamples_stuartLandau_checks`: eigenvector-normalization
  invariance of $l_i / l_r$, inverse-Reynolds growth-rate rescaling, and quantitative
  consistency checks for the cylinder-wake and open-cavity normal forms.

## Source correspondence

- Section 4.2 & Appendix Table 1 (`cyl.tex` Eq. (32), `cavity.tex` Eq. (37)): `hopfCubicIndices`,
  `hopfCenterAmplitudeRHS`.
- Section 4.3 (`The Stuart-Landau equation`, `cyl.tex` Eqs. (33)--(35), line 140) and
  Section 5.2 (`cavity.tex` Eqs. (38)--(40)): `hasDerivAt_conj_mul_self`,
  `hasDerivAt_normSq_real`, `hasDerivAt_polarPhase`, `cycleAverage`,
  `landauModulusAndPhase_of_hopfCenterAmplitude`, `stuartLandau_of_modulusSq_phase`,
  `landauRatio_scale_invariant`, `sigmaRe_linear_rescaling`, `paperExamples_stuartLandau_checks`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_03727

open scoped BigOperators

/-! ### Cubic Hopf Center-Manifold Amplitude ODE and Landau Coefficients -/

/-- The 16 quadratic and cubic multi-indices `(j, k, l)` satisfying `2 ≤ j + k + l ≤ 3`
corresponding to the nonlinear terms $\eta^j x^k (x^*)^l$ in the three-mode Hopf normal form
(`Appendix Table 1`, `cyl.tex` Eq. (32), `cavity.tex` Eq. (37)). -/
def hopfCubicIndices : Finset (ℕ × ℕ × ℕ) :=
  {(2, 0, 0), (1, 1, 0), (1, 0, 1), (0, 2, 0), (0, 1, 1), (0, 0, 2),
   (3, 0, 0), (2, 1, 0), (2, 0, 1), (1, 2, 0), (1, 1, 1), (1, 0, 2),
   (0, 3, 0), (0, 2, 1), (0, 1, 2), (0, 0, 3)}

lemma hopfCubicIndices_def :
    hopfCubicIndices =
      {(2, 0, 0), (1, 1, 0), (1, 0, 1), (0, 2, 0), (0, 1, 1), (0, 0, 2),
       (3, 0, 0), (2, 1, 0), (2, 0, 1), (1, 2, 0), (1, 1, 1), (1, 0, 2),
       (0, 3, 0), (0, 2, 1), (0, 1, 2), (0, 0, 3)} := rfl

theorem hopfCubicIndices_card : hopfCubicIndices.card = 16 := by
  decide

theorem hopfCubicIndices_resonant_iff (p : ℕ × ℕ × ℕ) :
    p ∈ hopfCubicIndices ∧ p.2.1 = p.2.2 + 1 ↔
      p = (1, 1, 0) ∨ p = (2, 1, 0) ∨ p = (0, 2, 1) := by
  constructor
  · rintro ⟨hp, hkl⟩
    simp only [hopfCubicIndices_def, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals subst h; simp only at hkl; first | omega | simp
  · rintro (rfl | rfl | rfl) <;> decide

/-- Right-hand side of the general cubic Hopf center-manifold amplitude equation
$\dot{x} = i\omega_c x + \sum_{2 \le j+k+l \le 3} c_{j,k,l}\eta^j x^k (x^*)^l$
(`cyl.tex` Eq. (32), `cavity.tex` Eq. (37)). -/
noncomputable def hopfCenterAmplitudeRHS (ωc η : ℝ) (c : ℕ × ℕ × ℕ → ℂ) (x : ℂ) : ℂ :=
  (Complex.I * ωc) * x +
    ∑ idx ∈ hopfCubicIndices,
      c idx * (η : ℂ) ^ idx.1 * x ^ idx.2.1 * (starRingEnd ℂ x) ^ idx.2.2

lemma hopfCenterAmplitudeRHS_def (ωc η : ℝ) (c : ℕ × ℕ × ℕ → ℂ) (x : ℂ) :
    hopfCenterAmplitudeRHS ωc η c x =
      (Complex.I * ωc) * x +
        ∑ idx ∈ hopfCubicIndices,
          c idx * (η : ℂ) ^ idx.1 * x ^ idx.2.1 * (starRingEnd ℂ x) ^ idx.2.2 := rfl

@[simp]
lemma hopfCenterAmplitudeRHS_apply (ωc η : ℝ) (c : ℕ × ℕ × ℕ → ℂ) (x : ℂ) :
    hopfCenterAmplitudeRHS ωc η c x =
      (Complex.I * ωc) * x +
        ∑ idx ∈ hopfCubicIndices,
          c idx * (η : ℂ) ^ idx.1 * x ^ idx.2.1 * (starRingEnd ℂ x) ^ idx.2.2 := rfl

/-- Linear growth rate $\sigma_r(\eta) = \mathrm{Re}(c_{1,1,0})\eta +
\mathrm{Re}(c_{2,1,0})\eta^2$ in the Landau modulus equation. -/
def landauSigmaR (η : ℝ) (c : ℕ × ℕ × ℕ → ℂ) : ℝ :=
  (c (1, 1, 0)).re * η + (c (2, 1, 0)).re * η ^ 2

lemma landauSigmaR_def (η : ℝ) (c : ℕ × ℕ × ℕ → ℂ) :
    landauSigmaR η c = (c (1, 1, 0)).re * η + (c (2, 1, 0)).re * η ^ 2 := rfl

@[simp]
lemma landauSigmaR_apply (η : ℝ) (c : ℕ × ℕ × ℕ → ℂ) :
    landauSigmaR η c = (c (1, 1, 0)).re * η + (c (2, 1, 0)).re * η ^ 2 := rfl

/-- Linear frequency shift $\sigma_i(\eta) = \mathrm{Im}(c_{1,1,0})\eta +
\mathrm{Im}(c_{2,1,0})\eta^2$ in the Landau phase drift equation. -/
def landauSigmaI (η : ℝ) (c : ℕ × ℕ × ℕ → ℂ) : ℝ :=
  (c (1, 1, 0)).im * η + (c (2, 1, 0)).im * η ^ 2

lemma landauSigmaI_def (η : ℝ) (c : ℕ × ℕ × ℕ → ℂ) :
    landauSigmaI η c = (c (1, 1, 0)).im * η + (c (2, 1, 0)).im * η ^ 2 := rfl

@[simp]
lemma landauSigmaI_apply (η : ℝ) (c : ℕ × ℕ × ℕ → ℂ) :
    landauSigmaI η c = (c (1, 1, 0)).im * η + (c (2, 1, 0)).im * η ^ 2 := rfl

/-- Real Landau saturation constant $l_r = -2\,\mathrm{Re}(c_{0,2,1})$ from the cubic
$|x|^2 x$ coefficient (`cyl.tex` Eqs. (33), (35); `cavity.tex` Eqs. (38), (40)). -/
def landauLr (c : ℕ × ℕ × ℕ → ℂ) : ℝ := -2 * (c (0, 2, 1)).re

lemma landauLr_def (c : ℕ × ℕ × ℕ → ℂ) :
    landauLr c = -2 * (c (0, 2, 1)).re := rfl

@[simp]
lemma landauLr_apply (c : ℕ × ℕ × ℕ → ℂ) :
    landauLr c = -2 * (c (0, 2, 1)).re := rfl

/-- Imaginary Landau constant $l_i = -2\,\mathrm{Im}(c_{0,2,1})$, so that the cubic term in
the Stuart--Landau equation is $-\frac{1}{2}(l_r + i l_i)|A|^2 A = c_{0,2,1}|A|^2 A$ and the
phase drift term is $-\frac{1}{2}l_i |A|^2 = \mathrm{Im}(c_{0,2,1})|A|^2$
(`cyl.tex` Eqs. (34)--(35), (40)). -/
def landauLi (c : ℕ × ℕ × ℕ → ℂ) : ℝ := -2 * (c (0, 2, 1)).im

lemma landauLi_def (c : ℕ × ℕ × ℕ → ℂ) :
    landauLi c = -2 * (c (0, 2, 1)).im := rfl

@[simp]
lemma landauLi_apply (c : ℕ × ℕ × ℕ → ℂ) :
    landauLi c = -2 * (c (0, 2, 1)).im := rfl

lemma cubicResonant_eq_landau (c : ℕ × ℕ × ℕ → ℂ) :
    c (0, 2, 1) = -(1 / 2 : ℂ) * ((landauLr c : ℂ) + Complex.I * (landauLi c : ℂ)) := by
  apply Complex.ext <;> simp [landauLr, landauLi]

/-! ### Exact `HasDerivAt` Identities for Modulus Squared and Polar Phase -/

private lemma hasDerivAt_conj {x : ℝ → ℂ} {xDot : ℂ} {t : ℝ} (hx : HasDerivAt x xDot t) :
    HasDerivAt (fun s ↦ starRingEnd ℂ (x s)) (starRingEnd ℂ xDot) t :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hx

/-- Product rule for $x^* x$: $\frac{d}{dt}(x^* x) = x^* \dot{x} + x \dot{x}^*$. -/
theorem hasDerivAt_conj_mul_self {x : ℝ → ℂ} {xDot : ℂ} {t : ℝ} (hx : HasDerivAt x xDot t) :
    HasDerivAt (fun s ↦ starRingEnd ℂ (x s) * x s)
      (starRingEnd ℂ (x t) * xDot + x t * starRingEnd ℂ xDot) t := by
  have hmul := (hasDerivAt_conj hx).mul hx
  convert hmul using 1
  ring

/-- Real-valued derivative $\frac{d}{dt}|x|^2 = \mathrm{Re}(x^* \dot{x} + x \dot{x}^*) =
2\,\mathrm{Re}(x^* \dot{x})$. -/
theorem hasDerivAt_normSq_real {x : ℝ → ℂ} {xDot : ℂ} {t : ℝ} (hx : HasDerivAt x xDot t) :
    HasDerivAt (fun s ↦ ‖x s‖ ^ 2)
      ((starRingEnd ℂ (x t) * xDot + x t * starRingEnd ℂ xDot).re) t := by
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_conj_mul_self hx)
  have hfn : (Complex.reCLM ∘ fun s ↦ starRingEnd ℂ (x s) * x s) = fun s ↦ ‖x s‖ ^ 2 := by
    funext s
    rw [Function.comp_apply, Complex.reCLM_apply, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  simpa [hfn] using hre

lemma normSq_deriv_eq_two_re {z w : ℂ} :
    (starRingEnd ℂ z * w + z * starRingEnd ℂ w).re = 2 * (starRingEnd ℂ z * w).re := by
  simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Exact derivative and slow-phase extraction for a polar trajectory
$x(t) = r(t)e^{i(\omega_c t + \phi(t))}$ (`cyl.tex` line 127). -/
theorem hasDerivAt_polarPhase {ωc : ℝ} {r φ : ℝ → ℝ} {rDot φDot : ℝ} {t : ℝ}
    (hr : HasDerivAt r rDot t) (hφ : HasDerivAt φ φDot t) (hrt : r t ≠ 0) :
    let x := fun s : ℝ ↦ (r s : ℂ) * Complex.exp (Complex.I * ((ωc * s + φ s : ℝ) : ℂ))
    let xDot := ((rDot : ℂ) + (r t : ℂ) * Complex.I * ((ωc + φDot : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((ωc * t + φ t : ℝ) : ℂ))
    HasDerivAt x xDot t ∧
      (starRingEnd ℂ (x t) * xDot + x t * starRingEnd ℂ xDot).re = 2 * r t * rDot ∧
      φDot = (starRingEnd ℂ (x t) * xDot).im / (r t) ^ 2 - ωc ∧
      ((starRingEnd ℂ (x t) * xDot - x t * starRingEnd ℂ xDot) /
        (2 * Complex.I * ((r t ^ 2 : ℝ) : ℂ))) - (ωc : ℂ) = (φDot : ℂ) := by
  dsimp only
  have hθ : HasDerivAt (fun s : ℝ ↦ ωc * s + φ s) (ωc + φDot) t := by
    have hmul : HasDerivAt (fun s : ℝ ↦ ωc * s) ωc t := by
      simpa [mul_one] using (hasDerivAt_id t).const_mul ωc
    exact hmul.add hφ
  have hθC : HasDerivAt (fun s : ℝ ↦ Complex.I * ((ωc * s + φ s : ℝ) : ℂ))
      (Complex.I * ((ωc + φDot : ℝ) : ℂ)) t := by
    have hofR : HasDerivAt (fun s : ℝ ↦ ((ωc * s + φ s : ℝ) : ℂ)) ((ωc + φDot : ℝ) : ℂ) t :=
      hθ.ofReal_comp
    simpa using hofR.const_mul Complex.I
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * ((ωc * s + φ s : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((ωc * t + φ t : ℝ) : ℂ)) *
        (Complex.I * ((ωc + φDot : ℝ) : ℂ))) t :=
    hθC.cexp
  have hrC : HasDerivAt (fun s : ℝ ↦ (r s : ℂ)) (rDot : ℂ) t := hr.ofReal_comp
  have hx : HasDerivAt (fun s : ℝ ↦ (r s : ℂ) * Complex.exp (Complex.I * ((ωc * s + φ s : ℝ) : ℂ)))
      (((rDot : ℂ) + (r t : ℂ) * Complex.I * ((ωc + φDot : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((ωc * t + φ t : ℝ) : ℂ))) t := by
    convert hrC.mul hexp using 1
    ring
  have hconj_exp :
      starRingEnd ℂ (Complex.exp (Complex.I * ((ωc * t + φ t : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((ωc * t + φ t : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    simp
  set E := Complex.exp (Complex.I * ((ωc * t + φ t : ℝ) : ℂ))
  have hprod :
      starRingEnd ℂ ((r t : ℂ) * E) *
        (((rDot : ℂ) + (r t : ℂ) * Complex.I * ((ωc + φDot : ℝ) : ℂ)) * E) =
      (r t * rDot : ℝ) + Complex.I * (((r t) ^ 2 * (ωc + φDot) : ℝ) : ℂ) := by
    calc starRingEnd ℂ ((r t : ℂ) * E) *
          (((rDot : ℂ) + (r t : ℂ) * Complex.I * ((ωc + φDot : ℝ) : ℂ)) * E)
        = (r t : ℂ) * ((rDot : ℂ) + (r t : ℂ) * Complex.I * ((ωc + φDot : ℝ) : ℂ)) *
            (starRingEnd ℂ E * E) := by
          rw [map_mul, Complex.conj_ofReal]
          ring
      _ = (r t : ℂ) * ((rDot : ℂ) + (r t : ℂ) * Complex.I * ((ωc + φDot : ℝ) : ℂ)) := by
          rw [hconj_exp, mul_one]
      _ = (r t * rDot : ℝ) + Complex.I * (((r t) ^ 2 * (ωc + φDot) : ℝ) : ℂ) := by
          push_cast
          ring
  have hrtC : (r t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrt
  refine ⟨hx, ?_, ?_, ?_⟩
  · rw [normSq_deriv_eq_two_re, hprod]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul]
    ring
  · rw [hprod]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add]
    have hr2 : (r t) ^ 2 ≠ 0 := pow_ne_zero 2 hrt
    field_simp [hr2]
    ring
  · have hdiff :
        starRingEnd ℂ ((r t : ℂ) * E) *
            (((rDot : ℂ) + (r t : ℂ) * Complex.I * ((ωc + φDot : ℝ) : ℂ)) * E) -
          ((r t : ℂ) * E) *
            starRingEnd ℂ (((rDot : ℂ) + (r t : ℂ) * Complex.I * ((ωc + φDot : ℝ) : ℂ)) * E) =
        2 * Complex.I * (((r t) ^ 2 * (ωc + φDot) : ℝ) : ℂ) := by
      have hconj :
          ((r t : ℂ) * E) *
            starRingEnd ℂ (((rDot : ℂ) + (r t : ℂ) * Complex.I * ((ωc + φDot : ℝ) : ℂ)) * E) =
          starRingEnd ℂ (starRingEnd ℂ ((r t : ℂ) * E) *
            (((rDot : ℂ) + (r t : ℂ) * Complex.I * ((ωc + φDot : ℝ) : ℂ)) * E)) := by
        simp [mul_comm]
      rw [hconj, hprod, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
      ring
    rw [hdiff]
    push_cast
    field_simp [hrtC, Complex.I_ne_zero]
    ring

/-! ### Period-Averaging Operator and Oscillatory Harmonic Cancellation -/

/-- Cycle average over one fundamental oscillation period $T = 2\pi / \omega_c$:
$\overline{f} = \frac{\omega_c}{2\pi} \int_0^{2\pi / \omega_c} f(t)\,dt$. -/
noncomputable def cycleAverage (ωc : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : E :=
  (ωc / (2 * Real.pi)) • ∫ t in (0 : ℝ)..(2 * Real.pi / ωc), f t

lemma cycleAverage_def (ωc : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    cycleAverage ωc f = (ωc / (2 * Real.pi)) • ∫ t in (0 : ℝ)..(2 * Real.pi / ωc), f t := rfl

lemma cycleAverage_const {ωc : ℝ} (hω : ωc ≠ 0) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (a : E) :
    cycleAverage ωc (fun _ ↦ a) = a := by
  rw [cycleAverage_def, intervalIntegral.integral_const, sub_zero, smul_smul]
  have hpi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hmul : (ωc / (2 * Real.pi)) * (2 * Real.pi / ωc) = 1 := by
    field_simp [hω, hpi]
  rw [hmul, one_smul]

lemma cycleAverage_add (ωc : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E}
    (hf : IntervalIntegrable f MeasureTheory.volume 0 (2 * Real.pi / ωc))
    (hg : IntervalIntegrable g MeasureTheory.volume 0 (2 * Real.pi / ωc)) :
    cycleAverage ωc (fun t ↦ f t + g t) = cycleAverage ωc f + cycleAverage ωc g := by
  simp only [cycleAverage_def, intervalIntegral.integral_add hf hg, smul_add]

private lemma intervalIntegrable_finset_sum {E : Type*} [NormedAddCommGroup E]
    {ι : Type*} {s : Finset ι} {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert i s hi ih =>
    have hf_s : ∀ j ∈ s, IntervalIntegrable (f j) MeasureTheory.volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hadd := (hf i (Finset.mem_insert_self i s)).add (ih hf_s)
    simpa [Finset.sum_insert hi] using hadd

lemma cycleAverage_sum (ωc : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → ℝ → E)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume 0 (2 * Real.pi / ωc)) :
    cycleAverage ωc (fun t ↦ ∑ i ∈ s, f i t) = ∑ i ∈ s, cycleAverage ωc (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cycleAverage_def]
  | insert i s hi ih =>
    have hf_s : ∀ j ∈ s, IntervalIntegrable (f j) MeasureTheory.volume 0 (2 * Real.pi / ωc) :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hfi : IntervalIntegrable (f i) MeasureTheory.volume 0 (2 * Real.pi / ωc) :=
      hf i (Finset.mem_insert_self i s)
    have hsum : IntervalIntegrable (fun t ↦ ∑ j ∈ s, f j t)
        MeasureTheory.volume 0 (2 * Real.pi / ωc) := intervalIntegrable_finset_sum hf_s
    have hfn : (fun t ↦ ∑ j ∈ insert i s, f j t) = (fun t ↦ f i t + ∑ j ∈ s, f j t) := by
      funext t
      exact Finset.sum_insert hi
    rw [hfn, cycleAverage_add ωc hfi hsum, Finset.sum_insert hi, ih hf_s]

lemma cycleAverage_smul (ωc : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (f : ℝ → E) :
    cycleAverage ωc (fun t ↦ c • f t) = c • cycleAverage ωc f := by
  rw [cycleAverage_def, intervalIntegral.integral_smul, smul_comm, cycleAverage_def]

lemma cycleAverage_re (ωc : ℝ) {f : ℝ → ℂ}
    (hf : IntervalIntegrable f MeasureTheory.volume 0 (2 * Real.pi / ωc)) :
    cycleAverage ωc (fun t ↦ (f t).re) = (cycleAverage ωc f).re := by
  rw [cycleAverage_def, cycleAverage_def, Complex.real_smul, Complex.re_ofReal_mul]
  congr 1
  exact Complex.reCLM.intervalIntegral_comp_comm hf

lemma cycleAverage_im (ωc : ℝ) {f : ℝ → ℂ}
    (hf : IntervalIntegrable f MeasureTheory.volume 0 (2 * Real.pi / ωc)) :
    cycleAverage ωc (fun t ↦ (f t).im) = (cycleAverage ωc f).im := by
  rw [cycleAverage_def, cycleAverage_def, Complex.real_smul, Complex.im_ofReal_mul]
  congr 1
  exact Complex.imCLM.intervalIntegral_comp_comm hf

/-- Exact vanishing of all nonzero oscillatory harmonics $e^{i k \omega_c t}$ ($k \in \mathbb{Z}$,
$k \ne 0$) averaged over one fundamental period $T = 2\pi / \omega_c$. -/
theorem cycleAverage_exp_eq_zero {ωc : ℝ} (hω : ωc ≠ 0) {k : ℤ} (hk : k ≠ 0) :
    cycleAverage ωc (fun t ↦ Complex.exp ((k : ℂ) * Complex.I * (ωc : ℂ) * (t : ℂ))) = 0 := by
  have hc : (k : ℂ) * Complex.I * (ωc : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ Complex.I_ne_zero) ?_
    · exact Int.cast_ne_zero.mpr hk
    · exact Complex.ofReal_ne_zero.mpr hω
  rw [cycleAverage_def, integral_exp_mul_complex hc]
  have hT :
      Complex.exp ((k : ℂ) * Complex.I * (ωc : ℂ) * ((2 * Real.pi / ωc : ℝ) : ℂ)) = 1 := by
    have harg :
        (k : ℂ) * Complex.I * (ωc : ℂ) * ((2 * Real.pi / ωc : ℝ) : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      have hωC : (ωc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
      field_simp [hωC]
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I k
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, hT, sub_self, zero_div, smul_zero]

lemma cycleAverage_const_mul_exp_eq_zero {ωc : ℝ} (hω : ωc ≠ 0) {k : ℤ} (hk : k ≠ 0) (z : ℂ) :
    cycleAverage ωc (fun t ↦ z * Complex.exp ((k : ℂ) * Complex.I * (ωc : ℂ) * (t : ℂ))) =
      0 := by
  have hint :
      (∫ x in (0 : ℝ)..(2 * Real.pi / ωc),
        Complex.exp ((k : ℂ) * Complex.I * (ωc : ℂ) * (x : ℂ))) = 0 := by
    have h := cycleAverage_exp_eq_zero hω hk
    rw [cycleAverage_def, Complex.real_smul] at h
    have hcoef : ((ωc / (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_ne_zero hω (mul_ne_zero two_ne_zero Real.pi_ne_zero))
    exact (mul_eq_zero.mp h).resolve_left hcoef
  rw [cycleAverage_def, intervalIntegral.integral_const_mul, hint, mul_zero, smul_zero]

/-! ### Cycle-Averaged Landau Modulus, Slow Phase Drift, and Stuart--Landau Equation -/

/-- Instantaneous squared-modulus rate along the fast carrier orbit
$x(t) = r e^{i(\omega_c t + \phi)}$ for `hopfCenterAmplitudeRHS`. -/
noncomputable def hopfInstModSqRate (ωc η : ℝ) (c : ℕ × ℕ × ℕ → ℂ) (r φ t : ℝ) : ℝ :=
  let x := (r : ℂ) * Complex.exp (Complex.I * ((ωc * t + φ : ℝ) : ℂ))
  (starRingEnd ℂ x * hopfCenterAmplitudeRHS ωc η c x +
    x * starRingEnd ℂ (hopfCenterAmplitudeRHS ωc η c x)).re

/-- Instantaneous slow-phase drift rate along the fast carrier orbit
$x(t) = r e^{i(\omega_c t + \phi)}$ for `hopfCenterAmplitudeRHS`. -/
noncomputable def hopfInstPhaseRate (ωc η : ℝ) (c : ℕ × ℕ × ℕ → ℂ) (r φ t : ℝ) : ℝ :=
  let x := (r : ℂ) * Complex.exp (Complex.I * ((ωc * t + φ : ℝ) : ℂ))
  (starRingEnd ℂ x * hopfCenterAmplitudeRHS ωc η c x).im / r ^ 2 - ωc

private lemma hopfCarrier_conj_mul_rhs (ωc η : ℝ) (c : ℕ × ℕ × ℕ → ℂ) (r φ t : ℝ) :
    let x := (r : ℂ) * Complex.exp (Complex.I * ((ωc * t + φ : ℝ) : ℂ))
    starRingEnd ℂ x * hopfCenterAmplitudeRHS ωc η c x =
      Complex.I * (ωc : ℂ) * ((r ^ 2 : ℝ) : ℂ) +
        ∑ idx ∈ hopfCubicIndices,
          (c idx * (η : ℂ) ^ idx.1 * ((r ^ (idx.2.1 + idx.2.2 + 1) : ℝ) : ℂ) *
            Complex.exp
              ((((idx.2.1 : ℤ) - (idx.2.2 : ℤ) - 1 : ℤ) : ℂ) * Complex.I * (φ : ℂ))) *
          Complex.exp
            ((((idx.2.1 : ℤ) - (idx.2.2 : ℤ) - 1 : ℤ) : ℂ) * Complex.I * (ωc : ℂ) *
              (t : ℂ)) := by
  dsimp only
  set θ : ℝ := ωc * t + φ
  set E : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hEconj : starRingEnd ℂ E = Complex.exp (-Complex.I * (θ : ℂ)) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hEE : starRingEnd ℂ E * E = 1 := by
    rw [hEconj, ← Complex.exp_add]
    simp
  rw [hopfCenterAmplitudeRHS_apply, mul_add, Finset.mul_sum]
  have hlin :
      starRingEnd ℂ ((r : ℂ) * E) * ((Complex.I * (ωc : ℂ)) * ((r : ℂ) * E)) =
        Complex.I * (ωc : ℂ) * ((r ^ 2 : ℝ) : ℂ) := by
    calc starRingEnd ℂ ((r : ℂ) * E) * ((Complex.I * (ωc : ℂ)) * ((r : ℂ) * E))
        = Complex.I * (ωc : ℂ) * ((r : ℂ) * (r : ℂ)) * (starRingEnd ℂ E * E) := by
          rw [map_mul, Complex.conj_ofReal]
          ring
      _ = Complex.I * (ωc : ℂ) * ((r ^ 2 : ℝ) : ℂ) := by
          rw [hEE, mul_one]
          push_cast
          ring
  rw [hlin]
  congr 1
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  have hpowE :
      E ^ idx.2.1 * (starRingEnd ℂ E) ^ idx.2.2 * starRingEnd ℂ E =
        Complex.exp ((((idx.2.1 : ℤ) - (idx.2.2 : ℤ) - 1 : ℤ) : ℂ) * Complex.I * (φ : ℂ)) *
          Complex.exp
            ((((idx.2.1 : ℤ) - (idx.2.2 : ℤ) - 1 : ℤ) : ℂ) * Complex.I * (ωc : ℂ) *
              (t : ℂ)) := by
    rw [hEconj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [θ]
    push_cast
    ring
  have hpowR : (r : ℂ) * (r : ℂ) ^ idx.2.1 * (r : ℂ) ^ idx.2.2 =
      ((r ^ (idx.2.1 + idx.2.2 + 1) : ℝ) : ℂ) := by
    push_cast
    rw [pow_add, pow_add, pow_one]
    ring
  calc starRingEnd ℂ ((r : ℂ) * E) *
        (c idx * (η : ℂ) ^ idx.1 * ((r : ℂ) * E) ^ idx.2.1 *
          (starRingEnd ℂ ((r : ℂ) * E)) ^ idx.2.2)
      = c idx * (η : ℂ) ^ idx.1 * ((r : ℂ) * (r : ℂ) ^ idx.2.1 * (r : ℂ) ^ idx.2.2) *
          (E ^ idx.2.1 * (starRingEnd ℂ E) ^ idx.2.2 * starRingEnd ℂ E) := by
        rw [map_mul, Complex.conj_ofReal, mul_pow, mul_pow]
        ring
    _ = (c idx * (η : ℂ) ^ idx.1 * ((r ^ (idx.2.1 + idx.2.2 + 1) : ℝ) : ℂ) *
          Complex.exp ((((idx.2.1 : ℤ) - (idx.2.2 : ℤ) - 1 : ℤ) : ℂ) * Complex.I * (φ : ℂ))) *
        Complex.exp
          ((((idx.2.1 : ℤ) - (idx.2.2 : ℤ) - 1 : ℤ) : ℂ) * Complex.I * (ωc : ℂ) * (t : ℂ)) := by
        rw [hpowR, hpowE]
        ring

private lemma cycleAverage_hopfCarrier_conj_mul_rhs {ωc : ℝ} (hω : ωc ≠ 0) (η : ℝ)
    (c : ℕ × ℕ × ℕ → ℂ) (r φ : ℝ) :
    cycleAverage ωc (fun t ↦
      let x := (r : ℂ) * Complex.exp (Complex.I * ((ωc * t + φ : ℝ) : ℂ))
      starRingEnd ℂ x * hopfCenterAmplitudeRHS ωc η c x) =
    Complex.I * (ωc : ℂ) * ((r ^ 2 : ℝ) : ℂ) +
      ((landauSigmaR η c : ℂ) + Complex.I * (landauSigmaI η c : ℂ)) * ((r ^ 2 : ℝ) : ℂ) +
      c (0, 2, 1) * ((r ^ 4 : ℝ) : ℂ) := by
  have hfn :
      (fun t : ℝ ↦
        let x := (r : ℂ) * Complex.exp (Complex.I * ((ωc * t + φ : ℝ) : ℂ))
        starRingEnd ℂ x * hopfCenterAmplitudeRHS ωc η c x) =
      fun t : ℝ ↦
        Complex.I * (ωc : ℂ) * ((r ^ 2 : ℝ) : ℂ) +
          ∑ idx ∈ hopfCubicIndices,
            (c idx * (η : ℂ) ^ idx.1 * ((r ^ (idx.2.1 + idx.2.2 + 1) : ℝ) : ℂ) *
              Complex.exp
                ((((idx.2.1 : ℤ) - (idx.2.2 : ℤ) - 1 : ℤ) : ℂ) * Complex.I * (φ : ℂ))) *
            Complex.exp
              ((((idx.2.1 : ℤ) - (idx.2.2 : ℤ) - 1 : ℤ) : ℂ) * Complex.I * (ωc : ℂ) * (t : ℂ)) :=
    funext fun t ↦ hopfCarrier_conj_mul_rhs ωc η c r φ t
  rw [hfn]
  have hint_const :
      IntervalIntegrable (fun _ : ℝ ↦ Complex.I * (ωc : ℂ) * ((r ^ 2 : ℝ) : ℂ))
        MeasureTheory.volume 0 (2 * Real.pi / ωc) :=
    continuous_const.intervalIntegrable _ _
  have hint_term :
      ∀ idx ∈ hopfCubicIndices,
        IntervalIntegrable (fun t : ℝ ↦
          (c idx * (η : ℂ) ^ idx.1 * ((r ^ (idx.2.1 + idx.2.2 + 1) : ℝ) : ℂ) *
            Complex.exp
              ((((idx.2.1 : ℤ) - (idx.2.2 : ℤ) - 1 : ℤ) : ℂ) * Complex.I * (φ : ℂ))) *
          Complex.exp
            ((((idx.2.1 : ℤ) - (idx.2.2 : ℤ) - 1 : ℤ) : ℂ) * Complex.I * (ωc : ℂ) * (t : ℂ)))
          MeasureTheory.volume 0 (2 * Real.pi / ωc) := fun idx _ ↦ by
    refine Continuous.intervalIntegrable ?_ _ _
    fun_prop
  have hint_sum :
      IntervalIntegrable (fun t : ℝ ↦ ∑ idx ∈ hopfCubicIndices,
        (c idx * (η : ℂ) ^ idx.1 * ((r ^ (idx.2.1 + idx.2.2 + 1) : ℝ) : ℂ) *
          Complex.exp
            ((((idx.2.1 : ℤ) - (idx.2.2 : ℤ) - 1 : ℤ) : ℂ) * Complex.I * (φ : ℂ))) *
        Complex.exp
          ((((idx.2.1 : ℤ) - (idx.2.2 : ℤ) - 1 : ℤ) : ℂ) * Complex.I * (ωc : ℂ) * (t : ℂ)))
        MeasureTheory.volume 0 (2 * Real.pi / ωc) :=
    intervalIntegrable_finset_sum hint_term
  rw [cycleAverage_add ωc hint_const hint_sum, cycleAverage_const hω,
    cycleAverage_sum ωc hopfCubicIndices _ hint_term]
  have hsplit :
      (∑ idx ∈ hopfCubicIndices, cycleAverage ωc (fun t ↦
        (c idx * (η : ℂ) ^ idx.1 * ((r ^ (idx.2.1 + idx.2.2 + 1) : ℝ) : ℂ) *
          Complex.exp
            ((((idx.2.1 : ℤ) - (idx.2.2 : ℤ) - 1 : ℤ) : ℂ) * Complex.I * (φ : ℂ))) *
        Complex.exp
          ((((idx.2.1 : ℤ) - (idx.2.2 : ℤ) - 1 : ℤ) : ℂ) * Complex.I * (ωc : ℂ) * (t : ℂ)))) =
      (∑ idx ∈ hopfCubicIndices,
        if idx.2.1 = idx.2.2 + 1 then
          c idx * (η : ℂ) ^ idx.1 * ((r ^ (idx.2.1 + idx.2.2 + 1) : ℝ) : ℂ)
        else 0) := by
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    by_cases hres : idx.2.1 = idx.2.2 + 1
    · simp only [hres, ↓reduceIte]
      simp [cycleAverage_const hω]
    · simp only [hres, ↓reduceIte]
      have hne : (idx.2.1 : ℤ) - (idx.2.2 : ℤ) - 1 ≠ 0 := by omega
      exact cycleAverage_const_mul_exp_eq_zero hω hne _
  rw [hsplit]
  have hfilt :
      (∑ idx ∈ hopfCubicIndices,
        if idx.2.1 = idx.2.2 + 1 then
          c idx * (η : ℂ) ^ idx.1 * ((r ^ (idx.2.1 + idx.2.2 + 1) : ℝ) : ℂ)
        else 0) =
      c (1, 1, 0) * (η : ℂ) * ((r ^ 2 : ℝ) : ℂ) +
        c (2, 1, 0) * ((η : ℂ) ^ 2) * ((r ^ 2 : ℝ) : ℂ) +
        c (0, 2, 1) * ((r ^ 4 : ℝ) : ℂ) := by
    have hsub : ({(1, 1, 0), (2, 1, 0), (0, 2, 1)} : Finset (ℕ × ℕ × ℕ)) ⊆ hopfCubicIndices := by
      decide
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [↓reduceIte, pow_one]
      norm_num
      ring
    · intro idx hmem hnot
      have hres_not : idx.2.1 ≠ idx.2.2 + 1 := by
        intro hkl
        have hmem' := (hopfCubicIndices_resonant_iff idx).mp ⟨hmem, hkl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hnot
        exact hnot hmem'
      simp [hres_not]
  rw [hfilt]
  apply Complex.ext
  · simp [landauSigmaR, Complex.add_re, Complex.mul_re]
    ring
  · simp [landauSigmaI, Complex.add_im, Complex.mul_im]
    ring

/-- **Cycle-averaged Landau modulus and slow phase drift equations**
(`cyl.tex` Eqs. (33)--(34); `cavity.tex` Eqs. (38)--(39)):
averaging the instantaneous squared-modulus rate and slow-phase drift rate of the general cubic
Hopf center-manifold amplitude ODE over one fundamental oscillation period $T = 2\pi/\omega_c$
eliminates all oscillatory harmonics and yields
$\overline{d|x|^2/dt} = 2\sigma_r(\eta)|A|^2 - l_r |A|^4$ and
$\overline{d\phi/dt} = \sigma_i(\eta) - \frac{1}{2} l_i |A|^2$. -/
theorem landauModulusAndPhase_of_hopfCenterAmplitude {ωc : ℝ} (hω : ωc ≠ 0) (η : ℝ)
    (c : ℕ × ℕ × ℕ → ℂ) {r : ℝ} (hr : r ≠ 0) (φ : ℝ) :
    cycleAverage ωc (hopfInstModSqRate ωc η c r φ) =
      2 * landauSigmaR η c * r ^ 2 - landauLr c * r ^ 4 ∧
    cycleAverage ωc (hopfInstPhaseRate ωc η c r φ) =
      landauSigmaI η c - (1 / 2 : ℝ) * landauLi c * r ^ 2 := by
  let g : ℝ → ℂ := fun t ↦
    let x := (r : ℂ) * Complex.exp (Complex.I * ((ωc * t + φ : ℝ) : ℂ))
    starRingEnd ℂ x * hopfCenterAmplitudeRHS ωc η c x
  have hg_cont : Continuous g := by
    have hx : Continuous (fun t : ℝ ↦
        (r : ℂ) * Complex.exp (Complex.I * ((ωc * t + φ : ℝ) : ℂ))) := by fun_prop
    have hsum : Continuous (fun t : ℝ ↦ ∑ idx ∈ hopfCubicIndices,
        c idx * (η : ℂ) ^ idx.1 *
          ((r : ℂ) * Complex.exp (Complex.I * ((ωc * t + φ : ℝ) : ℂ))) ^ idx.2.1 *
          (starRingEnd ℂ ((r : ℂ) * Complex.exp (Complex.I * ((ωc * t + φ : ℝ) : ℂ)))) ^
          idx.2.2) := by
      classical
      induction hopfCubicIndices using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert a s ha ih =>
        have hterm : Continuous (fun t : ℝ ↦
            c a * (η : ℂ) ^ a.1 * ((r : ℂ) * Complex.exp (Complex.I * ((ωc * t + φ : ℝ) : ℂ))) ^
              a.2.1 *
              (starRingEnd ℂ ((r : ℂ) * Complex.exp (Complex.I * ((ωc * t + φ : ℝ) : ℂ)))) ^
              a.2.2) := by
          refine Continuous.mul (Continuous.mul continuous_const (hx.pow a.2.1))
            ((Complex.continuous_conj.comp hx).pow a.2.2)
        have hfn : (fun t : ℝ ↦ ∑ idx ∈ insert a s,
            c idx * (η : ℂ) ^ idx.1 *
              ((r : ℂ) * Complex.exp (Complex.I * ((ωc * t + φ : ℝ) : ℂ))) ^ idx.2.1 *
              (starRingEnd ℂ ((r : ℂ) * Complex.exp (Complex.I * ((ωc * t + φ : ℝ) : ℂ)))) ^
              idx.2.2) =
            (fun t : ℝ ↦
              (c a * (η : ℂ) ^ a.1 *
                ((r : ℂ) * Complex.exp (Complex.I * ((ωc * t + φ : ℝ) : ℂ))) ^ a.2.1 *
                (starRingEnd ℂ ((r : ℂ) * Complex.exp (Complex.I * ((ωc * t + φ : ℝ) : ℂ)))) ^
                a.2.2) +
              ∑ idx ∈ s, c idx * (η : ℂ) ^ idx.1 *
                ((r : ℂ) * Complex.exp (Complex.I * ((ωc * t + φ : ℝ) : ℂ))) ^ idx.2.1 *
                (starRingEnd ℂ ((r : ℂ) * Complex.exp (Complex.I * ((ωc * t + φ : ℝ) : ℂ)))) ^
                idx.2.2) := by
          funext t
          exact Finset.sum_insert ha
        rw [hfn]
        exact hterm.add ih
    exact (Complex.continuous_conj.comp hx).mul ((continuous_const.mul hx).add hsum)
  have hg_int : IntervalIntegrable g MeasureTheory.volume 0 (2 * Real.pi / ωc) :=
    hg_cont.intervalIntegrable _ _
  have havg := cycleAverage_hopfCarrier_conj_mul_rhs hω η c r φ
  have hmod_fn : hopfInstModSqRate ωc η c r φ = fun t ↦ (2 : ℝ) • (g t).re := by
    ext t
    exact normSq_deriv_eq_two_re
  have hphase_fn :
      hopfInstPhaseRate ωc η c r φ = fun t ↦ ((r ^ 2)⁻¹ : ℝ) • (g t).im + (-ωc) := by
    ext t
    simp only [hopfInstPhaseRate, g, smul_eq_mul, div_eq_inv_mul, sub_eq_add_neg]
  have hg_im_int :
      IntervalIntegrable (fun t ↦ ((r ^ 2)⁻¹ : ℝ) • (g t).im) MeasureTheory.volume 0
        (2 * Real.pi / ωc) :=
    ((Complex.continuous_im.comp hg_cont).const_mul _).intervalIntegrable _ _
  have hconst_int :
      IntervalIntegrable (fun _ : ℝ ↦ -ωc) MeasureTheory.volume 0 (2 * Real.pi / ωc) :=
    continuous_const.intervalIntegrable _ _
  constructor
  · rw [hmod_fn, cycleAverage_smul ωc 2 (fun t ↦ (g t).re), cycleAverage_re ωc hg_int, havg,
      cubicResonant_eq_landau c]
    have hre1 : ((landauLr c : ℂ) + Complex.I * (landauLi c : ℂ)).re = landauLr c := by simp
    have him1 : ((landauLr c : ℂ) + Complex.I * (landauLi c : ℂ)).im = landauLi c := by simp
    have hhalf_re : (-(1 / 2 : ℂ)).re = -(1 / 2 : ℝ) := by norm_num
    have hhalf_im : (-(1 / 2 : ℂ)).im = 0 := by norm_num
    simp only [smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, hre1, him1, hhalf_re, hhalf_im]
    ring
  · rw [hphase_fn, cycleAverage_add ωc hg_im_int hconst_int,
      cycleAverage_smul ωc (r ^ 2)⁻¹ (fun t ↦ (g t).im), cycleAverage_im ωc hg_int,
      cycleAverage_const hω, havg, cubicResonant_eq_landau c]
    have hre1 : ((landauLr c : ℂ) + Complex.I * (landauLi c : ℂ)).re = landauLr c := by simp
    have him1 : ((landauLr c : ℂ) + Complex.I * (landauLi c : ℂ)).im = landauLi c := by simp
    have hhalf_re : (-(1 / 2 : ℂ)).re = -(1 / 2 : ℝ) := by norm_num
    have hhalf_im : (-(1 / 2 : ℂ)).im = 0 := by norm_num
    simp only [smul_eq_mul, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, hre1, him1, hhalf_re, hhalf_im]
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
    field_simp [hr2]
    ring

/-- **Complex Stuart--Landau equation** (`cyl.tex` Eq. (35); `cavity.tex` Eq. (40)):
combining the Landau modulus equation $\frac{d}{dt}|A|^2 = 2\sigma_r |A|^2 - l_r |A|^4$ and the
slow phase drift $\frac{d\phi}{dt} = \sigma_i - \frac{1}{2} l_i |A|^2$ for
$A(t) = r(t)e^{i\phi(t)}$ ($r(t) \ne 0$) yields
$\dot{A} = (\sigma_r + i\sigma_i)A - \frac{1}{2}(l_r + i l_i)|A|^2 A$. -/
theorem stuartLandau_of_modulusSq_phase {r φ : ℝ → ℝ} {t σr σi lr li : ℝ}
    (hr_diff : DifferentiableAt ℝ r t) (hr_ne : r t ≠ 0)
    (hmodSq : HasDerivAt (fun s ↦ (r s) ^ 2) (2 * σr * (r t) ^ 2 - lr * (r t) ^ 4) t)
    (hphase : HasDerivAt φ (σi - (1 / 2 : ℝ) * li * (r t) ^ 2) t) :
    let A := fun s : ℝ ↦ (r s : ℂ) * Complex.exp (Complex.I * (φ s : ℂ))
    HasDerivAt A
      (((σr : ℂ) + Complex.I * (σi : ℂ)) * A t -
        (1 / 2 : ℂ) * ((lr : ℂ) + Complex.I * (li : ℂ)) * ((‖A t‖ ^ 2 : ℝ) : ℂ) * A t) t := by
  dsimp only
  have hr : HasDerivAt r (σr * r t - (1 / 2 : ℝ) * lr * (r t) ^ 3) t := by
    have hr_sq := (hr_diff.hasDerivAt.pow 2)
    have huniq := hr_sq.unique hmodSq
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at huniq
    have hrDot : deriv r t = σr * r t - (1 / 2 : ℝ) * lr * (r t) ^ 3 := by
      have h2r : 2 * r t ≠ 0 := mul_ne_zero two_ne_zero hr_ne
      apply mul_left_cancel₀ h2r
      linarith [huniq]
    rw [← hrDot]
    exact hr_diff.hasDerivAt
  have hφC : HasDerivAt (fun s : ℝ ↦ Complex.I * (φ s : ℂ))
      (Complex.I * ((σi - (1 / 2 : ℝ) * li * (r t) ^ 2 : ℝ) : ℂ)) t := by
    simpa using hphase.ofReal_comp.const_mul Complex.I
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (φ s : ℂ)))
      (Complex.exp (Complex.I * (φ t : ℂ)) *
        (Complex.I * ((σi - (1 / 2 : ℝ) * li * (r t) ^ 2 : ℝ) : ℂ))) t :=
    hφC.cexp
  have hA : HasDerivAt (fun s : ℝ ↦ (r s : ℂ) * Complex.exp (Complex.I * (φ s : ℂ)))
      (((((σr * r t - (1 / 2 : ℝ) * lr * (r t) ^ 3 : ℝ) : ℂ) +
        (r t : ℂ) * Complex.I * ((σi - (1 / 2 : ℝ) * li * (r t) ^ 2 : ℝ) : ℂ))) *
        Complex.exp (Complex.I * (φ t : ℂ))) t := by
    convert hr.ofReal_comp.mul hexp using 1
    ring
  have hnorm : ‖(r t : ℂ) * Complex.exp (Complex.I * (φ t : ℂ))‖ ^ 2 = (r t) ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show Complex.I * (φ t : ℂ) = ((φ t : ℝ) : ℂ) * Complex.I from mul_comm _ _,
      Complex.norm_exp_ofReal_mul_I, mul_one, sq_abs]
  rw [hnorm]
  convert hA using 1
  push_cast
  ring

/-! ### Eigenvector Scale Invariance, Parameter Rescaling, and Paper Examples -/

/-- Coefficient transformation under rescaling the critical direct eigenvector
$\boldsymbol{v}_1 \mapsto s \boldsymbol{v}_1$ ($s \in \mathbb{C}^\times$), i.e. amplitude
rescaling $x_{\mathrm{new}} = s^{-1} x$. -/
noncomputable def rescaleHopfCoeffs (s : ℂ) (c : ℕ × ℕ × ℕ → ℂ) (idx : ℕ × ℕ × ℕ) : ℂ :=
  s⁻¹ * s ^ idx.2.1 * (starRingEnd ℂ s) ^ idx.2.2 * c idx

lemma rescaleHopfCoeffs_def (s : ℂ) (c : ℕ × ℕ × ℕ → ℂ) (idx : ℕ × ℕ × ℕ) :
    rescaleHopfCoeffs s c idx = s⁻¹ * s ^ idx.2.1 * (starRingEnd ℂ s) ^ idx.2.2 * c idx := rfl

/-- Exact equivariance of `hopfCenterAmplitudeRHS` under $x \mapsto s^{-1} x$. -/
theorem hopfCenterAmplitudeRHS_rescale {s : ℂ} (hs : s ≠ 0) (ωc η : ℝ) (c : ℕ × ℕ × ℕ → ℂ)
    (x : ℂ) :
    hopfCenterAmplitudeRHS ωc η (rescaleHopfCoeffs s c) (s⁻¹ * x) =
      s⁻¹ * hopfCenterAmplitudeRHS ωc η c x := by
  simp only [hopfCenterAmplitudeRHS_apply, rescaleHopfCoeffs_def, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [mul_pow, map_mul, mul_pow, map_inv₀]
    have h1 : s ^ idx.2.1 * (s⁻¹) ^ idx.2.1 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hs, one_pow]
    have h2 : (starRingEnd ℂ s) ^ idx.2.2 * ((starRingEnd ℂ s)⁻¹) ^ idx.2.2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr hs), one_pow]
    calc s⁻¹ * s ^ idx.2.1 * (starRingEnd ℂ s) ^ idx.2.2 * c idx * (η : ℂ) ^ idx.1 *
          ((s⁻¹) ^ idx.2.1 * x ^ idx.2.1) *
          (((starRingEnd ℂ s)⁻¹) ^ idx.2.2 * (starRingEnd ℂ x) ^ idx.2.2)
        = s⁻¹ * (c idx * (η : ℂ) ^ idx.1 * x ^ idx.2.1 * (starRingEnd ℂ x) ^ idx.2.2) *
            (s ^ idx.2.1 * (s⁻¹) ^ idx.2.1) *
            ((starRingEnd ℂ s) ^ idx.2.2 * ((starRingEnd ℂ s)⁻¹) ^ idx.2.2) := by ring
      _ = s⁻¹ * (c idx * (η : ℂ) ^ idx.1 * x ^ idx.2.1 * (starRingEnd ℂ x) ^ idx.2.2) := by
          rw [h1, h2, mul_one, mul_one]

/-- Invariance of linear Stuart--Landau growth rate and frequency shift under critical-mode
normalization rescaling. -/
theorem landauSigma_rescale_invariant {s : ℂ} (hs : s ≠ 0) (η : ℝ) (c : ℕ × ℕ × ℕ → ℂ) :
    landauSigmaR η (rescaleHopfCoeffs s c) = landauSigmaR η c ∧
      landauSigmaI η (rescaleHopfCoeffs s c) = landauSigmaI η c := by
  have h110 : rescaleHopfCoeffs s c (1, 1, 0) = c (1, 1, 0) := by
    simp [rescaleHopfCoeffs_def, inv_mul_cancel₀ hs]
  have h210 : rescaleHopfCoeffs s c (2, 1, 0) = c (2, 1, 0) := by
    simp [rescaleHopfCoeffs_def, inv_mul_cancel₀ hs]
  simp [landauSigmaR, landauSigmaI, h110, h210]

/-- Transformation of the Landau constants $(l_r, l_i)$ and exact invariance of the Landau
ratio $l_i / l_r$ (`cyl.tex` line 140) under critical eigenvector scaling
$\boldsymbol{v}_1 \mapsto s \boldsymbol{v}_1$ ($x \mapsto s^{-1} x$, scaling $(l_r, l_i)$ by
$\|s\|^2$) as well as inverse scaling $x \mapsto s x$ (scaling $(l_r, l_i)$ by $\|s\|^{-2}$). -/
theorem landauRatio_scale_invariant {s : ℂ} (hs : s ≠ 0) (c : ℕ × ℕ × ℕ → ℂ) :
    landauLr (rescaleHopfCoeffs s c) = ‖s‖ ^ 2 * landauLr c ∧
      landauLi (rescaleHopfCoeffs s c) = ‖s‖ ^ 2 * landauLi c ∧
      landauLr (rescaleHopfCoeffs s⁻¹ c) = ‖s‖ ^ (-2 : ℤ) * landauLr c ∧
      landauLi (rescaleHopfCoeffs s⁻¹ c) = ‖s‖ ^ (-2 : ℤ) * landauLi c ∧
      landauLi (rescaleHopfCoeffs s c) / landauLr (rescaleHopfCoeffs s c) =
        landauLi c / landauLr c ∧
      landauLi (rescaleHopfCoeffs s⁻¹ c) / landauLr (rescaleHopfCoeffs s⁻¹ c) =
        landauLi c / landauLr c := by
  have h021 (t : ℂ) (ht : t ≠ 0) :
      rescaleHopfCoeffs t c (0, 2, 1) = ((‖t‖ ^ 2 : ℝ) : ℂ) * c (0, 2, 1) := by
    have hst : t⁻¹ * t ^ 2 * (starRingEnd ℂ t) ^ 1 = ((‖t‖ ^ 2 : ℝ) : ℂ) := by
      calc t⁻¹ * t ^ 2 * (starRingEnd ℂ t) ^ 1
          = (t⁻¹ * t) * (t * starRingEnd ℂ t) := by ring
        _ = t * starRingEnd ℂ t := by rw [inv_mul_cancel₀ ht, one_mul]
        _ = ((Complex.normSq t : ℝ) : ℂ) := by rw [Complex.mul_conj]
        _ = ((‖t‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.normSq_eq_norm_sq]
    simp only [rescaleHopfCoeffs_def]
    rw [hst]
  have hL (t : ℂ) (ht : t ≠ 0) :
      landauLr (rescaleHopfCoeffs t c) = ‖t‖ ^ 2 * landauLr c ∧
        landauLi (rescaleHopfCoeffs t c) = ‖t‖ ^ 2 * landauLi c := by
    have hc := h021 t ht
    constructor
    · simp only [landauLr, hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    · simp only [landauLi, hc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  obtain ⟨hlr_s, hli_s⟩ := hL s hs
  obtain ⟨hlr_inv, hli_inv⟩ := hL s⁻¹ (inv_ne_zero hs)
  have hnorm_inv : ‖s⁻¹‖ ^ 2 = ‖s‖ ^ (-2 : ℤ) := by
    rw [norm_inv, inv_pow, zpow_neg]
    norm_cast
  rw [hnorm_inv] at hlr_inv hli_inv
  have hnorm_ne : ‖s‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hs)
  have hzpow_ne : ‖s‖ ^ (-2 : ℤ) ≠ 0 := zpow_ne_zero _ (norm_ne_zero_iff.mpr hs)
  refine ⟨hlr_s, hli_s, hlr_inv, hli_inv, ?_, ?_⟩
  · rw [hli_s, hlr_s, mul_div_mul_left _ _ hnorm_ne]
  · rw [hli_inv, hlr_inv, mul_div_mul_left _ _ hzpow_ne]

/-- Parameter-to-Reynolds-number relation $\mathrm{Re}(\eta) = \mathrm{Re}_c / (1 - \eta)$ from
$\mathrm{Re}^{-1} = \mathrm{Re}_c^{-1}(1 - \eta)$ (`derivation_p1.tex` line 151, `cyl.tex`
line 140). -/
noncomputable def reynoldsOfEta (Rec η : ℝ) : ℝ := Rec / (1 - η)

lemma reynoldsOfEta_def (Rec η : ℝ) : reynoldsOfEta Rec η = Rec / (1 - η) := rfl

theorem sigmaRe_linear_rescaling {Rec η : ℝ} (hRec : Rec ≠ 0) (hη : η ≠ 1) (σr : ℝ) :
    (reynoldsOfEta Rec η)⁻¹ = Rec⁻¹ * (1 - η) ∧
      σr * η = (Rec * σr) * (Rec⁻¹ - (reynoldsOfEta Rec η)⁻¹) := by
  have h1η : 1 - η ≠ 0 := sub_ne_zero.mpr hη.symm
  constructor
  · rw [reynoldsOfEta_def, inv_div]
    field_simp [hRec, h1η]
  · rw [reynoldsOfEta_def, inv_div]
    field_simp [hRec, h1η]
    ring

/-- Quantitative consistency check for the cylinder-wake (`cyl.tex` Eqs. (32)--(35), line 140)
and open-cavity (`cavity.tex` Eqs. (37)--(40)) Stuart--Landau parameters. -/
theorem paperExamples_stuartLandau_checks :
    (0.1976 : ℝ) * 46.30 = 9.14888 ∧
      -2 * (-2.526e-3 : ℝ) = 0.005052 ∧
      -2 * (8.010e-3 : ℝ) = -0.01602 ∧
      (-(1 / 2 : ℂ) * ((0.0051 : ℂ) - Complex.I * (0.0160 : ℂ)) =
        -(0.00255 : ℂ) + Complex.I * (0.0080 : ℂ)) ∧
      (-(1 / 2 : ℂ) * ((1148.78 : ℂ) - Complex.I * (684.94 : ℂ)) =
        -(574.39 : ℂ) + Complex.I * (342.47 : ℂ)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · apply Complex.ext <;> simp <;> norm_num
  · apply Complex.ext <;> simp <;> norm_num

end Papers.arxiv_2411_03727
