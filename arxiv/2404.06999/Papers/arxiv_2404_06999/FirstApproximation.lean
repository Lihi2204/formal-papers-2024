module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "On quantum Floquet
   theorem", arXiv:2404.06999, https://arxiv.org/abs/2404.06999. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06999.TechnicalEstimates
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# First-Order Mode Approximation and Forcing Estimates

This module develops the first-order approximation $\psi^{(1)}$ to the $k_0$-th column of the
quantum Schrödinger propagator $W(t)$ in the Fourier basis, its integration-by-parts remainder
$\psi^{(11)}$, and the quantitative estimates on the forcing term $\Phi_k(t)$ governing the error
$\psi - \psi^{(1)}$.

## Main declarations

* `Papers.arxiv_2404_06999.freePhase`: Unimodular free Schrödinger phase
  $e^{\frac{t}{ih} k^2}$.
* `Papers.arxiv_2404_06999.firstApproxMode`: Explicit first-order mode approximation
  $\psi_k^{(1)}(t)$ solving the decoupled initial-value problem with
  $\psi_k^{(1)}(0) = \delta_{kk_0}$.
* `Papers.arxiv_2404_06999.firstApproxRem`: Integration-by-parts remainder $\psi_k^{(11)}(t)$
  and its second integration-by-parts decay estimate (`norm_firstApproxRem_le`).
* `Papers.arxiv_2404_06999.phiForcingIntegrand` and `Papers.arxiv_2404_06999.phiForcing`:
  Forcing integrand and integrated forcing term $\Phi_k(t)$ in the variation-of-constants equation
  for $\vartheta_k(t) = e^{-\frac{t}{ih}k^2}(\psi_k(t) - \psi_k^{(1)}(t))$.

## Source correspondence

* First-order initial-value problem: `firstApproxMode`,
  `firstApproxMode_zero`, `hasDerivAt_firstApproxMode`, `deriv_firstApproxMode_ivp`.
* Integration-by-parts representation: `firstApproxRem`,
  `firstApproxMode_eq_ibp`, `norm_firstApproxRem_le`.
* Forcing integral: `phiForcingIntegrand`, `phiForcing`, `hasDerivAt_phiForcing`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Topology
open scoped Interval Real
open scoped Papers.arxiv_2404_06999

namespace Papers.arxiv_2404_06999

/-! ### 1. Free Schrödinger phase -/

/-- The free Schrödinger phase $e^{\frac{t}{ih} k^2}$ for $h, t \in \mathbb{R}$ and
$k \in \mathbb{Z}$. -/
noncomputable def freePhase (h t : ℝ) (k : ℤ) : ℂ :=
  Complex.exp (((t : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ)))

lemma freePhase_def (h t : ℝ) (k : ℤ) :
    freePhase h t k = Complex.exp (((t : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ))) := by rfl

private lemma div_I_mul_ofReal_eq {h : ℝ} (hh : 0 < h) (r : ℝ) :
    (r : ℂ) / (Complex.I * (h : ℂ)) = ((-(r / h) : ℝ) : ℂ) * Complex.I := by
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  rw [div_eq_iff (mul_ne_zero Complex.I_ne_zero hh0)]
  push_cast
  calc
    (r : ℂ) = (-((r : ℂ) / (h : ℂ)) * Complex.I) * (Complex.I * (h : ℂ)) := by
      field_simp [hh0]
      rw [Complex.I_sq]
      ring

private lemma norm_exp_div_I_mul {h : ℝ} (hh : 0 < h) (r : ℝ) :
    ‖Complex.exp ((r : ℂ) / (Complex.I * (h : ℂ)))‖ = 1 := by
  rw [div_I_mul_ofReal_eq hh r]
  exact Complex.norm_exp_ofReal_mul_I (-(r / h))

/-- Unimodularity $\|e^{\frac{t}{ih} k^2}\| = 1$ for $h > 0$. -/
@[simp]
theorem norm_freePhase {h : ℝ} (hh : 0 < h) (t : ℝ) (k : ℤ) : ‖freePhase h t k‖ = 1 := by
  rw [freePhase_def]
  have hcast : ((t : ℂ) * (k : ℂ) ^ 2) = ((t * (k : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast]
  exact norm_exp_div_I_mul hh (t * (k : ℝ) ^ 2)

@[simp, grind =]
lemma freePhase_zero (h : ℝ) (k : ℤ) : freePhase h 0 k = 1 := by
  simp [freePhase_def]

@[simp, grind =]
lemma freePhase_neg_k (h t : ℝ) (k : ℤ) : freePhase h t (-k) = freePhase h t k := by
  simp [freePhase_def]

theorem freePhase_add_t (h t₁ t₂ : ℝ) (k : ℤ) :
    freePhase h (t₁ + t₂) k = freePhase h t₁ k * freePhase h t₂ k := by
  simp only [freePhase_def, ← Complex.exp_add]
  congr 1
  push_cast
  ring

@[simp]
lemma star_freePhase (h t : ℝ) (k : ℤ) : star (freePhase h t k) = freePhase h (-t) k := by
  rw [freePhase_def, freePhase_def, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_pow, Complex.conj_ofReal, map_intCast, Complex.conj_I]
  push_cast
  ring

lemma freePhase_mul_star_self (h t : ℝ) (k : ℤ) :
    freePhase h t k * star (freePhase h t k) = 1 := by
  rw [star_freePhase, ← freePhase_add_t, add_neg_cancel, freePhase_zero]

lemma star_freePhase_mul_self (h t : ℝ) (k : ℤ) :
    star (freePhase h t k) * freePhase h t k = 1 := by
  rw [mul_comm, freePhase_mul_star_self]

lemma freePhase_mul_exp_diff (h t : ℝ) (k₁ k₂ : ℤ) :
    freePhase h t k₁ *
        Complex.exp (((t : ℂ) * ((k₂ : ℂ) ^ 2 - (k₁ : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) =
      freePhase h t k₂ := by
  simp only [freePhase_def, ← Complex.exp_add]
  congr 1
  ring

lemma star_freePhase_mul_freePhase (h t : ℝ) (k₁ k₂ : ℤ) :
    star (freePhase h t k₁) * freePhase h t k₂ =
      Complex.exp (((t : ℂ) * ((k₂ : ℂ) ^ 2 - (k₁ : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) := by
  rw [star_freePhase, freePhase_def, freePhase_def, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma hasDerivAt_cexp_real_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.exp ((τ : ℂ) * c)) (Complex.exp ((t : ℂ) * c) * c) t := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ) * c) ((1 : ℂ) * c) t :=
    ((hasDerivAt_id t).ofReal_comp).mul_const c
  simpa using h1.cexp

private lemma continuous_cexp_real_mul (c : ℂ) :
    Continuous (fun τ : ℝ ↦ Complex.exp ((τ : ℂ) * c)) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_cexp_real_mul c t).continuousAt

/-- Time derivative of the free Schrödinger phase:
$\frac{d}{dt} e^{\frac{t}{ih} k^2} = \frac{k^2}{ih} e^{\frac{t}{ih} k^2}$. -/
theorem hasDerivAt_freePhase (h : ℝ) (k : ℤ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ freePhase h τ k)
      (((k : ℂ) ^ 2 / (Complex.I * (h : ℂ))) * freePhase h t k) t := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ ((τ : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ)))
      (((1 : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ))) t :=
    (((hasDerivAt_id t).ofReal_comp).mul_const ((k : ℂ) ^ 2)).div_const (Complex.I * (h : ℂ))
  simpa only [freePhase_def, one_mul, mul_comm, mul_div_assoc'] using h1.cexp

theorem continuous_freePhase (h : ℝ) (k : ℤ) : Continuous (fun τ : ℝ ↦ freePhase h τ k) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_freePhase h k t).continuousAt

/-! ### 2. First-order mode approximation $\psi^{(1)}$ and remainder $\psi^{(11)}$ -/

/-- Explicit first-order approximation $\psi_k^{(1)}(t)$ to the $k_0$-th column of the Schrödinger
propagator in the Fourier basis. -/
noncomputable def firstApproxMode
    (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (h : ℝ) (k₀ k : ℤ) (t : ℝ) : ℂ :=
  if k = k₀ then freePhase h t k₀
  else
    (freePhase h t k / (Complex.I * (h : ℂ))) *
      ∫ τ in (0 : ℝ)..t, spatialFourierCoeff V (k - k₀) τ *
        Complex.exp (((τ : ℂ) * ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ)))

lemma firstApproxMode_def (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (h : ℝ) (k₀ k : ℤ) (t : ℝ) :
    firstApproxMode V h k₀ k t =
      if k = k₀ then freePhase h t k₀
      else
        (freePhase h t k / (Complex.I * (h : ℂ))) *
          ∫ τ in (0 : ℝ)..t, spatialFourierCoeff V (k - k₀) τ *
            Complex.exp (((τ : ℂ) * ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) := by
  rfl

@[simp]
lemma firstApproxMode_self (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (h : ℝ) (k₀ : ℤ) (t : ℝ) :
    firstApproxMode V h k₀ k₀ t = freePhase h t k₀ := by
  simp [firstApproxMode_def]

lemma firstApproxMode_of_ne (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (h : ℝ) {k₀ k : ℤ}
    (hne : k ≠ k₀) (t : ℝ) :
    firstApproxMode V h k₀ k t =
      (freePhase h t k / (Complex.I * (h : ℂ))) *
        ∫ τ in (0 : ℝ)..t, spatialFourierCoeff V (k - k₀) τ *
          Complex.exp (((τ : ℂ) * ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) := by
  simp [firstApproxMode_def, hne]

lemma firstApproxMode_neg_self (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (h : ℝ) {k₀ : ℤ}
    (hk₀ : k₀ ≠ 0) (t : ℝ) :
    firstApproxMode V h k₀ (-k₀) t =
      (freePhase h t k₀ / (Complex.I * (h : ℂ))) *
        ∫ τ in (0 : ℝ)..t, spatialFourierCoeff V (-2 * k₀) τ := by
  have hne : -k₀ ≠ k₀ := by omega
  rw [firstApproxMode_of_ne V h hne t, freePhase_neg_k]
  have hsub : (-k₀ : ℤ) - k₀ = -2 * k₀ := by ring
  rw [hsub]
  simp

lemma firstApproxMode_of_sq_ne (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (h : ℝ) {k₀ k : ℤ}
    (hsq : k ^ 2 ≠ k₀ ^ 2) (t : ℝ) :
    firstApproxMode V h k₀ k t =
      (freePhase h t k / (Complex.I * (h : ℂ))) *
        ∫ τ in (0 : ℝ)..t, spatialFourierCoeff V (k - k₀) τ *
          Complex.exp (((τ : ℂ) * ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) :=
  firstApproxMode_of_ne V h (fun hkk₀ ↦ hsq (by rw [hkk₀])) t

/-- Initial condition $\psi_k^{(1)}(0) = \delta_{k k_0}$. -/
@[simp]
theorem firstApproxMode_zero (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (h : ℝ) (k₀ k : ℤ) :
    firstApproxMode V h k₀ k 0 = if k = k₀ then 1 else 0 := by
  rw [firstApproxMode_def]
  split_ifs <;> simp

private lemma continuous_integral_zero_right {f : ℝ → ℂ} (hf : Continuous f) :
    Continuous (fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t, f τ) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).continuousAt

/-- Time continuity of each mode $\psi_k^{(1)}$ for any potential
$V \in C^{\alpha,\beta,\gamma}$. -/
theorem continuous_firstApproxMode {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (h : ℝ) (k₀ k : ℤ) :
    Continuous (firstApproxMode V h k₀ k) := by
  by_cases hkk₀ : k = k₀
  · subst hkk₀
    have hfun : firstApproxMode V h k k = fun τ ↦ freePhase h τ k :=
      funext (firstApproxMode_self V h k)
    rw [hfun]
    exact continuous_freePhase h k
  · have hint_cont : Continuous (fun τ : ℝ ↦ spatialFourierCoeff V (k - k₀) τ *
        Complex.exp (((τ : ℂ) * ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ)))) := by
      refine (hV.contDiff_fourier (k - k₀)).continuous.mul ?_
      have heq : (fun τ : ℝ ↦
          Complex.exp (((τ : ℂ) * ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ)))) =
          (fun τ : ℝ ↦ Complex.exp ((τ : ℂ) *
            (((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2) / (Complex.I * (h : ℂ))))) := by
        ext τ; ring_nf
      rw [heq]
      exact continuous_cexp_real_mul _
    have hfun : firstApproxMode V h k₀ k = fun t ↦
        (freePhase h t k / (Complex.I * (h : ℂ))) *
          ∫ τ in (0 : ℝ)..t, spatialFourierCoeff V (k - k₀) τ *
            Complex.exp (((τ : ℂ) * ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) :=
      funext (firstApproxMode_of_ne V h hkk₀)
    rw [hfun]
    exact ((continuous_freePhase h k).div_const _).mul (continuous_integral_zero_right hint_cont)

private lemma norm_exp_diff_div_I_mul {h : ℝ} (hh : 0 < h) (τ : ℝ) (a b : ℤ) :
    ‖Complex.exp (((τ : ℂ) * ((a : ℂ) ^ 2 - (b : ℂ) ^ 2)) / (Complex.I * (h : ℂ)))‖ = 1 := by
  have hcast : ((τ : ℂ) * ((a : ℂ) ^ 2 - (b : ℂ) ^ 2)) =
      ((τ * ((a : ℝ) ^ 2 - (b : ℝ) ^ 2) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast]
  exact norm_exp_div_I_mul hh _

/-- Decay bound on off-diagonal first-order modes ($k \ne k_0$):
$\|\psi_k^{(1)}(t)\| \le
\frac{|t|}{h} \frac{c_v e^{-\beta |k - k_0|}}{\langle k - k_0 \rangle^\alpha}$. -/
theorem norm_firstApproxMode_of_ne_le {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ}
    {β c_v : ℝ} (hV : IsSmoothPotential V α γ β c_v) {h : ℝ} (hh : 0 < h) {k₀ k : ℤ}
    (hne : k ≠ k₀) (t : ℝ) :
    ‖firstApproxMode V h k₀ k t‖ ≤
      (|t| / h) * c_v * Real.exp (-β * |(k - k₀ : ℝ)|) / (japaneseBracket (k - k₀)) ^ α := by
  rw [firstApproxMode_of_ne V h hne t, norm_mul, norm_div, norm_freePhase hh, norm_mul,
    Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hh.le, one_mul]
  let C : ℝ := c_v * Real.exp (-β * |(k - k₀ : ℝ)|) / (japaneseBracket (k - k₀)) ^ α
  have hint_le : ‖∫ τ in (0 : ℝ)..t, spatialFourierCoeff V (k - k₀) τ *
      Complex.exp (((τ : ℂ) * ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ)))‖ ≤
      C * |t| := by
    simpa [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
      (b := t) (C := C) fun τ _ ↦ by
        rw [norm_mul, norm_exp_diff_div_I_mul hh, mul_one]
        simpa only [C, Int.cast_sub] using norm_spatialFourierCoeff_le hV (k - k₀) τ
  calc
    1 / h * ‖∫ τ in (0 : ℝ)..t, spatialFourierCoeff V (k - k₀) τ *
        Complex.exp (((τ : ℂ) * ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ)))‖
      ≤ 1 / h * (C * |t|) := mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (|t| / h) * c_v * Real.exp (-β * |(k - k₀ : ℝ)|) / (japaneseBracket (k - k₀)) ^ α := by
      simp only [C]; ring

/-- Differentiability and exact derivative formula for $\psi_k^{(1)}(t)$ solving the decoupled
Schrödinger initial-value problem. -/
theorem hasDerivAt_firstApproxMode {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hmean : HasZeroSpatialMean V) {h : ℝ} (hh : 0 < h)
    (k₀ k : ℤ) (t : ℝ) :
    HasDerivAt (firstApproxMode V h k₀ k)
      (((k : ℂ) ^ 2 * firstApproxMode V h k₀ k t +
        spatialFourierCoeff V (k - k₀) t * firstApproxMode V h k₀ k₀ t) /
          (Complex.I * (h : ℂ))) t := by
  by_cases hkk₀ : k = k₀
  · subst hkk₀
    have h0 : spatialFourierCoeff V (k - k) t = 0 := by
      simpa using (hasZeroSpatialMean_iff V).mp hmean t
    have hval : firstApproxMode V h k k t = freePhase h t k := firstApproxMode_self V h k t
    have hfun : firstApproxMode V h k k = fun τ ↦ freePhase h τ k :=
      funext (firstApproxMode_self V h k)
    rw [hval, hfun]
    convert hasDerivAt_freePhase h k t using 1
    rw [h0, zero_mul, add_zero]
    ring
  · have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    let g : ℝ → ℂ := fun τ ↦ spatialFourierCoeff V (k - k₀) τ *
      Complex.exp (((τ : ℂ) * ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ)))
    have hg_cont : Continuous g := by
      refine (hV.contDiff_fourier (k - k₀)).continuous.mul ?_
      have heq : (fun τ : ℝ ↦
          Complex.exp (((τ : ℂ) * ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ)))) =
          (fun τ : ℝ ↦ Complex.exp ((τ : ℂ) *
            (((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2) / (Complex.I * (h : ℂ))))) := by
        ext τ; ring_nf
      rw [heq]
      exact continuous_cexp_real_mul _
    have hI : HasDerivAt (fun u : ℝ ↦ ∫ τ in (0 : ℝ)..u, g τ) (g t) t :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
        hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
    have hp : HasDerivAt (fun τ : ℝ ↦ freePhase h τ k / (Complex.I * (h : ℂ)))
        ((((k : ℂ) ^ 2 / (Complex.I * (h : ℂ))) * freePhase h t k) / (Complex.I * (h : ℂ))) t :=
      (hasDerivAt_freePhase h k t).div_const _
    have hprod := hp.mul hI
    have hfun : firstApproxMode V h k₀ k =
        fun u ↦ (freePhase h u k / (Complex.I * (h : ℂ))) * ∫ τ in (0 : ℝ)..u, g τ :=
      funext (firstApproxMode_of_ne V h hkk₀)
    rw [firstApproxMode_self, firstApproxMode_of_ne V h hkk₀ t, hfun]
    convert hprod using 1
    have hphase : freePhase h t k *
        Complex.exp (((t : ℂ) * ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) =
        freePhase h t k₀ := freePhase_mul_exp_diff h t k k₀
    simp only [g]
    calc
      ((k : ℂ) ^ 2 * ((freePhase h t k / (Complex.I * (h : ℂ))) * ∫ τ in (0 : ℝ)..t, g τ) +
          spatialFourierCoeff V (k - k₀) t * freePhase h t k₀) / (Complex.I * (h : ℂ))
        = (((k : ℂ) ^ 2 / (Complex.I * (h : ℂ))) * freePhase h t k / (Complex.I * (h : ℂ))) *
            (∫ τ in (0 : ℝ)..t, g τ) +
          (freePhase h t k / (Complex.I * (h : ℂ))) *
            (spatialFourierCoeff V (k - k₀) t *
              Complex.exp (((t : ℂ) * ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ)))) := by
          rw [← hphase]
          field_simp [Complex.I_ne_zero, hh0]

/-- Differential equation satisfied by $\psi_k^{(1)}(t)$:
$ih \dot{\psi}_k^{(1)}(t) = k^2 \psi_k^{(1)}(t) + v_{k - k_0}(t) \psi_{k_0}^{(1)}(t)$. -/
theorem deriv_firstApproxMode_ivp {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hmean : HasZeroSpatialMean V) {h : ℝ} (hh : 0 < h)
    (k₀ k : ℤ) (t : ℝ) :
    (Complex.I * (h : ℂ)) * deriv (firstApproxMode V h k₀ k) t =
      (k : ℂ) ^ 2 * firstApproxMode V h k₀ k t +
        spatialFourierCoeff V (k - k₀) t * firstApproxMode V h k₀ k₀ t := by
  have hih : Complex.I * (h : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hh.ne')
  rw [(hasDerivAt_firstApproxMode hV hmean hh k₀ k t).deriv, mul_div_cancel₀ _ hih]

/-- Remainder $\psi_k^{(11)}(t)$ after one integration by parts of $\psi_k^{(1)}(t)$,
vanishing for $k^2 = k_0^2$. -/
noncomputable def firstApproxRem
    (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (h : ℝ) (k₀ k : ℤ) (t : ℝ) : ℂ :=
  if k ^ 2 = k₀ ^ 2 then 0
  else
    -freePhase h t k *
      ∫ τ in (0 : ℝ)..t,
        (deriv (spatialFourierCoeff V (k - k₀)) τ / ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) *
          Complex.exp (((τ : ℂ) * ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ)))

lemma firstApproxRem_def (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (h : ℝ) (k₀ k : ℤ) (t : ℝ) :
    firstApproxRem V h k₀ k t =
      if k ^ 2 = k₀ ^ 2 then 0
      else
        -freePhase h t k *
          ∫ τ in (0 : ℝ)..t,
            (deriv (spatialFourierCoeff V (k - k₀)) τ / ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) *
              Complex.exp (((τ : ℂ) * ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) := by
  rfl

@[simp]
lemma firstApproxRem_self (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (h : ℝ) (k₀ : ℤ) (t : ℝ) :
    firstApproxRem V h k₀ k₀ t = 0 := by
  simp [firstApproxRem_def]

@[simp]
lemma firstApproxRem_neg_self (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (h : ℝ) (k₀ : ℤ) (t : ℝ) :
    firstApproxRem V h k₀ (-k₀) t = 0 := by
  simp [firstApproxRem_def]

lemma firstApproxRem_of_sq_eq (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (h : ℝ) {k₀ k : ℤ}
    (hsq : k ^ 2 = k₀ ^ 2) (t : ℝ) : firstApproxRem V h k₀ k t = 0 := by
  simp [firstApproxRem_def, hsq]

lemma firstApproxRem_of_sq_ne (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (h : ℝ) {k₀ k : ℤ}
    (hsq : k ^ 2 ≠ k₀ ^ 2) (t : ℝ) :
    firstApproxRem V h k₀ k t =
      -freePhase h t k *
        ∫ τ in (0 : ℝ)..t,
          (deriv (spatialFourierCoeff V (k - k₀)) τ / ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) *
            Complex.exp (((τ : ℂ) * ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) := by
  simp [firstApproxRem_def, hsq]

private lemma hasDerivAt_inv_diff_cexp {h : ℝ} (hh : 0 < h) {d : ℝ} (hd : d ≠ 0) (τ : ℝ) :
    HasDerivAt
      (fun σ : ℝ ↦
        ((Complex.I * (h : ℂ)) / (d : ℂ)) *
          Complex.exp (((σ : ℂ) * (d : ℂ)) / (Complex.I * (h : ℂ))))
      (Complex.exp (((τ : ℂ) * (d : ℂ)) / (Complex.I * (h : ℂ)))) τ := by
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hih : Complex.I * (h : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hh0
  have hd0 : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  have hfn : ∀ σ : ℝ, ((σ : ℂ) * (d : ℂ)) / (Complex.I * (h : ℂ)) =
      (σ : ℂ) * ((d : ℂ) / (Complex.I * (h : ℂ))) := fun σ ↦ mul_div_assoc _ _ _
  simp_rw [hfn]
  have hbase := (hasDerivAt_cexp_real_mul ((d : ℂ) / (Complex.I * (h : ℂ))) τ).const_mul
    ((Complex.I * (h : ℂ)) / (d : ℂ))
  convert hbase using 1
  field_simp [hih, hd0]

private lemma sq_sub_sq_ne_zero_real {a b : ℤ} (hsq : b ^ 2 ≠ a ^ 2) :
    (a : ℝ) ^ 2 - (b : ℝ) ^ 2 ≠ 0 := by
  intro hzero
  have hz : a ^ 2 - b ^ 2 = 0 := by exact_mod_cast hzero
  exact hsq (sub_eq_zero.mp hz).symm

private lemma sq_sub_sq_ne_zero_complex {a b : ℤ} (hsq : b ^ 2 ≠ a ^ 2) :
    (a : ℂ) ^ 2 - (b : ℂ) ^ 2 ≠ 0 := by
  have hr : ((a : ℝ) ^ 2 - (b : ℝ) ^ 2 : ℝ) ≠ 0 := sq_sub_sq_ne_zero_real hsq
  exact_mod_cast hr

private lemma norm_integral_mul_cexp_ibp_le {h : ℝ} (hh : 0 < h) {d : ℝ} (hd : d ≠ 0)
    {u u' : ℝ → ℂ} {t M : ℝ}
    (hu : ∀ τ ∈ [[0, t]], HasDerivAt u (u' τ) τ)
    (hu'_cont : Continuous u')
    (hbound : ∀ τ ∈ [[0, t]], ‖u' τ‖ ≤ M) :
    ‖∫ τ in (0 : ℝ)..t, u τ * Complex.exp (((τ : ℂ) * (d : ℂ)) / (Complex.I * (h : ℂ)))‖ ≤
      (‖u t‖ + ‖u 0‖ + |t| * M) * (h / |d|) := by
  let v : ℝ → ℂ := fun τ ↦ ((Complex.I * (h : ℂ)) / (d : ℂ)) *
    Complex.exp (((τ : ℂ) * (d : ℂ)) / (Complex.I * (h : ℂ)))
  let v' : ℝ → ℂ := fun τ ↦ Complex.exp (((τ : ℂ) * (d : ℂ)) / (Complex.I * (h : ℂ)))
  have hv : ∀ τ ∈ [[0, t]], HasDerivAt v (v' τ) τ := fun τ _ ↦ hasDerivAt_inv_diff_cexp hh hd τ
  have hv'_cont : Continuous v' := by
    have heq : v' = fun τ : ℝ ↦ Complex.exp ((τ : ℂ) * ((d : ℂ) / (Complex.I * (h : ℂ)))) := by
      ext τ; simp [v']; ring_nf
    rw [heq]
    exact continuous_cexp_real_mul _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (hu'_cont.intervalIntegrable 0 t) (hv'_cont.intervalIntegrable 0 t)
  change ‖∫ τ in (0 : ℝ)..t, u τ * v' τ‖ ≤ _
  rw [hibp]
  have hv_norm : ∀ τ : ℝ, ‖v τ‖ = h / |d| := fun τ ↦ by
    simp only [v]
    rw [norm_mul, norm_div, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg hh.le, Complex.norm_real, Real.norm_eq_abs, one_mul]
    have hexp : ‖Complex.exp (((τ : ℂ) * (d : ℂ)) / (Complex.I * (h : ℂ)))‖ = 1 := by
      have hcast : ((τ : ℂ) * (d : ℂ)) = ((τ * d : ℝ) : ℂ) := by push_cast; ring
      rw [hcast]
      exact norm_exp_div_I_mul hh (τ * d)
    rw [hexp, mul_one]
  have hint_norm : ‖∫ τ in (0 : ℝ)..t, u' τ * v τ‖ ≤ |t| * M * (h / |d|) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (C := M * (h / |d|)) fun τ hτ ↦ by
        rw [norm_mul (u' τ) (v τ), hv_norm τ]
        exact mul_le_mul_of_nonneg_right (hbound τ (Set.uIoc_subset_uIcc hτ)) (by positivity)
    simpa [sub_zero, mul_comm, mul_left_comm, mul_assoc] using hle
  calc
    ‖u t * v t - u 0 * v 0 - ∫ τ in (0 : ℝ)..t, u' τ * v τ‖
      ≤ ‖u t * v t - u 0 * v 0‖ + ‖∫ τ in (0 : ℝ)..t, u' τ * v τ‖ := norm_sub_le _ _
    _ ≤ (‖u t * v t‖ + ‖u 0 * v 0‖) + |t| * M * (h / |d|) :=
      add_le_add (norm_sub_le _ _) hint_norm
    _ = (‖u t‖ * (h / |d|) + ‖u 0‖ * (h / |d|)) + |t| * M * (h / |d|) := by
      rw [norm_mul (u t) (v t), norm_mul (u 0) (v 0), hv_norm t, hv_norm 0]
    _ = (‖u t‖ + ‖u 0‖ + |t| * M) * (h / |d|) := by ring

/-- Integration-by-parts decomposition of $\psi_k^{(1)}(t)$ for $k^2 \ne k_0^2$. -/
theorem firstApproxMode_eq_ibp {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hγ : 1 ≤ γ) {h : ℝ} (hh : 0 < h)
    {k₀ k : ℤ} (hsq : k ^ 2 ≠ k₀ ^ 2) (t : ℝ) :
    firstApproxMode V h k₀ k t =
      (spatialFourierCoeff V (k - k₀) t * freePhase h t k₀ -
        spatialFourierCoeff V (k - k₀) 0 * freePhase h t k) / ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2) +
        firstApproxRem V h k₀ k t := by
  have hd_real : (k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2 ≠ 0 := sq_sub_sq_ne_zero_real hsq
  have hd_cplx : (k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2 ≠ 0 := sq_sub_sq_ne_zero_complex hsq
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hdiff : Differentiable ℝ (spatialFourierCoeff V (k - k₀)) :=
    (hV.contDiff_fourier (k - k₀)).differentiable (Nat.cast_ne_zero.mpr (by omega))
  have hu'_cont : Continuous (deriv (spatialFourierCoeff V (k - k₀))) :=
    (hV.contDiff_fourier (k - k₀)).continuous_deriv (by exact_mod_cast hγ)
  let d : ℝ := (k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2
  let v : ℝ → ℂ := fun τ ↦ ((Complex.I * (h : ℂ)) / (d : ℂ)) *
    Complex.exp (((τ : ℂ) * (d : ℂ)) / (Complex.I * (h : ℂ)))
  let v' : ℝ → ℂ := fun τ ↦ Complex.exp (((τ : ℂ) * (d : ℂ)) / (Complex.I * (h : ℂ)))
  have hv : ∀ τ ∈ [[0, t]], HasDerivAt v (v' τ) τ := fun τ _ ↦ hasDerivAt_inv_diff_cexp hh hd_real τ
  have hv'_cont : Continuous v' := by
    have heq : v' = fun τ : ℝ ↦ Complex.exp ((τ : ℂ) * ((d : ℂ) / (Complex.I * (h : ℂ)))) := by
      ext τ; simp [v']; ring_nf
    rw [heq]
    exact continuous_cexp_real_mul _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := spatialFourierCoeff V (k - k₀))
    (u' := deriv (spatialFourierCoeff V (k - k₀))) (v := v) (v' := v')
    (fun τ _ ↦ (hdiff τ).hasDerivAt) hv (hu'_cont.intervalIntegrable 0 t)
    (hv'_cont.intervalIntegrable 0 t)
  rw [firstApproxMode_of_sq_ne V h hsq t, firstApproxRem_of_sq_ne V h hsq t]
  have hd_cast : (d : ℂ) = (k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2 := by simp [d]
  have hint_eq :
      (∫ τ in (0 : ℝ)..t, spatialFourierCoeff V (k - k₀) τ *
        Complex.exp (((τ : ℂ) * ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ)))) =
      (spatialFourierCoeff V (k - k₀) t * v t - spatialFourierCoeff V (k - k₀) 0 * v 0) -
        ∫ τ in (0 : ℝ)..t, deriv (spatialFourierCoeff V (k - k₀)) τ * v τ := by
    simpa [v', hd_cast] using hibp
  rw [hint_eq]
  have hv0 : v 0 = (Complex.I * (h : ℂ)) / ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2) := by
    simp [v, hd_cast]
  have hvt : v t = ((Complex.I * (h : ℂ)) / ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) *
      Complex.exp (((t : ℂ) * ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) := by
    simp [v, hd_cast]
  have hint_pull :
      (∫ τ in (0 : ℝ)..t, deriv (spatialFourierCoeff V (k - k₀)) τ * v τ) =
      (Complex.I * (h : ℂ)) * ∫ τ in (0 : ℝ)..t,
        (deriv (spatialFourierCoeff V (k - k₀)) τ / ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) *
          Complex.exp (((τ : ℂ) * ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simp only [v, hd_cast]
    ring
  rw [hint_pull, hv0, hvt]
  have hphase : freePhase h t k *
      Complex.exp (((t : ℂ) * ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) =
      freePhase h t k₀ := freePhase_mul_exp_diff h t k k₀
  have hterm1 : (freePhase h t k / (Complex.I * (h : ℂ))) *
      (spatialFourierCoeff V (k - k₀) t *
        ((Complex.I * (h : ℂ) / ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) *
          Complex.exp (((t : ℂ) * ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ))))) =
      (spatialFourierCoeff V (k - k₀) t * freePhase h t k₀) / ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2) := by
    rw [← hphase]
    field_simp [Complex.I_ne_zero, hh0, hd_cplx]
  have hterm2 : (freePhase h t k / (Complex.I * (h : ℂ))) *
      (spatialFourierCoeff V (k - k₀) 0 *
        (Complex.I * (h : ℂ) / ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2))) =
      (spatialFourierCoeff V (k - k₀) 0 * freePhase h t k) / ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2) := by
    field_simp [Complex.I_ne_zero, hh0, hd_cplx]
  have hterm3 : (freePhase h t k / (Complex.I * (h : ℂ))) *
      ((Complex.I * (h : ℂ)) * ∫ τ in (0 : ℝ)..t,
        (deriv (spatialFourierCoeff V (k - k₀)) τ / ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) *
          Complex.exp (((τ : ℂ) * ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ)))) =
      freePhase h t k * ∫ τ in (0 : ℝ)..t,
        (deriv (spatialFourierCoeff V (k - k₀)) τ / ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) *
          Complex.exp (((τ : ℂ) * ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) := by
    field_simp [Complex.I_ne_zero, hh0]
  rw [mul_sub, mul_sub, hterm1, hterm2, hterm3]
  ring

private lemma norm_firstApproxRem_le_direct {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ}
    {β c_v : ℝ} (hV : IsSmoothPotential V α γ β c_v) (hγ : 1 ≤ γ) {h : ℝ} (hh : 0 < h)
    {k₀ k : ℤ} (hsq : k ^ 2 ≠ k₀ ^ 2) (t : ℝ) :
    ‖firstApproxRem V h k₀ k t‖ ≤
      |t| * c_v * Real.exp (-β * |(k - k₀ : ℝ)|) /
        (|(k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2| * (japaneseBracket (k - k₀)) ^ α) := by
  rw [firstApproxRem_of_sq_ne V h hsq t, norm_mul, norm_neg, norm_freePhase hh, one_mul]
  let C : ℝ := c_v * Real.exp (-β * |(k - k₀ : ℝ)|) /
    (|(k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2| * (japaneseBracket (k - k₀)) ^ α)
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
    (C := C)
    (f := fun τ ↦ (deriv (spatialFourierCoeff V (k - k₀)) τ / ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) *
      Complex.exp (((τ : ℂ) * ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ))))
    fun τ _ ↦ by
      rw [norm_mul (deriv (spatialFourierCoeff V (k - k₀)) τ / ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)),
        norm_exp_diff_div_I_mul hh, mul_one, norm_div]
      have hden : ‖(k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2‖ = |(k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2| := by
        have hcast : (k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2 = (((k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2 : ℝ) : ℂ) := by
          push_cast; ring
        rw [hcast, Complex.norm_real, Real.norm_eq_abs]
      rw [hden]
      have hderiv := norm_deriv_spatialFourierCoeff_le hV hγ (k - k₀) τ
      calc
        ‖deriv (spatialFourierCoeff V (k - k₀)) τ‖ / |(k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2|
          ≤ (c_v * Real.exp (-β * |(k - k₀ : ℝ)|) / (japaneseBracket (k - k₀)) ^ α) /
              |(k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2| :=
            div_le_div_of_nonneg_right (by simpa only [Int.cast_sub] using hderiv) (abs_nonneg _)
        _ = C := by simp only [C]; ring
  have hle' : ‖∫ τ in (0 : ℝ)..t,
      (deriv (spatialFourierCoeff V (k - k₀)) τ / ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) *
        Complex.exp (((τ : ℂ) * ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ)))‖ ≤
      C * |t| := by
    simpa [sub_zero] using hle
  refine hle'.trans_eq ?_
  simp only [C]
  ring

/-- Second integration-by-parts bound on the remainder $\psi_k^{(11)}(t)$ for $\gamma \ge 2$ and
all $k_0, k \in \mathbb{Z}$, $t \in \mathbb{R}$:
$\|\psi_k^{(11)}(t)\| \le
\frac{9(2 + |t|) h c_v e^{-\beta |k - k_0|}}
{\langle k_0 \rangle^2 \langle k - k_0 \rangle^\alpha}$. -/
theorem norm_firstApproxRem_le {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hγ : 2 ≤ γ) {h : ℝ} (hh : 0 < h)
    (k₀ k : ℤ) (t : ℝ) :
    ‖firstApproxRem V h k₀ k t‖ ≤
      9 * (2 + |t|) * h * c_v * Real.exp (-β * |(k - k₀ : ℝ)|) /
        ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ α) := by
  have hcv := hV.cv_nonneg
  by_cases hsq : k ^ 2 = k₀ ^ 2
  · rw [firstApproxRem_of_sq_eq V h hsq t, norm_zero]
    exact div_nonneg (by positivity)
      (mul_nonneg (japaneseBracket_pow_pos k₀ 2).le (japaneseBracket_pow_pos (k - k₀) α).le)
  have h1γ : 1 ≤ γ := le_trans (by norm_num) hγ
  have hd_real : (k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2 ≠ 0 := sq_sub_sq_ne_zero_real hsq
  have hcont1 : ContDiff ℝ 1 (deriv (spatialFourierCoeff V (k - k₀))) := by
    have h2 : ContDiff ℝ ((1 : ℕ) + 1 : ℕ) (spatialFourierCoeff V (k - k₀)) :=
      (hV.contDiff_fourier (k - k₀)).of_le (by exact_mod_cast hγ)
    exact (contDiff_succ_iff_deriv.mp h2).2.2
  have hdiff1 : Differentiable ℝ (deriv (spatialFourierCoeff V (k - k₀))) :=
    hcont1.differentiable (by norm_num)
  have hu'_cont : Continuous (deriv (deriv (spatialFourierCoeff V (k - k₀)))) :=
    hcont1.continuous_deriv (by norm_num)
  let d : ℝ := (k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2
  let M₀ : ℝ := c_v * Real.exp (-β * |(k - k₀ : ℝ)|) / (japaneseBracket (k - k₀)) ^ α
  let u : ℝ → ℂ := fun τ ↦ deriv (spatialFourierCoeff V (k - k₀)) τ / ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)
  let u' : ℝ → ℂ := fun τ ↦
    deriv (deriv (spatialFourierCoeff V (k - k₀))) τ / ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)
  have hden_norm : ‖(k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2‖ = |d| := by
    have hcast : (k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2 = ((d : ℝ) : ℂ) := by simp [d]
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  have hu : ∀ τ ∈ [[0, t]], HasDerivAt u (u' τ) τ := fun τ _ ↦
    (hdiff1 τ).hasDerivAt.div_const _
  have hbound : ∀ τ ∈ [[0, t]], ‖u' τ‖ ≤ M₀ / |d| := fun τ _ ↦ by
    rw [norm_div, hden_norm]
    exact div_le_div_of_nonneg_right
      (by simpa only [M₀, Int.cast_sub] using
        norm_deriv_deriv_spatialFourierCoeff_le hV hγ (k - k₀) τ)
      (abs_nonneg d)
  have hibp := norm_integral_mul_cexp_ibp_le hh hd_real hu (hu'_cont.div_const _) hbound
  have hut : ‖u t‖ ≤ M₀ / |d| := by
    rw [norm_div, hden_norm]
    exact div_le_div_of_nonneg_right
      (by simpa only [M₀, Int.cast_sub] using norm_deriv_spatialFourierCoeff_le hV h1γ (k - k₀) t)
      (abs_nonneg d)
  have hu0 : ‖u 0‖ ≤ M₀ / |d| := by
    rw [norm_div, hden_norm]
    exact div_le_div_of_nonneg_right
      (by simpa only [M₀, Int.cast_sub] using norm_deriv_spatialFourierCoeff_le hV h1γ (k - k₀) 0)
      (abs_nonneg d)
  have hsq_inv : 1 / |d| ≤ 3 / japaneseBracket k₀ := by
    have hle := inv_abs_sq_sub_sq_le_of_sq_ne (k := k₀) (l := k) (Ne.symm hsq)
    refine hle.trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) (japaneseBracket_pos k₀)
      (by linarith [japaneseBracket_pos k])
  have hsq_inv2 : 1 / |d| ^ 2 ≤ 9 / (japaneseBracket k₀) ^ 2 := by
    have hpow := pow_le_pow_left₀ (by positivity) hsq_inv 2
    simpa [div_pow, one_pow, show (3 : ℝ) ^ 2 = 9 by norm_num] using hpow
  rw [firstApproxRem_of_sq_ne V h hsq t, norm_mul, norm_neg, norm_freePhase hh, one_mul]
  have hibp' : ‖∫ τ in (0 : ℝ)..t, u τ *
      Complex.exp (((τ : ℂ) * (d : ℂ)) / (Complex.I * (h : ℂ)))‖ ≤
      (2 + |t|) * h * M₀ * (1 / |d| ^ 2) := by
    refine hibp.trans ?_
    have h1 : ‖u t‖ + ‖u 0‖ + |t| * (M₀ / |d|) ≤ (2 + |t|) * (M₀ / |d|) := by
      have h2 := add_le_add hut hu0
      linarith
    calc
      (‖u t‖ + ‖u 0‖ + |t| * (M₀ / |d|)) * (h / |d|)
        ≤ ((2 + |t|) * (M₀ / |d|)) * (h / |d|) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (2 + |t|) * h * M₀ * (1 / |d| ^ 2) := by ring
  have hM0 : 0 ≤ M₀ := div_nonneg (mul_nonneg hcv (Real.exp_pos _).le)
    (japaneseBracket_pow_pos (k - k₀) α).le
  calc
    ‖∫ τ in (0 : ℝ)..t,
        (deriv (spatialFourierCoeff V (k - k₀)) τ / ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) *
          Complex.exp (((τ : ℂ) * ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ)))‖
      = ‖∫ τ in (0 : ℝ)..t, u τ * Complex.exp (((τ : ℂ) * (d : ℂ)) / (Complex.I * (h : ℂ)))‖ := by
          simp [u, d]
    _ ≤ (2 + |t|) * h * M₀ * (1 / |d| ^ 2) := hibp'
    _ ≤ (2 + |t|) * h * M₀ * (9 / (japaneseBracket k₀) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq_inv2 (by positivity)
    _ = 9 * (2 + |t|) * h * c_v * Real.exp (-β * |(k - k₀ : ℝ)|) /
          ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ α) := by
        simp only [M₀]; ring

/-! ### 3. Forcing integral $\Phi_k(t)$ and its regularity -/

/-- Integrand $\dot{\Phi}_k(\tau) = e^{-\frac{\tau}{ih} k^2}
\sum_{j \ne k_0} v_{k - j}(\tau) \psi_j^{(1)}(\tau)$
of the forcing integral $\Phi_k(t)$. -/
noncomputable def phiForcingIntegrand
    (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (h : ℝ) (k₀ k : ℤ) (τ : ℝ) : ℂ :=
  star (freePhase h τ k) *
    ∑' j : ℤ, if j = k₀ then 0 else spatialFourierCoeff V (k - j) τ * firstApproxMode V h k₀ j τ

lemma phiForcingIntegrand_def
    (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (h : ℝ) (k₀ k : ℤ) (τ : ℝ) :
    phiForcingIntegrand V h k₀ k τ =
      star (freePhase h τ k) *
        ∑' j : ℤ,
          if j = k₀ then 0 else spatialFourierCoeff V (k - j) τ * firstApproxMode V h k₀ j τ := by
  rfl

private lemma norm_phiInnerTerm_le {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) {h : ℝ} (hh : 0 < h) (k₀ k j : ℤ) {R τ : ℝ}
    (hR : |τ| ≤ R) :
    ‖if j = k₀ then (0 : ℂ) else
        spatialFourierCoeff V (k - j) τ * firstApproxMode V h k₀ j τ‖ ≤
      (R / h) * c_v ^ 2 * (1 / (japaneseBracket (k - j)) ^ α) := by
  have hcv := hV.cv_nonneg
  have hR0 : 0 ≤ R := (abs_nonneg τ).trans hR
  by_cases hj : j = k₀
  · simp only [hj, ↓reduceIte, norm_zero]
    exact mul_nonneg (mul_nonneg (div_nonneg hR0 hh.le) (sq_nonneg c_v))
      (div_nonneg zero_le_one (japaneseBracket_pow_pos (k - k₀) α).le)
  · simp only [hj, ↓reduceIte, norm_mul]
    have h1 := norm_spatialFourierCoeff_le hV (k - j) τ
    have h2 := norm_firstApproxMode_of_ne_le hV hh hj τ
    have hexp1 : Real.exp (-β * |(k - j : ℝ)|) ≤ 1 := by
      simpa only [Int.cast_sub] using Real.exp_le_one_iff.mpr
        (by nlinarith [hV.beta_nonneg, abs_nonneg (k - j : ℝ)])
    have hexp2 : Real.exp (-β * |(j - k₀ : ℝ)|) ≤ 1 := by
      simpa only [Int.cast_sub] using Real.exp_le_one_iff.mpr
        (by nlinarith [hV.beta_nonneg, abs_nonneg (j - k₀ : ℝ)])
    have hjb : 1 ≤ (japaneseBracket (j - k₀)) ^ α := one_le_japaneseBracket_pow (j - k₀) α
    have h1' : ‖spatialFourierCoeff V (k - j) τ‖ ≤ c_v / (japaneseBracket (k - j)) ^ α :=
      h1.trans (div_le_div_of_nonneg_right
        (mul_le_of_le_one_right hcv (by simpa [Int.cast_sub] using hexp1))
        (japaneseBracket_pow_pos _ α).le)
    have hnum : (|τ| / h) * c_v * Real.exp (-β * |(j - k₀ : ℝ)|) ≤ (R / h) * c_v := by
      have hτh : |τ| / h ≤ R / h := div_le_div_of_nonneg_right hR hh.le
      have hmul : (|τ| / h) * c_v ≤ (R / h) * c_v := mul_le_mul_of_nonneg_right hτh hcv
      have hnn : 0 ≤ (|τ| / h) * c_v := mul_nonneg (div_nonneg (abs_nonneg τ) hh.le) hcv
      exact (mul_le_of_le_one_right hnn (by simpa [Int.cast_sub] using hexp2)).trans hmul
    have h2' : ‖firstApproxMode V h k₀ j τ‖ ≤ (R / h) * c_v := by
      refine h2.trans ?_
      have hnn : 0 ≤ (|τ| / h) * c_v * Real.exp (-β * |(j - k₀ : ℝ)|) :=
        mul_nonneg (mul_nonneg (div_nonneg (abs_nonneg τ) hh.le) hcv) (Real.exp_pos _).le
      exact (div_le_self hnn hjb).trans hnum
    calc
      ‖spatialFourierCoeff V (k - j) τ‖ * ‖firstApproxMode V h k₀ j τ‖
        ≤ (c_v / (japaneseBracket (k - j)) ^ α) * ((R / h) * c_v) :=
          mul_le_mul h1' h2' (norm_nonneg _) (div_nonneg hcv (japaneseBracket_pow_pos _ α).le)
      _ = (R / h) * c_v ^ 2 * (1 / (japaneseBracket (k - j)) ^ α) := by ring

/-- Summability of the inner $j$-series in `phiForcingIntegrand` for $\alpha \ge 2$ and $h > 0$. -/
theorem summable_phiForcingTerm {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) {h : ℝ} (hh : 0 < h)
    (k₀ k : ℤ) (τ : ℝ) :
    Summable (fun j : ℤ ↦
      if j = k₀ then (0 : ℂ) else
        spatialFourierCoeff V (k - j) τ * firstApproxMode V h k₀ j τ) := by
  have hbase : Summable (fun j : ℤ ↦ 1 / (japaneseBracket (k - j)) ^ α) :=
    (Equiv.subLeft k).summable_iff.mpr (summable_inv_japaneseBracket_pow hα)
  exact Summable.of_norm_bounded (hbase.mul_left ((|τ| / h) * c_v ^ 2)) fun j ↦
    norm_phiInnerTerm_le hV hh k₀ k j (le_refl |τ|)

/-- Continuity of `phiForcingIntegrand V h k₀ k` on $\mathbb{R}$ for $\alpha \ge 2$ and $h > 0$. -/
theorem continuous_phiForcingIntegrand {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) {h : ℝ} (hh : 0 < h) (k₀ k : ℤ) :
    Continuous (phiForcingIntegrand V h k₀ k) := by
  have hstar : Continuous (fun τ : ℝ ↦ star (freePhase h τ k)) := by
    simp_rw [star_freePhase]
    exact (continuous_freePhase h k).comp continuous_neg
  refine hstar.mul (continuous_iff_continuousAt.mpr fun t ↦ ?_)
  let R : ℝ := |t| + 1
  let s : Set ℝ := Set.Ioo (t - 1) (t + 1)
  have hbase : Summable (fun j : ℤ ↦ (R / h) * c_v ^ 2 * (1 / (japaneseBracket (k - j)) ^ α)) :=
    ((Equiv.subLeft k).summable_iff.mpr (summable_inv_japaneseBracket_pow hα)).mul_left _
  have hcont_j : ∀ j : ℤ, ContinuousOn
      (fun τ : ℝ ↦ if j = k₀ then (0 : ℂ) else
        spatialFourierCoeff V (k - j) τ * firstApproxMode V h k₀ j τ) s := fun j ↦ by
    by_cases hj : j = k₀
    · simp only [hj, ↓reduceIte]; exact continuousOn_const
    · simp only [hj, ↓reduceIte]
      exact ((hV.contDiff_fourier (k - j)).continuous.mul
        (continuous_firstApproxMode hV h k₀ j)).continuousOn
  have hbound : ∀ j : ℤ, ∀ τ ∈ s,
      ‖if j = k₀ then (0 : ℂ) else
          spatialFourierCoeff V (k - j) τ * firstApproxMode V h k₀ j τ‖ ≤
        (R / h) * c_v ^ 2 * (1 / (japaneseBracket (k - j)) ^ α) := fun j τ hτ ↦
    norm_phiInnerTerm_le hV hh k₀ k j (by
      rw [abs_le]
      rcases hτ with ⟨h1, h2⟩
      constructor <;> linarith [neg_le_abs t, le_abs_self t])
  exact (continuousOn_tsum hcont_j hbase hbound).continuousAt
    (Ioo_mem_nhds (by linarith) (by linarith))

/-- Forcing integral $\Phi_k(t) = \int_0^t \dot{\Phi}_k(\tau)\,d\tau$. -/
noncomputable def phiForcing
    (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (h : ℝ) (k₀ k : ℤ) (t : ℝ) : ℂ :=
  ∫ τ in (0 : ℝ)..t, phiForcingIntegrand V h k₀ k τ

lemma phiForcing_def (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (h : ℝ) (k₀ k : ℤ) (t : ℝ) :
    phiForcing V h k₀ k t = ∫ τ in (0 : ℝ)..t, phiForcingIntegrand V h k₀ k τ := by rfl

@[simp]
lemma phiForcing_zero (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (h : ℝ) (k₀ k : ℤ) :
    phiForcing V h k₀ k 0 = 0 := by
  simp [phiForcing_def]

/-- Derivative of the forcing integral $\Phi_k$: $\frac{d}{dt}\Phi_k(t) = \dot{\Phi}_k(t)$. -/
theorem hasDerivAt_phiForcing {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) {h : ℝ} (hh : 0 < h)
    (k₀ k : ℤ) (t : ℝ) :
    HasDerivAt (phiForcing V h k₀ k) (phiForcingIntegrand V h k₀ k t) t := by
  have hc := continuous_phiForcingIntegrand hV hα hh k₀ k
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt


end Papers.arxiv_2404_06999
