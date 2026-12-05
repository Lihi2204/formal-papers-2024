module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "On quantum Floquet
   theorem", arXiv:2404.06999, https://arxiv.org/abs/2404.06999. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06999.ForcingBounds
public import Papers.arxiv_2404_06999.MonodromyConjugation
public import Papers.arxiv_2404_06999.SchrodingerPropagator
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Propagator Mode Approximation and Monodromy Remainder Bounds

This module proves Proposition 3.1 and Theorem 2.1 of Treschev's *On quantum Floquet theorem*.

## Main declarations

* `Papers.arxiv_2404_06999.interactionError` and
  `Papers.arxiv_2404_06999.hasDerivAt_interactionError`: the interaction-picture mode error
  $\vartheta_k(t) = e^{-\frac{t}{ih}k^2}(\psi_k(t) - \psi_k^{(1)}(t))$ and its
  variation-of-constants differential equation.
* `Papers.arxiv_2404_06999.propApproxConst` and
  `norm_propagatorColumn_sub_firstApproxMode_le`: Proposition 3.1, bounding $\|\psi_k(t) -
  \psi_k^{(1)}(t)\|$ uniformly on $|t| \le t_0$
  via a capped weighted integral Gronwall argument.
* `Papers.arxiv_2404_06999.monodromyRemConst` and
  `norm_seqMatrixEntry_monodromyRem_le`: Theorem 2.1, combining forward ($t = 2\pi$) and
  backward ($t = -2\pi$, adjoint)
  propagator bounds to control
  $\mathcal{M}^{(2)} = \mathcal{M} - \mathcal{M}^{(0)} - \mathcal{M}^{(d)} - \mathcal{M}^{(1)}$.

## Source correspondence

* Interaction-picture error equation: `interactionError`,
  `hasDerivAt_interactionError`, `interactionError_sub_forcing_eq_integral`.
* Propagator column approximation (`Proposition 3.1`):
  `propApproxConst`, `norm_propagatorColumn_sub_firstApproxMode_le`.
* Monodromy remainder estimate (`Theorem 2.1`): `monodromyRemConst`,
  `norm_seqMatrixEntry_monodromyRem_le`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Topology
open scoped ComplexConjugate InnerProductSpace Interval Real
open scoped Papers.arxiv_2404_06999

namespace Papers.arxiv_2404_06999

/-! ### 1. Interaction-picture mode error $\vartheta_k(t)$ -/

lemma freePropagatorCoeff_eq_freePhase (h t : ℝ) (k : ℤ) :
    freePropagatorCoeff h t k = freePhase h t k := by
  rw [freePropagatorCoeff_def, freePhase_def]

/-- Interaction-picture mode approximation error
$\vartheta_k(t) = e^{-\frac{t}{ih} k^2} (\psi_k(t) - \psi_k^{(1)}(t))$. -/
noncomputable def interactionError
    (V : AddCircle (2 * Real.pi) → ℝ → ℝ) {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) (h : ℝ) (k₀ : ℤ) (t : ℝ) (k : ℤ) : ℂ :=
  freePhase h (-t) k *
    (propagatorColumn V hV hα h k₀ t k - firstApproxMode V h k₀ k t)

@[simp]
lemma interactionError_zero
    (V : AddCircle (2 * Real.pi) → ℝ → ℝ) {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) (h : ℝ) (k₀ k : ℤ) :
    interactionError V hV hα h k₀ 0 k = 0 := by
  simp [interactionError]

lemma norm_propagatorColumn_sub_firstApproxMode_eq
    (V : AddCircle (2 * Real.pi) → ℝ → ℝ) {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) {h : ℝ} (hh : 0 < h)
    (k₀ : ℤ) (t : ℝ) (k : ℤ) :
    ‖propagatorColumn V hV hα h k₀ t k - firstApproxMode V h k₀ k t‖ =
      ‖interactionError V hV hα h k₀ t k‖ := by
  rw [interactionError, norm_mul, norm_freePhase hh, one_mul]

lemma norm_interactionError_le
    (V : AddCircle (2 * Real.pi) → ℝ → ℝ) {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) {h : ℝ} (hh : 0 < h)
    (k₀ : ℤ) (t : ℝ) (k : ℤ) :
    ‖interactionError V hV hα h k₀ t k‖ ≤ 2 + (|t| / h) * c_v := by
  rw [← norm_propagatorColumn_sub_firstApproxMode_eq V hV hα hh k₀ t k]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖propagatorColumn V hV hα h k₀ t k‖ ≤ 1 :=
    norm_propagatorColumn_le_one V hV hα h k₀ t k
  have h2 : ‖firstApproxMode V h k₀ k t‖ ≤ 1 + (|t| / h) * c_v := by
    by_cases hkk₀ : k = k₀
    · subst hkk₀
      rw [firstApproxMode_self, norm_freePhase hh]
      have hnn : 0 ≤ (|t| / h) * c_v := mul_nonneg (div_nonneg (abs_nonneg t) hh.le) hV.cv_nonneg
      linarith
    · have hne := norm_firstApproxMode_of_ne_le hV hh hkk₀ t
      have hexp : Real.exp (-β * |(k - k₀ : ℝ)|) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hV.beta_nonneg, abs_nonneg (k - k₀ : ℝ)])
      have hnum : (|t| / h) * c_v * Real.exp (-β * |(k - k₀ : ℝ)|) ≤ (|t| / h) * c_v :=
        mul_le_of_le_one_right (mul_nonneg (div_nonneg (abs_nonneg t) hh.le) hV.cv_nonneg)
          (by simpa [Int.cast_sub] using hexp)
      have hdiv : (|t| / h) * c_v * Real.exp (-β * |(k - k₀ : ℝ)|) /
          (japaneseBracket (k - k₀)) ^ α ≤ (|t| / h) * c_v :=
        (div_le_self (mul_nonneg (mul_nonneg (div_nonneg (abs_nonneg t) hh.le) hV.cv_nonneg)
          (Real.exp_pos _).le) (one_le_japaneseBracket_pow _ α)).trans hnum
      linarith
  linarith

private lemma summable_interaction_exp_mul_error
    {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) {h : ℝ} (hh : 0 < h)
    (k₀ k : ℤ) (t : ℝ) :
    Summable (fun j : ℤ ↦
      Complex.exp (((t : ℂ) * ((j : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) *
        spatialFourierCoeff V (k - j) t * interactionError V hV hα h k₀ t j) := by
  have hbase : Summable (fun j : ℤ ↦ ‖spatialFourierCoeff V (k - j) t‖) :=
    (Equiv.subLeft k).summable_iff.mpr (hV.summable_norm_spatialFourierCoeff hα t)
  refine Summable.of_norm_bounded (hbase.mul_right (2 + (|t| / h) * c_v)) fun j ↦ ?_
  rw [norm_mul, norm_mul]
  have hexp :
      ‖Complex.exp (((t : ℂ) * ((j : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ)))‖ = 1 := by
    have h1 : Complex.exp (((t : ℂ) * ((j : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) =
        star (freePhase h t k) * freePhase h t j :=
      (star_freePhase_mul_freePhase h t k j).symm
    rw [h1, norm_mul, norm_star, norm_freePhase hh, norm_freePhase hh, mul_one]
  rw [hexp, one_mul]
  exact mul_le_mul_of_nonneg_left (norm_interactionError_le V hV hα hh k₀ t j) (norm_nonneg _)

/-- Variation-of-constants ODE for the interaction-picture mode error
$\dot{\vartheta}_k(t) = \frac{1}{ih}\sum_{j \in \mathbb{Z}} e^{\frac{t}{ih}(j^2 - k^2)}
v_{k - j}(t)\vartheta_j(t) + \frac{1}{ih}\dot{\Phi}_k(t)$. -/
theorem hasDerivAt_interactionError
    {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hmean : HasZeroSpatialMean V)
    (hα : 2 ≤ α) {h : ℝ} (hh : 0 < h) (k₀ k : ℤ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ interactionError V hV hα h k₀ τ k)
      ((1 / (Complex.I * (h : ℂ))) *
        (∑' j : ℤ,
          Complex.exp (((t : ℂ) * ((j : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) *
            spatialFourierCoeff V (k - j) t * interactionError V hV hα h k₀ t j) +
        (1 / (Complex.I * (h : ℂ))) * phiForcingIntegrand V h k₀ k t) t := by
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hd_psi : HasDerivAt (fun τ : ℝ ↦ freePhase h (-τ) k * propagatorColumn V hV hα h k₀ τ k)
      ((1 / (Complex.I * (h : ℂ))) *
        ∑' j : ℤ,
          Complex.exp (((t : ℂ) * ((j : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) *
            spatialFourierCoeff V (k - j) t *
            (freePhase h (-t) j * propagatorColumn V hV hα h k₀ t j)) t := by
    simpa only [freePropagatorCoeff_eq_freePhase] using
      propagatorColumn_interaction_hasDerivAt V hV hα h k₀ t k
  have hd_phase_neg : HasDerivAt (fun τ : ℝ ↦ freePhase h (-τ) k)
      (-(((k : ℂ) ^ 2 / (Complex.I * (h : ℂ))) * freePhase h (-t) k)) t :=
    ((hasDerivAt_freePhase h k (-t)).scomp t (hasDerivAt_neg t)).congr_deriv (by simp)
  have hd_psi1 : HasDerivAt (fun τ : ℝ ↦ freePhase h (-τ) k * firstApproxMode V h k₀ k τ)
      ((1 / (Complex.I * (h : ℂ))) *
        (Complex.exp (((t : ℂ) * ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) *
          spatialFourierCoeff V (k - k₀) t *
          (freePhase h (-t) k₀ * firstApproxMode V h k₀ k₀ t))) t := by
    refine (hd_phase_neg.mul (hasDerivAt_firstApproxMode hV hmean hh k₀ k t)).congr_deriv ?_
    have hk₀_one : freePhase h (-t) k₀ * firstApproxMode V h k₀ k₀ t = 1 := by
      rw [firstApproxMode_self, ← star_freePhase, star_freePhase_mul_self]
    have hphase_eq :
        freePhase h (-t) k * firstApproxMode V h k₀ k₀ t =
          Complex.exp (((t : ℂ) * ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) := by
      rw [firstApproxMode_self, ← star_freePhase, star_freePhase_mul_freePhase]
    calc
      -(((k : ℂ) ^ 2 / (Complex.I * (h : ℂ))) * freePhase h (-t) k) * firstApproxMode V h k₀ k t +
          freePhase h (-t) k *
            (((k : ℂ) ^ 2 * firstApproxMode V h k₀ k t +
              spatialFourierCoeff V (k - k₀) t * firstApproxMode V h k₀ k₀ t) /
              (Complex.I * (h : ℂ)))
        = (1 / (Complex.I * (h : ℂ))) *
            (spatialFourierCoeff V (k - k₀) t *
              (freePhase h (-t) k * firstApproxMode V h k₀ k₀ t)) := by
          field_simp [Complex.I_ne_zero, hh0]; ring
      _ = (1 / (Complex.I * (h : ℂ))) *
            (Complex.exp (((t : ℂ) * ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) *
              spatialFourierCoeff V (k - k₀) t *
              (freePhase h (-t) k₀ * firstApproxMode V h k₀ k₀ t)) := by
          rw [hphase_eq, hk₀_one]; ring
  have hd_sub := hd_psi.sub hd_psi1
  have hfun_eq : (fun τ : ℝ ↦ interactionError V hV hα h k₀ τ k) =
      (fun τ : ℝ ↦ freePhase h (-τ) k * propagatorColumn V hV hα h k₀ τ k -
        freePhase h (-τ) k * firstApproxMode V h k₀ k τ) := by
    ext τ; simp only [interactionError]; ring
  rw [hfun_eq]
  refine hd_sub.congr_deriv ?_
  let termPsi : ℤ → ℂ := fun j ↦
    Complex.exp (((t : ℂ) * ((j : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) *
      spatialFourierCoeff V (k - j) t * (freePhase h (-t) j * propagatorColumn V hV hα h k₀ t j)
  let termPsi1 : ℤ → ℂ := fun j ↦
    Complex.exp (((t : ℂ) * ((j : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) *
      spatialFourierCoeff V (k - j) t * (freePhase h (-t) j * firstApproxMode V h k₀ j t)
  have hsum_psi : Summable termPsi := by
    have hbase : Summable (fun j : ℤ ↦ ‖spatialFourierCoeff V (k - j) t‖) :=
      (Equiv.subLeft k).summable_iff.mpr (hV.summable_norm_spatialFourierCoeff hα t)
    refine Summable.of_norm_bounded hbase fun j ↦ ?_
    dsimp only [termPsi]
    rw [norm_mul, norm_mul, norm_mul, ← star_freePhase_mul_freePhase, norm_mul, norm_star,
      norm_freePhase hh, norm_freePhase hh, norm_freePhase hh, one_mul, one_mul, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_propagatorColumn_le_one V hV hα h k₀ t j)
  have hsum_psi1 : Summable termPsi1 := by
    have hbase : Summable (fun j : ℤ ↦ ‖spatialFourierCoeff V (k - j) t‖) :=
      (Equiv.subLeft k).summable_iff.mpr (hV.summable_norm_spatialFourierCoeff hα t)
    refine Summable.of_norm_bounded (hbase.mul_right (1 + (|t| / h) * c_v)) fun j ↦ ?_
    dsimp only [termPsi1]
    rw [norm_mul, norm_mul, norm_mul, ← star_freePhase_mul_freePhase, norm_mul, norm_star,
      norm_freePhase hh, norm_freePhase hh, norm_freePhase hh, one_mul, one_mul, one_mul]
    by_cases hjk₀ : j = k₀
    · subst hjk₀
      rw [firstApproxMode_self, norm_freePhase hh]
      have hnn : 0 ≤ (|t| / h) * c_v := mul_nonneg (div_nonneg (abs_nonneg t) hh.le) hV.cv_nonneg
      exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    · have hne := norm_firstApproxMode_of_ne_le hV hh hjk₀ t
      have hexp : Real.exp (-β * |(j - k₀ : ℝ)|) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hV.beta_nonneg, abs_nonneg (j - k₀ : ℝ)])
      have hnum : (|t| / h) * c_v * Real.exp (-β * |(j - k₀ : ℝ)|) ≤ 1 + (|t| / h) * c_v := by
        have h1 := mul_le_of_le_one_right
          (mul_nonneg (div_nonneg (abs_nonneg t) hh.le) hV.cv_nonneg) hexp
        linarith
      have hdiv : (|t| / h) * c_v * Real.exp (-β * |(j - k₀ : ℝ)|) /
          (japaneseBracket (j - k₀)) ^ α ≤ 1 + (|t| / h) * c_v :=
        (div_le_self (mul_nonneg (mul_nonneg (div_nonneg (abs_nonneg t) hh.le) hV.cv_nonneg)
          (Real.exp_pos _).le) (one_le_japaneseBracket_pow _ α)).trans hnum
      exact mul_le_mul_of_nonneg_left (hne.trans hdiv) (norm_nonneg _)
  have hphi_eq : phiForcingIntegrand V h k₀ k t = ∑' j : ℤ, if j = k₀ then 0 else termPsi1 j := by
    rw [phiForcingIntegrand_def, ← (summable_phiForcingTerm hV hα hh k₀ k t).tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    split_ifs with hjk₀
    · simp
    · dsimp only [termPsi1]
      rw [← star_freePhase_mul_freePhase, ← star_freePhase]
      calc
        star (freePhase h t k) * (spatialFourierCoeff V (k - j) t *
            firstApproxMode V h k₀ j t)
          = star (freePhase h t k) * spatialFourierCoeff V (k - j) t *
              firstApproxMode V h k₀ j t * (star (freePhase h t j) * freePhase h t j) := by
            rw [star_freePhase_mul_self, mul_one]; ring
        _ = star (freePhase h t k) * freePhase h t j * spatialFourierCoeff V (k - j) t *
              (star (freePhase h t j) * firstApproxMode V h k₀ j t) := by ring
  have hsum_off : Summable (fun j : ℤ ↦ if j = k₀ then 0 else termPsi1 j) :=
    hsum_psi1.norm.of_norm_bounded fun j ↦ by split_ifs <;> simp
  have hsum_diag : Summable (fun j : ℤ ↦ if j = k₀ then termPsi1 k₀ else 0) :=
    summable_of_ne_finset_zero (s := {k₀}) fun j hj ↦ by
      split_ifs with h
      · exact absurd h (by simpa using hj)
      · rfl
  have hsplit_psi1 : (∑' j : ℤ, termPsi1 j) = termPsi1 k₀ + phiForcingIntegrand V h k₀ k t := by
    have hfun : termPsi1 = fun j ↦
        (if j = k₀ then termPsi1 k₀ else 0) + (if j = k₀ then 0 else termPsi1 j) := by
      ext j; split_ifs with h <;> simp [h]
    rw [hfun, hsum_diag.tsum_add hsum_off, tsum_ite_eq]
    simp [hphi_eq]
  have hdiff_tsum :
      (∑' j : ℤ, termPsi j) - (∑' j : ℤ, termPsi1 j) =
        ∑' j : ℤ,
          Complex.exp (((t : ℂ) * ((j : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) *
            spatialFourierCoeff V (k - j) t * interactionError V hV hα h k₀ t j := by
    rw [← hsum_psi.tsum_sub hsum_psi1]
    refine tsum_congr fun j ↦ ?_
    dsimp only [termPsi, termPsi1, interactionError]
    ring
  calc
    (1 / (Complex.I * (h : ℂ))) * ∑' j : ℤ, termPsi j -
        (1 / (Complex.I * (h : ℂ))) * termPsi1 k₀
      = (1 / (Complex.I * (h : ℂ))) *
          (((∑' j : ℤ, termPsi j) - (∑' j : ℤ, termPsi1 j)) + phiForcingIntegrand V h k₀ k t) := by
        rw [hsplit_psi1]; ring
    _ = (1 / (Complex.I * (h : ℂ))) *
          (∑' j : ℤ,
            Complex.exp (((t : ℂ) * ((j : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) *
              spatialFourierCoeff V (k - j) t * interactionError V hV hα h k₀ t j) +
        (1 / (Complex.I * (h : ℂ))) * phiForcingIntegrand V h k₀ k t := by
        rw [hdiff_tsum]; ring

private lemma continuous_interactionError_rhs
    {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hmean : HasZeroSpatialMean V)
    (hα : 2 ≤ α) {h : ℝ} (hh : 0 < h) (k₀ k : ℤ) :
    Continuous (fun τ : ℝ ↦
      (1 / (Complex.I * (h : ℂ))) *
        ∑' j : ℤ,
          Complex.exp (((τ : ℂ) * ((j : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) *
            spatialFourierCoeff V (k - j) τ * interactionError V hV hα h k₀ τ j) := by
  have hG_eq : (fun τ : ℝ ↦
      (1 / (Complex.I * (h : ℂ))) *
        ∑' j : ℤ,
          Complex.exp (((τ : ℂ) * ((j : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) *
            spatialFourierCoeff V (k - j) τ * interactionError V hV hα h k₀ τ j) =
      fun τ : ℝ ↦
        deriv (fun σ : ℝ ↦ interactionError V hV hα h k₀ σ k) τ -
          (1 / (Complex.I * (h : ℂ))) * phiForcingIntegrand V h k₀ k τ := by
    ext τ
    rw [(hasDerivAt_interactionError hV hmean hα hh k₀ k τ).deriv]
    ring
  rw [hG_eq]
  have hd_cont : Continuous (fun τ : ℝ ↦
      deriv (fun σ : ℝ ↦ interactionError V hV hα h k₀ σ k) τ) := by
    have heq : (fun τ : ℝ ↦ deriv (fun σ : ℝ ↦ interactionError V hV hα h k₀ σ k) τ) =
        fun τ : ℝ ↦
          ((k : ℂ) ^ 2 / (Complex.I * (h : ℂ))) *
              (-(freePhase h (-τ) k * propagatorColumn V hV hα h k₀ τ k)) +
            freePhase h (-τ) k *
              (((k : ℂ) ^ 2 * propagatorColumn V hV hα h k₀ τ k +
                  ∑' j : ℤ, spatialFourierCoeff V (k - j) τ *
                    propagatorColumn V hV hα h k₀ τ j) / (Complex.I * (h : ℂ))) -
            (((k : ℂ) ^ 2 / (Complex.I * (h : ℂ))) *
                (-(freePhase h (-τ) k * firstApproxMode V h k₀ k τ)) +
              freePhase h (-τ) k *
                (((k : ℂ) ^ 2 * firstApproxMode V h k₀ k τ +
                    spatialFourierCoeff V (k - k₀) τ * firstApproxMode V h k₀ k₀ τ) /
                  (Complex.I * (h : ℂ)))) := by
      ext τ
      have hd_psi := (propagatorColumn_hasDerivAt V hV hα h k₀ τ k)
      have hd_neg : HasDerivAt (fun σ : ℝ ↦ freePhase h (-σ) k)
          (-(((k : ℂ) ^ 2 / (Complex.I * (h : ℂ))) * freePhase h (-τ) k)) τ :=
        ((hasDerivAt_freePhase h k (-τ)).scomp τ (hasDerivAt_neg τ)).congr_deriv (by simp)
      have h1 := (hd_neg.mul hd_psi).deriv
      have h2 := (hd_neg.mul (hasDerivAt_firstApproxMode hV hmean hh k₀ k τ)).deriv
      have hfun : (fun σ : ℝ ↦ interactionError V hV hα h k₀ σ k) =
          ((fun s : ℝ ↦ freePhase h (-s) k) * fun s : ℝ ↦ propagatorColumn V hV hα h k₀ s k) -
          ((fun s : ℝ ↦ freePhase h (-s) k) * firstApproxMode V h k₀ k) := by
        ext σ; simp only [interactionError, Pi.sub_apply, Pi.mul_apply]; ring
      rw [hfun,
        ((hd_neg.mul hd_psi).sub
          (hd_neg.mul (hasDerivAt_firstApproxMode hV hmean hh k₀ k τ))).deriv]
      ring
    rw [heq]
    have hphase_neg : Continuous (fun τ : ℝ ↦ freePhase h (-τ) k) :=
      (continuous_freePhase h k).comp continuous_neg
    have hcol_cont : Continuous (fun τ : ℝ ↦ propagatorColumn V hV hα h k₀ τ k) :=
      continuous_iff_continuousAt.mpr fun τ ↦
        (propagatorColumn_hasDerivAt V hV hα h k₀ τ k).continuousAt
    have htsum_cont : Continuous (fun τ : ℝ ↦
        ∑' j : ℤ, spatialFourierCoeff V (k - j) τ * propagatorColumn V hV hα h k₀ τ j) := by
      rw [continuous_iff_continuousAt]; intro τ₀
      have hbase : Summable (fun j : ℤ ↦ c_v * (1 / (japaneseBracket (k - j)) ^ α)) :=
        ((Equiv.subLeft k).summable_iff.mpr (summable_inv_japaneseBracket_pow hα)).mul_left c_v
      have hc_j : ∀ j : ℤ, Continuous (fun τ : ℝ ↦
          spatialFourierCoeff V (k - j) τ * propagatorColumn V hV hα h k₀ τ j) := fun j ↦
        (hV.contDiff_fourier (k - j)).continuous.mul
          (continuous_iff_continuousAt.mpr fun τ ↦
            (propagatorColumn_hasDerivAt V hV hα h k₀ τ j).continuousAt)
      refine (continuous_tsum hc_j hbase fun j τ ↦ ?_).continuousAt
      rw [norm_mul]
      have hv1 := norm_spatialFourierCoeff_le hV (k - j) τ
      have hexp : Real.exp (-β * |((k - j : ℤ) : ℝ)|) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hV.beta_nonneg, abs_nonneg ((k - j : ℤ) : ℝ)])
      have hv1' : ‖spatialFourierCoeff V (k - j) τ‖ ≤ c_v * (1 / (japaneseBracket (k - j)) ^ α) :=
        hv1.trans <| (div_le_div_of_nonneg_right (mul_le_of_le_one_right hV.cv_nonneg hexp)
          (japaneseBracket_pow_pos _ α).le).trans_eq (by ring)
      exact mul_le_of_le_one_right
        (mul_nonneg hV.cv_nonneg (div_nonneg zero_le_one (japaneseBracket_pow_pos _ α).le))
        (norm_propagatorColumn_le_one V hV hα h k₀ τ j) |>.trans'
        (mul_le_mul_of_nonneg_right hv1' (norm_nonneg _))
    exact (((continuous_const.mul (hphase_neg.mul hcol_cont).neg).add
      (hphase_neg.mul (((continuous_const.mul hcol_cont).add htsum_cont).div_const _))).sub
      ((continuous_const.mul (hphase_neg.mul (continuous_firstApproxMode hV h k₀ k)).neg).add
        (hphase_neg.mul (((continuous_const.mul (continuous_firstApproxMode hV h k₀ k)).add
          ((hV.contDiff_fourier (k - k₀)).continuous.mul
            (continuous_firstApproxMode hV h k₀ k₀))).div_const _))))
  exact hd_cont.sub (continuous_const.mul (continuous_phiForcingIntegrand hV hα hh k₀ k))

/-- Integral variation-of-constants identity
$\vartheta_k(t) - \frac{1}{ih}\Phi_k(t) = \int_0^t \frac{1}{ih}\sum_{j \in \mathbb{Z}}
e^{\frac{\tau}{ih}(j^2 - k^2)} v_{k - j}(\tau)\vartheta_j(\tau)\,d\tau$. -/
theorem interactionError_sub_forcing_eq_integral
    {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hmean : HasZeroSpatialMean V)
    (hα : 2 ≤ α) {h : ℝ} (hh : 0 < h) (k₀ k : ℤ) (t : ℝ) :
    interactionError V hV hα h k₀ t k -
        (1 / (Complex.I * (h : ℂ))) * phiForcing V h k₀ k t =
      ∫ τ in (0 : ℝ)..t,
        (1 / (Complex.I * (h : ℂ))) *
          ∑' j : ℤ,
            Complex.exp (((τ : ℂ) * ((j : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) *
              spatialFourierCoeff V (k - j) τ * interactionError V hV hα h k₀ τ j := by
  let F : ℝ → ℂ := fun τ ↦
    interactionError V hV hα h k₀ τ k - (1 / (Complex.I * (h : ℂ))) * phiForcing V h k₀ k τ
  let G : ℝ → ℂ := fun τ ↦
    (1 / (Complex.I * (h : ℂ))) *
      ∑' j : ℤ,
        Complex.exp (((τ : ℂ) * ((j : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) *
          spatialFourierCoeff V (k - j) τ * interactionError V hV hα h k₀ τ j
  have hF_deriv : ∀ τ : ℝ, HasDerivAt F (G τ) τ := fun τ ↦ by
    have h1 := hasDerivAt_interactionError hV hmean hα hh k₀ k τ
    have h2 := (hasDerivAt_phiForcing hV hα hh k₀ k τ).const_mul (1 / (Complex.I * (h : ℂ)))
    convert h1.sub h2 using 1
    dsimp only [G]; ring
  have hG_cont : Continuous G := continuous_interactionError_rhs hV hmean hα hh k₀ k
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hF_deriv τ)
    (hG_cont.intervalIntegrable 0 t (μ := volume))
  simpa [F, G] using hint.symm

/-! ### 2. Proposition 3.1 -/

/-- Explicit constant $c_\psi = c_\psi(c_v, h, \alpha, t_0)$ in Proposition 3.1. -/
noncomputable def propApproxConst (c_v h : ℝ) (α : ℕ) (t₀ : ℝ) : ℝ :=
  let c_α1 : ℝ := convConst ((α - 1 : ℕ) : ℝ)
  let c_Φ : ℝ := phiBoundConst h c_v α t₀
  let L : ℝ := 2 * c_v * c_α1 / h + 1
  c_Φ / h + (c_Φ / h) * Real.exp (2 * L * t₀)

lemma propApproxConst_nonneg {c_v h t₀ : ℝ} (_hcv : 0 ≤ c_v) (hh : 0 < h) (ht₀ : 0 ≤ t₀) (α : ℕ) :
    0 ≤ propApproxConst c_v h α t₀ := by
  dsimp only [propApproxConst]
  have hΦ : 0 ≤ phiBoundConst h c_v α t₀ := phiBoundConst_nonneg hh.le ht₀ α
  positivity

/-- Proposition 3.1: for any potential
$V \in C^{\alpha,\beta,\gamma}$ with $\alpha \ge 3$, $\gamma \ge 1$, and zero spatial mean,
and any $h > 0$, $|t| \le t_0$, the $k_0$-th propagator column $\psi(t)$ satisfies
$\|\psi_k(t) - \psi_k^{(1)}(t)\| \le
\frac{c_\psi e^{-\beta |k - k_0|}}{\langle k_0 \rangle^2 \langle k - k_0 \rangle^{\alpha - 1}}$. -/
theorem norm_propagatorColumn_sub_firstApproxMode_le
    {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hmean : HasZeroSpatialMean V)
    (hα : 3 ≤ α) (hγ : 1 ≤ γ) {h : ℝ} (hh : 0 < h)
    (k₀ : ℤ) {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : |t| ≤ t₀) (k : ℤ) :
    ‖propagatorColumn V hV (show 2 ≤ α by omega) h k₀ t k - firstApproxMode V h k₀ k t‖ ≤
      propApproxConst c_v h α t₀ * Real.exp (-β * |(k - k₀ : ℝ)|) /
        ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) := by
  have hα2 : 2 ≤ α := by omega
  have hα_sub : 2 ≤ α - 1 := by omega
  have hcv := hV.cv_nonneg
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  let c_α1 : ℝ := convConst ((α - 1 : ℕ) : ℝ)
  let c_Φ : ℝ := phiBoundConst h c_v α t₀
  let L : ℝ := 2 * c_v * c_α1 / h + 1
  have hc_α1 : 0 ≤ c_α1 := convConst_nonneg _
  have hc_Φ : 0 ≤ c_Φ := phiBoundConst_nonneg hh.le ht₀ α
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  let R : ℝ := (japaneseBracket (k - k₀)) ^ (α - 1) * Real.exp (β * |(k - k₀ : ℝ)|)
  have hR1 : 1 ≤ R := one_le_mul_of_one_le_of_one_le (one_le_japaneseBracket_pow _ _)
    (Real.one_le_exp (mul_nonneg hV.beta_nonneg (abs_nonneg _)))
  let W : ℤ → ℝ := fun j ↦
    min ((japaneseBracket (j - k₀)) ^ (α - 1) * Real.exp (β * |(j - k₀ : ℝ)|)) R
  have hW1 : ∀ j : ℤ, 1 ≤ W j := fun j ↦
    le_min (one_le_mul_of_one_le_of_one_le (one_le_japaneseBracket_pow _ _)
      (Real.one_le_exp (mul_nonneg hV.beta_nonneg (abs_nonneg _)))) hR1
  have hW_pos : ∀ j : ℤ, 0 < W j := fun j ↦ lt_of_lt_of_le zero_lt_one (hW1 j)
  have hW_le_R : ∀ j : ℤ, W j ≤ R := fun j ↦ min_le_right _ _
  have hW_le_wt : ∀ j : ℤ,
      W j ≤ (japaneseBracket (j - k₀)) ^ (α - 1) * Real.exp (β * |(j - k₀ : ℝ)|) :=
    fun j ↦ min_le_left _ _
  let ξ : ℤ → ℝ → ℂ := fun j τ ↦
    (W j : ℂ) * (interactionError V hV hα2 h k₀ τ j -
      (1 / (Complex.I * (h : ℂ))) * phiForcing V h k₀ j τ)
  have hξ_norm : ∀ j : ℤ, ∀ τ : ℝ,
      ‖ξ j τ‖ = W j * ‖interactionError V hV hα2 h k₀ τ j -
        (1 / (Complex.I * (h : ℂ))) * phiForcing V h k₀ j τ‖ := fun j τ ↦ by
    dsimp only [ξ]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW_pos j).le]
  let B : ℝ := R * ((2 + (t₀ / h) * c_v) + c_Φ / h)
  have hB0 : 0 ≤ B := mul_nonneg (le_trans zero_le_one hR1) (by positivity)
  have hξ_bdd : ∀ j : ℤ, ∀ τ : ℝ, |τ| ≤ t₀ → ‖ξ j τ‖ ≤ B := fun j τ hτ ↦ by
    rw [hξ_norm]
    have h1 : ‖interactionError V hV hα2 h k₀ τ j‖ ≤ 2 + (t₀ / h) * c_v :=
      (norm_interactionError_le V hV hα2 hh k₀ τ j).trans
        (by gcongr)
    have h2 : ‖(1 / (Complex.I * (h : ℂ))) * phiForcing V h k₀ j τ‖ ≤ c_Φ / h := by
      rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_I, Complex.norm_real,
        Real.norm_of_nonneg hh.le, one_mul]
      have hphi := norm_phiForcing_le hV hmean hα2 hγ hh k₀ j ht₀ hτ
      have hexp : Real.exp (-β * |(j - k₀ : ℝ)|) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hV.beta_nonneg, abs_nonneg (j - k₀ : ℝ)])
      have hjb : (1 : ℝ) ≤ (japaneseBracket k₀) ^ 2 * (japaneseBracket (j - k₀)) ^ (α - 1) :=
        one_le_mul_of_one_le_of_one_le (one_le_japaneseBracket_pow _ 2)
          (one_le_japaneseBracket_pow _ _)
      have hphi' : ‖phiForcing V h k₀ j τ‖ ≤ c_Φ :=
        hphi.trans <| (div_le_self (mul_nonneg hc_Φ (Real.exp_pos _).le) hjb).trans
          (mul_le_of_le_one_right hc_Φ hexp)
      calc
        1 / h * ‖phiForcing V h k₀ j τ‖ ≤ 1 / h * c_Φ :=
          mul_le_mul_of_nonneg_left hphi' (by positivity)
        _ = c_Φ / h := by ring
    have hsub : ‖interactionError V hV hα2 h k₀ τ j -
        (1 / (Complex.I * (h : ℂ))) * phiForcing V h k₀ j τ‖ ≤
        (2 + (t₀ / h) * c_v) + c_Φ / h :=
      (norm_sub_le _ _).trans (add_le_add h1 h2)
    exact mul_le_mul (hW_le_R j) hsub (norm_nonneg _) (le_trans zero_le_one hR1)
  let Dom := {p : ℤ × ℝ // |p.2| ≤ t₀}
  have hBdd : BddAbove (Set.range fun p : Dom ↦ Real.exp (-L * |p.1.2|) * ‖ξ p.1.1 p.1.2‖) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨p, rfl⟩
    have hexp : Real.exp (-L * |p.1.2|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hL_pos.le, abs_nonneg p.1.2])
    exact (mul_le_of_le_one_left (norm_nonneg _) hexp).trans (hξ_bdd p.1.1 p.1.2 p.2)
  let M : ℝ := ⨆ p : Dom, Real.exp (-L * |p.1.2|) * ‖ξ p.1.1 p.1.2‖
  have hM0 : 0 ≤ M := by
    have hp0 : Dom := ⟨(0, 0), by simpa using ht₀⟩
    exact le_trans (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (le_ciSup hBdd hp0)
  have hξ_le_M : ∀ j : ℤ, ∀ τ : ℝ, |τ| ≤ t₀ → ‖ξ j τ‖ ≤ M * Real.exp (L * |τ|) := by
    intro j τ hτ
    have hsup := le_ciSup hBdd ⟨(j, τ), hτ⟩
    have hmul := mul_le_mul_of_nonneg_right hsup (Real.exp_pos (L * |τ|)).le
    have hexp : Real.exp (-L * |τ|) * Real.exp (L * |τ|) = 1 := by
      rw [← Real.exp_add]; simp
    calc
      ‖ξ j τ‖ = (Real.exp (-L * |τ|) * ‖ξ j τ‖) * Real.exp (L * |τ|) := by
        rw [mul_comm (Real.exp (-L * |τ|)), mul_assoc, hexp, mul_one]
      _ ≤ M * Real.exp (L * |τ|) := hmul
  have hgronwall : ∀ (m : ℤ) (u : ℝ) (hu : |u| ≤ t₀),
      Real.exp (-L * |u|) * ‖ξ m u‖ ≤
        (c_Φ / (h * (japaneseBracket k₀) ^ 2) + M) * (1 - Real.exp (-L * t₀)) := by
    intro m u hu
    have hconv_base : Summable (fun j : ℤ ↦
        1 / ((japaneseBracket (m - j)) ^ (α - 1) * (japaneseBracket (j - k₀)) ^ (α - 1))) := by
      simpa using summable_exp_japaneseBracket_pow hα_sub le_rfl m k₀
    have hconv_le : (∑' j : ℤ,
        1 / ((japaneseBracket (m - j)) ^ (α - 1) * (japaneseBracket (j - k₀)) ^ (α - 1))) ≤
        c_α1 / (japaneseBracket (m - k₀)) ^ (α - 1) := by
      simpa [c_α1] using tsum_exp_japaneseBracket_pow_le hα_sub le_rfl m k₀
    have hinv_base : Summable (fun j : ℤ ↦ 1 / (japaneseBracket (m - j)) ^ (α - 1)) :=
      (Equiv.subLeft m).summable_iff.mpr (summable_inv_japaneseBracket_pow hα_sub)
    have hinv_le : (∑' j : ℤ, 1 / (japaneseBracket (m - j)) ^ (α - 1)) ≤ c_α1 := by
      have htsum_eq : (∑' j : ℤ, 1 / (japaneseBracket (m - j)) ^ (α - 1)) =
          ∑' r : ℤ, 1 / (japaneseBracket r) ^ (α - 1) :=
        (Equiv.subLeft m).tsum_eq (fun r ↦ 1 / (japaneseBracket r) ^ (α - 1))
      rw [htsum_eq]
      dsimp only [c_α1]
      rw [convConst_def]
      simp only [Real.rpow_natCast]
      exact le_mul_of_one_le_left
        (tsum_nonneg fun _ ↦ div_nonneg zero_le_one (japaneseBracket_pow_pos _ _).le)
        (Real.one_le_rpow (by norm_num) (by positivity))
    have h_integrand : ∀ τ : ℝ, |τ| ≤ t₀ →
        W m * ‖(1 / (Complex.I * (h : ℂ))) *
          ∑' j : ℤ,
            Complex.exp (((τ : ℂ) * ((j : ℂ) ^ 2 - (m : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) *
              spatialFourierCoeff V (m - j) τ * interactionError V hV hα2 h k₀ τ j‖ ≤
          c_v * c_Φ * c_α1 / (h ^ 2 * (japaneseBracket k₀) ^ 2) +
            L * M * Real.exp (L * |τ|) := by
      intro τ hτ
      have h_pt : ∀ j : ℤ,
          W m * ‖Complex.exp (((τ : ℂ) * ((j : ℂ) ^ 2 - (m : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) *
              spatialFourierCoeff V (m - j) τ * interactionError V hV hα2 h k₀ τ j‖ ≤
            (c_v * (c_Φ / h) / (japaneseBracket k₀) ^ 2) *
              ((japaneseBracket (m - k₀)) ^ (α - 1) /
                ((japaneseBracket (m - j)) ^ (α - 1) * (japaneseBracket (j - k₀)) ^ (α - 1))) +
            (c_v * M * Real.exp (L * |τ|)) *
              ((japaneseBracket (m - k₀)) ^ (α - 1) /
                ((japaneseBracket (m - j)) ^ (α - 1) * (japaneseBracket (j - k₀)) ^ (α - 1)) +
                1 / (japaneseBracket (m - j)) ^ (α - 1)) := fun j ↦ by
        rw [norm_mul, norm_mul]
        have hexp1 :
            ‖Complex.exp (((τ : ℂ) * ((j : ℂ) ^ 2 - (m : ℂ) ^ 2)) / (Complex.I * (h : ℂ)))‖ =
              1 := by
          have h1 := (star_freePhase_mul_freePhase h τ m j).symm
          rw [h1, norm_mul, norm_star, norm_freePhase hh, norm_freePhase hh, mul_one]
        rw [hexp1, one_mul]
        have hdecomp : interactionError V hV hα2 h k₀ τ j =
            (1 / (Complex.I * (h : ℂ))) * phiForcing V h k₀ j τ +
              ξ j τ / (W j : ℂ) := by
          dsimp only [ξ]
          have hWj : (W j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hW_pos j).ne'
          field_simp [hWj]; ring
        have hnorm_err : ‖interactionError V hV hα2 h k₀ τ j‖ ≤
            (c_Φ / h) * Real.exp (-β * |(j - k₀ : ℝ)|) /
              ((japaneseBracket k₀) ^ 2 * (japaneseBracket (j - k₀)) ^ (α - 1)) +
            (M * Real.exp (L * |τ|)) / W j := by
          rw [hdecomp]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_I, Complex.norm_real,
              Real.norm_of_nonneg hh.le, one_mul]
            have hphi := norm_phiForcing_le hV hmean hα2 hγ hh k₀ j ht₀ hτ
            calc
              1 / h * ‖phiForcing V h k₀ j τ‖ ≤
                  1 / h * (c_Φ * Real.exp (-β * |(j - k₀ : ℝ)|) /
                    ((japaneseBracket k₀) ^ 2 * (japaneseBracket (j - k₀)) ^ (α - 1))) :=
                mul_le_mul_of_nonneg_left hphi (by positivity)
              _ = (c_Φ / h) * Real.exp (-β * |(j - k₀ : ℝ)|) /
                    ((japaneseBracket k₀) ^ 2 * (japaneseBracket (j - k₀)) ^ (α - 1)) := by ring
          · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hW_pos j).le]
            exact div_le_div_of_nonneg_right (hξ_le_M j τ hτ) (hW_pos j).le
        have hv := norm_spatialFourierCoeff_le hV (m - j) τ
        simp only [Int.cast_sub] at hv
        have hexp_tri :
            Real.exp (β * |(m - k₀ : ℝ)|) * Real.exp (-β * |(m - j : ℝ)|) *
              Real.exp (-β * |(j - k₀ : ℝ)|) ≤ 1 := by
          rw [← Real.exp_add, ← Real.exp_add]
          apply Real.exp_le_one_iff.mpr
          have habs : |(m - k₀ : ℝ)| ≤ |(m - j : ℝ)| + |(j - k₀ : ℝ)| := by
            rw [show (m - k₀ : ℝ) = (m - j : ℝ) + (j - k₀ : ℝ) by ring]
            exact abs_add_le _ _
          nlinarith [hV.beta_nonneg]
        have hjb_mono : (japaneseBracket (m - j)) ^ (α - 1) ≤ (japaneseBracket (m - j)) ^ α :=
          pow_le_pow_right₀ (one_le_japaneseBracket _) (by omega)
        have hcphi_div : 0 ≤ c_Φ / h := div_nonneg hc_Φ hh.le
        have h_term1 :
            W m * (c_v * Real.exp (-β * |(m - j : ℝ)|) / (japaneseBracket (m - j)) ^ α) *
              ((c_Φ / h) * Real.exp (-β * |(j - k₀ : ℝ)|) /
                ((japaneseBracket k₀) ^ 2 * (japaneseBracket (j - k₀)) ^ (α - 1))) ≤
            (c_v * (c_Φ / h) / (japaneseBracket k₀) ^ 2) *
              ((japaneseBracket (m - k₀)) ^ (α - 1) /
                ((japaneseBracket (m - j)) ^ (α - 1) * (japaneseBracket (j - k₀)) ^ (α - 1))) := by
          calc
            W m * (c_v * Real.exp (-β * |(m - j : ℝ)|) / (japaneseBracket (m - j)) ^ α) *
                ((c_Φ / h) * Real.exp (-β * |(j - k₀ : ℝ)|) /
                  ((japaneseBracket k₀) ^ 2 * (japaneseBracket (j - k₀)) ^ (α - 1)))
              ≤ ((japaneseBracket (m - k₀)) ^ (α - 1) * Real.exp (β * |(m - k₀ : ℝ)|)) *
                  (c_v * Real.exp (-β * |(m - j : ℝ)|) / (japaneseBracket (m - j)) ^ α) *
                  ((c_Φ / h) * Real.exp (-β * |(j - k₀ : ℝ)|) /
                    ((japaneseBracket k₀) ^ 2 * (japaneseBracket (j - k₀)) ^ (α - 1))) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (hW_le_wt m)
                    (div_nonneg (mul_nonneg hcv (Real.exp_pos _).le)
                      (japaneseBracket_pow_pos _ α).le))
                  (div_nonneg (mul_nonneg hcphi_div (Real.exp_pos _).le)
                    (mul_nonneg (japaneseBracket_pow_pos _ 2).le
                      (japaneseBracket_pow_pos _ _).le))
            _ = (c_v * (c_Φ / h) / (japaneseBracket k₀) ^ 2) *
                  ((japaneseBracket (m - k₀)) ^ (α - 1) /
                    ((japaneseBracket (m - j)) ^ α * (japaneseBracket (j - k₀)) ^ (α - 1))) *
                  (Real.exp (β * |(m - k₀ : ℝ)|) * Real.exp (-β * |(m - j : ℝ)|) *
                    Real.exp (-β * |(j - k₀ : ℝ)|)) := by ring
            _ ≤ (c_v * (c_Φ / h) / (japaneseBracket k₀) ^ 2) *
                  ((japaneseBracket (m - k₀)) ^ (α - 1) /
                    ((japaneseBracket (m - j)) ^ (α - 1) *
                      (japaneseBracket (j - k₀)) ^ (α - 1))) * 1 := by
                refine mul_le_mul ?_ hexp_tri (by positivity)
                  (mul_nonneg (div_nonneg (mul_nonneg hcv hcphi_div)
                    (japaneseBracket_pow_pos _ 2).le)
                    (div_nonneg (japaneseBracket_pow_pos _ _).le
                      (mul_nonneg (japaneseBracket_pow_pos _ _).le
                        (japaneseBracket_pow_pos _ _).le)))
                refine mul_le_mul_of_nonneg_left ?_
                  (div_nonneg (mul_nonneg hcv hcphi_div) (japaneseBracket_pow_pos _ 2).le)
                exact div_le_div_of_nonneg_left (japaneseBracket_pow_pos _ _).le
                  (mul_pos (japaneseBracket_pow_pos _ _) (japaneseBracket_pow_pos _ _))
                  (mul_le_mul_of_nonneg_right hjb_mono (japaneseBracket_pow_pos _ _).le)
            _ = (c_v * (c_Φ / h) / (japaneseBracket k₀) ^ 2) *
                  ((japaneseBracket (m - k₀)) ^ (α - 1) /
                    ((japaneseBracket (m - j)) ^ (α - 1) *
                      (japaneseBracket (j - k₀)) ^ (α - 1))) := by ring
        have h_weight_ratio :
            W m * Real.exp (-β * |(m - j : ℝ)|) / (W j * (japaneseBracket (m - j)) ^ α) ≤
              (japaneseBracket (m - k₀)) ^ (α - 1) /
                ((japaneseBracket (m - j)) ^ (α - 1) * (japaneseBracket (j - k₀)) ^ (α - 1)) +
              1 / (japaneseBracket (m - j)) ^ (α - 1) := by
          by_cases hR_le : (japaneseBracket (j - k₀)) ^ (α - 1) * Real.exp (β * |(j - k₀ : ℝ)|) ≤ R
          · have hWj_eq : W j = (japaneseBracket (j - k₀)) ^ (α - 1) *
                Real.exp (β * |(j - k₀ : ℝ)|) := min_eq_left hR_le
            have h1 : W m * Real.exp (-β * |(m - j : ℝ)|) / (W j * (japaneseBracket (m - j)) ^ α) ≤
                (japaneseBracket (m - k₀)) ^ (α - 1) /
                  ((japaneseBracket (m - j)) ^ (α - 1) * (japaneseBracket (j - k₀)) ^ (α - 1)) := by
              rw [hWj_eq]
              calc
                W m * Real.exp (-β * |(m - j : ℝ)|) /
                    ((japaneseBracket (j - k₀)) ^ (α - 1) * Real.exp (β * |(j - k₀ : ℝ)|) *
                      (japaneseBracket (m - j)) ^ α)
                  ≤ ((japaneseBracket (m - k₀)) ^ (α - 1) * Real.exp (β * |(m - k₀ : ℝ)|)) *
                      Real.exp (-β * |(m - j : ℝ)|) /
                      ((japaneseBracket (j - k₀)) ^ (α - 1) * Real.exp (β * |(j - k₀ : ℝ)|) *
                        (japaneseBracket (m - j)) ^ α) :=
                    div_le_div_of_nonneg_right
                      (mul_le_mul_of_nonneg_right (hW_le_wt m) (Real.exp_pos _).le)
                      (mul_nonneg (mul_nonneg (japaneseBracket_pow_pos _ _).le
                        (Real.exp_pos _).le) (japaneseBracket_pow_pos _ _).le)
                _ = ((japaneseBracket (m - k₀)) ^ (α - 1) /
                      ((japaneseBracket (m - j)) ^ α * (japaneseBracket (j - k₀)) ^ (α - 1))) *
                      (Real.exp (β * |(m - k₀ : ℝ)|) * Real.exp (-β * |(m - j : ℝ)|) *
                        (Real.exp (β * |(j - k₀ : ℝ)|))⁻¹) := by ring
                _ ≤ ((japaneseBracket (m - k₀)) ^ (α - 1) /
                      ((japaneseBracket (m - j)) ^ (α - 1) *
                        (japaneseBracket (j - k₀)) ^ (α - 1))) * 1 := by
                    rw [← Real.exp_neg, ← neg_mul]
                    refine mul_le_mul ?_ hexp_tri (by positivity)
                      (div_nonneg (japaneseBracket_pow_pos _ _).le
                        (mul_nonneg (japaneseBracket_pow_pos _ _).le
                          (japaneseBracket_pow_pos _ _).le))
                    exact div_le_div_of_nonneg_left (japaneseBracket_pow_pos _ _).le
                      (mul_pos (japaneseBracket_pow_pos _ _) (japaneseBracket_pow_pos _ _))
                      (mul_le_mul_of_nonneg_right hjb_mono (japaneseBracket_pow_pos _ _).le)
                _ = _ := by ring
            exact h1.trans (le_add_of_nonneg_right
              (div_nonneg zero_le_one (japaneseBracket_pow_pos _ _).le))
          · push Not at hR_le
            have hWj_eq : W j = R := min_eq_right hR_le.le
            have hexp_le1 : Real.exp (-β * |(m - j : ℝ)|) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [hV.beta_nonneg, abs_nonneg (m - j : ℝ)])
            have h2 : W m * Real.exp (-β * |(m - j : ℝ)|) / (W j * (japaneseBracket (m - j)) ^ α) ≤
                1 / (japaneseBracket (m - j)) ^ (α - 1) := by
              rw [hWj_eq]
              calc
                W m * Real.exp (-β * |(m - j : ℝ)|) / (R * (japaneseBracket (m - j)) ^ α)
                  ≤ (R * 1) / (R * (japaneseBracket (m - j)) ^ (α - 1)) :=
                    div_le_div₀ (by positivity)
                      (mul_le_mul (hW_le_R m) hexp_le1 (Real.exp_pos _).le
                        (le_trans zero_le_one hR1))
                      (mul_pos (lt_of_lt_of_le zero_lt_one hR1) (japaneseBracket_pow_pos _ _))
                      (mul_le_mul_of_nonneg_left hjb_mono (le_trans zero_le_one hR1))
                _ = 1 / (japaneseBracket (m - j)) ^ (α - 1) := by
                    have hRne : R ≠ 0 := (lt_of_lt_of_le zero_lt_one hR1).ne'
                    field_simp [hRne]
            exact h2.trans (le_add_of_nonneg_left
              (div_nonneg (japaneseBracket_pow_pos _ _).le
                (mul_nonneg (japaneseBracket_pow_pos _ _).le
                  (japaneseBracket_pow_pos _ _).le)))
        calc
          W m * (‖spatialFourierCoeff V (m - j) τ‖ * ‖interactionError V hV hα2 h k₀ τ j‖)
            ≤ W m * ((c_v * Real.exp (-β * |(m - j : ℝ)|) / (japaneseBracket (m - j)) ^ α) *
                ((c_Φ / h) * Real.exp (-β * |(j - k₀ : ℝ)|) /
                  ((japaneseBracket k₀) ^ 2 * (japaneseBracket (j - k₀)) ^ (α - 1)) +
                (M * Real.exp (L * |τ|)) / W j)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hv hnorm_err (norm_nonneg _)
                  (div_nonneg (mul_nonneg hcv (Real.exp_pos _).le)
                    (japaneseBracket_pow_pos _ α).le))
                (hW_pos m).le
          _ = W m * (c_v * Real.exp (-β * |(m - j : ℝ)|) / (japaneseBracket (m - j)) ^ α) *
                ((c_Φ / h) * Real.exp (-β * |(j - k₀ : ℝ)|) /
                  ((japaneseBracket k₀) ^ 2 * (japaneseBracket (j - k₀)) ^ (α - 1))) +
              (c_v * M * Real.exp (L * |τ|)) *
                (W m * Real.exp (-β * |(m - j : ℝ)|) / (W j * (japaneseBracket (m - j)) ^ α)) := by
              ring
          _ ≤ (c_v * (c_Φ / h) / (japaneseBracket k₀) ^ 2) *
                ((japaneseBracket (m - k₀)) ^ (α - 1) /
                  ((japaneseBracket (m - j)) ^ (α - 1) * (japaneseBracket (j - k₀)) ^ (α - 1))) +
              (c_v * M * Real.exp (L * |τ|)) *
                ((japaneseBracket (m - k₀)) ^ (α - 1) /
                  ((japaneseBracket (m - j)) ^ (α - 1) * (japaneseBracket (j - k₀)) ^ (α - 1)) +
                1 / (japaneseBracket (m - j)) ^ (α - 1)) :=
              add_le_add h_term1 (mul_le_mul_of_nonneg_left h_weight_ratio (by positivity))
      rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_I, Complex.norm_real,
        Real.norm_of_nonneg hh.le, one_mul]
      have htsum_norm := norm_tsum_le_tsum_norm
        (summable_interaction_exp_mul_error hV hα2 hh k₀ m τ).norm
      have h2a_sum : Summable (fun j : ℤ ↦ (japaneseBracket (m - k₀)) ^ (α - 1) /
          ((japaneseBracket (m - j)) ^ (α - 1) * (japaneseBracket (j - k₀)) ^ (α - 1))) :=
        (hconv_base.mul_left ((japaneseBracket (m - k₀)) ^ (α - 1))).congr fun j ↦ by ring
      have hmaj_sum : Summable (fun j : ℤ ↦
          (c_v * (c_Φ / h) / (japaneseBracket k₀) ^ 2) *
            ((japaneseBracket (m - k₀)) ^ (α - 1) /
              ((japaneseBracket (m - j)) ^ (α - 1) * (japaneseBracket (j - k₀)) ^ (α - 1))) +
          (c_v * M * Real.exp (L * |τ|)) *
            ((japaneseBracket (m - k₀)) ^ (α - 1) /
              ((japaneseBracket (m - j)) ^ (α - 1) * (japaneseBracket (j - k₀)) ^ (α - 1)) +
            1 / (japaneseBracket (m - j)) ^ (α - 1))) :=
        (h2a_sum.mul_left _).add ((h2a_sum.add hinv_base).mul_left _)
      have htsum_le := ((summable_interaction_exp_mul_error hV hα2 hh k₀ m τ).norm.tsum_le_tsum
        (fun j ↦ by
          have h1 := h_pt j
          have hWne : W m ≠ 0 := (hW_pos m).ne'
          rw [le_div_iff₀' (hW_pos m)]
          exact h1.trans_eq (by field_simp [hWne]))
        (hmaj_sum.div_const (W m)))
      have hsum_eval :
          (∑' j : ℤ,
            ((c_v * (c_Φ / h) / (japaneseBracket k₀) ^ 2) *
              ((japaneseBracket (m - k₀)) ^ (α - 1) /
                ((japaneseBracket (m - j)) ^ (α - 1) * (japaneseBracket (j - k₀)) ^ (α - 1))) +
            (c_v * M * Real.exp (L * |τ|)) *
              ((japaneseBracket (m - k₀)) ^ (α - 1) /
                ((japaneseBracket (m - j)) ^ (α - 1) * (japaneseBracket (j - k₀)) ^ (α - 1)) +
              1 / (japaneseBracket (m - j)) ^ (α - 1)))) ≤
            (c_v * (c_Φ / h) / (japaneseBracket k₀) ^ 2) * c_α1 +
            (c_v * M * Real.exp (L * |τ|)) * (2 * c_α1) := by
        have h1_sum := h2a_sum.mul_left (c_v * (c_Φ / h) / (japaneseBracket k₀) ^ 2)
        rw [h1_sum.tsum_add ((h2a_sum.add hinv_base).mul_left _), tsum_mul_left, tsum_mul_left,
          h2a_sum.tsum_add hinv_base]
        have h2a_eq : (∑' j : ℤ, (japaneseBracket (m - k₀)) ^ (α - 1) /
            ((japaneseBracket (m - j)) ^ (α - 1) * (japaneseBracket (j - k₀)) ^ (α - 1))) ≤
            c_α1 := by
          have heq : (∑' j : ℤ, (japaneseBracket (m - k₀)) ^ (α - 1) /
              ((japaneseBracket (m - j)) ^ (α - 1) * (japaneseBracket (j - k₀)) ^ (α - 1))) =
              (japaneseBracket (m - k₀)) ^ (α - 1) * ∑' j : ℤ,
                1 / ((japaneseBracket (m - j)) ^ (α - 1) *
                  (japaneseBracket (j - k₀)) ^ (α - 1)) := by
            rw [← tsum_mul_left]; refine tsum_congr fun j ↦ by ring
          rw [heq]
          refine (mul_le_mul_of_nonneg_left hconv_le (japaneseBracket_pow_pos _ _).le).trans_eq ?_
          have hne : (japaneseBracket (m - k₀)) ^ (α - 1) ≠ 0 := (japaneseBracket_pow_pos _ _).ne'
          field_simp [hne]
        have hcphi_div : 0 ≤ c_Φ / h := div_nonneg hc_Φ hh.le
        refine add_le_add (mul_le_mul_of_nonneg_left h2a_eq
          (div_nonneg (mul_nonneg hcv hcphi_div) (japaneseBracket_pow_pos _ 2).le)) ?_
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h1_bound :
          (c_v * (c_Φ / h) / (japaneseBracket k₀) ^ 2) * c_α1 ≤
          c_v * c_Φ * c_α1 / (h * (japaneseBracket k₀) ^ 2) := by
        ring_nf; exact le_rfl
      have h2_bound :
          (c_v * M * Real.exp (L * |τ|)) * (2 * c_α1) ≤ h * (L * M * Real.exp (L * |τ|)) := by
        have hcoeff_le : c_v * (2 * c_α1) ≤ L * h := by
          dsimp only [L]
          field_simp [hh.ne']
          linarith
        calc
          (c_v * M * Real.exp (L * |τ|)) * (2 * c_α1)
            = (c_v * (2 * c_α1)) * (M * Real.exp (L * |τ|)) := by ring
          _ ≤ (L * h) * (M * Real.exp (L * |τ|)) :=
              mul_le_mul_of_nonneg_right hcoeff_le (mul_nonneg hM0 (Real.exp_pos _).le)
          _ = h * (L * M * Real.exp (L * |τ|)) := by ring
      have hsum_all :
          W m * ‖∑' j : ℤ,
            Complex.exp (((τ : ℂ) * ((j : ℂ) ^ 2 - (m : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) *
              spatialFourierCoeff V (m - j) τ * interactionError V hV hα2 h k₀ τ j‖ ≤
          c_v * c_Φ * c_α1 / (h * (japaneseBracket k₀) ^ 2) +
            h * (L * M * Real.exp (L * |τ|)) := by
        have hWne : W m ≠ 0 := (hW_pos m).ne'
        have htsum_le' :
            (∑' j : ℤ,
              ‖Complex.exp (((τ : ℂ) * ((j : ℂ) ^ 2 - (m : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) *
                spatialFourierCoeff V (m - j) τ * interactionError V hV hα2 h k₀ τ j‖) ≤
            (∑' j : ℤ,
              ((c_v * (c_Φ / h) / (japaneseBracket k₀) ^ 2) *
                ((japaneseBracket (m - k₀)) ^ (α - 1) /
                  ((japaneseBracket (m - j)) ^ (α - 1) * (japaneseBracket (j - k₀)) ^ (α - 1))) +
              (c_v * M * Real.exp (L * |τ|)) *
                ((japaneseBracket (m - k₀)) ^ (α - 1) /
                  ((japaneseBracket (m - j)) ^ (α - 1) * (japaneseBracket (j - k₀)) ^ (α - 1)) +
                1 / (japaneseBracket (m - j)) ^ (α - 1)))) / W m :=
          htsum_le.trans_eq tsum_div_const
        have htsum_bound :
            W m * ∑' j : ℤ,
              ‖Complex.exp (((τ : ℂ) * ((j : ℂ) ^ 2 - (m : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) *
                spatialFourierCoeff V (m - j) τ * interactionError V hV hα2 h k₀ τ j‖ ≤
            c_v * c_Φ * c_α1 / (h * (japaneseBracket k₀) ^ 2) +
              h * (L * M * Real.exp (L * |τ|)) := by
          calc
            W m * ∑' j : ℤ,
                ‖Complex.exp (((τ : ℂ) * ((j : ℂ) ^ 2 - (m : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) *
                  spatialFourierCoeff V (m - j) τ * interactionError V hV hα2 h k₀ τ j‖
              ≤ W m * ((∑' j : ℤ,
                  ((c_v * (c_Φ / h) / (japaneseBracket k₀) ^ 2) *
                    ((japaneseBracket (m - k₀)) ^ (α - 1) /
                      ((japaneseBracket (m - j)) ^ (α - 1) *
                        (japaneseBracket (j - k₀)) ^ (α - 1))) +
                  (c_v * M * Real.exp (L * |τ|)) *
                    ((japaneseBracket (m - k₀)) ^ (α - 1) /
                      ((japaneseBracket (m - j)) ^ (α - 1) *
                        (japaneseBracket (j - k₀)) ^ (α - 1)) +
                    1 / (japaneseBracket (m - j)) ^ (α - 1)))) / W m) :=
                mul_le_mul_of_nonneg_left htsum_le' (hW_pos m).le
            _ = ∑' j : ℤ,
                  ((c_v * (c_Φ / h) / (japaneseBracket k₀) ^ 2) *
                    ((japaneseBracket (m - k₀)) ^ (α - 1) /
                      ((japaneseBracket (m - j)) ^ (α - 1) *
                        (japaneseBracket (j - k₀)) ^ (α - 1))) +
                  (c_v * M * Real.exp (L * |τ|)) *
                    ((japaneseBracket (m - k₀)) ^ (α - 1) /
                      ((japaneseBracket (m - j)) ^ (α - 1) *
                        (japaneseBracket (j - k₀)) ^ (α - 1)) +
                    1 / (japaneseBracket (m - j)) ^ (α - 1))) := by
                field_simp [hWne]
            _ ≤ (c_v * (c_Φ / h) / (japaneseBracket k₀) ^ 2) * c_α1 +
                (c_v * M * Real.exp (L * |τ|)) * (2 * c_α1) := hsum_eval
            _ ≤ c_v * c_Φ * c_α1 / (h * (japaneseBracket k₀) ^ 2) +
                h * (L * M * Real.exp (L * |τ|)) := add_le_add h1_bound h2_bound
        exact (mul_le_mul_of_nonneg_left htsum_norm (hW_pos m).le).trans htsum_bound
      exact (by
        calc
          W m * (1 / h * ‖∑' j : ℤ,
              Complex.exp (((τ : ℂ) * ((j : ℂ) ^ 2 - (m : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) *
                spatialFourierCoeff V (m - j) τ * interactionError V hV hα2 h k₀ τ j‖)
            = (1 / h) * (W m * ‖∑' j : ℤ,
                Complex.exp (((τ : ℂ) * ((j : ℂ) ^ 2 - (m : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) *
                  spatialFourierCoeff V (m - j) τ * interactionError V hV hα2 h k₀ τ j‖) := by ring
          _ ≤ (1 / h) * (c_v * c_Φ * c_α1 / (h * (japaneseBracket k₀) ^ 2) +
                h * (L * M * Real.exp (L * |τ|))) :=
              mul_le_mul_of_nonneg_left hsum_all (by positivity)
          _ = c_v * c_Φ * c_α1 / (h * h * (japaneseBracket k₀) ^ 2) +
                L * M * Real.exp (L * |τ|) := by
              field_simp [hh.ne']
          _ = c_v * c_Φ * c_α1 / (h ^ 2 * (japaneseBracket k₀) ^ 2) +
                L * M * Real.exp (L * |τ|) := by ring)
    let A : ℝ := c_Φ / (h * (japaneseBracket k₀) ^ 2)
    have hA0 : 0 ≤ A := by dsimp only [A]; positivity
    have hLA : c_v * c_Φ * c_α1 / (h ^ 2 * (japaneseBracket k₀) ^ 2) ≤ L * A := by
      have h1 : c_v * c_α1 / h ≤ L := by
        dsimp only [L]
        have hpos : 0 ≤ c_v * c_α1 / h := by positivity
        have h2eq : 2 * c_v * c_α1 / h = 2 * (c_v * c_α1 / h) := by ring
        linarith
      calc
        c_v * c_Φ * c_α1 / (h ^ 2 * (japaneseBracket k₀) ^ 2)
          = (c_v * c_α1 / h) * A := by dsimp only [A]; ring
        _ ≤ L * A := mul_le_mul_of_nonneg_right h1 hA0
    have hG_cont : Continuous (fun τ : ℝ ↦
        W m * ‖(1 / (Complex.I * (h : ℂ))) *
          ∑' j : ℤ,
            Complex.exp (((τ : ℂ) * ((j : ℂ) ^ 2 - (m : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) *
              spatialFourierCoeff V (m - j) τ * interactionError V hV hα2 h k₀ τ j‖) :=
      continuous_const.mul (continuous_interactionError_rhs hV hmean hα2 hh k₀ m).norm
    have hint_eq : ξ m u = (W m : ℂ) * ∫ τ in (0 : ℝ)..u,
        (1 / (Complex.I * (h : ℂ))) *
          ∑' j : ℤ,
            Complex.exp (((τ : ℂ) * ((j : ℂ) ^ 2 - (m : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) *
              spatialFourierCoeff V (m - j) τ * interactionError V hV hα2 h k₀ τ j := by
      dsimp only [ξ]
      rw [interactionError_sub_forcing_eq_integral hV hmean hα2 hh k₀ m u]
    have hξ_int : ‖ξ m u‖ ≤ |∫ τ in (0 : ℝ)..u,
        W m * ‖(1 / (Complex.I * (h : ℂ))) *
          ∑' j : ℤ,
            Complex.exp (((τ : ℂ) * ((j : ℂ) ^ 2 - (m : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) *
              spatialFourierCoeff V (m - j) τ * interactionError V hV hα2 h k₀ τ j‖| := by
      rw [hint_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW_pos m).le]
      have h1 := intervalIntegral.norm_integral_le_abs_integral_norm
        (a := (0 : ℝ)) (b := u) (μ := volume)
        (f := fun τ : ℝ ↦ (1 / (Complex.I * (h : ℂ))) *
          ∑' j : ℤ,
            Complex.exp (((τ : ℂ) * ((j : ℂ) ^ 2 - (m : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) *
              spatialFourierCoeff V (m - j) τ * interactionError V hV hα2 h k₀ τ j)
      have h2 : W m * |∫ τ in (0 : ℝ)..u,
          ‖(1 / (Complex.I * (h : ℂ))) *
            ∑' j : ℤ,
              Complex.exp (((τ : ℂ) * ((j : ℂ) ^ 2 - (m : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) *
                spatialFourierCoeff V (m - j) τ * interactionError V hV hα2 h k₀ τ j‖| =
          |∫ τ in (0 : ℝ)..u,
            W m * ‖(1 / (Complex.I * (h : ℂ))) *
              ∑' j : ℤ,
                Complex.exp (((τ : ℂ) * ((j : ℂ) ^ 2 - (m : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) *
                  spatialFourierCoeff V (m - j) τ *
                    interactionError V hV hα2 h k₀ τ j‖| := by
        nth_rw 1 [← abs_of_pos (hW_pos m)]
        rw [← abs_mul, ← smul_eq_mul (W m), ← intervalIntegral.integral_smul]
        simp_rw [smul_eq_mul]
      exact (mul_le_mul_of_nonneg_left h1 (hW_pos m).le).trans_eq h2
    have h_abs_int : |∫ τ in (0 : ℝ)..u,
        W m * ‖(1 / (Complex.I * (h : ℂ))) *
          ∑' j : ℤ,
            Complex.exp (((τ : ℂ) * ((j : ℂ) ^ 2 - (m : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) *
              spatialFourierCoeff V (m - j) τ * interactionError V hV hα2 h k₀ τ j‖| ≤
        A * (L * |u|) + M * (Real.exp (L * |u|) - 1) := by
      rcases le_total 0 u with hu0 | hu0
      · have habs_u : |u| = u := abs_of_nonneg hu0
        have h_prim : ∀ τ ∈ [[0, u]],
            HasDerivAt (fun σ : ℝ ↦ L * A * σ + M * Real.exp (L * σ))
              (L * A + L * M * Real.exp (L * τ)) τ := fun τ _ ↦ by
          have hd1 : HasDerivAt (fun σ : ℝ ↦ L * A * σ) (L * A) τ := by
            simpa using (hasDerivAt_id τ).const_mul (L * A)
          have hd2 : HasDerivAt (fun σ : ℝ ↦ M * Real.exp (L * σ))
              (L * M * Real.exp (L * τ)) τ := by
            have hlin : HasDerivAt (fun σ : ℝ ↦ L * σ) L τ := by
              simpa using (hasDerivAt_id τ).const_mul L
            exact (((Real.hasDerivAt_exp (L * τ)).comp τ hlin).const_mul M).congr_deriv (by ring)
          exact hd1.add hd2
        have h_cont_rhs : Continuous (fun τ : ℝ ↦ L * A + L * M * Real.exp (L * τ)) :=
          continuous_const.add (continuous_const.mul (continuous_const.mul continuous_id).rexp)
        have h_eval : (∫ τ in (0 : ℝ)..u, (L * A + L * M * Real.exp (L * τ))) =
            A * (L * |u|) + M * (Real.exp (L * |u|) - 1) := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_prim
            (h_cont_rhs.intervalIntegrable 0 u (μ := volume)), habs_u]
          simp only [mul_zero, Real.exp_zero, mul_one]
          ring
        have h_mono : (∫ τ in (0 : ℝ)..u,
            W m * ‖(1 / (Complex.I * (h : ℂ))) *
              ∑' j : ℤ,
                Complex.exp (((τ : ℂ) * ((j : ℂ) ^ 2 - (m : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) *
                  spatialFourierCoeff V (m - j) τ * interactionError V hV hα2 h k₀ τ j‖) ≤
            ∫ τ in (0 : ℝ)..u, (L * A + L * M * Real.exp (L * τ)) := by
          refine intervalIntegral.integral_mono_on hu0
            (hG_cont.intervalIntegrable 0 u (μ := volume))
            (h_cont_rhs.intervalIntegrable 0 u (μ := volume)) fun τ hτ ↦ ?_
          have hτ0 : 0 ≤ τ := hτ.1
          have hτ_le : |τ| ≤ t₀ := by rw [abs_of_nonneg hτ0]; linarith [hτ.2, habs_u]
          have h1 := h_integrand τ hτ_le
          rw [abs_of_nonneg hτ0] at h1
          linarith
        have h_nn : 0 ≤ ∫ τ in (0 : ℝ)..u,
            W m * ‖(1 / (Complex.I * (h : ℂ))) *
              ∑' j : ℤ,
                Complex.exp (((τ : ℂ) * ((j : ℂ) ^ 2 - (m : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) *
                  spatialFourierCoeff V (m - j) τ * interactionError V hV hα2 h k₀ τ j‖ :=
          intervalIntegral.integral_nonneg hu0 fun τ _ ↦ mul_nonneg (hW_pos m).le (norm_nonneg _)
        rw [abs_of_nonneg h_nn]
        exact h_mono.trans_eq h_eval
      · have habs_u : |u| = -u := abs_of_nonpos hu0
        have h_prim : ∀ τ ∈ [[u, 0]],
            HasDerivAt (fun σ : ℝ ↦ L * A * σ - M * Real.exp (-L * σ))
              (L * A + L * M * Real.exp (-L * τ)) τ := fun τ _ ↦ by
          have hd1 : HasDerivAt (fun σ : ℝ ↦ L * A * σ) (L * A) τ := by
            simpa using (hasDerivAt_id τ).const_mul (L * A)
          have hd2 : HasDerivAt (fun σ : ℝ ↦ M * Real.exp (-L * σ))
              (-(L * M * Real.exp (-L * τ))) τ := by
            have hlin : HasDerivAt (fun σ : ℝ ↦ -L * σ) (-L) τ := by
              simpa using (hasDerivAt_id τ).const_mul (-L)
            exact (((Real.hasDerivAt_exp (-L * τ)).comp τ hlin).const_mul M).congr_deriv (by ring)
          convert hd1.sub hd2 using 1
          ring
        have h_cont_rhs : Continuous (fun τ : ℝ ↦ L * A + L * M * Real.exp (-L * τ)) :=
          continuous_const.add (continuous_const.mul (continuous_const.mul continuous_id).rexp)
        have h_eval : (∫ τ in u..(0 : ℝ), (L * A + L * M * Real.exp (-L * τ))) =
            A * (L * |u|) + M * (Real.exp (L * |u|) - 1) := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_prim
            (h_cont_rhs.intervalIntegrable u 0 (μ := volume)), habs_u]
          simp only [mul_zero, Real.exp_zero, mul_one]
          ring
        have h_mono : (∫ τ in u..(0 : ℝ),
            W m * ‖(1 / (Complex.I * (h : ℂ))) *
              ∑' j : ℤ,
                Complex.exp (((τ : ℂ) * ((j : ℂ) ^ 2 - (m : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) *
                  spatialFourierCoeff V (m - j) τ * interactionError V hV hα2 h k₀ τ j‖) ≤
            ∫ τ in u..(0 : ℝ), (L * A + L * M * Real.exp (-L * τ)) := by
          refine intervalIntegral.integral_mono_on hu0
            (hG_cont.intervalIntegrable u 0 (μ := volume))
            (h_cont_rhs.intervalIntegrable u 0 (μ := volume)) fun τ hτ ↦ ?_
          have hτ0 : τ ≤ 0 := hτ.2
          have hτ_le : |τ| ≤ t₀ := by rw [abs_of_nonpos hτ0]; linarith [hτ.1, habs_u]
          have h1 := h_integrand τ hτ_le
          rw [abs_of_nonpos hτ0, mul_neg, ← neg_mul] at h1
          linarith
        have h_nn : 0 ≤ ∫ τ in u..(0 : ℝ),
            W m * ‖(1 / (Complex.I * (h : ℂ))) *
              ∑' j : ℤ,
                Complex.exp (((τ : ℂ) * ((j : ℂ) ^ 2 - (m : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) *
                  spatialFourierCoeff V (m - j) τ * interactionError V hV hα2 h k₀ τ j‖ :=
          intervalIntegral.integral_nonneg hu0 fun τ _ ↦ mul_nonneg (hW_pos m).le (norm_nonneg _)
        rw [intervalIntegral.integral_symm, abs_neg, abs_of_nonneg h_nn]
        exact h_mono.trans_eq h_eval
    have h_exp_prod : Real.exp (-L * |u|) * Real.exp (L * |u|) = 1 := by
      rw [← Real.exp_add]; simp
    have h_x_exp : (L * |u|) * Real.exp (-L * |u|) ≤ 1 - Real.exp (-L * |u|) := by
      have h1 := Real.add_one_le_exp (L * |u|)
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-L * |u|)).le
      rw [add_mul, one_mul, mul_comm (Real.exp (L * |u|)) (Real.exp (-L * |u|)), h_exp_prod] at h2
      linarith
    have h_exp_mono : 1 - Real.exp (-L * |u|) ≤ 1 - Real.exp (-L * t₀) := by
      have h1 : Real.exp (-L * t₀) ≤ Real.exp (-L * |u|) := by
        refine Real.exp_le_exp.mpr ?_
        have hLu : L * |u| ≤ L * t₀ := mul_le_mul_of_nonneg_left hu hL_pos.le
        linarith
      linarith
    calc
      Real.exp (-L * |u|) * ‖ξ m u‖
        ≤ Real.exp (-L * |u|) * (A * (L * |u|) + M * (Real.exp (L * |u|) - 1)) :=
          mul_le_mul_of_nonneg_left (hξ_int.trans h_abs_int) (Real.exp_pos _).le
      _ = A * ((L * |u|) * Real.exp (-L * |u|)) +
            M * (Real.exp (-L * |u|) * Real.exp (L * |u|) - Real.exp (-L * |u|)) := by ring
      _ = A * ((L * |u|) * Real.exp (-L * |u|)) + M * (1 - Real.exp (-L * |u|)) := by
          rw [h_exp_prod]
      _ ≤ A * (1 - Real.exp (-L * t₀)) + M * (1 - Real.exp (-L * t₀)) :=
          add_le_add (mul_le_mul_of_nonneg_left (h_x_exp.trans h_exp_mono) hA0)
            (mul_le_mul_of_nonneg_left h_exp_mono hM0)
      _ = (A + M) * (1 - Real.exp (-L * t₀)) := by ring
  let A : ℝ := c_Φ / (h * (japaneseBracket k₀) ^ 2)
  have hA0 : 0 ≤ A := by dsimp only [A]; positivity
  have : Nonempty Dom := ⟨⟨(0, 0), by simpa using ht₀⟩⟩
  have hM_le_sup : M ≤ (A + M) * (1 - Real.exp (-L * t₀)) :=
    ciSup_le fun p ↦ hgronwall p.1.1 p.1.2 p.2
  have hM_le_A : M ≤ A * Real.exp (L * t₀) := by
    have h1 : M * Real.exp (-L * t₀) ≤ A := by
      have h_one_sub : 1 - Real.exp (-L * t₀) ≤ 1 := by linarith [Real.exp_pos (-L * t₀)]
      have h2 : M * Real.exp (-L * t₀) ≤ A * (1 - Real.exp (-L * t₀)) := by linarith
      exact h2.trans (mul_le_of_le_one_right hA0 h_one_sub)
    have h_prod : Real.exp (-L * t₀) * Real.exp (L * t₀) = 1 := by
      rw [← Real.exp_add]; simp
    calc
      M = (M * Real.exp (-L * t₀)) * Real.exp (L * t₀) := by rw [mul_assoc, h_prod, mul_one]
      _ ≤ A * Real.exp (L * t₀) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have hWk_eq : W k = R := min_self R
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hR_ne : R ≠ 0 := hR_pos.ne'
  have h_err_sub :
      ‖interactionError V hV hα2 h k₀ t k -
          (1 / (Complex.I * (h : ℂ))) * phiForcing V h k₀ k t‖ ≤
        ((c_Φ / h) * Real.exp (2 * L * t₀)) * Real.exp (-β * |(k - k₀ : ℝ)|) /
          ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) := by
    have h1 := hξ_le_M k t ht
    rw [hξ_norm, hWk_eq] at h1
    have h_exp_t : Real.exp (L * |t|) ≤ Real.exp (L * t₀) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hL_pos.le)
    have h2 : R * ‖interactionError V hV hα2 h k₀ t k -
        (1 / (Complex.I * (h : ℂ))) * phiForcing V h k₀ k t‖ ≤
        A * Real.exp (2 * L * t₀) := by
      calc
        R * ‖interactionError V hV hα2 h k₀ t k -
            (1 / (Complex.I * (h : ℂ))) * phiForcing V h k₀ k t‖
          ≤ M * Real.exp (L * |t|) := h1
        _ ≤ (A * Real.exp (L * t₀)) * Real.exp (L * t₀) :=
            mul_le_mul hM_le_A h_exp_t (Real.exp_pos _).le (mul_nonneg hA0 (Real.exp_pos _).le)
        _ = A * Real.exp (2 * L * t₀) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have h_div := div_le_div_of_nonneg_right h2 hR_pos.le
    rw [mul_div_cancel_left₀ _ hR_ne] at h_div
    refine h_div.trans_eq ?_
    dsimp only [A, R]
    have h_exp_neg : Real.exp (-β * |(k - k₀ : ℝ)|) = (Real.exp (β * |(k - k₀ : ℝ)|))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have hjb1 : (japaneseBracket k₀) ^ 2 ≠ 0 := (japaneseBracket_pow_pos k₀ 2).ne'
    have hjb2 : (japaneseBracket (k - k₀)) ^ (α - 1) ≠ 0 :=
      (japaneseBracket_pow_pos (k - k₀) (α - 1)).ne'
    have hexp_ne : Real.exp (β * |(k - k₀ : ℝ)|) ≠ 0 := (Real.exp_pos _).ne'
    rw [h_exp_neg]
    field_simp [hh.ne', hjb1, hjb2, hexp_ne]
  have h_phi_term :
      ‖(1 / (Complex.I * (h : ℂ))) * phiForcing V h k₀ k t‖ ≤
        (c_Φ / h) * Real.exp (-β * |(k - k₀ : ℝ)|) /
          ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) := by
    rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg hh.le, one_mul]
    have hphi := norm_phiForcing_le hV hmean hα2 hγ hh k₀ k ht₀ ht
    calc
      1 / h * ‖phiForcing V h k₀ k t‖ ≤
          1 / h * (c_Φ * Real.exp (-β * |(k - k₀ : ℝ)|) /
            ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1))) :=
        mul_le_mul_of_nonneg_left hphi (by positivity)
      _ = (c_Φ / h) * Real.exp (-β * |(k - k₀ : ℝ)|) /
            ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) := by ring
  rw [norm_propagatorColumn_sub_firstApproxMode_eq V hV hα2 hh k₀ t k]
  calc
    ‖interactionError V hV hα2 h k₀ t k‖
      = ‖(interactionError V hV hα2 h k₀ t k -
            (1 / (Complex.I * (h : ℂ))) * phiForcing V h k₀ k t) +
          (1 / (Complex.I * (h : ℂ))) * phiForcing V h k₀ k t‖ := by ring_nf
    _ ≤ ‖interactionError V hV hα2 h k₀ t k -
            (1 / (Complex.I * (h : ℂ))) * phiForcing V h k₀ k t‖ +
          ‖(1 / (Complex.I * (h : ℂ))) * phiForcing V h k₀ k t‖ := norm_add_le _ _
    _ ≤ ((c_Φ / h) * Real.exp (2 * L * t₀)) * Real.exp (-β * |(k - k₀ : ℝ)|) /
          ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) +
        (c_Φ / h) * Real.exp (-β * |(k - k₀ : ℝ)|) /
          ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) :=
        add_le_add h_err_sub h_phi_term
    _ = propApproxConst c_v h α t₀ * Real.exp (-β * |(k - k₀ : ℝ)|) /
          ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) := by
        dsimp only [propApproxConst]; ring

end Papers.arxiv_2404_06999
