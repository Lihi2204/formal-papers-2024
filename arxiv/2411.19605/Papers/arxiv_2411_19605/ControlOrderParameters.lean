module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourab Kumar Sar, Md Sayeed Anwar, Martin
   Moriamé, Dibakar Ghosh, Timoteo Carletti, "A strategy to control synchronized dynamics in
   swarmalator systems", arXiv:2411.19605 (v1), https://arxiv.org/abs/2411.19605v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19605.HamiltonianControl

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Local Order Parameters and Control Term Reformulation

This module formalizes the local frequency-weighted order parameters and the order-parameter
reformulation of the phase control term (`CarlettiEtAl.tex:185-201`, `\eqref{ctrl_term_op}` and
`\eqref{pk}`) from Section 4 of Sar, Anwar, Moriamé, Ghosh, and Carletti (`arXiv:2411.19605v1`).

## Main declarations

- `Papers.arxiv_2411_19605.localMeanFieldPlus`,
  `Papers.arxiv_2411_19605.localMeanFieldMinus`: complex local order parameters
  $\tilde{W}^k_{\pm} = N^{-1}\sum_{j=1}^N (\omega_j - \omega_k)^{-1}
  e^{\mathrm{i}(x_j \pm \theta_j)}$ (`CarlettiEtAl.tex:188`).
- `Papers.arxiv_2411_19605.localOrderParamPlus`,
  `Papers.arxiv_2411_19605.localOrderParamMinus`,
  `Papers.arxiv_2411_19605.localOrderPhasePlus`,
  `Papers.arxiv_2411_19605.localOrderPhaseMinus`: magnitudes $\tilde{S}^k_{\pm}$ and arguments
  $\tilde{\psi}^k_{\pm}$, with polar decompositions `localMeanFieldPlus_eq_polar` and
  `localMeanFieldMinus_eq_polar`.
- `Papers.arxiv_2411_19605.controlFeedbackTerm`: the feedback correction $\mathcal{P}_i$ defined
  in `\eqref{pk}` (`CarlettiEtAl.tex:197-200`).
- `Papers.arxiv_2411_19605.phaseControlTermOrderParam`: the order-parameter expression for
  $\theta_i^C$ in `\eqref{ctrl_term_op}` (`CarlettiEtAl.tex:193-195`).
- `Papers.arxiv_2411_19605.phaseControlTerm_eq_orderParam`: exact algebraic-trigonometric
  equivalence between `\eqref{phase_control_term}` (`phaseControlTerm`) and `\eqref{ctrl_term_op}`
  (`phaseControlTermOrderParam`).
- `Papers.arxiv_2411_19605.kuramotoTorus_controlled_angle_dynamics_orderParam`: direct restatement
  of the exact controlled Hamiltonian flow $\dot{\theta}_i|_{\mathcal{T}^K}$ in terms of the
  global and local order parameters (with sharp prefactor $-K^2/8 = 2 \cdot (-K^2/16)$).

## Source correspondence

- Local order parameters (`CarlettiEtAl.tex:186-190`) → `localMeanFieldPlus`,
  `localMeanFieldMinus`, `localOrderParamPlus`, `localOrderParamMinus`, `localOrderPhasePlus`,
  `localOrderPhaseMinus`
- `\eqref{ctrl_term_op}` (`CarlettiEtAl.tex:193-195`) → `phaseControlTermOrderParam`,
  `phaseControlTerm_eq_orderParam`
- `\eqref{pk}` (`CarlettiEtAl.tex:197-200`) → `controlFeedbackTerm`

## Formalization Notes

Printed `\eqref{phase_control_term}` and `\eqref{ctrl_term_op}` are mutually identical
(`phaseControlTerm_eq_orderParam`), so `\eqref{ctrl_term_op}` inherits the factor-of-$1/2$
discrepancy from `\eqref{phase_control_term}` relative to $\partial_{I_i} f_1|_{\mathcal{T}^K}$
(sharp order-parameter coefficient $-K^2/8$ instead of $-K^2/16$, see
`kuramotoTorus_controlled_angle_dynamics_orderParam`).
-/

public section

namespace Papers.arxiv_2411_19605

open scoped BigOperators

section Definitions

variable (N : ℕ)

/-- Positive local frequency-weighted complex order parameter:
$$\tilde{W}^k_+ = \frac{1}{N} \sum_{j=1}^N
  \frac{e^{\mathrm{i}(x_j + \theta_j)}}{\omega_j - \omega_k}$$
(the diagonal $j = k$ vanishes cleanly under Lean's convention `z / 0 = 0`). -/
noncomputable def localMeanFieldPlus (ω x θ : ConfigSpace N) (k : Fin N) : ℂ :=
  ((N : ℝ)⁻¹ : ℂ) * ∑ j : Fin N,
    Complex.exp (Complex.I * ((x j + θ j : ℝ) : ℂ)) / ((ω j - ω k : ℝ) : ℂ)

theorem localMeanFieldPlus_def (ω x θ : ConfigSpace N) (k : Fin N) :
    localMeanFieldPlus N ω x θ k =
      ((N : ℝ)⁻¹ : ℂ) * ∑ j : Fin N,
        Complex.exp (Complex.I * ((x j + θ j : ℝ) : ℂ)) / ((ω j - ω k : ℝ) : ℂ) := by
  dsimp [localMeanFieldPlus]

/-- Negative local frequency-weighted complex order parameter:
$$\tilde{W}^k_- = \frac{1}{N} \sum_{j=1}^N
  \frac{e^{\mathrm{i}(x_j - \theta_j)}}{\omega_j - \omega_k}.$$ -/
noncomputable def localMeanFieldMinus (ω x θ : ConfigSpace N) (k : Fin N) : ℂ :=
  ((N : ℝ)⁻¹ : ℂ) * ∑ j : Fin N,
    Complex.exp (Complex.I * ((x j - θ j : ℝ) : ℂ)) / ((ω j - ω k : ℝ) : ℂ)

theorem localMeanFieldMinus_def (ω x θ : ConfigSpace N) (k : Fin N) :
    localMeanFieldMinus N ω x θ k =
      ((N : ℝ)⁻¹ : ℂ) * ∑ j : Fin N,
        Complex.exp (Complex.I * ((x j - θ j : ℝ) : ℂ)) / ((ω j - ω k : ℝ) : ℂ) := by
  dsimp [localMeanFieldMinus]

/-- Magnitude $\tilde{S}^k_+ = \lvert \tilde{W}^k_+ \rvert$. -/
noncomputable def localOrderParamPlus (ω x θ : ConfigSpace N) (k : Fin N) : ℝ :=
  ‖localMeanFieldPlus N ω x θ k‖

theorem localOrderParamPlus_def (ω x θ : ConfigSpace N) (k : Fin N) :
    localOrderParamPlus N ω x θ k = ‖localMeanFieldPlus N ω x θ k‖ := by
  dsimp [localOrderParamPlus]

/-- Magnitude $\tilde{S}^k_- = \lvert \tilde{W}^k_- \rvert$. -/
noncomputable def localOrderParamMinus (ω x θ : ConfigSpace N) (k : Fin N) : ℝ :=
  ‖localMeanFieldMinus N ω x θ k‖

theorem localOrderParamMinus_def (ω x θ : ConfigSpace N) (k : Fin N) :
    localOrderParamMinus N ω x θ k = ‖localMeanFieldMinus N ω x θ k‖ := by
  dsimp [localOrderParamMinus]

/-- Argument $\tilde{\psi}^k_+ = \arg(\tilde{W}^k_+)$. -/
noncomputable def localOrderPhasePlus (ω x θ : ConfigSpace N) (k : Fin N) : ℝ :=
  Complex.arg (localMeanFieldPlus N ω x θ k)

theorem localOrderPhasePlus_def (ω x θ : ConfigSpace N) (k : Fin N) :
    localOrderPhasePlus N ω x θ k = Complex.arg (localMeanFieldPlus N ω x θ k) := by
  dsimp [localOrderPhasePlus]

/-- Argument $\tilde{\psi}^k_- = \arg(\tilde{W}^k_-)$. -/
noncomputable def localOrderPhaseMinus (ω x θ : ConfigSpace N) (k : Fin N) : ℝ :=
  Complex.arg (localMeanFieldMinus N ω x θ k)

theorem localOrderPhaseMinus_def (ω x θ : ConfigSpace N) (k : Fin N) :
    localOrderPhaseMinus N ω x θ k = Complex.arg (localMeanFieldMinus N ω x θ k) := by
  dsimp [localOrderPhaseMinus]

/-- Secondary feedback sum $\mathcal{P}_i$ from `\eqref{pk}` (`CarlettiEtAl.tex:197-200`). -/
noncomputable def controlFeedbackTerm (ω x θ : ConfigSpace N) (i : Fin N) : ℝ :=
  (1 / (N : ℝ)) * ∑ l : Fin N,
    ((Real.cos ((x i + θ i) - (x l + θ l)) + Real.cos ((x i - θ i) - (x l - θ l))) *
        (localOrderParamPlus N ω x θ l *
            Real.cos (localOrderPhasePlus N ω x θ l - (x l + θ l)) +
          localOrderParamMinus N ω x θ l *
            Real.cos (localOrderPhaseMinus N ω x θ l - (x l - θ l))) +
      (1 / (ω i - ω l)) *
        (Real.sin ((x i + θ i) - (x l + θ l)) - Real.sin ((x i - θ i) - (x l - θ l))) *
        (globalOrderParamPlus N x θ *
            Real.sin (globalOrderPhasePlus N x θ - (x l + θ l)) -
          globalOrderParamMinus N x θ *
            Real.sin (globalOrderPhaseMinus N x θ - (x l - θ l))))

theorem controlFeedbackTerm_def (ω x θ : ConfigSpace N) (i : Fin N) :
    controlFeedbackTerm N ω x θ i =
      (1 / (N : ℝ)) * ∑ l : Fin N,
        ((Real.cos ((x i + θ i) - (x l + θ l)) + Real.cos ((x i - θ i) - (x l - θ l))) *
            (localOrderParamPlus N ω x θ l *
                Real.cos (localOrderPhasePlus N ω x θ l - (x l + θ l)) +
              localOrderParamMinus N ω x θ l *
                Real.cos (localOrderPhaseMinus N ω x θ l - (x l - θ l))) +
          (1 / (ω i - ω l)) *
            (Real.sin ((x i + θ i) - (x l + θ l)) - Real.sin ((x i - θ i) - (x l - θ l))) *
            (globalOrderParamPlus N x θ *
                Real.sin (globalOrderPhasePlus N x θ - (x l + θ l)) -
              globalOrderParamMinus N x θ *
                Real.sin (globalOrderPhaseMinus N x θ - (x l - θ l)))) := by
  dsimp [controlFeedbackTerm]

/-- Order-parameter expression for $\theta_i^C$ from `\eqref{ctrl_term_op}`
(`CarlettiEtAl.tex:193-195`). -/
noncomputable def phaseControlTermOrderParam (ω : ConfigSpace N) (K : ℝ)
    (x θ : ConfigSpace N) (i : Fin N) : ℝ :=
  -(K ^ 2 / 16) *
    (globalOrderParamPlus N x θ * localOrderParamPlus N ω x θ i *
        Real.cos (globalOrderPhasePlus N x θ - localOrderPhasePlus N ω x θ i) +
      globalOrderParamPlus N x θ * localOrderParamMinus N ω x θ i *
        Real.cos (globalOrderPhasePlus N x θ + localOrderPhaseMinus N ω x θ i - 2 * x i) +
      globalOrderParamMinus N x θ * localOrderParamPlus N ω x θ i *
        Real.cos (globalOrderPhaseMinus N x θ + localOrderPhasePlus N ω x θ i - 2 * x i) +
      globalOrderParamMinus N x θ * localOrderParamMinus N ω x θ i *
        Real.cos (globalOrderPhaseMinus N x θ - localOrderPhaseMinus N ω x θ i) -
      controlFeedbackTerm N ω x θ i)

theorem phaseControlTermOrderParam_def (ω : ConfigSpace N) (K : ℝ)
    (x θ : ConfigSpace N) (i : Fin N) :
    phaseControlTermOrderParam N ω K x θ i =
      -(K ^ 2 / 16) *
        (globalOrderParamPlus N x θ * localOrderParamPlus N ω x θ i *
            Real.cos (globalOrderPhasePlus N x θ - localOrderPhasePlus N ω x θ i) +
          globalOrderParamPlus N x θ * localOrderParamMinus N ω x θ i *
            Real.cos (globalOrderPhasePlus N x θ + localOrderPhaseMinus N ω x θ i - 2 * x i) +
          globalOrderParamMinus N x θ * localOrderParamPlus N ω x θ i *
            Real.cos (globalOrderPhaseMinus N x θ + localOrderPhasePlus N ω x θ i - 2 * x i) +
          globalOrderParamMinus N x θ * localOrderParamMinus N ω x θ i *
            Real.cos (globalOrderPhaseMinus N x θ - localOrderPhaseMinus N ω x θ i) -
          controlFeedbackTerm N ω x θ i) := by
  dsimp [phaseControlTermOrderParam]

end Definitions

section PolarIdentities

variable (N : ℕ)

/-- Polar decomposition $\tilde{W}^k_+ = \tilde{S}^k_+ e^{\mathrm{i}\tilde{\psi}^k_+}$. -/
theorem localMeanFieldPlus_eq_polar (ω x θ : ConfigSpace N) (k : Fin N) :
    localMeanFieldPlus N ω x θ k =
      (localOrderParamPlus N ω x θ k : ℂ) *
        Complex.exp (Complex.I * (localOrderPhasePlus N ω x θ k : ℂ)) := by
  rw [localOrderParamPlus_def, localOrderPhasePlus_def, mul_comm Complex.I]
  exact (Complex.norm_mul_exp_arg_mul_I _).symm

/-- Polar decomposition $\tilde{W}^k_- = \tilde{S}^k_- e^{\mathrm{i}\tilde{\psi}^k_-}$. -/
theorem localMeanFieldMinus_eq_polar (ω x θ : ConfigSpace N) (k : Fin N) :
    localMeanFieldMinus N ω x θ k =
      (localOrderParamMinus N ω x θ k : ℂ) *
        Complex.exp (Complex.I * (localOrderPhaseMinus N ω x θ k : ℂ)) := by
  rw [localOrderParamMinus_def, localOrderPhaseMinus_def, mul_comm Complex.I]
  exact (Complex.norm_mul_exp_arg_mul_I _).symm

/-- Nonnegativity of $\tilde{S}^k_+$. -/
theorem localOrderParamPlus_nonneg (ω x θ : ConfigSpace N) (k : Fin N) :
    0 ≤ localOrderParamPlus N ω x θ k := by
  rw [localOrderParamPlus_def]
  exact norm_nonneg _

/-- Nonnegativity of $\tilde{S}^k_-$. -/
theorem localOrderParamMinus_nonneg (ω x θ : ConfigSpace N) (k : Fin N) :
    0 ≤ localOrderParamMinus N ω x θ k := by
  rw [localOrderParamMinus_def]
  exact norm_nonneg _

private lemma norm_mul_cos_arg_sub (z : ℂ) (α : ℝ) :
    ‖z‖ * Real.cos (Complex.arg z - α) =
      (z * Complex.exp (-Complex.I * (α : ℂ))).re := by
  have hz : z = (‖z‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg z : ℂ)) := by
    rw [mul_comm Complex.I]
    exact (Complex.norm_mul_exp_arg_mul_I z).symm
  conv_rhs => rw [hz]
  rw [mul_assoc, ← Complex.exp_add]
  have harg : Complex.I * (Complex.arg z : ℂ) + -Complex.I * (α : ℂ) =
      ((Complex.arg z - α : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re]
  ring

private lemma norm_mul_sin_arg_sub_local (z : ℂ) (α : ℝ) :
    ‖z‖ * Real.sin (Complex.arg z - α) =
      (z * Complex.exp (-Complex.I * (α : ℂ))).im := by
  have hz : z = (‖z‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg z : ℂ)) := by
    rw [mul_comm Complex.I]
    exact (Complex.norm_mul_exp_arg_mul_I z).symm
  conv_rhs => rw [hz]
  rw [mul_assoc, ← Complex.exp_add]
  have harg : Complex.I * (Complex.arg z : ℂ) + -Complex.I * (α : ℂ) =
      ((Complex.arg z - α : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_im]
  ring

private lemma sum_weighted_cos_sub (w : Fin N → ℝ) (ϕ : Fin N → ℝ) (α : ℝ) :
    (N : ℝ)⁻¹ * ∑ j : Fin N, w j * Real.cos (ϕ j - α) =
      ((((N : ℝ)⁻¹ : ℂ) * ∑ j : Fin N,
        Complex.exp (Complex.I * (ϕ j : ℂ)) * ((w j : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (α : ℂ))).re := by
  have hprod :
      (((N : ℝ)⁻¹ : ℂ) * ∑ j : Fin N, Complex.exp (Complex.I * (ϕ j : ℂ)) * ((w j : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (α : ℂ)) =
      (N : ℝ)⁻¹ • ∑ j : Fin N, (w j) • Complex.exp (((ϕ j - α : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.real_smul, mul_assoc, mul_comm ((w j : ℝ) : ℂ), ← mul_assoc, ← Complex.exp_add]
    have harg : Complex.I * (ϕ j : ℂ) + -Complex.I * (α : ℂ) =
        ((ϕ j - α : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, mul_comm ((w j : ℝ) : ℂ)]
  rw [hprod, Complex.smul_re, smul_eq_mul, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re]
  ring

private lemma sum_weighted_sin_sub (w : Fin N → ℝ) (ϕ : Fin N → ℝ) (α : ℝ) :
    (N : ℝ)⁻¹ * ∑ j : Fin N, w j * Real.sin (ϕ j - α) =
      ((((N : ℝ)⁻¹ : ℂ) * ∑ j : Fin N,
        Complex.exp (Complex.I * (ϕ j : ℂ)) * ((w j : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (α : ℂ))).im := by
  have hprod :
      (((N : ℝ)⁻¹ : ℂ) * ∑ j : Fin N, Complex.exp (Complex.I * (ϕ j : ℂ)) * ((w j : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (α : ℂ)) =
      (N : ℝ)⁻¹ • ∑ j : Fin N, (w j) • Complex.exp (((ϕ j - α : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.real_smul, mul_assoc, mul_comm ((w j : ℝ) : ℂ), ← mul_assoc, ← Complex.exp_add]
    have harg : Complex.I * (ϕ j : ℂ) + -Complex.I * (α : ℂ) =
        ((ϕ j - α : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, mul_comm ((w j : ℝ) : ℂ)]
  rw [hprod, Complex.smul_im, smul_eq_mul, Complex.im_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_im]
  ring

private lemma localMeanFieldPlus_mul_exp (ω x θ : ConfigSpace N) (k : Fin N) :
    localMeanFieldPlus N ω x θ k =
      ((N : ℝ)⁻¹ : ℂ) * ∑ j : Fin N,
        Complex.exp (Complex.I * ((x j + θ j : ℝ) : ℂ)) * (((ω j - ω k)⁻¹ : ℝ) : ℂ) := by
  rw [localMeanFieldPlus_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [div_eq_mul_inv, Complex.ofReal_inv]

private lemma localMeanFieldMinus_mul_exp (ω x θ : ConfigSpace N) (k : Fin N) :
    localMeanFieldMinus N ω x θ k =
      ((N : ℝ)⁻¹ : ℂ) * ∑ j : Fin N,
        Complex.exp (Complex.I * ((x j - θ j : ℝ) : ℂ)) * (((ω j - ω k)⁻¹ : ℝ) : ℂ) := by
  rw [localMeanFieldMinus_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [div_eq_mul_inv, Complex.ofReal_inv]

private lemma globalOrderParamPlus_mul_cos (x θ : ConfigSpace N) (α : ℝ) :
    globalOrderParamPlus N x θ * Real.cos (globalOrderPhasePlus N x θ - α) =
      (N : ℝ)⁻¹ * ∑ j : Fin N, Real.cos ((x j + θ j) - α) := by
  rw [globalOrderParamPlus_def, globalOrderPhasePlus_def, norm_mul_cos_arg_sub,
    globalMeanFieldPlus_def]
  have h := sum_weighted_cos_sub N (fun _ ↦ 1) (fun j ↦ x j + θ j) α
  simpa using h.symm

private lemma globalOrderParamMinus_mul_cos (x θ : ConfigSpace N) (α : ℝ) :
    globalOrderParamMinus N x θ * Real.cos (globalOrderPhaseMinus N x θ - α) =
      (N : ℝ)⁻¹ * ∑ j : Fin N, Real.cos ((x j - θ j) - α) := by
  rw [globalOrderParamMinus_def, globalOrderPhaseMinus_def, norm_mul_cos_arg_sub,
    globalMeanFieldMinus_def]
  have h := sum_weighted_cos_sub N (fun _ ↦ 1) (fun j ↦ x j - θ j) α
  simpa using h.symm

private lemma globalOrderParamPlus_mul_sin_local (x θ : ConfigSpace N) (α : ℝ) :
    globalOrderParamPlus N x θ * Real.sin (globalOrderPhasePlus N x θ - α) =
      (N : ℝ)⁻¹ * ∑ j : Fin N, Real.sin ((x j + θ j) - α) := by
  rw [globalOrderParamPlus_def, globalOrderPhasePlus_def, norm_mul_sin_arg_sub_local,
    globalMeanFieldPlus_def]
  have h := sum_weighted_sin_sub N (fun _ ↦ 1) (fun j ↦ x j + θ j) α
  simpa using h.symm

private lemma globalOrderParamMinus_mul_sin_local (x θ : ConfigSpace N) (α : ℝ) :
    globalOrderParamMinus N x θ * Real.sin (globalOrderPhaseMinus N x θ - α) =
      (N : ℝ)⁻¹ * ∑ j : Fin N, Real.sin ((x j - θ j) - α) := by
  rw [globalOrderParamMinus_def, globalOrderPhaseMinus_def, norm_mul_sin_arg_sub_local,
    globalMeanFieldMinus_def]
  have h := sum_weighted_sin_sub N (fun _ ↦ 1) (fun j ↦ x j - θ j) α
  simpa using h.symm

theorem localOrderParamPlus_mul_cos (ω x θ : ConfigSpace N) (k : Fin N) (α : ℝ) :
    localOrderParamPlus N ω x θ k * Real.cos (localOrderPhasePlus N ω x θ k - α) =
      (N : ℝ)⁻¹ * ∑ j : Fin N, (ω j - ω k)⁻¹ * Real.cos ((x j + θ j) - α) := by
  rw [localOrderParamPlus_def, localOrderPhasePlus_def, norm_mul_cos_arg_sub,
    localMeanFieldPlus_mul_exp]
  exact (sum_weighted_cos_sub N (fun j ↦ (ω j - ω k)⁻¹) (fun j ↦ x j + θ j) α).symm

theorem localOrderParamMinus_mul_cos (ω x θ : ConfigSpace N) (k : Fin N) (α : ℝ) :
    localOrderParamMinus N ω x θ k * Real.cos (localOrderPhaseMinus N ω x θ k - α) =
      (N : ℝ)⁻¹ * ∑ j : Fin N, (ω j - ω k)⁻¹ * Real.cos ((x j - θ j) - α) := by
  rw [localOrderParamMinus_def, localOrderPhaseMinus_def, norm_mul_cos_arg_sub,
    localMeanFieldMinus_mul_exp]
  exact (sum_weighted_cos_sub N (fun j ↦ (ω j - ω k)⁻¹) (fun j ↦ x j - θ j) α).symm

private lemma localOrderParamPlus_mul_sin (ω x θ : ConfigSpace N) (k : Fin N) (α : ℝ) :
    localOrderParamPlus N ω x θ k * Real.sin (localOrderPhasePlus N ω x θ k - α) =
      (N : ℝ)⁻¹ * ∑ j : Fin N, (ω j - ω k)⁻¹ * Real.sin ((x j + θ j) - α) := by
  rw [localOrderParamPlus_def, localOrderPhasePlus_def, norm_mul_sin_arg_sub_local,
    localMeanFieldPlus_mul_exp]
  exact (sum_weighted_sin_sub N (fun j ↦ (ω j - ω k)⁻¹) (fun j ↦ x j + θ j) α).symm

private lemma localOrderParamMinus_mul_sin (ω x θ : ConfigSpace N) (k : Fin N) (α : ℝ) :
    localOrderParamMinus N ω x θ k * Real.sin (localOrderPhaseMinus N ω x θ k - α) =
      (N : ℝ)⁻¹ * ∑ j : Fin N, (ω j - ω k)⁻¹ * Real.sin ((x j - θ j) - α) := by
  rw [localOrderParamMinus_def, localOrderPhaseMinus_def, norm_mul_sin_arg_sub_local,
    localMeanFieldMinus_mul_exp]
  exact (sum_weighted_sin_sub N (fun j ↦ (ω j - ω k)⁻¹) (fun j ↦ x j - θ j) α).symm

private lemma cos_mul_cos_eq_half (dx dθ : ℝ) :
    Real.cos dx * Real.cos dθ =
      (1 / 2 : ℝ) * (Real.cos (dx + dθ) + Real.cos (dx - dθ)) := by
  rw [Real.cos_add, Real.cos_sub]
  ring

private lemma cos_mul_sin_eq_half (dx dθ : ℝ) :
    Real.cos dx * Real.sin dθ =
      (1 / 2 : ℝ) * (Real.sin (dx + dθ) - Real.sin (dx - dθ)) := by
  rw [Real.sin_add, Real.sin_sub]
  ring

/-- Exact index-sum formula for the secondary feedback term $\mathcal{P}_i$ without
polar arguments. -/
theorem controlFeedbackTerm_eq_double_sum (ω x θ : ConfigSpace N) (i : Fin N) :
    controlFeedbackTerm N ω x θ i =
      4 * ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) * ∑ l : Fin N,
        (Real.cos (x l - x i) * Real.cos (θ i - θ l) *
            (∑ j : Fin N, (1 / (ω j - ω l)) * Real.cos (x l - x j) * Real.cos (θ j - θ l)) +
          (1 / (ω i - ω l)) * Real.cos (x l - x i) * Real.sin (θ i - θ l) *
            (∑ j : Fin N, Real.cos (x l - x j) * Real.sin (θ j - θ l))) := by
  rw [controlFeedbackTerm_def]
  have hsum :
      ∑ l : Fin N,
        ((Real.cos (x l - x i) * Real.cos (θ i - θ l)) *
            ((N : ℝ)⁻¹ * ∑ j : Fin N,
              (1 / (ω j - ω l)) * Real.cos (x l - x j) * Real.cos (θ j - θ l)) +
          (1 / (ω i - ω l)) * (Real.cos (x l - x i) * Real.sin (θ i - θ l)) *
            ((N : ℝ)⁻¹ * ∑ j : Fin N, Real.cos (x l - x j) * Real.sin (θ j - θ l))) =
      (1 / 4 : ℝ) * ∑ l : Fin N,
        ((Real.cos ((x i + θ i) - (x l + θ l)) + Real.cos ((x i - θ i) - (x l - θ l))) *
            (localOrderParamPlus N ω x θ l *
                Real.cos (localOrderPhasePlus N ω x θ l - (x l + θ l)) +
              localOrderParamMinus N ω x θ l *
                Real.cos (localOrderPhaseMinus N ω x θ l - (x l - θ l))) +
          (1 / (ω i - ω l)) *
            (Real.sin ((x i + θ i) - (x l + θ l)) - Real.sin ((x i - θ i) - (x l - θ l))) *
            (globalOrderParamPlus N x θ *
                Real.sin (globalOrderPhasePlus N x θ - (x l + θ l)) -
              globalOrderParamMinus N x θ *
                Real.sin (globalOrderPhaseMinus N x θ - (x l - θ l)))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hcl : (N : ℝ)⁻¹ *
        ∑ j : Fin N, (1 / (ω j - ω l)) * Real.cos (x l - x j) * Real.cos (θ j - θ l) =
        (1 / 2 : ℝ) *
          (localOrderParamPlus N ω x θ l *
              Real.cos (localOrderPhasePlus N ω x θ l - (x l + θ l)) +
            localOrderParamMinus N ω x θ l *
              Real.cos (localOrderPhaseMinus N ω x θ l - (x l - θ l))) := by
      rw [localOrderParamPlus_mul_cos, localOrderParamMinus_mul_cos, ← mul_add,
        ← Finset.sum_add_distrib]
      have hs :
          ∑ j : Fin N,
            ((ω j - ω l)⁻¹ * Real.cos ((x j + θ j) - (x l + θ l)) +
              (ω j - ω l)⁻¹ * Real.cos ((x j - θ j) - (x l - θ l))) =
          2 * ∑ j : Fin N,
            (1 / (ω j - ω l)) * Real.cos (x l - x j) * Real.cos (θ j - θ l) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 : (x j + θ j) - (x l + θ l) = (x j - x l) + (θ j - θ l) := by ring
        have h2 : (x j - θ j) - (x l - θ l) = (x j - x l) - (θ j - θ l) := by ring
        have hx : Real.cos (x l - x j) = Real.cos (x j - x l) := by
          rw [← Real.cos_neg]
          congr 1
          ring
        rw [h1, h2, hx, mul_assoc (1 / (ω j - ω l)), cos_mul_cos_eq_half, one_div]
        ring
      rw [hs]
      ring
    have hsl : (N : ℝ)⁻¹ * ∑ j : Fin N, Real.cos (x l - x j) * Real.sin (θ j - θ l) =
        (1 / 2 : ℝ) *
          (globalOrderParamPlus N x θ *
              Real.sin (globalOrderPhasePlus N x θ - (x l + θ l)) -
            globalOrderParamMinus N x θ *
              Real.sin (globalOrderPhaseMinus N x θ - (x l - θ l))) := by
      rw [globalOrderParamPlus_mul_sin_local, globalOrderParamMinus_mul_sin_local, ← mul_sub,
        ← Finset.sum_sub_distrib]
      have hs :
          ∑ j : Fin N,
            (Real.sin ((x j + θ j) - (x l + θ l)) - Real.sin ((x j - θ j) - (x l - θ l))) =
          2 * ∑ j : Fin N, Real.cos (x l - x j) * Real.sin (θ j - θ l) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 : (x j + θ j) - (x l + θ l) = (x j - x l) + (θ j - θ l) := by ring
        have h2 : (x j - θ j) - (x l - θ l) = (x j - x l) - (θ j - θ l) := by ring
        have hx : Real.cos (x l - x j) = Real.cos (x j - x l) := by
          rw [← Real.cos_neg]
          congr 1
          ring
        rw [h1, h2, hx, cos_mul_sin_eq_half]
        ring
      rw [hs]
      ring
    have hcos_il : Real.cos (x l - x i) * Real.cos (θ i - θ l) =
        (1 / 2 : ℝ) *
          (Real.cos ((x i + θ i) - (x l + θ l)) + Real.cos ((x i - θ i) - (x l - θ l))) := by
      have h1 : (x i + θ i) - (x l + θ l) = (x i - x l) + (θ i - θ l) := by ring
      have h2 : (x i - θ i) - (x l - θ l) = (x i - x l) - (θ i - θ l) := by ring
      have hx : Real.cos (x l - x i) = Real.cos (x i - x l) := by
        rw [← Real.cos_neg]
        congr 1
        ring
      rw [h1, h2, hx, cos_mul_cos_eq_half]
    have hsin_il : Real.cos (x l - x i) * Real.sin (θ i - θ l) =
        (1 / 2 : ℝ) *
          (Real.sin ((x i + θ i) - (x l + θ l)) - Real.sin ((x i - θ i) - (x l - θ l))) := by
      have h1 : (x i + θ i) - (x l + θ l) = (x i - x l) + (θ i - θ l) := by ring
      have h2 : (x i - θ i) - (x l - θ l) = (x i - x l) - (θ i - θ l) := by ring
      have hx : Real.cos (x l - x i) = Real.cos (x i - x l) := by
        rw [← Real.cos_neg]
        congr 1
        ring
      rw [h1, h2, hx, cos_mul_sin_eq_half]
    rw [hcl, hsl, hcos_il, hsin_il]
    ring
  calc
    controlFeedbackTerm N ω x θ i
      = (1 / (N : ℝ)) * (4 * ((1 / 4 : ℝ) * ∑ l : Fin N,
          ((Real.cos ((x i + θ i) - (x l + θ l)) + Real.cos ((x i - θ i) - (x l - θ l))) *
              (localOrderParamPlus N ω x θ l *
                  Real.cos (localOrderPhasePlus N ω x θ l - (x l + θ l)) +
                localOrderParamMinus N ω x θ l *
                  Real.cos (localOrderPhaseMinus N ω x θ l - (x l - θ l))) +
            (1 / (ω i - ω l)) *
              (Real.sin ((x i + θ i) - (x l + θ l)) - Real.sin ((x i - θ i) - (x l - θ l))) *
              (globalOrderParamPlus N x θ *
                  Real.sin (globalOrderPhasePlus N x θ - (x l + θ l)) -
                globalOrderParamMinus N x θ *
                  Real.sin (globalOrderPhaseMinus N x θ - (x l - θ l)))))) := by
          rw [controlFeedbackTerm_def]
          ring
    _ = (1 / (N : ℝ)) * (4 * ∑ l : Fin N,
          ((Real.cos (x l - x i) * Real.cos (θ i - θ l)) *
              ((N : ℝ)⁻¹ * ∑ j : Fin N,
                (1 / (ω j - ω l)) * Real.cos (x l - x j) * Real.cos (θ j - θ l)) +
            (1 / (ω i - ω l)) * (Real.cos (x l - x i) * Real.sin (θ i - θ l)) *
              ((N : ℝ)⁻¹ * ∑ j : Fin N, Real.cos (x l - x j) * Real.sin (θ j - θ l)))) := by
          rw [← hsum]
    _ = 4 * ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) * ∑ l : Fin N,
          (Real.cos (x l - x i) * Real.cos (θ i - θ l) *
              (∑ j : Fin N, (1 / (ω j - ω l)) * Real.cos (x l - x j) * Real.cos (θ j - θ l)) +
            (1 / (ω i - ω l)) * Real.cos (x l - x i) * Real.sin (θ i - θ l) *
              (∑ j : Fin N, Real.cos (x l - x j) * Real.sin (θ j - θ l))) := by
          simp only [one_div, mul_assoc, mul_add, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_ <;> ring

/-- Exact equivalence between `\eqref{phase_control_term}` (`phaseControlTerm`) and
`\eqref{ctrl_term_op}` (`phaseControlTermOrderParam`) for all $N, \omega, K, x, \theta, i$. -/
theorem phaseControlTerm_eq_orderParam (ω : ConfigSpace N) (K : ℝ)
    (x θ : ConfigSpace N) (i : Fin N) :
    phaseControlTerm N ω K x θ i = phaseControlTermOrderParam N ω K x θ i := by
  rw [phaseControlTerm_def, phaseControlTermOrderParam_def]
  have hc1 :
      (N : ℝ)⁻¹ * ∑ j : Fin N, Real.cos (x j - x i) * Real.cos (θ j - θ i) =
        (1 / 2 : ℝ) *
          (globalOrderParamPlus N x θ *
              Real.cos (globalOrderPhasePlus N x θ - (x i + θ i)) +
            globalOrderParamMinus N x θ *
              Real.cos (globalOrderPhaseMinus N x θ - (x i - θ i))) := by
    rw [globalOrderParamPlus_mul_cos, globalOrderParamMinus_mul_cos, ← mul_add,
      ← Finset.sum_add_distrib]
    have hsum :
        ∑ j : Fin N,
          (Real.cos ((x j + θ j) - (x i + θ i)) + Real.cos ((x j - θ j) - (x i - θ i))) =
        2 * ∑ j : Fin N, Real.cos (x j - x i) * Real.cos (θ j - θ i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : (x j + θ j) - (x i + θ i) = (x j - x i) + (θ j - θ i) := by ring
      have h2 : (x j - θ j) - (x i - θ i) = (x j - x i) - (θ j - θ i) := by ring
      rw [h1, h2, cos_mul_cos_eq_half]
      ring
    rw [hsum]
    ring
  have hc2 :
      (N : ℝ)⁻¹ *
          ∑ l : Fin N, (1 / (ω l - ω i)) * Real.cos (x l - x i) * Real.cos (θ l - θ i) =
        (1 / 2 : ℝ) *
          (localOrderParamPlus N ω x θ i *
              Real.cos (localOrderPhasePlus N ω x θ i - (x i + θ i)) +
            localOrderParamMinus N ω x θ i *
              Real.cos (localOrderPhaseMinus N ω x θ i - (x i - θ i))) := by
    rw [localOrderParamPlus_mul_cos, localOrderParamMinus_mul_cos, ← mul_add,
      ← Finset.sum_add_distrib]
    have hsum :
        ∑ j : Fin N,
          ((ω j - ω i)⁻¹ * Real.cos ((x j + θ j) - (x i + θ i)) +
            (ω j - ω i)⁻¹ * Real.cos ((x j - θ j) - (x i - θ i))) =
        2 * ∑ l : Fin N, (1 / (ω l - ω i)) * Real.cos (x l - x i) * Real.cos (θ l - θ i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : (x j + θ j) - (x i + θ i) = (x j - x i) + (θ j - θ i) := by ring
      have h2 : (x j - θ j) - (x i - θ i) = (x j - x i) - (θ j - θ i) := by ring
      rw [h1, h2, mul_assoc (1 / (ω j - ω i)), cos_mul_cos_eq_half, one_div]
      ring
    rw [hsum]
    ring
  have hs1 :
      (N : ℝ)⁻¹ * ∑ l : Fin N, Real.cos (x l - x i) * Real.sin (θ l - θ i) =
        (1 / 2 : ℝ) *
          (globalOrderParamPlus N x θ *
              Real.sin (globalOrderPhasePlus N x θ - (x i + θ i)) -
            globalOrderParamMinus N x θ *
              Real.sin (globalOrderPhaseMinus N x θ - (x i - θ i))) := by
    rw [globalOrderParamPlus_mul_sin_local, globalOrderParamMinus_mul_sin_local, ← mul_sub,
      ← Finset.sum_sub_distrib]
    have hsum :
        ∑ j : Fin N,
          (Real.sin ((x j + θ j) - (x i + θ i)) - Real.sin ((x j - θ j) - (x i - θ i))) =
        2 * ∑ l : Fin N, Real.cos (x l - x i) * Real.sin (θ l - θ i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : (x j + θ j) - (x i + θ i) = (x j - x i) + (θ j - θ i) := by ring
      have h2 : (x j - θ j) - (x i - θ i) = (x j - x i) - (θ j - θ i) := by ring
      rw [h1, h2, cos_mul_sin_eq_half]
      ring
    rw [hsum]
    ring
  have hs2 :
      (N : ℝ)⁻¹ *
          ∑ j : Fin N, (1 / (ω j - ω i)) * Real.cos (x j - x i) * Real.sin (θ j - θ i) =
        (1 / 2 : ℝ) *
          (localOrderParamPlus N ω x θ i *
              Real.sin (localOrderPhasePlus N ω x θ i - (x i + θ i)) -
            localOrderParamMinus N ω x θ i *
              Real.sin (localOrderPhaseMinus N ω x θ i - (x i - θ i))) := by
    rw [localOrderParamPlus_mul_sin, localOrderParamMinus_mul_sin, ← mul_sub,
      ← Finset.sum_sub_distrib]
    have hsum :
        ∑ j : Fin N,
          ((ω j - ω i)⁻¹ * Real.sin ((x j + θ j) - (x i + θ i)) -
            (ω j - ω i)⁻¹ * Real.sin ((x j - θ j) - (x i - θ i))) =
        2 * ∑ j : Fin N, (1 / (ω j - ω i)) * Real.cos (x j - x i) * Real.sin (θ j - θ i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : (x j + θ j) - (x i + θ i) = (x j - x i) + (θ j - θ i) := by ring
      have h2 : (x j - θ j) - (x i - θ i) = (x j - x i) - (θ j - θ i) := by ring
      rw [h1, h2, mul_assoc (1 / (ω j - ω i)), cos_mul_sin_eq_half, one_div]
      ring
    rw [hsum]
    ring
  have hP :
      (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * ∑ l : Fin N,
        (Real.cos (x l - x i) * Real.cos (θ i - θ l) *
            (∑ j : Fin N, (1 / (ω j - ω l)) * Real.cos (x l - x j) * Real.cos (θ j - θ l)) +
          (1 / (ω i - ω l)) * Real.cos (x l - x i) * Real.sin (θ i - θ l) *
            (∑ j : Fin N, Real.cos (x l - x j) * Real.sin (θ j - θ l))) =
      (1 / 4 : ℝ) * controlFeedbackTerm N ω x θ i := by
    rw [controlFeedbackTerm_eq_double_sum]
    ring
  have hmain :
      (N : ℝ)⁻¹ * (N : ℝ)⁻¹ *
        ((∑ j : Fin N, Real.cos (x j - x i) * Real.cos (θ j - θ i)) *
            (∑ l : Fin N, (1 / (ω l - ω i)) * Real.cos (x l - x i) * Real.cos (θ l - θ i)) +
          (∑ j : Fin N, (1 / (ω j - ω i)) * Real.cos (x j - x i) * Real.sin (θ j - θ i)) *
            (∑ l : Fin N, Real.cos (x l - x i) * Real.sin (θ l - θ i))) =
      (1 / 4 : ℝ) *
        (globalOrderParamPlus N x θ * localOrderParamPlus N ω x θ i *
            Real.cos (globalOrderPhasePlus N x θ - localOrderPhasePlus N ω x θ i) +
          globalOrderParamPlus N x θ * localOrderParamMinus N ω x θ i *
            Real.cos (globalOrderPhasePlus N x θ + localOrderPhaseMinus N ω x θ i - 2 * x i) +
          globalOrderParamMinus N x θ * localOrderParamPlus N ω x θ i *
            Real.cos (globalOrderPhaseMinus N x θ + localOrderPhasePlus N ω x θ i - 2 * x i) +
          globalOrderParamMinus N x θ * localOrderParamMinus N ω x θ i *
            Real.cos (globalOrderPhaseMinus N x θ - localOrderPhaseMinus N ω x θ i)) := by
    have hprod_split :
        (N : ℝ)⁻¹ * (N : ℝ)⁻¹ *
          ((∑ j : Fin N, Real.cos (x j - x i) * Real.cos (θ j - θ i)) *
              (∑ l : Fin N, (1 / (ω l - ω i)) * Real.cos (x l - x i) * Real.cos (θ l - θ i)) +
            (∑ j : Fin N, (1 / (ω j - ω i)) * Real.cos (x j - x i) * Real.sin (θ j - θ i)) *
              (∑ l : Fin N, Real.cos (x l - x i) * Real.sin (θ l - θ i))) =
        ((N : ℝ)⁻¹ * ∑ j : Fin N, Real.cos (x j - x i) * Real.cos (θ j - θ i)) *
            ((N : ℝ)⁻¹ * ∑ l : Fin N,
              (1 / (ω l - ω i)) * Real.cos (x l - x i) * Real.cos (θ l - θ i)) +
          ((N : ℝ)⁻¹ * ∑ j : Fin N,
              (1 / (ω j - ω i)) * Real.cos (x j - x i) * Real.sin (θ j - θ i)) *
            ((N : ℝ)⁻¹ * ∑ l : Fin N, Real.cos (x l - x i) * Real.sin (θ l - θ i)) := by
      ring
    rw [hprod_split, hc1, hc2, hs1, hs2]
    have hc_a1 :
        Real.cos (globalOrderPhasePlus N x θ - localOrderPhasePlus N ω x θ i) =
          Real.cos (globalOrderPhasePlus N x θ - (x i + θ i)) *
            Real.cos (localOrderPhasePlus N ω x θ i - (x i + θ i)) +
          Real.sin (globalOrderPhasePlus N x θ - (x i + θ i)) *
            Real.sin (localOrderPhasePlus N ω x θ i - (x i + θ i)) := by
      have ha1 : globalOrderPhasePlus N x θ - localOrderPhasePlus N ω x θ i =
          (globalOrderPhasePlus N x θ - (x i + θ i)) -
            (localOrderPhasePlus N ω x θ i - (x i + θ i)) := by ring
      rw [ha1, Real.cos_sub]
    have hc_a2 :
        Real.cos (globalOrderPhasePlus N x θ + localOrderPhaseMinus N ω x θ i - 2 * x i) =
          Real.cos (globalOrderPhasePlus N x θ - (x i + θ i)) *
            Real.cos (localOrderPhaseMinus N ω x θ i - (x i - θ i)) -
          Real.sin (globalOrderPhasePlus N x θ - (x i + θ i)) *
            Real.sin (localOrderPhaseMinus N ω x θ i - (x i - θ i)) := by
      have ha2 : globalOrderPhasePlus N x θ + localOrderPhaseMinus N ω x θ i - 2 * x i =
          (globalOrderPhasePlus N x θ - (x i + θ i)) +
            (localOrderPhaseMinus N ω x θ i - (x i - θ i)) := by ring
      rw [ha2, Real.cos_add]
    have hc_a3 :
        Real.cos (globalOrderPhaseMinus N x θ + localOrderPhasePlus N ω x θ i - 2 * x i) =
          Real.cos (globalOrderPhaseMinus N x θ - (x i - θ i)) *
            Real.cos (localOrderPhasePlus N ω x θ i - (x i + θ i)) -
          Real.sin (globalOrderPhaseMinus N x θ - (x i - θ i)) *
            Real.sin (localOrderPhasePlus N ω x θ i - (x i + θ i)) := by
      have ha3 : globalOrderPhaseMinus N x θ + localOrderPhasePlus N ω x θ i - 2 * x i =
          (globalOrderPhaseMinus N x θ - (x i - θ i)) +
            (localOrderPhasePlus N ω x θ i - (x i + θ i)) := by ring
      rw [ha3, Real.cos_add]
    have hc_a4 :
        Real.cos (globalOrderPhaseMinus N x θ - localOrderPhaseMinus N ω x θ i) =
          Real.cos (globalOrderPhaseMinus N x θ - (x i - θ i)) *
            Real.cos (localOrderPhaseMinus N ω x θ i - (x i - θ i)) +
          Real.sin (globalOrderPhaseMinus N x θ - (x i - θ i)) *
            Real.sin (localOrderPhaseMinus N ω x θ i - (x i - θ i)) := by
      have ha4 : globalOrderPhaseMinus N x θ - localOrderPhaseMinus N ω x θ i =
          (globalOrderPhaseMinus N x θ - (x i - θ i)) -
            (localOrderPhaseMinus N ω x θ i - (x i - θ i)) := by ring
      rw [ha4, Real.cos_sub]
    rw [hc_a1, hc_a2, hc_a3, hc_a4]
    ring
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
  have hlhs :
      -(K ^ 2 / (4 * (N : ℝ) ^ 2)) *
        ((∑ j : Fin N, Real.cos (x j - x i) * Real.cos (θ j - θ i)) *
            (∑ l : Fin N, (1 / (ω l - ω i)) * Real.cos (x l - x i) * Real.cos (θ l - θ i)) +
          (∑ j : Fin N, (1 / (ω j - ω i)) * Real.cos (x j - x i) * Real.sin (θ j - θ i)) *
            (∑ l : Fin N, Real.cos (x l - x i) * Real.sin (θ l - θ i)) -
          ∑ l : Fin N,
            (Real.cos (x l - x i) * Real.cos (θ i - θ l) *
                (∑ j : Fin N, (1 / (ω j - ω l)) * Real.cos (x l - x j) * Real.cos (θ j - θ l)) +
              (1 / (ω i - ω l)) * Real.cos (x l - x i) * Real.sin (θ i - θ l) *
                (∑ j : Fin N, Real.cos (x l - x j) * Real.sin (θ j - θ l)))) =
      -(K ^ 2 / 4) *
        ((N : ℝ)⁻¹ * (N : ℝ)⁻¹ *
          ((∑ j : Fin N, Real.cos (x j - x i) * Real.cos (θ j - θ i)) *
              (∑ l : Fin N, (1 / (ω l - ω i)) * Real.cos (x l - x i) * Real.cos (θ l - θ i)) +
            (∑ j : Fin N, (1 / (ω j - ω i)) * Real.cos (x j - x i) * Real.sin (θ j - θ i)) *
              (∑ l : Fin N, Real.cos (x l - x i) * Real.sin (θ l - θ i))) -
        (N : ℝ)⁻¹ * (N : ℝ)⁻¹ *
          ∑ l : Fin N,
            (Real.cos (x l - x i) * Real.cos (θ i - θ l) *
                (∑ j : Fin N, (1 / (ω j - ω l)) * Real.cos (x l - x j) * Real.cos (θ j - θ l)) +
              (1 / (ω i - ω l)) * Real.cos (x l - x i) * Real.sin (θ i - θ l) *
                (∑ j : Fin N, Real.cos (x l - x j) * Real.sin (θ j - θ l)))) := by
    field_simp [hN]
  rw [hlhs, hmain, hP]
  ring

/-- Order-parameter form of the exact controlled phase flow on the Kuramoto torus $\mathcal{T}^K$,
combining `kuramotoTorus_controlled_angle_dynamics`, `phaseVel_eq_orderParam`, and
`phaseControlTerm_eq_orderParam`. -/
theorem kuramotoTorus_controlled_angle_dynamics_orderParam (ω : ConfigSpace N) (K : ℝ)
    (x : ConfigSpace N) {z : PhaseSpace N} (hz : z ∈ kuramotoTorus N) (i : Fin N) :
    ((phaseSymplecticForm N).hamiltonianVectorField
        (controlledHamiltonian N ω K x) z).1 i =
      ω i +
        (K / 2) *
          (globalOrderParamPlus N x z.1 *
              Real.sin (globalOrderPhasePlus N x z.1 - (x i + z.1 i)) -
            globalOrderParamMinus N x z.1 *
              Real.sin (globalOrderPhaseMinus N x z.1 - (x i - z.1 i))) -
        (K ^ 2 / 8) *
          (globalOrderParamPlus N x z.1 * localOrderParamPlus N ω x z.1 i *
              Real.cos (globalOrderPhasePlus N x z.1 - localOrderPhasePlus N ω x z.1 i) +
            globalOrderParamPlus N x z.1 * localOrderParamMinus N ω x z.1 i *
              Real.cos
                (globalOrderPhasePlus N x z.1 + localOrderPhaseMinus N ω x z.1 i - 2 * x i) +
            globalOrderParamMinus N x z.1 * localOrderParamPlus N ω x z.1 i *
              Real.cos
                (globalOrderPhaseMinus N x z.1 + localOrderPhasePlus N ω x z.1 i - 2 * x i) +
            globalOrderParamMinus N x z.1 * localOrderParamMinus N ω x z.1 i *
              Real.cos (globalOrderPhaseMinus N x z.1 - localOrderPhaseMinus N ω x z.1 i) -
            controlFeedbackTerm N ω x z.1 i) := by
  rw [kuramotoTorus_controlled_angle_dynamics N ω K x hz i,
    phaseVel_eq_orderParam N ω K x z.1 i, phaseControlTerm_eq_orderParam,
    phaseControlTermOrderParam_def]
  ring

end PolarIdentities

end Papers.arxiv_2411_19605
