module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan. M. Lawrie, Gregor. Tanner,
   Gregory. J. Chaplain, "A Non-diffracting Resonant Angular Filter", arXiv:2410.17329 (v1),
   https://arxiv.org/abs/2410.17329. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17329.GraphModel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# BNN Bloch Bond Elimination and Interface Scattering Matrix

This module formalizes the second half of Section 2 (`\label{sec: Filter Formulation}`) of
Lawrie, Tanner, and Chaplain (`arXiv:2410.17329v1`): Bloch bond propagation across $\mu^{\text{th}}$
nearest neighbours, Schur-complement elimination of the bond amplitudes, the reduced $2 \times 2$
interface scattering matrix $\mathbf{S}_\mu$, and unitary current conservation $T + R = 1$.

## Main declarations

- `bondBlochMatrix`, `bond_endpoint_matching_of_bloch`: the $2 \times 2$ Bloch transfer matrix
  $\mathbf{B}_\mu$ along BNN bonds of length $\ell_\mu$ and exact endpoint matching
  $\psi_{m,u}(\ell_\mu) = \psi_{m+\mu,d}(0)$ and $\psi_{m,d}(\ell_\mu) = \psi_{m-\mu,u}(0)$.
- `resonanceDenom`, `leadToBondCoupling`, `leadTransmission`, `interfaceScatteringMatrix`,
  `resonanceDenom_ne_zero_iff`: $\Omega = 2(e^{-ik\ell_\mu} - \cos(\kappa_y\mu\ell))$, the
  coupling matrix $\boldsymbol{\rho}_\mu$, the lead transmission coefficient $t_\mu$, and the
  reduced matrix $\mathbf{S}_\mu$.
- `bnn_elimination_scattering`, `transmittance_add_reflectance_eq_one`,
  `interfaceScatteringMatrix_mem_unitaryGroup`: exact Schur elimination of the internal bonds
  when $\Omega \neq 0$, energy conservation $|t_\mu|^2 + |t_\mu - 1|^2 = 1$, and unitarity
  $\mathbf{S}_\mu \in U(2)$.

## Source correspondence

- `main.tex` (`\label{sec: Filter Formulation}`,
  `arXiv:2410.17329v1`):
  - Eqs. (8)--(10) & `\eqref{Bloch condition definition 2}`: `bondBlochMatrix`,
    `bond_endpoint_matching_of_bloch`.
  - `\eqref{Coupling equation}`--`\eqref{Transmission}`: `resonanceDenom`, `leadToBondCoupling`,
    `leadTransmission`, `interfaceScatteringMatrix`, `bnn_elimination_scattering`,
    `transmittance_add_reflectance_eq_one`, `interfaceScatteringMatrix_mem_unitaryGroup`.
-/

@[expose] public section

namespace Papers.arxiv_2410_17329

open Complex Matrix

/-- The $2 \times 2$ Bloch propagation matrix along the BNN bonds of length $\ell_\mu$:
$$\mathbf{B}_\mu(k, \kappa_y) = e^{ik\ell_\mu} \begin{pmatrix} 0 & e^{-i\kappa_y\mu\ell} \\
e^{i\kappa_y\mu\ell} & 0 \end{pmatrix}.$$ -/
noncomputable def bondBlochMatrix (μ : ℕ) (ℓ ℓμ κy k : ℝ) : Matrix LeadDir LeadDir ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | .l, .r => exp (I * (k : ℂ) * (ℓμ : ℂ)) * exp (-I * (κy : ℂ) * (μ : ℂ) * (ℓ : ℂ))
    | .r, .l => exp (I * (k : ℂ) * (ℓμ : ℂ)) * exp (I * (κy : ℂ) * (μ : ℂ) * (ℓ : ℂ))
    | _, _ => 0

lemma bondBlochMatrix_def (μ : ℕ) (ℓ ℓμ κy k : ℝ) :
    bondBlochMatrix μ ℓ ℓμ κy k = Matrix.of fun i j : LeadDir ↦ match i, j with
      | .l, .r => exp (I * (k : ℂ) * (ℓμ : ℂ)) * exp (-I * (κy : ℂ) * (μ : ℂ) * (ℓ : ℂ))
      | .r, .l => exp (I * (k : ℂ) * (ℓμ : ℂ)) * exp (I * (κy : ℂ) * (μ : ℂ) * (ℓ : ℂ))
      | _, _ => 0 := rfl

@[simp]
lemma bondBlochMatrix_ll (μ : ℕ) (ℓ ℓμ κy k : ℝ) :
    bondBlochMatrix μ ℓ ℓμ κy k .l .l = 0 := rfl

@[simp]
lemma bondBlochMatrix_rr (μ : ℕ) (ℓ ℓμ κy k : ℝ) :
    bondBlochMatrix μ ℓ ℓμ κy k .r .r = 0 := rfl

@[simp]
lemma bondBlochMatrix_lr (μ : ℕ) (ℓ ℓμ κy k : ℝ) :
    bondBlochMatrix μ ℓ ℓμ κy k .l .r =
      exp (I * (k : ℂ) * (ℓμ : ℂ)) * exp (-I * (κy : ℂ) * (μ : ℂ) * (ℓ : ℂ)) := rfl

@[simp]
lemma bondBlochMatrix_rl (μ : ℕ) (ℓ ℓμ κy k : ℝ) :
    bondBlochMatrix μ ℓ ℓμ κy k .r .l =
      exp (I * (k : ℂ) * (ℓμ : ℂ)) * exp (I * (κy : ℂ) * (μ : ℂ) * (ℓ : ℂ)) := rfl

/-- The Bloch bond propagation law $\mathbf{b}_{du}^{\mathrm{in}} = \mathbf{B}_\mu
\mathbf{b}_{du}^{\mathrm{out}}$ implies exact wavefunction continuity across opposite ends of
every BNN bond: $\psi_{m,u}(\ell_\mu) = \psi_{m+\mu,d}(0)$ and $\psi_{m,d}(\ell_\mu) =
\psi_{m-\mu,u}(0)$ for all $m \in \mathbb{Z}$. -/
theorem bond_endpoint_matching_of_bloch {μ : ℕ} {ℓ ℓμ κy k : ℝ} {bOut bIn : EdgeDir → ℂ}
    (hbloch : bondBlock bIn = bondBlochMatrix μ ℓ ℓμ κy k *ᵥ bondBlock bOut) (m : ℤ) :
    edgeWave ℓ κy k (bOut .u) (bIn .u) m ℓμ =
      edgeWave ℓ κy k (bOut .d) (bIn .d) (m + (μ : ℤ)) 0 ∧
    edgeWave ℓ κy k (bOut .d) (bIn .d) m ℓμ =
      edgeWave ℓ κy k (bOut .u) (bIn .u) (m - (μ : ℤ)) 0 := by
  have hd : bIn .d =
      exp (I * (k : ℂ) * (ℓμ : ℂ)) * exp (-I * (κy : ℂ) * (μ : ℂ) * (ℓ : ℂ)) * bOut .u := by
    have h := congr_fun hbloch .l
    simp only [bondBlock_l, bondBlock_r, Matrix.mulVec, dotProduct, sum_leadDir,
      bondBlochMatrix_ll, bondBlochMatrix_lr, zero_mul, zero_add] at h
    exact h
  have hu : bIn .u =
      exp (I * (k : ℂ) * (ℓμ : ℂ)) * exp (I * (κy : ℂ) * (μ : ℂ) * (ℓ : ℂ)) * bOut .d := by
    have h := congr_fun hbloch .r
    simp only [bondBlock_l, bondBlock_r, Matrix.mulVec, dotProduct, sum_leadDir,
      bondBlochMatrix_rl, bondBlochMatrix_rr, zero_mul, add_zero] at h
    exact h
  have hexp_pm :
      exp (I * (κy : ℂ) * (μ : ℂ) * (ℓ : ℂ)) * exp (-I * (κy : ℂ) * (μ : ℂ) * (ℓ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hexp_k :
      exp (I * (k : ℂ) * (ℓμ : ℂ)) * exp (-I * (k : ℂ) * (ℓμ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  refine ⟨?_, ?_⟩
  · rw [edgeWave_zero, edgeWave_def, hd, hu]
    have hphase :
        exp (I * (κy : ℂ) * (((m + (μ : ℤ) : ℤ) : ℂ)) * (ℓ : ℂ)) =
          exp (I * (κy : ℂ) * (m : ℂ) * (ℓ : ℂ)) * exp (I * (κy : ℂ) * (μ : ℂ) * (ℓ : ℂ)) := by
      push_cast; rw [← Complex.exp_add]; congr 1; ring
    rw [hphase]
    linear_combination
      exp (I * (κy : ℂ) * (m : ℂ) * (ℓ : ℂ)) * exp (I * (κy : ℂ) * (μ : ℂ) * (ℓ : ℂ)) *
        bOut .d * hexp_k -
      exp (I * (κy : ℂ) * (m : ℂ) * (ℓ : ℂ)) * exp (I * (k : ℂ) * (ℓμ : ℂ)) * bOut .u * hexp_pm
  · rw [edgeWave_zero, edgeWave_def, hd, hu]
    have hphase :
        exp (I * (κy : ℂ) * (((m - (μ : ℤ) : ℤ) : ℂ)) * (ℓ : ℂ)) =
          exp (I * (κy : ℂ) * (m : ℂ) * (ℓ : ℂ)) * exp (-I * (κy : ℂ) * (μ : ℂ) * (ℓ : ℂ)) := by
      push_cast; rw [← Complex.exp_add]; congr 1; ring
    rw [hphase]
    linear_combination
      exp (I * (κy : ℂ) * (m : ℂ) * (ℓ : ℂ)) * exp (-I * (κy : ℂ) * (μ : ℂ) * (ℓ : ℂ)) *
        bOut .u * hexp_k -
      exp (I * (κy : ℂ) * (m : ℂ) * (ℓ : ℂ)) * exp (I * (k : ℂ) * (ℓμ : ℂ)) * bOut .d * hexp_pm

/-- Resonance denominator $\Omega = 2\left(e^{-ik\ell_\mu} - \cos(\kappa_y\mu\ell)\right)$
governing the Schur-complement elimination of the internal BNN bond amplitudes. -/
noncomputable def resonanceDenom (μ : ℕ) (ℓ ℓμ κy k : ℝ) : ℂ :=
  2 * (exp (-I * (k : ℂ) * (ℓμ : ℂ)) - (Real.cos (κy * (μ : ℝ) * ℓ) : ℂ))

lemma resonanceDenom_def (μ : ℕ) (ℓ ℓμ κy k : ℝ) :
    resonanceDenom μ ℓ ℓμ κy k =
      2 * (exp (-I * (k : ℂ) * (ℓμ : ℂ)) - (Real.cos (κy * (μ : ℝ) * ℓ) : ℂ)) := rfl

/-- The $2 \times 2$ lead-to-bond coupling matrix $\boldsymbol{\rho}_\mu$ mapping incoming lead
amplitudes $(b_l^{\mathrm{in}}, b_r^{\mathrm{in}})$ to incoming bond amplitudes
$(b_d^{\mathrm{in}}, b_u^{\mathrm{in}})$:
$$\boldsymbol{\rho}_\mu = \frac{1}{\Omega}\begin{pmatrix}
e^{-i\kappa_y\mu\ell} - e^{ik\ell_\mu} & e^{-i\kappa_y\mu\ell} - e^{ik\ell_\mu} \\
e^{i\kappa_y\mu\ell} - e^{ik\ell_\mu} & e^{i\kappa_y\mu\ell} - e^{ik\ell_\mu}
\end{pmatrix}.$$ -/
noncomputable def leadToBondCoupling (μ : ℕ) (ℓ ℓμ κy k : ℝ) : Matrix LeadDir LeadDir ℂ :=
  (resonanceDenom μ ℓ ℓμ κy k)⁻¹ •
    Matrix.of fun i _ ↦ match i with
      | .l => exp (-I * (κy : ℂ) * (μ : ℂ) * (ℓ : ℂ)) - exp (I * (k : ℂ) * (ℓμ : ℂ))
      | .r => exp (I * (κy : ℂ) * (μ : ℂ) * (ℓ : ℂ)) - exp (I * (k : ℂ) * (ℓμ : ℂ))

lemma leadToBondCoupling_def (μ : ℕ) (ℓ ℓμ κy k : ℝ) :
    leadToBondCoupling μ ℓ ℓμ κy k =
      (resonanceDenom μ ℓ ℓμ κy k)⁻¹ •
        Matrix.of fun i (_ : LeadDir) ↦ match i with
          | .l => exp (-I * (κy : ℂ) * (μ : ℂ) * (ℓ : ℂ)) - exp (I * (k : ℂ) * (ℓμ : ℂ))
          | .r => exp (I * (κy : ℂ) * (μ : ℂ) * (ℓ : ℂ)) - exp (I * (k : ℂ) * (ℓμ : ℂ)) := rfl

@[simp]
lemma leadToBondCoupling_l (μ : ℕ) (ℓ ℓμ κy k : ℝ) (j : LeadDir) :
    leadToBondCoupling μ ℓ ℓμ κy k .l j =
      (exp (-I * (κy : ℂ) * (μ : ℂ) * (ℓ : ℂ)) - exp (I * (k : ℂ) * (ℓμ : ℂ))) /
        resonanceDenom μ ℓ ℓμ κy k := by
  simp [leadToBondCoupling_def, div_eq_mul_inv, mul_comm]

@[simp]
lemma leadToBondCoupling_r (μ : ℕ) (ℓ ℓμ κy k : ℝ) (j : LeadDir) :
    leadToBondCoupling μ ℓ ℓμ κy k .r j =
      (exp (I * (κy : ℂ) * (μ : ℂ) * (ℓ : ℂ)) - exp (I * (k : ℂ) * (ℓμ : ℂ))) /
        resonanceDenom μ ℓ ℓμ κy k := by
  simp [leadToBondCoupling_def, div_eq_mul_inv, mul_comm]

/-- The lead transmission coefficient $t_\mu$ across the BNN interface:
$$t_\mu = \frac{i\sin(k\ell_\mu)}{\cos(\kappa_y\mu\ell) - \cos(k\ell_\mu) + i\sin(k\ell_\mu)}.$$ -/
noncomputable def leadTransmission (μ : ℕ) (ℓ ℓμ κy k : ℝ) : ℂ :=
  (I * (Real.sin (k * ℓμ) : ℂ)) /
    ((Real.cos (κy * (μ : ℝ) * ℓ) : ℂ) - (Real.cos (k * ℓμ) : ℂ) +
      I * (Real.sin (k * ℓμ) : ℂ))

lemma leadTransmission_def (μ : ℕ) (ℓ ℓμ κy k : ℝ) :
    leadTransmission μ ℓ ℓμ κy k =
      (I * (Real.sin (k * ℓμ) : ℂ)) /
        ((Real.cos (κy * (μ : ℝ) * ℓ) : ℂ) - (Real.cos (k * ℓμ) : ℂ) +
          I * (Real.sin (k * ℓμ) : ℂ)) := rfl

/-- The reduced $2 \times 2$ interface scattering matrix $\mathbf{S}_\mu$:
$$\mathbf{S}_\mu = \begin{pmatrix} t_\mu - 1 & t_\mu \\ t_\mu & t_\mu - 1 \end{pmatrix}.$$ -/
noncomputable def interfaceScatteringMatrix (μ : ℕ) (ℓ ℓμ κy k : ℝ) : Matrix LeadDir LeadDir ℂ :=
  let t := leadTransmission μ ℓ ℓμ κy k
  Matrix.of fun i j ↦ if i = j then t - 1 else t

lemma interfaceScatteringMatrix_def (μ : ℕ) (ℓ ℓμ κy k : ℝ) :
    interfaceScatteringMatrix μ ℓ ℓμ κy k =
      Matrix.of fun i j : LeadDir ↦
        if i = j then leadTransmission μ ℓ ℓμ κy k - 1 else leadTransmission μ ℓ ℓμ κy k := rfl

@[simp]
lemma interfaceScatteringMatrix_apply (μ : ℕ) (ℓ ℓμ κy k : ℝ) (i j : LeadDir) :
    interfaceScatteringMatrix μ ℓ ℓμ κy k i j =
      if i = j then leadTransmission μ ℓ ℓμ κy k - 1 else leadTransmission μ ℓ ℓμ κy k := rfl

private lemma exp_neg_mul_I (x : ℝ) :
    exp (-I * (x : ℂ)) = (Real.cos x : ℂ) - I * (Real.sin x : ℂ) := by
  have h : -I * (x : ℂ) = ((-x : ℝ) : ℂ) * I := by push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma exp_pos_mul_I (x : ℝ) :
    exp (I * (x : ℂ)) = (Real.cos x : ℂ) + I * (Real.sin x : ℂ) := by
  have h : I * (x : ℂ) = (x : ℂ) * I := by ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

private lemma resonanceDenom_eq_neg_two_denom (μ : ℕ) (ℓ ℓμ κy k : ℝ) :
    resonanceDenom μ ℓ ℓμ κy k =
      -2 * ((Real.cos (κy * (μ : ℝ) * ℓ) : ℂ) - (Real.cos (k * ℓμ) : ℂ) +
        I * (Real.sin (k * ℓμ) : ℂ)) := by
  rw [resonanceDenom_def]
  have hk : -I * (k : ℂ) * (ℓμ : ℂ) = -I * ((k * ℓμ : ℝ) : ℂ) := by push_cast; ring
  rw [hk, exp_neg_mul_I]
  ring

/-- Non-vanishing of $\Omega$ is equivalent to non-vanishing of the denominator of $t_\mu$. -/
theorem resonanceDenom_ne_zero_iff (μ : ℕ) (ℓ ℓμ κy k : ℝ) :
    resonanceDenom μ ℓ ℓμ κy k ≠ 0 ↔
      (Real.cos (κy * (μ : ℝ) * ℓ) : ℂ) - (Real.cos (k * ℓμ) : ℂ) +
        I * (Real.sin (k * ℓμ) : ℂ) ≠ 0 := by
  rw [resonanceDenom_eq_neg_two_denom]
  simp [neg_eq_zero]

private lemma two_cos_eq_exp_add (x : ℝ) :
    2 * (Real.cos x : ℂ) = exp (I * (x : ℂ)) + exp (-I * (x : ℂ)) := by
  rw [exp_pos_mul_I, exp_neg_mul_I]
  ring

private lemma two_I_sin_eq_exp_sub (x : ℝ) :
    2 * I * (Real.sin x : ℂ) = exp (I * (x : ℂ)) - exp (-I * (x : ℂ)) := by
  rw [exp_pos_mul_I, exp_neg_mul_I]
  ring

/-- Elimination of the internal BNN bond amplitudes: whenever $\Omega \neq 0$, a full amplitude
configuration satisfies the Kirchhoff--Neumann vertex scattering law and the BNN Bloch bond
propagation law if and only if $\mathbf{b}_{du}^{\mathrm{in}} = \boldsymbol{\rho}_\mu
\mathbf{b}_{lr}^{\mathrm{in}}$, $\mathbf{b}_{lr}^{\mathrm{out}} = \mathbf{S}_\mu
\mathbf{b}_{lr}^{\mathrm{in}}$, and $\mathbf{b}_{du}^{\mathrm{out}}$ is given by the vertex bond
block equation. -/
theorem bnn_elimination_scattering {μ : ℕ} {ℓ ℓμ κy k : ℝ}
    (hΩ : resonanceDenom μ ℓ ℓμ κy k ≠ 0) (bOut bIn : EdgeDir → ℂ) :
    (bOut = vertexScatteringMatrix *ᵥ bIn ∧
      bondBlock bIn = bondBlochMatrix μ ℓ ℓμ κy k *ᵥ bondBlock bOut) ↔
    (bondBlock bIn = leadToBondCoupling μ ℓ ℓμ κy k *ᵥ leadBlock bIn ∧
      leadBlock bOut = interfaceScatteringMatrix μ ℓ ℓμ κy k *ᵥ leadBlock bIn ∧
      bondBlock bOut =
        offDiagBlockMatrix *ᵥ leadBlock bIn + diagBlockMatrix *ᵥ bondBlock bIn) := by
  set α : ℂ := exp (I * (k : ℂ) * (ℓμ : ℂ))
  set αinv : ℂ := exp (-I * (k : ℂ) * (ℓμ : ℂ))
  set β : ℂ := exp (I * (κy : ℂ) * (μ : ℂ) * (ℓ : ℂ))
  set βinv : ℂ := exp (-I * (κy : ℂ) * (μ : ℂ) * (ℓ : ℂ))
  have hα : α * αinv = 1 := by
    dsimp [α, αinv]; rw [← Complex.exp_add]; simp
  have hβ : β * βinv = 1 := by
    dsimp [β, βinv]; rw [← Complex.exp_add]; simp
  have h2cosθ : 2 * (Real.cos (κy * (μ : ℝ) * ℓ) : ℂ) = β + βinv := by
    have h1 : I * ((κy * (μ : ℝ) * ℓ : ℝ) : ℂ) = I * (κy : ℂ) * (μ : ℂ) * (ℓ : ℂ) := by
      push_cast; ring
    have h2 : -I * ((κy * (μ : ℝ) * ℓ : ℝ) : ℂ) = -I * (κy : ℂ) * (μ : ℂ) * (ℓ : ℂ) := by
      push_cast; ring
    have h := two_cos_eq_exp_add (κy * (μ : ℝ) * ℓ)
    rw [h1, h2] at h
    exact h
  have h2Isinφ : 2 * I * (Real.sin (k * ℓμ) : ℂ) = α - αinv := by
    have h1 : I * ((k * ℓμ : ℝ) : ℂ) = I * (k : ℂ) * (ℓμ : ℂ) := by push_cast; ring
    have h2 : -I * ((k * ℓμ : ℝ) : ℂ) = -I * (k : ℂ) * (ℓμ : ℂ) := by push_cast; ring
    have h := two_I_sin_eq_exp_sub (k * ℓμ)
    rw [h1, h2] at h
    exact h
  have hΩ_eq : resonanceDenom μ ℓ ℓμ κy k = 2 * αinv - (β + βinv) := by
    rw [resonanceDenom_def]
    change 2 * (αinv - (Real.cos (κy * (μ : ℝ) * ℓ) : ℂ)) = 2 * αinv - (β + βinv)
    linear_combination -h2cosθ
  have hD : (Real.cos (κy * (μ : ℝ) * ℓ) : ℂ) - (Real.cos (k * ℓμ) : ℂ) +
      I * (Real.sin (k * ℓμ) : ℂ) ≠ 0 :=
    (resonanceDenom_ne_zero_iff μ ℓ ℓμ κy k).mp hΩ
  have ht_eq : leadTransmission μ ℓ ℓμ κy k = -(α - αinv) / resonanceDenom μ ℓ ℓμ κy k := by
    rw [leadTransmission_def, div_eq_div_iff hD hΩ, resonanceDenom_eq_neg_two_denom]
    calc
      I * (Real.sin (k * ℓμ) : ℂ) *
          (-2 * ((Real.cos (κy * (μ : ℝ) * ℓ) : ℂ) - (Real.cos (k * ℓμ) : ℂ) +
            I * (Real.sin (k * ℓμ) : ℂ)))
        = -(2 * I * (Real.sin (k * ℓμ) : ℂ)) *
            ((Real.cos (κy * (μ : ℝ) * ℓ) : ℂ) - (Real.cos (k * ℓμ) : ℂ) +
              I * (Real.sin (k * ℓμ) : ℂ)) := by ring
      _ = -(α - αinv) *
            ((Real.cos (κy * (μ : ℝ) * ℓ) : ℂ) - (Real.cos (k * ℓμ) : ℂ) +
              I * (Real.sin (k * ℓμ) : ℂ)) := by rw [h2Isinφ]
  have hρl : (leadToBondCoupling μ ℓ ℓμ κy k *ᵥ leadBlock bIn) .l =
      (βinv - α) * (bIn .l + bIn .r) / resonanceDenom μ ℓ ℓμ κy k := by
    simp only [Matrix.mulVec, dotProduct, sum_leadDir, leadToBondCoupling_l, leadBlock_l,
      leadBlock_r]
    change (βinv - α) / resonanceDenom μ ℓ ℓμ κy k * bIn .l +
        (βinv - α) / resonanceDenom μ ℓ ℓμ κy k * bIn .r = _
    ring
  have hρr : (leadToBondCoupling μ ℓ ℓμ κy k *ᵥ leadBlock bIn) .r =
      (β - α) * (bIn .l + bIn .r) / resonanceDenom μ ℓ ℓμ κy k := by
    simp only [Matrix.mulVec, dotProduct, sum_leadDir, leadToBondCoupling_r, leadBlock_l,
      leadBlock_r]
    change (β - α) / resonanceDenom μ ℓ ℓμ κy k * bIn .l +
        (β - α) / resonanceDenom μ ℓ ℓμ κy k * bIn .r = _
    ring
  rw [vertexScattering_block_iff]
  constructor
  · rintro ⟨⟨hlead, hbond⟩, hbloch⟩
    have hbl := congr_fun hbond .l
    have hbr := congr_fun hbond .r
    have hml := congr_fun hbloch .l
    have hmr := congr_fun hbloch .r
    simp only [Pi.add_apply, leadBlock_l, leadBlock_r, bondBlock_l, bondBlock_r,
      diagBlockMatrix_apply, offDiagBlockMatrix_apply, Matrix.mulVec, dotProduct, sum_leadDir,
      reduceCtorEq, ↓reduceIte] at hbl hbr
    simp only [bondBlock_l, bondBlock_r, bondBlochMatrix_ll, bondBlochMatrix_lr,
      bondBlochMatrix_rl, bondBlochMatrix_rr, Matrix.mulVec, dotProduct, sum_leadDir,
      zero_mul, zero_add, add_zero] at hml hmr
    change bIn .d = α * βinv * bOut .u at hml
    change bIn .u = α * β * bOut .d at hmr
    have eq1 : 2 * αinv * bIn .d = βinv * (bIn .l + bIn .r + bIn .d - bIn .u) := by
      have h1 : 2 * αinv * bIn .d = 2 * (α * αinv) * βinv * bOut .u := by
        rw [hml]; ring
      rw [h1, hα, hbr]; ring
    have eq2 : 2 * αinv * bIn .u = β * (bIn .l + bIn .r - bIn .d + bIn .u) := by
      have h2 : 2 * αinv * bIn .u = 2 * (α * αinv) * β * bOut .d := by
        rw [hmr]; ring
      rw [h2, hα, hbl]; ring
    have hα_ne : α ≠ 0 := Complex.exp_ne_zero _
    have hβ_ne : β ≠ 0 := Complex.exp_ne_zero _
    have hαinv_eq : αinv = α⁻¹ := eq_inv_of_mul_eq_one_right hα
    have hβinv_eq : βinv = β⁻¹ := eq_inv_of_mul_eq_one_right hβ
    have hkey_d : resonanceDenom μ ℓ ℓμ κy k * bIn .d = (βinv - α) * (bIn .l + bIn .r) := by
      rw [hΩ_eq]
      have eq1' := eq1
      have eq2' := eq2
      simp only [hαinv_eq, hβinv_eq] at eq1' eq2' ⊢
      field_simp [hα_ne, hβ_ne] at eq1' eq2' ⊢
      linear_combination (1 / 2 : ℂ) * (2 - α * β) * eq1' - (1 / 2 : ℂ) * α * eq2'
    have hkey_u : resonanceDenom μ ℓ ℓμ κy k * bIn .u = (β - α) * (bIn .l + bIn .r) := by
      rw [hΩ_eq]
      have eq1' := eq1
      have eq2' := eq2
      simp only [hαinv_eq, hβinv_eq] at eq1' eq2' ⊢
      field_simp [hα_ne, hβ_ne] at eq1' eq2' ⊢
      linear_combination -(1 / 2 : ℂ) * (α * β) * eq1' + (1 / 2 : ℂ) * (2 * β - α) * eq2'
    have hkey_sum :
        resonanceDenom μ ℓ ℓμ κy k * (bIn .d + bIn .u) =
          (β + βinv - 2 * α) * (bIn .l + bIn .r) := by
      linear_combination hkey_d + hkey_u
    have hbIn_d : bIn .d = (leadToBondCoupling μ ℓ ℓμ κy k *ᵥ leadBlock bIn) .l := by
      rw [hρl, eq_div_iff hΩ, mul_comm]
      exact hkey_d
    have hbIn_u : bIn .u = (leadToBondCoupling μ ℓ ℓμ κy k *ᵥ leadBlock bIn) .r := by
      rw [hρr, eq_div_iff hΩ, mul_comm]
      exact hkey_u
    refine ⟨?_, ?_, hbond⟩
    · ext s; cases s
      · exact hbIn_d
      · exact hbIn_u
    · ext s
      have hleads := congr_fun hlead s
      cases s
      · simp only [Pi.add_apply, leadBlock_l, leadBlock_r, bondBlock_l, bondBlock_r,
          diagBlockMatrix_apply, offDiagBlockMatrix_apply, interfaceScatteringMatrix_apply,
          Matrix.mulVec, dotProduct, sum_leadDir, reduceCtorEq, ↓reduceIte] at hleads ⊢
        rw [hleads, ht_eq]
        apply mul_left_cancel₀ hΩ
        have hdiv : resonanceDenom μ ℓ ℓμ κy k * (-(α - αinv) / resonanceDenom μ ℓ ℓμ κy k) =
            -(α - αinv) := mul_div_cancel₀ _ hΩ
        have hlhs :
            resonanceDenom μ ℓ ℓμ κy k *
              (-(1 / 2 : ℂ) * bIn .l + (1 / 2 : ℂ) * bIn .r +
                ((1 / 2 : ℂ) * bIn .d + (1 / 2 : ℂ) * bIn .u)) =
            (1 / 2 : ℂ) * resonanceDenom μ ℓ ℓμ κy k * (-bIn .l + bIn .r) +
              (1 / 2 : ℂ) * (resonanceDenom μ ℓ ℓμ κy k * (bIn .d + bIn .u)) := by ring
        have hrhs :
            resonanceDenom μ ℓ ℓμ κy k *
              ((-(α - αinv) / resonanceDenom μ ℓ ℓμ κy k - 1) * bIn .l +
                -(α - αinv) / resonanceDenom μ ℓ ℓμ κy k * bIn .r) =
            resonanceDenom μ ℓ ℓμ κy k * (-(α - αinv) / resonanceDenom μ ℓ ℓμ κy k) *
              (bIn .l + bIn .r) - resonanceDenom μ ℓ ℓμ κy k * bIn .l := by ring
        rw [hlhs, hkey_sum, hrhs, hdiv, hΩ_eq]
        ring
      · simp only [Pi.add_apply, leadBlock_l, leadBlock_r, bondBlock_l, bondBlock_r,
          diagBlockMatrix_apply, offDiagBlockMatrix_apply, interfaceScatteringMatrix_apply,
          Matrix.mulVec, dotProduct, sum_leadDir, reduceCtorEq, ↓reduceIte] at hleads ⊢
        rw [hleads, ht_eq]
        apply mul_left_cancel₀ hΩ
        have hdiv : resonanceDenom μ ℓ ℓμ κy k * (-(α - αinv) / resonanceDenom μ ℓ ℓμ κy k) =
            -(α - αinv) := mul_div_cancel₀ _ hΩ
        have hlhs :
            resonanceDenom μ ℓ ℓμ κy k *
              ((1 / 2 : ℂ) * bIn .l + -(1 / 2 : ℂ) * bIn .r +
                ((1 / 2 : ℂ) * bIn .d + (1 / 2 : ℂ) * bIn .u)) =
            (1 / 2 : ℂ) * resonanceDenom μ ℓ ℓμ κy k * (bIn .l - bIn .r) +
              (1 / 2 : ℂ) * (resonanceDenom μ ℓ ℓμ κy k * (bIn .d + bIn .u)) := by ring
        have hrhs :
            resonanceDenom μ ℓ ℓμ κy k *
              (-(α - αinv) / resonanceDenom μ ℓ ℓμ κy k * bIn .l +
                (-(α - αinv) / resonanceDenom μ ℓ ℓμ κy k - 1) * bIn .r) =
            resonanceDenom μ ℓ ℓμ κy k * (-(α - αinv) / resonanceDenom μ ℓ ℓμ κy k) *
              (bIn .l + bIn .r) - resonanceDenom μ ℓ ℓμ κy k * bIn .r := by ring
        rw [hlhs, hkey_sum, hrhs, hdiv, hΩ_eq]
        ring
  · rintro ⟨hρ, hS, hbond⟩
    have hd_eq : bIn .d = (leadToBondCoupling μ ℓ ℓμ κy k *ᵥ leadBlock bIn) .l :=
      congr_fun hρ .l
    have hu_eq : bIn .u = (leadToBondCoupling μ ℓ ℓμ κy k *ᵥ leadBlock bIn) .r :=
      congr_fun hρ .r
    rw [hρl] at hd_eq
    rw [hρr] at hu_eq
    have hkey_d : resonanceDenom μ ℓ ℓμ κy k * bIn .d = (βinv - α) * (bIn .l + bIn .r) := by
      rw [hd_eq]; exact mul_div_cancel₀ _ hΩ
    have hkey_u : resonanceDenom μ ℓ ℓμ κy k * bIn .u = (β - α) * (bIn .l + bIn .r) := by
      rw [hu_eq]; exact mul_div_cancel₀ _ hΩ
    have hkey_sum :
        resonanceDenom μ ℓ ℓμ κy k * (bIn .d + bIn .u) =
          (β + βinv - 2 * α) * (bIn .l + bIn .r) := by
      linear_combination hkey_d + hkey_u
    refine ⟨⟨?_, hbond⟩, ?_⟩
    · ext s
      have hSs := congr_fun hS s
      cases s
      · simp only [Pi.add_apply, leadBlock_l, leadBlock_r, bondBlock_l, bondBlock_r,
          diagBlockMatrix_apply, offDiagBlockMatrix_apply, interfaceScatteringMatrix_apply,
          Matrix.mulVec, dotProduct, sum_leadDir, reduceCtorEq, ↓reduceIte] at hSs ⊢
        rw [hSs, ht_eq]
        apply mul_left_cancel₀ hΩ
        have hdiv : resonanceDenom μ ℓ ℓμ κy k * (-(α - αinv) / resonanceDenom μ ℓ ℓμ κy k) =
            -(α - αinv) := mul_div_cancel₀ _ hΩ
        have hrhs :
            resonanceDenom μ ℓ ℓμ κy k *
              (-(1 / 2 : ℂ) * bIn .l + (1 / 2 : ℂ) * bIn .r +
                ((1 / 2 : ℂ) * bIn .d + (1 / 2 : ℂ) * bIn .u)) =
            (1 / 2 : ℂ) * resonanceDenom μ ℓ ℓμ κy k * (-bIn .l + bIn .r) +
              (1 / 2 : ℂ) * (resonanceDenom μ ℓ ℓμ κy k * (bIn .d + bIn .u)) := by ring
        have hlhs :
            resonanceDenom μ ℓ ℓμ κy k *
              ((-(α - αinv) / resonanceDenom μ ℓ ℓμ κy k - 1) * bIn .l +
                -(α - αinv) / resonanceDenom μ ℓ ℓμ κy k * bIn .r) =
            resonanceDenom μ ℓ ℓμ κy k * (-(α - αinv) / resonanceDenom μ ℓ ℓμ κy k) *
              (bIn .l + bIn .r) - resonanceDenom μ ℓ ℓμ κy k * bIn .l := by ring
        rw [hlhs, hrhs, hkey_sum, hdiv, hΩ_eq]
        ring
      · simp only [Pi.add_apply, leadBlock_l, leadBlock_r, bondBlock_l, bondBlock_r,
          diagBlockMatrix_apply, offDiagBlockMatrix_apply, interfaceScatteringMatrix_apply,
          Matrix.mulVec, dotProduct, sum_leadDir, reduceCtorEq, ↓reduceIte] at hSs ⊢
        rw [hSs, ht_eq]
        apply mul_left_cancel₀ hΩ
        have hdiv : resonanceDenom μ ℓ ℓμ κy k * (-(α - αinv) / resonanceDenom μ ℓ ℓμ κy k) =
            -(α - αinv) := mul_div_cancel₀ _ hΩ
        have hrhs :
            resonanceDenom μ ℓ ℓμ κy k *
              ((1 / 2 : ℂ) * bIn .l + -(1 / 2 : ℂ) * bIn .r +
                ((1 / 2 : ℂ) * bIn .d + (1 / 2 : ℂ) * bIn .u)) =
            (1 / 2 : ℂ) * resonanceDenom μ ℓ ℓμ κy k * (bIn .l - bIn .r) +
              (1 / 2 : ℂ) * (resonanceDenom μ ℓ ℓμ κy k * (bIn .d + bIn .u)) := by ring
        have hlhs :
            resonanceDenom μ ℓ ℓμ κy k *
              (-(α - αinv) / resonanceDenom μ ℓ ℓμ κy k * bIn .l +
                (-(α - αinv) / resonanceDenom μ ℓ ℓμ κy k - 1) * bIn .r) =
            resonanceDenom μ ℓ ℓμ κy k * (-(α - αinv) / resonanceDenom μ ℓ ℓμ κy k) *
              (bIn .l + bIn .r) - resonanceDenom μ ℓ ℓμ κy k * bIn .r := by ring
        rw [hlhs, hrhs, hkey_sum, hdiv, hΩ_eq]
        ring
    · have hbl := congr_fun hbond .l
      have hbr := congr_fun hbond .r
      simp only [Pi.add_apply, leadBlock_l, leadBlock_r, bondBlock_l, bondBlock_r,
        diagBlockMatrix_apply, offDiagBlockMatrix_apply, Matrix.mulVec, dotProduct, sum_leadDir,
        reduceCtorEq, ↓reduceIte] at hbl hbr
      have hα_ne : α ≠ 0 := Complex.exp_ne_zero _
      have hβ_ne : β ≠ 0 := Complex.exp_ne_zero _
      have hαinv_eq : αinv = α⁻¹ := eq_inv_of_mul_eq_one_right hα
      have hβinv_eq : βinv = β⁻¹ := eq_inv_of_mul_eq_one_right hβ
      ext s; cases s
      · simp only [bondBlock_l, bondBlock_r, bondBlochMatrix_ll, bondBlochMatrix_lr,
          Matrix.mulVec, dotProduct, sum_leadDir, zero_mul, zero_add]
        change bIn .d = α * βinv * bOut .u
        rw [hbr]
        apply mul_left_cancel₀ hΩ
        have hrhs :
            resonanceDenom μ ℓ ℓμ κy k *
              (α * βinv *
                ((1 / 2 : ℂ) * bIn .l + (1 / 2 : ℂ) * bIn .r +
                  ((1 / 2 : ℂ) * bIn .d + -(1 / 2 : ℂ) * bIn .u))) =
            (1 / 2 : ℂ) * α * βinv *
              (resonanceDenom μ ℓ ℓμ κy k * (bIn .l + bIn .r) +
                resonanceDenom μ ℓ ℓμ κy k * bIn .d -
                resonanceDenom μ ℓ ℓμ κy k * bIn .u) := by ring
        rw [hrhs, hkey_d, hkey_u, hΩ_eq, hαinv_eq, hβinv_eq]
        field_simp [hα_ne, hβ_ne]
        ring
      · simp only [bondBlock_l, bondBlock_r, bondBlochMatrix_rl, bondBlochMatrix_rr,
          Matrix.mulVec, dotProduct, sum_leadDir, zero_mul, add_zero]
        change bIn .u = α * β * bOut .d
        rw [hbl]
        apply mul_left_cancel₀ hΩ
        have hrhs :
            resonanceDenom μ ℓ ℓμ κy k *
              (α * β *
                ((1 / 2 : ℂ) * bIn .l + (1 / 2 : ℂ) * bIn .r +
                  (-(1 / 2 : ℂ) * bIn .d + (1 / 2 : ℂ) * bIn .u))) =
            (1 / 2 : ℂ) * α * β *
              (resonanceDenom μ ℓ ℓμ κy k * (bIn .l + bIn .r) -
                resonanceDenom μ ℓ ℓμ κy k * bIn .d +
                resonanceDenom μ ℓ ℓμ κy k * bIn .u) := by ring
        rw [hrhs, hkey_d, hkey_u, hΩ_eq, hαinv_eq, hβinv_eq]
        field_simp [hα_ne, hβ_ne]
        ring

/-- Energy conservation across the leads: whenever $\Omega \neq 0$, the transmittance
$T = |t_\mu|^2$ and reflectance $R = |t_\mu - 1|^2$ satisfy $T + R = 1$. -/
theorem transmittance_add_reflectance_eq_one {μ : ℕ} {ℓ ℓμ κy k : ℝ}
    (hΩ : resonanceDenom μ ℓ ℓμ κy k ≠ 0) :
    ‖leadTransmission μ ℓ ℓμ κy k‖ ^ 2 + ‖leadTransmission μ ℓ ℓμ κy k - 1‖ ^ 2 = 1 := by
  set a : ℝ := Real.cos (κy * (μ : ℝ) * ℓ) - Real.cos (k * ℓμ)
  set b : ℝ := Real.sin (k * ℓμ)
  have hD : (a : ℂ) + I * (b : ℂ) ≠ 0 := by
    have h := (resonanceDenom_ne_zero_iff μ ℓ ℓμ κy k).mp hΩ
    simpa [a, b, Complex.ofReal_sub] using h
  have hnormD_pos : 0 < a ^ 2 + b ^ 2 := by
    by_contra hle
    push Not at hle
    have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    apply hD
    simp [ha0, hb0]
  have ht : leadTransmission μ ℓ ℓμ κy k = (I * (b : ℂ)) / ((a : ℂ) + I * (b : ℂ)) := by
    rw [leadTransmission_def]
    simp [a, b, Complex.ofReal_sub]
  have hr : leadTransmission μ ℓ ℓμ κy k - 1 = -(a : ℂ) / ((a : ℂ) + I * (b : ℂ)) := by
    rw [ht, div_sub_one hD]
    congr 1; ring
  have hnorm_num1 : ‖I * (b : ℂ)‖ ^ 2 = b ^ 2 := by
    rw [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnorm_num2 : ‖-(a : ℂ)‖ ^ 2 = a ^ 2 := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnorm_den : ‖(a : ℂ) + I * (b : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    have hre : ((a : ℂ) + I * (b : ℂ)).re = a := by simp
    have him : ((a : ℂ) + I * (b : ℂ)).im = b := by simp
    rw [Complex.normSq_apply, hre, him]
    ring
  rw [hr, ht, norm_div, norm_div, div_pow, div_pow, hnorm_num1, hnorm_num2, hnorm_den]
  have hne : a ^ 2 + b ^ 2 ≠ 0 := ne_of_gt hnormD_pos
  field_simp [hne]
  ring

/-- Whenever $\Omega \neq 0$, the $2 \times 2$ interface scattering matrix $\mathbf{S}_\mu$ is
unitary ($\mathbf{S}_\mu \in U(2)$). -/
theorem interfaceScatteringMatrix_mem_unitaryGroup {μ : ℕ} {ℓ ℓμ κy k : ℝ}
    (hΩ : resonanceDenom μ ℓ ℓμ κy k ≠ 0) :
    interfaceScatteringMatrix μ ℓ ℓμ κy k ∈ Matrix.unitaryGroup LeadDir ℂ := by
  set a : ℝ := Real.cos (κy * (μ : ℝ) * ℓ) - Real.cos (k * ℓμ)
  set b : ℝ := Real.sin (k * ℓμ)
  have hD : (a : ℂ) + I * (b : ℂ) ≠ 0 := by
    have h := (resonanceDenom_ne_zero_iff μ ℓ ℓμ κy k).mp hΩ
    simpa [a, b, Complex.ofReal_sub] using h
  have hDstar : (a : ℂ) - I * (b : ℂ) ≠ 0 := by
    intro h0
    have hconj : star ((a : ℂ) - I * (b : ℂ)) = 0 := by rw [h0, star_zero]
    simp only [star_sub, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I] at hconj
    apply hD
    linear_combination hconj
  have ht : leadTransmission μ ℓ ℓμ κy k = (I * (b : ℂ)) / ((a : ℂ) + I * (b : ℂ)) := by
    rw [leadTransmission_def]
    simp [a, b, Complex.ofReal_sub]
  have hr : leadTransmission μ ℓ ℓμ κy k - 1 = -(a : ℂ) / ((a : ℂ) + I * (b : ℂ)) := by
    rw [ht, div_sub_one hD]
    congr 1; ring
  have hstar_t : star (leadTransmission μ ℓ ℓμ κy k) =
      (-I * (b : ℂ)) / ((a : ℂ) - I * (b : ℂ)) := by
    rw [ht, star_div₀]
    simp only [star_mul, star_add, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    exact congrArg₂ (· / ·) (by ring) (by ring)
  have hstar_r : star (leadTransmission μ ℓ ℓμ κy k - 1) =
      -(a : ℂ) / ((a : ℂ) - I * (b : ℂ)) := by
    rw [hr, star_div₀]
    simp only [star_neg, star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    exact congrArg₂ (· / ·) (by ring) (by ring)
  have hI2 : (I : ℂ) ^ 2 = -1 := I_sq
  have hprod : ((a : ℂ) + I * (b : ℂ)) * ((a : ℂ) - I * (b : ℂ)) = (a : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
    calc ((a : ℂ) + I * (b : ℂ)) * ((a : ℂ) - I * (b : ℂ))
      _ = (a : ℂ) ^ 2 - I ^ 2 * (b : ℂ) ^ 2 := by ring
      _ = (a : ℂ) ^ 2 + (b : ℂ) ^ 2 := by rw [hI2]; ring
  have hdiag :
      (leadTransmission μ ℓ ℓμ κy k - 1) * star (leadTransmission μ ℓ ℓμ κy k - 1) +
        leadTransmission μ ℓ ℓμ κy k * star (leadTransmission μ ℓ ℓμ κy k) = 1 := by
    rw [hstar_r, hstar_t, hr, ht]
    have hprod_ne : ((a : ℂ) + I * (b : ℂ)) * ((a : ℂ) - I * (b : ℂ)) ≠ 0 := mul_ne_zero hD hDstar
    rw [div_mul_div_comm, div_mul_div_comm, ← add_div, div_eq_one_iff_eq hprod_ne, hprod]
    calc (-(a : ℂ)) * -(a : ℂ) + I * (b : ℂ) * (-I * (b : ℂ))
      _ = (a : ℂ) ^ 2 - I ^ 2 * (b : ℂ) ^ 2 := by ring
      _ = (a : ℂ) ^ 2 + (b : ℂ) ^ 2 := by rw [hI2]; ring
  have hoff :
      (leadTransmission μ ℓ ℓμ κy k - 1) * star (leadTransmission μ ℓ ℓμ κy k) +
        leadTransmission μ ℓ ℓμ κy k * star (leadTransmission μ ℓ ℓμ κy k - 1) = 0 := by
    rw [hstar_r, hstar_t, hr, ht, div_mul_div_comm, div_mul_div_comm, ← add_div]
    simp only [div_eq_zero_iff]
    left; ring
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  rw [Matrix.mul_apply, sum_leadDir]
  cases i <;> cases j <;>
    simp only [interfaceScatteringMatrix_apply, Matrix.star_apply, Matrix.one_apply,
      reduceCtorEq, ↓reduceIte]
  · exact hdiag
  · exact hoff
  · simpa [add_comm] using hoff
  · simpa [add_comm] using hdiag

end Papers.arxiv_2410_17329
