module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Golsa Ghiaasi, Bruno
   Clerckx, "Localized and Distributed Beyond Diagonal Reconfigurable Intelligent Surfaces with
   Lossy Interconnections: Modeling and Optimization", arXiv:2402.05881 (v1),
   https://arxiv.org/abs/2402.05881v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.Cayley

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.Compact

/-!
# General and Simplified Lossy BD-RIS Transmission-Line Circuit Models

This module formalizes the general $N$-port transmission-line admittance model of a BD-RIS with
lossy interconnections from Section IV and the three simplified models
from Section V of Nerini, Ghiaasi, and Clerckx (`arXiv:2402.05881v1`).

## Main declarations

- `Papers.arxiv_2402_05881.scatteringOfAdmittance`: scattering matrix
  $\boldsymbol{\Theta} = (\mathbf{I} + Z_0 \mathbf{Y})^{-1}(\mathbf{I} - Z_0 \mathbf{Y})$,
  bridged to `Matrix.cayley`, with symmetry, unitarity (for lossless $\mathbf{Y} = j\mathbf{B}$),
  and passivity contraction (for passive $\Re\{\mathbf{Y}\} \succeq 0$).
- `Papers.arxiv_2402_05881.telegrapherVoltage`, `Papers.arxiv_2402_05881.telegrapherCurrent`:
  sinusoidal steady-state telegrapher line solutions and ODE verification.
- `Papers.arxiv_2402_05881.shortCircuitInputImpedance`: input impedance
  $Z_{\mathrm{in}} =
  Z_0 \frac{e^{\gamma \ell} - e^{-\gamma \ell}}{e^{\gamma \ell} + e^{-\gamma \ell}}$
  of a short-circuited transmission line.
- `Papers.arxiv_2402_05881.lossyOffDiagAdmittance`,
  `Papers.arxiv_2402_05881.lossyDiagAdmittance`,
  `Papers.arxiv_2402_05881.generalLossyAdmittanceMatrix`: exact off-diagonal and diagonal
  entries of the general lossy BD-RIS admittance matrix $\mathbf{Y}$ derived from telegrapher
  equations and Kirchhoff's current law.
- `Papers.arxiv_2402_05881.modelAOffDiagAdmittance`,
  `Papers.arxiv_2402_05881.modelADiagAdmittance`,
  `Papers.arxiv_2402_05881.modelAOffDiagAdmittance_circle`,
  `Papers.arxiv_2402_05881.exists_reactance_modelAOffDiagAdmittance_eq`,
  `Papers.arxiv_2402_05881.tendsto_modelAOffDiagAdmittance_cocompact`,
  `Papers.arxiv_2402_05881.modelADiagAdmittance_re_pos`: Simplified Model A
  ($\ell_{n,m} = \frac{\pi}{\beta} K_{n,m}$), its punctured-circle locus in $\mathbb{C}$ and
  open-circuit limit, and strict positivity of $\Re\{[\mathbf{Y}]_{m,m}\}$.
- `Papers.arxiv_2402_05881.modelBOffDiagAdmittance`,
  `Papers.arxiv_2402_05881.modelBDiagAdmittance`: Simplified Model B ($\alpha = 0$, lossless
  interconnections of arbitrary length) and pure imaginariness of $\mathbf{Y}$.
- `Papers.arxiv_2402_05881.modelCOffDiagAdmittance`,
  `Papers.arxiv_2402_05881.modelCDiagAdmittance`: Simplified Model C ($\alpha = 0$ and
  $\ell_{n,m} = \frac{\pi}{\beta} K_{n,m}$) and equivalence to $\ell_{n,m} = 0$ for even
  $K_{n,m}$.

## Source correspondence

- `main.tex` (`arXiv:2402.05881v1`):
  - Section IV (`\label{sec:gen-model}`, `\eqref{eq:T(Y)}`–`\eqref{eq:Ym}`):
    `scatteringOfAdmittance`, `telegrapherVoltage`, `telegrapherCurrent`,
    `shortCircuitInputImpedance`, `forwardWaveAmplitude`, `lossyOffDiagAdmittance`,
    `lossyDiagAdmittance`, `generalLossyAdmittanceMatrix`.
  - Section V-A (`\label{sec:A}`, `\eqref{eq:Ynm-mult1}`–`\eqref{eq:Ym-mult2}`, `\eqref{eq:r}`):
    `modelAOffDiagAdmittance`, `modelACircleRadius`, `modelAOffDiagAdmittance_circle`,
    `modelAOffDiagAdmittance_ne_zero`, `abs_im_modelAOffDiagAdmittance_le_abs_radius`,
    `exists_reactance_modelAOffDiagAdmittance_eq`, `tendsto_modelAOffDiagAdmittance_cocompact`,
    `modelADiagAdmittance`, `modelADiagAdmittance_re`, `modelADiagAdmittance_re_pos`.
  - Section V-B (`\label{sec:B}`, `\eqref{eq:Ynm-lossless}`–`\eqref{eq:Ym-lossless2}`):
    `modelBOffDiagAdmittance`, `modelBDiagAdmittance`.
  - Section V-C (`\label{sec:C}`, `\eqref{eq:Ynm-ideal}`–`\eqref{eq:Ym-ideal2}`):
    `modelCOffDiagAdmittance`, `modelCDiagAdmittance`, `modelC_even_eq_zero_length`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_05881

open Complex Matrix
open scoped ComplexConjugate

/-! ### Scattering Matrix and Admittance Matrix Cayley Relation (Section IV) -/

/-- Scattering matrix $\boldsymbol{\Theta} = (\mathbf{I} + Z_0 \mathbf{Y})^{-1}
(\mathbf{I} - Z_0 \mathbf{Y})$ of an $N$-port network with reference impedance $Z_0$ and
admittance matrix $\mathbf{Y}$. -/
@[expose] def scatteringOfAdmittance {N : ℕ} (Z₀ : ℝ) (Y : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (1 + (Z₀ : ℂ) • Y)⁻¹ * (1 - (Z₀ : ℂ) • Y)

theorem scatteringOfAdmittance_def {N : ℕ} (Z₀ : ℝ) (Y : Matrix (Fin N) (Fin N) ℂ) :
    scatteringOfAdmittance Z₀ Y = (1 + (Z₀ : ℂ) • Y)⁻¹ * (1 - (Z₀ : ℂ) • Y) :=
  rfl

/-- Bridge between `scatteringOfAdmittance` and `Matrix.cayley`:
$\boldsymbol{\Theta} = \mathrm{cayley}(j Z_0 \mathbf{Y})$, since
$\mathrm{cayley}(\mathbf{A}) = (\mathbf{I} + j\mathbf{A})(\mathbf{I} - j\mathbf{A})^{-1}
= (\mathbf{I} - j\mathbf{A})^{-1}(\mathbf{I} + j\mathbf{A})$. -/
theorem scatteringOfAdmittance_eq_cayley {N : ℕ} (Z₀ : ℝ) (Y : Matrix (Fin N) (Fin N) ℂ) :
    scatteringOfAdmittance Z₀ Y = Matrix.cayley ((I * (Z₀ : ℂ)) • Y) := by
  rw [scatteringOfAdmittance, Matrix.cayley_eq_inv_mul]
  have hsmul : I • ((I * (Z₀ : ℂ)) • Y) = -((Z₀ : ℂ) • Y) := by
    rw [smul_smul]
    have hII : I * (I * (Z₀ : ℂ)) = -(Z₀ : ℂ) := by
      calc
        I * (I * (Z₀ : ℂ)) = (I * I) * (Z₀ : ℂ) := by ring
        _ = (-1) * (Z₀ : ℂ) := by rw [I_mul_I]
        _ = -(Z₀ : ℂ) := by ring
    rw [hII, neg_smul]
  rw [hsmul, sub_neg_eq_add, ← sub_eq_add_neg]

/-- Commutativity of $(\mathbf{I} + Z_0 \mathbf{Y})$ and $(\mathbf{I} - Z_0 \mathbf{Y})$, giving
$\boldsymbol{\Theta} = (\mathbf{I} - Z_0 \mathbf{Y})(\mathbf{I} + Z_0 \mathbf{Y})^{-1}$. -/
theorem scatteringOfAdmittance_eq_mul_inv {N : ℕ} (Z₀ : ℝ) (Y : Matrix (Fin N) (Fin N) ℂ) :
    scatteringOfAdmittance Z₀ Y = (1 - (Z₀ : ℂ) • Y) * (1 + (Z₀ : ℂ) • Y)⁻¹ := by
  rw [scatteringOfAdmittance_eq_cayley, Matrix.cayley_def]
  have hsmul : I • ((I * (Z₀ : ℂ)) • Y) = -((Z₀ : ℂ) • Y) := by
    rw [smul_smul]
    calc
      (I * (I * (Z₀ : ℂ))) • Y = ((I * I) * (Z₀ : ℂ)) • Y := by ring_nf
      _ = ((-1) * (Z₀ : ℂ)) • Y := by rw [I_mul_I]
      _ = -((Z₀ : ℂ) • Y) := by rw [neg_one_mul, neg_smul]
  rw [hsmul, sub_neg_eq_add, ← sub_eq_add_neg]

/-- If the admittance matrix $\mathbf{Y}$ is symmetric ($\mathbf{Y}^T = \mathbf{Y}$), then the
scattering matrix $\boldsymbol{\Theta} = (\mathbf{I} + Z_0 \mathbf{Y})^{-1}
(\mathbf{I} - Z_0 \mathbf{Y})$ is also symmetric ($\boldsymbol{\Theta}^T = \boldsymbol{\Theta}$). -/
theorem scatteringOfAdmittance_isSymm {N : ℕ} (Z₀ : ℝ) {Y : Matrix (Fin N) (Fin N) ℂ}
    (hY : Y.IsSymm) : (scatteringOfAdmittance Z₀ Y).IsSymm := by
  rw [Matrix.IsSymm, scatteringOfAdmittance_eq_mul_inv, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, Matrix.transpose_add, Matrix.transpose_sub,
    Matrix.transpose_one, Matrix.transpose_smul, hY.eq]
  rw [← scatteringOfAdmittance_def, scatteringOfAdmittance_eq_mul_inv]

/-- For a lossless reciprocal BD-RIS with purely imaginary symmetric admittance matrix
$\mathbf{Y} = j \mathbf{B}$ ($\mathbf{B} \in \mathbb{R}^{N \times N}$, $\mathbf{B}^T = \mathbf{B}$),
$\mathbf{I} + Z_0 \mathbf{Y}$ is invertible and $\boldsymbol{\Theta}$ is unitary. -/
theorem isUnit_det_one_add_pureImag {N : ℕ} (Z₀ : ℝ) {B : Matrix (Fin N) (Fin N) ℝ}
    (hB : B.IsSymm) :
    IsUnit (1 + (Z₀ : ℂ) • (I • B.map Complex.ofReal)).det := by
  let A : Matrix (Fin N) (Fin N) ℂ := -((Z₀ • B).map Complex.ofReal)
  have hA : A.IsHermitian := by
    have hsym : (-((Z₀ • B))).IsSymm := (hB.smul Z₀).neg
    rw [← Matrix.isHermitian_iff_isSymm] at hsym
    have hsemi : Function.Semiconj Complex.ofRealHom (starRingEnd ℝ) (starRingEnd ℂ) :=
      fun x ↦ by simp
    have hhm := hsym.map Complex.ofRealHom hsemi
    have heq : A = (-(Z₀ • B)).map Complex.ofRealHom := by
      ext i j; simp [A]
    rwa [heq]
  have h1 : 1 - I • A = 1 + (Z₀ : ℂ) • (I • B.map Complex.ofReal) := by
    ext i j
    simp [A]
    ring
  rw [← h1]
  exact hA.isUnit_det_one_sub_I_smul

/-- Unitarity of $\boldsymbol{\Theta} = (\mathbf{I} + j Z_0 \mathbf{B})^{-1}
(\mathbf{I} - j Z_0 \mathbf{B})$ for any real symmetric susceptance matrix $\mathbf{B}$. -/
theorem scatteringOfAdmittance_pureImag_mem_unitaryGroup {N : ℕ} (Z₀ : ℝ)
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.IsSymm) :
    scatteringOfAdmittance Z₀ (I • B.map Complex.ofReal) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  let A : Matrix (Fin N) (Fin N) ℂ := -((Z₀ • B).map Complex.ofReal)
  have hA : A.IsHermitian := by
    have hsym : (-((Z₀ • B))).IsSymm := (hB.smul Z₀).neg
    rw [← Matrix.isHermitian_iff_isSymm] at hsym
    have hsemi : Function.Semiconj Complex.ofRealHom (starRingEnd ℝ) (starRingEnd ℂ) :=
      fun x ↦ by simp
    have hhm := hsym.map Complex.ofRealHom hsemi
    have heq : A = (-(Z₀ • B)).map Complex.ofRealHom := by
      ext i j; simp [A]
    rwa [heq]
  have hsmul : (I * (Z₀ : ℂ)) • (I • B.map Complex.ofReal) = A := by
    ext i j
    simp only [A, Matrix.smul_apply, Matrix.neg_apply, Matrix.map_apply, smul_eq_mul]
    rw [mul_assoc, mul_left_comm (Z₀ : ℂ) I (B i j : ℂ), ← mul_assoc I I, I_mul_I]
    push_cast
    ring
  rw [scatteringOfAdmittance_eq_cayley, hsmul]
  exact hA.cayley_mem_unitaryGroup

private lemma re_star_dotProduct_map_ofReal_nonneg {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosSemidef) (v : Fin N → ℂ) :
    0 ≤ (star v ⬝ᵥ (G.map Complex.ofReal *ᵥ v)).re := by
  have hre : (star v ⬝ᵥ (G.map Complex.ofReal *ᵥ v)).re =
      (fun i ↦ (v i).re) ⬝ᵥ (G *ᵥ fun i ↦ (v i).re) +
        (fun i ↦ (v i).im) ⬝ᵥ (G *ᵥ fun i ↦ (v i).im) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Complex.star_def,
      Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hre]
  have hr : 0 ≤ (fun i ↦ (v i).re) ⬝ᵥ (G *ᵥ fun i ↦ (v i).re) :=
    hG.dotProduct_mulVec_nonneg (fun i ↦ (v i).re)
  have hi : 0 ≤ (fun i ↦ (v i).im) ⬝ᵥ (G *ᵥ fun i ↦ (v i).im) :=
    hG.dotProduct_mulVec_nonneg (fun i ↦ (v i).im)
  exact add_nonneg hr hi

private lemma re_I_mul_star_dotProduct_map_ofReal_eq_zero {N : ℕ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hB : B.IsSymm) (v : Fin N → ℂ) :
    (I * (star v ⬝ᵥ (B.map Complex.ofReal *ᵥ v))).re = 0 := by
  have hself : star (star v ⬝ᵥ (B.map Complex.ofReal *ᵥ v)) =
      star v ⬝ᵥ (B.map Complex.ofReal *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, star_sum,
      star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hB.apply j i]
    ring
  have him : (star v ⬝ᵥ (B.map Complex.ofReal *ᵥ v)).im = 0 :=
    Complex.conj_eq_iff_im.1 (by simpa [Complex.star_def] using hself)
  simp [Complex.mul_re, him]

/-- For any passive admittance matrix $\mathbf{Y} = \mathbf{G} + j\mathbf{B}$
($\mathbf{G} \succeq 0$ real symmetric, $\mathbf{B}$ real symmetric) and $Z_0 > 0$,
$\mathbf{I} + Z_0 \mathbf{Y}$ is nonsingular and $\boldsymbol{\Theta}$ is a contraction
($\|\boldsymbol{\Theta}\mathbf{v}\|_2 \le \|\mathbf{v}\|_2$). -/
theorem isUnit_det_one_add_of_posSemidef {N : ℕ} {Z₀ : ℝ} (hZ₀ : 0 < Z₀)
    {G B : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosSemidef) (hB : B.IsSymm) :
    IsUnit (1 + (Z₀ : ℂ) • (G.map Complex.ofReal + I • B.map Complex.ofReal)).det := by
  let M : Matrix (Fin N) (Fin N) ℂ :=
    1 + (Z₀ : ℂ) • (G.map Complex.ofReal + I • B.map Complex.ofReal)
  change IsUnit M.det
  rw [isUnit_iff_ne_zero, Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨v, hv0, hMv⟩
  apply hv0
  have hzero : star v ⬝ᵥ (M *ᵥ v) = 0 := by rw [hMv, dotProduct_zero]
  have hvv : (star v ⬝ᵥ v).re = ∑ i : Fin N, ‖v i‖ ^ 2 := by
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hM_expand : star v ⬝ᵥ (M *ᵥ v) =
      (star v ⬝ᵥ v) + (Z₀ : ℂ) * (star v ⬝ᵥ (G.map Complex.ofReal *ᵥ v)) +
        (Z₀ : ℂ) * (I * (star v ⬝ᵥ (B.map Complex.ofReal *ᵥ v))) := by
    simp only [M, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  have hre_quad : (star v ⬝ᵥ (M *ᵥ v)).re =
      (∑ i : Fin N, ‖v i‖ ^ 2) + Z₀ * (star v ⬝ᵥ (G.map Complex.ofReal *ᵥ v)).re := by
    rw [hM_expand, Complex.add_re, Complex.add_re, hvv, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, re_I_mul_star_dotProduct_map_ofReal_eq_zero hB v, mul_zero, add_zero]
  have hG_nonneg := re_star_dotProduct_map_ofReal_nonneg hG v
  have hsum_le : ∑ i : Fin N, ‖v i‖ ^ 2 ≤ 0 := by
    have hre0 : (star v ⬝ᵥ (M *ᵥ v)).re = 0 := by rw [hzero, Complex.zero_re]
    nlinarith
  have hsum_eq : ∑ i : Fin N, ‖v i‖ ^ 2 = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  ext i
  have hi0 : ‖v i‖ ^ 2 = 0 :=
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _) |>.1 hsum_eq i (Finset.mem_univ i)
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 hi0)

/-- Passivity contraction for the scattering matrix of a passive admittance matrix
$\mathbf{Y} = \mathbf{G} + j\mathbf{B}$ ($\mathbf{G} \succeq 0$, $\mathbf{B}^T = \mathbf{B}$,
$Z_0 > 0$): $\|\boldsymbol{\Theta}\mathbf{x}\|_2^2 \le \|\mathbf{x}\|_2^2$. -/
theorem norm_scatteringOfAdmittance_mulVec_le {N : ℕ} {Z₀ : ℝ} (hZ₀ : 0 < Z₀)
    {G B : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosSemidef) (hB : B.IsSymm) (x : Fin N → ℂ) :
    ∑ i : Fin N,
        ‖(scatteringOfAdmittance Z₀ (G.map Complex.ofReal + I • B.map Complex.ofReal) *ᵥ x) i‖ ^ 2 ≤
      ∑ i : Fin N, ‖x i‖ ^ 2 := by
  let Y : Matrix (Fin N) (Fin N) ℂ := G.map Complex.ofReal + I • B.map Complex.ofReal
  let M : Matrix (Fin N) (Fin N) ℂ := 1 + (Z₀ : ℂ) • Y
  let K : Matrix (Fin N) (Fin N) ℂ := 1 - (Z₀ : ℂ) • Y
  have hM : IsUnit M.det := isUnit_det_one_add_of_posSemidef hZ₀ hG hB
  let u : Fin N → ℂ := M⁻¹ *ᵥ x
  have hx : x = M *ᵥ u := by
    dsimp [u]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]
  have hΘx : scatteringOfAdmittance Z₀ Y *ᵥ x = K *ᵥ u := by
    rw [scatteringOfAdmittance_eq_mul_inv]
    change (K * M⁻¹) *ᵥ x = K *ᵥ u
    rw [Matrix.mulVec_mulVec]
  have hnorm_sq : ∀ z : Fin N → ℂ, ∑ i : Fin N, ‖z i‖ ^ 2 = (star z ⬝ᵥ z).re := by
    intro z
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hcross_eq : (star u ⬝ᵥ (Y *ᵥ u)).re + (star (Y *ᵥ u) ⬝ᵥ u).re =
      2 * (star u ⬝ᵥ (G.map Complex.ofReal *ᵥ u)).re := by
    have hconj : star (star u ⬝ᵥ (Y *ᵥ u)) = star (Y *ᵥ u) ⬝ᵥ u := by
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hre_sym : (star (Y *ᵥ u) ⬝ᵥ u).re = (star u ⬝ᵥ (Y *ᵥ u)).re := by
      rw [← hconj, Complex.star_def, Complex.conj_re]
    have hY_re : (star u ⬝ᵥ (Y *ᵥ u)).re = (star u ⬝ᵥ (G.map Complex.ofReal *ᵥ u)).re := by
      have hY_exp : star u ⬝ᵥ (Y *ᵥ u) =
          star u ⬝ᵥ (G.map Complex.ofReal *ᵥ u) +
            I * (star u ⬝ᵥ (B.map Complex.ofReal *ᵥ u)) := by
        simp only [Y, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
          smul_eq_mul]
      rw [hY_exp, Complex.add_re, re_I_mul_star_dotProduct_map_ofReal_eq_zero hB u, add_zero]
    rw [hre_sym, hY_re]
    ring
  have hquad_pos : star x ⬝ᵥ x =
      star u ⬝ᵥ u + ((Z₀ : ℂ) ^ 2) * (star (Y *ᵥ u) ⬝ᵥ (Y *ᵥ u)) +
        (Z₀ : ℂ) * (star u ⬝ᵥ (Y *ᵥ u) + star (Y *ᵥ u) ⬝ᵥ u) := by
    rw [hx]
    simp only [M, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, star_add, star_smul,
      Complex.star_def, Complex.conj_ofReal, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    ring
  have hquad_neg : star (K *ᵥ u) ⬝ᵥ (K *ᵥ u) =
      star u ⬝ᵥ u + ((Z₀ : ℂ) ^ 2) * (star (Y *ᵥ u) ⬝ᵥ (Y *ᵥ u)) -
        (Z₀ : ℂ) * (star u ⬝ᵥ (Y *ᵥ u) + star (Y *ᵥ u) ⬝ᵥ u) := by
    simp only [K, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, star_sub, star_smul,
      Complex.star_def, Complex.conj_ofReal, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    ring
  have hdiff_re : (star x ⬝ᵥ x).re - (star (K *ᵥ u) ⬝ᵥ (K *ᵥ u)).re =
      4 * Z₀ * (star u ⬝ᵥ (G.map Complex.ofReal *ᵥ u)).re := by
    have hdiff : star x ⬝ᵥ x - star (K *ᵥ u) ⬝ᵥ (K *ᵥ u) =
        ((2 * Z₀ : ℝ) : ℂ) * (star u ⬝ᵥ (Y *ᵥ u) + star (Y *ᵥ u) ⬝ᵥ u) := by
      rw [hquad_pos, hquad_neg]
      push_cast
      ring
    have hre_diff := congrArg Complex.re hdiff
    rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.add_re, hcross_eq] at hre_diff
    linarith
  have hG_nonneg := re_star_dotProduct_map_ofReal_nonneg hG u
  rw [hΘx, hnorm_sq (K *ᵥ u), hnorm_sq x]
  nlinarith

/-! ### Telegrapher Equations and General Lossy Admittance Matrix (Section IV) -/

/-- Sinusoidal steady-state voltage $V(z) = V_0^+ e^{-\gamma z} + V_0^- e^{\gamma z}$ along a
transmission line with propagation constant $\gamma \in \mathbb{C}$. -/
@[expose] def telegrapherVoltage (V0p V0m γ : ℂ) (z : ℝ) : ℂ :=
  V0p * Complex.exp (-γ * z) + V0m * Complex.exp (γ * z)

theorem telegrapherVoltage_def (V0p V0m γ : ℂ) (z : ℝ) :
    telegrapherVoltage V0p V0m γ z = V0p * Complex.exp (-γ * z) + V0m * Complex.exp (γ * z) :=
  rfl

/-- Sinusoidal steady-state current $I(z) = \frac{V_0^+ e^{-\gamma z} - V_0^- e^{\gamma z}}{Z_0}$
along a transmission line with characteristic impedance $Z_0 \in \mathbb{R}$. -/
@[expose] def telegrapherCurrent (V0p V0m γ : ℂ) (Z₀ : ℝ) (z : ℝ) : ℂ :=
  (V0p * Complex.exp (-γ * z) - V0m * Complex.exp (γ * z)) / (Z₀ : ℂ)

theorem telegrapherCurrent_def (V0p V0m γ : ℂ) (Z₀ : ℝ) (z : ℝ) :
    telegrapherCurrent V0p V0m γ Z₀ z =
      (V0p * Complex.exp (-γ * z) - V0m * Complex.exp (γ * z)) / (Z₀ : ℂ) :=
  rfl

/-- Telegrapher voltage ODE: $\frac{dV}{dz}(z) = -\gamma Z_0 I(z)$. -/
theorem hasDerivAt_telegrapherVoltage (V0p V0m γ : ℂ) {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) (z : ℝ) :
    HasDerivAt (telegrapherVoltage V0p V0m γ)
      (-γ * (Z₀ : ℂ) * telegrapherCurrent V0p V0m γ Z₀ z) z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ V0p * Complex.exp (-γ * t))
      (V0p * (Complex.exp (-γ * z) * (-γ))) z := by
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-γ * t))
        (Complex.exp (-γ * z) * (-γ)) z := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -γ * (t : ℂ)) (-γ) z := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := z)).const_mul (-γ)
      exact hlin.cexp
    exact hexp.const_mul V0p
  have h2 : HasDerivAt (fun t : ℝ ↦ V0m * Complex.exp (γ * t))
      (V0m * (Complex.exp (γ * z) * γ)) z := by
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (γ * t))
        (Complex.exp (γ * z) * γ) z := by
      have hlin : HasDerivAt (fun t : ℝ ↦ γ * (t : ℂ)) γ z := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := z)).const_mul γ
      exact hlin.cexp
    exact hexp.const_mul V0m
  have hsum := h1.add h2
  have hZ₀c : (Z₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ₀
  have hval : V0p * (Complex.exp (-γ * z) * (-γ)) + V0m * (Complex.exp (γ * z) * γ) =
      -γ * (Z₀ : ℂ) * telegrapherCurrent V0p V0m γ Z₀ z := by
    rw [telegrapherCurrent]
    field_simp [hZ₀c]
    ring
  rw [← hval]
  exact hsum

/-- Telegrapher current ODE: $\frac{dI}{dz}(z) = -\frac{\gamma}{Z_0} V(z)$. -/
theorem hasDerivAt_telegrapherCurrent (V0p V0m γ : ℂ) (Z₀ : ℝ) (z : ℝ) :
    HasDerivAt (telegrapherCurrent V0p V0m γ Z₀)
      (-(γ / (Z₀ : ℂ)) * telegrapherVoltage V0p V0m γ z) z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ V0p * Complex.exp (-γ * t))
      (V0p * (Complex.exp (-γ * z) * (-γ))) z := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -γ * (t : ℂ)) (-γ) z := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := z)).const_mul (-γ)
    exact hlin.cexp.const_mul V0p
  have h2 : HasDerivAt (fun t : ℝ ↦ V0m * Complex.exp (γ * t))
      (V0m * (Complex.exp (γ * z) * γ)) z := by
    have hlin : HasDerivAt (fun t : ℝ ↦ γ * (t : ℂ)) γ z := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := z)).const_mul γ
    exact hlin.cexp.const_mul V0m
  have hdiv := (h1.sub h2).div_const (Z₀ : ℂ)
  have hval : (V0p * (Complex.exp (-γ * z) * (-γ)) - V0m * (Complex.exp (γ * z) * γ)) /
      (Z₀ : ℂ) = -(γ / (Z₀ : ℂ)) * telegrapherVoltage V0p V0m γ z := by
    rw [telegrapherVoltage]
    ring
  rw [← hval]
  exact hdiv

/-- Short-circuit boundary condition $V(0) = 0 \iff V_0^- = -V_0^+$. -/
theorem telegrapherVoltage_zero_eq_zero_iff (V0p V0m γ : ℂ) :
    telegrapherVoltage V0p V0m γ 0 = 0 ↔ V0m = -V0p := by
  simp only [telegrapherVoltage, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  constructor
  · intro h; exact eq_neg_of_add_eq_zero_right h
  · intro h; rw [h, add_neg_cancel]

/-- Simplified voltage $V(z) = V_0^+(e^{-\gamma z} - e^{\gamma z})$ on a transmission line
terminated in a short circuit at $z = 0$. -/
theorem telegrapherVoltage_shortCircuit (V0p γ : ℂ) (z : ℝ) :
    telegrapherVoltage V0p (-V0p) γ z = V0p * (Complex.exp (-γ * z) - Complex.exp (γ * z)) := by
  simp [telegrapherVoltage]
  ring

/-- Simplified current $I(z) = \frac{V_0^+}{Z_0}(e^{-\gamma z} + e^{\gamma z})$ on a transmission
line terminated in a short circuit at $z = 0$. -/
theorem telegrapherCurrent_shortCircuit (V0p γ : ℂ) (Z₀ : ℝ) (z : ℝ) :
    telegrapherCurrent V0p (-V0p) γ Z₀ z =
      (V0p / (Z₀ : ℂ)) * (Complex.exp (-γ * z) + Complex.exp (γ * z)) := by
  simp [telegrapherCurrent]
  ring

/-- Input impedance $Z_{\mathrm{in}} = Z_0 \frac{e^{\gamma \ell} - e^{-\gamma \ell}}
{e^{\gamma \ell} + e^{-\gamma \ell}}$ at distance $\ell$ from a short-circuit termination. -/
@[expose] def shortCircuitInputImpedance (γ : ℂ) (Z₀ ℓ : ℝ) : ℂ :=
  (Z₀ : ℂ) * (Complex.exp (γ * ℓ) - Complex.exp (-γ * ℓ)) /
    (Complex.exp (γ * ℓ) + Complex.exp (-γ * ℓ))

theorem shortCircuitInputImpedance_def (γ : ℂ) (Z₀ ℓ : ℝ) :
    shortCircuitInputImpedance γ Z₀ ℓ =
      (Z₀ : ℂ) * (Complex.exp (γ * ℓ) - Complex.exp (-γ * ℓ)) /
        (Complex.exp (γ * ℓ) + Complex.exp (-γ * ℓ)) :=
  rfl

/-- Verification of $Z_{\mathrm{in}} = V(-\ell) / I(-\ell)$ for a short-circuited line. -/
theorem telegrapherVoltage_div_current_neg_eq_inputImpedance
    {V0p : ℂ} (hV : V0p ≠ 0) (γ : ℂ) {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) (ℓ : ℝ) :
    telegrapherVoltage V0p (-V0p) γ (-ℓ) / telegrapherCurrent V0p (-V0p) γ Z₀ (-ℓ) =
      shortCircuitInputImpedance γ Z₀ ℓ := by
  rw [telegrapherVoltage_shortCircuit, telegrapherCurrent_shortCircuit, shortCircuitInputImpedance]
  have hZ₀c : (Z₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ₀
  have hneg : -γ * ((-ℓ : ℝ) : ℂ) = γ * (ℓ : ℂ) := by push_cast; ring
  have hpos : γ * ((-ℓ : ℝ) : ℂ) = -γ * (ℓ : ℂ) := by push_cast; ring
  rw [hneg, hpos]
  by_cases hsum : Complex.exp (γ * ℓ) + Complex.exp (-γ * ℓ) = 0
  · rw [hsum, mul_zero, div_zero, div_zero]
  · field_simp [hV, hZ₀c, hsum]

/-- Forward traveling wave amplitude $V_0^+$ at port $m$ driven by voltage $V_m$ through series
impedance $Z_{n,m}$ and a short-circuited line of length $\ell_{n,m}$:
$V_0^+ = \frac{V_m Z_0}{Z_{n,m}(e^{\gamma \ell_{n,m}} + e^{-\gamma \ell_{n,m}}) +
Z_0(e^{\gamma \ell_{n,m}} - e^{-\gamma \ell_{n,m}})}$. -/
@[expose] def forwardWaveAmplitude (V_m Z_nm γ : ℂ) (Z₀ ℓ_nm : ℝ) : ℂ :=
  V_m * (Z₀ : ℂ) /
    (Z_nm * (Complex.exp (γ * ℓ_nm) + Complex.exp (-γ * ℓ_nm)) +
      (Z₀ : ℂ) * (Complex.exp (γ * ℓ_nm) - Complex.exp (-γ * ℓ_nm)))

theorem forwardWaveAmplitude_def (V_m Z_nm γ : ℂ) (Z₀ ℓ_nm : ℝ) :
    forwardWaveAmplitude V_m Z_nm γ Z₀ ℓ_nm =
      V_m * (Z₀ : ℂ) /
        (Z_nm * (Complex.exp (γ * ℓ_nm) + Complex.exp (-γ * ℓ_nm)) +
          (Z₀ : ℂ) * (Complex.exp (γ * ℓ_nm) - Complex.exp (-γ * ℓ_nm))) :=
  rfl

/-- Voltage divider equivalence at $z = -\ell_{n,m}$:
$V(-\ell_{n,m}) = V_m \frac{Z_{\mathrm{in}}}{Z_{\mathrm{in}} + Z_{n,m}}$ matches
$V_0^+(e^{\gamma \ell_{n,m}} - e^{-\gamma \ell_{n,m}})$ with $V_0^+$ given by
`forwardWaveAmplitude`. -/
theorem telegrapherVoltage_neg_eq_divider (V_m Z_nm γ : ℂ) (Z₀ ℓ_nm : ℝ)
    (hsum : Complex.exp (γ * ℓ_nm) + Complex.exp (-γ * ℓ_nm) ≠ 0) :
    telegrapherVoltage (forwardWaveAmplitude V_m Z_nm γ Z₀ ℓ_nm)
      (-forwardWaveAmplitude V_m Z_nm γ Z₀ ℓ_nm) γ (-ℓ_nm) =
      V_m * (shortCircuitInputImpedance γ Z₀ ℓ_nm /
        (shortCircuitInputImpedance γ Z₀ ℓ_nm + Z_nm)) := by
  rw [telegrapherVoltage_shortCircuit, forwardWaveAmplitude, shortCircuitInputImpedance]
  have hneg : -γ * ((-ℓ_nm : ℝ) : ℂ) = γ * (ℓ_nm : ℂ) := by push_cast; ring
  have hpos : γ * ((-ℓ_nm : ℝ) : ℂ) = -γ * (ℓ_nm : ℂ) := by push_cast; ring
  rw [hneg, hpos]
  let Eplus : ℂ := Complex.exp (γ * ℓ_nm)
  let Eminus : ℂ := Complex.exp (-γ * ℓ_nm)
  have hsumE : Eplus + Eminus ≠ 0 := hsum
  have hZin_eq :
      (Z₀ : ℂ) * (Eplus - Eminus) / (Eplus + Eminus) /
          ((Z₀ : ℂ) * (Eplus - Eminus) / (Eplus + Eminus) + Z_nm) =
        (Z₀ : ℂ) * (Eplus - Eminus) /
          (Z_nm * (Eplus + Eminus) + (Z₀ : ℂ) * (Eplus - Eminus)) := by
    have hzin_num : (Z₀ : ℂ) * (Eplus - Eminus) / (Eplus + Eminus) + Z_nm =
        (Z_nm * (Eplus + Eminus) + (Z₀ : ℂ) * (Eplus - Eminus)) / (Eplus + Eminus) := by
      field_simp [hsumE]
      ring
    rw [hzin_num, div_div_div_cancel_right₀ hsumE]
  change V_m * (Z₀ : ℂ) / (Z_nm * (Eplus + Eminus) + (Z₀ : ℂ) * (Eplus - Eminus)) *
      (Eplus - Eminus) =
    V_m * ((Z₀ : ℂ) * (Eplus - Eminus) / (Eplus + Eminus) /
      ((Z₀ : ℂ) * (Eplus - Eminus) / (Eplus + Eminus) + Z_nm))
  rw [hZin_eq]
  ring

/-- Off-diagonal entry $[\mathbf{Y}]_{n,m}$ ($n \neq m$) of the general lossy BD-RIS admittance
matrix:
$[\mathbf{Y}]_{n,m} = \frac{-2}{Z_{n,m}(e^{\gamma \ell_{n,m}} + e^{-\gamma \ell_{n,m}}) +
Z_0(e^{\gamma \ell_{n,m}} - e^{-\gamma \ell_{n,m}})}$. -/
@[expose] def lossyOffDiagAdmittance (Z_nm γ : ℂ) (Z₀ ℓ_nm : ℝ) : ℂ :=
  -2 / (Z_nm * (Complex.exp (γ * ℓ_nm) + Complex.exp (-γ * ℓ_nm)) +
    (Z₀ : ℂ) * (Complex.exp (γ * ℓ_nm) - Complex.exp (-γ * ℓ_nm)))

theorem lossyOffDiagAdmittance_def (Z_nm γ : ℂ) (Z₀ ℓ_nm : ℝ) :
    lossyOffDiagAdmittance Z_nm γ Z₀ ℓ_nm =
      -2 / (Z_nm * (Complex.exp (γ * ℓ_nm) + Complex.exp (-γ * ℓ_nm)) +
        (Z₀ : ℂ) * (Complex.exp (γ * ℓ_nm) - Complex.exp (-γ * ℓ_nm))) :=
  rfl

/-- Derivation of $[\mathbf{Y}]_{n,m} = I_n / V_m$ with $I_n = -I(0)$ from the short-circuited
telegrapher current. -/
theorem lossyOffDiagAdmittance_eq_port_ratio {V_m : ℂ} (hVm : V_m ≠ 0) (Z_nm γ : ℂ)
    {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) (ℓ_nm : ℝ) :
    (-telegrapherCurrent (forwardWaveAmplitude V_m Z_nm γ Z₀ ℓ_nm)
      (-forwardWaveAmplitude V_m Z_nm γ Z₀ ℓ_nm) γ Z₀ 0) / V_m =
      lossyOffDiagAdmittance Z_nm γ Z₀ ℓ_nm := by
  rw [telegrapherCurrent_shortCircuit, forwardWaveAmplitude, lossyOffDiagAdmittance]
  have hZ₀c : (Z₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ₀
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp [hVm, hZ₀c]
  ring

/-- Diagonal entry $[\mathbf{Y}]_{m,m}$ of the general lossy BD-RIS admittance matrix:
$[\mathbf{Y}]_{m,m} = \frac{1}{Z_m} - \sum_{n \neq m}
\frac{e^{\gamma \ell_{n,m}} + e^{-\gamma \ell_{n,m}}}{2} [\mathbf{Y}]_{n,m}$. -/
@[expose] def lossyDiagAdmittance {N : ℕ} (Z_m : ℂ) (Z_col : Fin N → ℂ) (γ : ℂ) (Z₀ : ℝ)
    (ℓ_col : Fin N → ℝ) (m : Fin N) : ℂ :=
  1 / Z_m - ∑ n ∈ Finset.univ.erase m,
    ((Complex.exp (γ * ℓ_col n) + Complex.exp (-γ * ℓ_col n)) / 2) *
      lossyOffDiagAdmittance (Z_col n) γ Z₀ (ℓ_col n)

theorem lossyDiagAdmittance_def {N : ℕ} (Z_m : ℂ) (Z_col : Fin N → ℂ) (γ : ℂ) (Z₀ : ℝ)
    (ℓ_col : Fin N → ℝ) (m : Fin N) :
    lossyDiagAdmittance Z_m Z_col γ Z₀ ℓ_col m =
      1 / Z_m - ∑ n ∈ Finset.univ.erase m,
        ((Complex.exp (γ * ℓ_col n) + Complex.exp (-γ * ℓ_col n)) / 2) *
          lossyOffDiagAdmittance (Z_col n) γ Z₀ (ℓ_col n) :=
  rfl

/-- Kirchhoff's current law derivation of $[\mathbf{Y}]_{m,m} = I_m / V_m$ where
$I_m = \frac{V_m}{Z_m} + \sum_{n \neq m} I(-\ell_{n,m})$. -/
theorem lossyDiagAdmittance_eq_kcl {N : ℕ} {V_m : ℂ} (hVm : V_m ≠ 0) (Z_m : ℂ)
    (Z_col : Fin N → ℂ) (γ : ℂ) {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) (ℓ_col : Fin N → ℝ) (m : Fin N) :
    (V_m / Z_m + ∑ n ∈ Finset.univ.erase m,
      telegrapherCurrent (forwardWaveAmplitude V_m (Z_col n) γ Z₀ (ℓ_col n))
        (-forwardWaveAmplitude V_m (Z_col n) γ Z₀ (ℓ_col n)) γ Z₀ (-ℓ_col n)) / V_m =
      lossyDiagAdmittance Z_m Z_col γ Z₀ ℓ_col m := by
  rw [lossyDiagAdmittance, add_div, Finset.sum_div, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  have hZ₀c : (Z₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ₀
  congr 1
  · field_simp [hVm]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [telegrapherCurrent_shortCircuit, forwardWaveAmplitude, lossyOffDiagAdmittance]
    have hneg : -γ * ((-ℓ_col n : ℝ) : ℂ) = γ * (ℓ_col n : ℂ) := by push_cast; ring
    have hpos : γ * ((-ℓ_col n : ℝ) : ℂ) = -γ * (ℓ_col n : ℂ) := by push_cast; ring
    rw [hneg, hpos]
    by_cases hden :
        Z_col n * (Complex.exp (γ * ℓ_col n) + Complex.exp (-γ * ℓ_col n)) +
          (Z₀ : ℂ) * (Complex.exp (γ * ℓ_col n) - Complex.exp (-γ * ℓ_col n)) = 0
    · rw [hden]
      simp
    · field_simp [hVm, hZ₀c, hden]

/-- Full $N \times N$ general lossy BD-RIS admittance matrix $\mathbf{Y}$ parameterized by
shunt impedances $Z_m$, interconnection impedances $Z_{n,m}$, transmission-line lengths
$\ell_{n,m}$, propagation constant $\gamma$, and characteristic impedance $Z_0$. -/
@[expose] def generalLossyAdmittanceMatrix {N : ℕ} (Z_diag : Fin N → ℂ)
    (Z_inter : Fin N → Fin N → ℂ) (γ : ℂ) (Z₀ : ℝ) (ℓ : Fin N → Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun n m ↦
    if n = m then lossyDiagAdmittance (Z_diag m) (fun k ↦ Z_inter k m) γ Z₀ (fun k ↦ ℓ k m) m
    else lossyOffDiagAdmittance (Z_inter n m) γ Z₀ (ℓ n m)

theorem generalLossyAdmittanceMatrix_apply_self {N : ℕ} (Z_diag : Fin N → ℂ)
    (Z_inter : Fin N → Fin N → ℂ) (γ : ℂ) (Z₀ : ℝ) (ℓ : Fin N → Fin N → ℝ) (m : Fin N) :
    generalLossyAdmittanceMatrix Z_diag Z_inter γ Z₀ ℓ m m =
      lossyDiagAdmittance (Z_diag m) (fun k ↦ Z_inter k m) γ Z₀ (fun k ↦ ℓ k m) m := by
  simp [generalLossyAdmittanceMatrix]

theorem generalLossyAdmittanceMatrix_apply_ne {N : ℕ} (Z_diag : Fin N → ℂ)
    (Z_inter : Fin N → Fin N → ℂ) (γ : ℂ) (Z₀ : ℝ) (ℓ : Fin N → Fin N → ℝ)
    {n m : Fin N} (hnm : n ≠ m) :
    generalLossyAdmittanceMatrix Z_diag Z_inter γ Z₀ ℓ n m =
      lossyOffDiagAdmittance (Z_inter n m) γ Z₀ (ℓ n m) := by
  simp [generalLossyAdmittanceMatrix, hnm]

/-- Reciprocity of the BD-RIS circuit ($\mathbf{Y}^T = \mathbf{Y}$) whenever $Z_{n,m} = Z_{m,n}$
and $\ell_{n,m} = \ell_{m,n}$. -/
theorem generalLossyAdmittanceMatrix_isSymm {N : ℕ} (Z_diag : Fin N → ℂ)
    (Z_inter : Fin N → Fin N → ℂ) (γ : ℂ) (Z₀ : ℝ) (ℓ : Fin N → Fin N → ℝ)
    (hZ : ∀ n m, Z_inter n m = Z_inter m n) (hℓ : ∀ n m, ℓ n m = ℓ m n) :
    (generalLossyAdmittanceMatrix Z_diag Z_inter γ Z₀ ℓ).IsSymm := by
  ext n m
  by_cases hnm : n = m
  · subst hnm; rfl
  · have hmn : m ≠ n := Ne.symm hnm
    simp [generalLossyAdmittanceMatrix, hnm, hmn, hZ n m, hℓ n m]

/-! ### Simplified Model A: Interconnection Lengths Multiple of $\lambda / 2$ (Section V-A) -/

/-- Simplified Model A off-diagonal admittance entry for $\ell_{n,m} = \frac{\pi}{\beta} K_{n,m}$
($K_{n,m} \in \mathbb{Z}$) and purely reactive impedance $Z_{n,m} = j X_{n,m}$:
$[\mathbf{Y}]_{n,m} = \frac{-(-1)^{K_{n,m}}}{j X_{n,m} \cosh(\alpha \ell_{n,m}) +
Z_0 \sinh(\alpha \ell_{n,m})}$. -/
@[expose] def modelAOffDiagAdmittance (X_nm α β Z₀ : ℝ) (K_nm : ℤ) : ℂ :=
  -((-1 : ℂ) ^ K_nm) /
    (I * (X_nm : ℂ) * (Real.cosh (α * ((Real.pi / β) * K_nm)) : ℂ) +
      (Z₀ : ℂ) * (Real.sinh (α * ((Real.pi / β) * K_nm)) : ℂ))

theorem modelAOffDiagAdmittance_def (X_nm α β Z₀ : ℝ) (K_nm : ℤ) :
    modelAOffDiagAdmittance X_nm α β Z₀ K_nm =
      -((-1 : ℂ) ^ K_nm) /
        (I * (X_nm : ℂ) * (Real.cosh (α * ((Real.pi / β) * K_nm)) : ℂ) +
          (Z₀ : ℂ) * (Real.sinh (α * ((Real.pi / β) * K_nm)) : ℂ)) :=
  rfl

private lemma exp_add_I_mul_pi_zsmul (a : ℝ) (K : ℤ) :
    Complex.exp ((a : ℂ) + I * ((Real.pi : ℂ) * K)) =
      ((-1 : ℂ) ^ K) * (Real.exp a : ℂ) := by
  rw [Complex.exp_add, Complex.ofReal_exp, mul_comm]
  congr 1
  have hmul : I * ((Real.pi : ℂ) * K) = (K : ℂ) * (Real.pi * I) := by ring
  rw [hmul, Complex.exp_int_mul, Complex.exp_pi_mul_I]

private lemma exp_neg_sub_I_mul_pi_zsmul (a : ℝ) (K : ℤ) :
    Complex.exp (-(a : ℂ) - I * ((Real.pi : ℂ) * K)) =
      ((-1 : ℂ) ^ K) * (Real.exp (-a) : ℂ) := by
  have hrew : -(a : ℂ) - I * ((Real.pi : ℂ) * K) =
      ((-a : ℝ) : ℂ) + I * ((Real.pi : ℂ) * ((-K : ℤ) : ℂ)) := by
    push_cast; ring
  rw [hrew, exp_add_I_mul_pi_zsmul]
  congr 1
  have heven : Even (2 * K) := ⟨K, by ring⟩
  rw [show (-K : ℤ) = K - 2 * K by ring, zpow_sub₀ (by norm_num), heven.neg_one_zpow, div_one]

/-- Exact reduction of `lossyOffDiagAdmittance` to `modelAOffDiagAdmittance` when
$\ell_{n,m} = \frac{\pi}{\beta} K_{n,m}$, $\gamma = \alpha + j\beta$, and $Z_{n,m} = j X_{n,m}$. -/
theorem lossyOffDiagAdmittance_modelA_eq (X_nm α : ℝ) {β : ℝ} (hβ : β ≠ 0) (Z₀ : ℝ)
    (K_nm : ℤ) :
    lossyOffDiagAdmittance (I * (X_nm : ℂ)) ((α : ℂ) + I * (β : ℂ)) Z₀
      ((Real.pi / β) * K_nm) = modelAOffDiagAdmittance X_nm α β Z₀ K_nm := by
  let ℓ : ℝ := (Real.pi / β) * K_nm
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  have hpos : ((α : ℂ) + I * (β : ℂ)) * (ℓ : ℂ) =
      ((α * ℓ : ℝ) : ℂ) + I * ((Real.pi : ℂ) * K_nm) := by
    dsimp [ℓ]
    push_cast
    field_simp [hβc]
  have hneg : -((α : ℂ) + I * (β : ℂ)) * (ℓ : ℂ) =
      -((α * ℓ : ℝ) : ℂ) - I * ((Real.pi : ℂ) * K_nm) := by
    calc
      -((α : ℂ) + I * (β : ℂ)) * (ℓ : ℂ) = -(((α : ℂ) + I * (β : ℂ)) * (ℓ : ℂ)) := by ring
      _ = -(((α * ℓ : ℝ) : ℂ) + I * ((Real.pi : ℂ) * K_nm)) := by rw [hpos]
      _ = -((α * ℓ : ℝ) : ℂ) - I * ((Real.pi : ℂ) * K_nm) := by ring
  rw [lossyOffDiagAdmittance, modelAOffDiagAdmittance]
  change -2 / ((I * (X_nm : ℂ)) * (Complex.exp (((α : ℂ) + I * (β : ℂ)) * (ℓ : ℂ)) +
      Complex.exp (-((α : ℂ) + I * (β : ℂ)) * (ℓ : ℂ))) +
      (Z₀ : ℂ) * (Complex.exp (((α : ℂ) + I * (β : ℂ)) * (ℓ : ℂ)) -
      Complex.exp (-((α : ℂ) + I * (β : ℂ)) * (ℓ : ℂ)))) =
    -((-1 : ℂ) ^ K_nm) / (I * (X_nm : ℂ) * (Real.cosh (α * ℓ) : ℂ) +
      (Z₀ : ℂ) * (Real.sinh (α * ℓ) : ℂ))
  rw [hpos, hneg, exp_add_I_mul_pi_zsmul, exp_neg_sub_I_mul_pi_zsmul]
  have hcosh : (Real.exp (α * ℓ) : ℂ) + (Real.exp (-(α * ℓ)) : ℂ) =
      2 * (Real.cosh (α * ℓ) : ℂ) := by
    rw [Real.cosh_eq]
    push_cast
    ring
  have hsinh : (Real.exp (α * ℓ) : ℂ) - (Real.exp (-(α * ℓ)) : ℂ) =
      2 * (Real.sinh (α * ℓ) : ℂ) := by
    rw [Real.sinh_eq]
    push_cast
    ring
  have hadd : ((-1 : ℂ) ^ K_nm * (Real.exp (α * ℓ) : ℂ) +
      (-1 : ℂ) ^ K_nm * (Real.exp (-(α * ℓ)) : ℂ)) =
      2 * ((-1 : ℂ) ^ K_nm * (Real.cosh (α * ℓ) : ℂ)) := by
    rw [← mul_add, hcosh]
    ring
  have hsub : ((-1 : ℂ) ^ K_nm * (Real.exp (α * ℓ) : ℂ) -
      (-1 : ℂ) ^ K_nm * (Real.exp (-(α * ℓ)) : ℂ)) =
      2 * ((-1 : ℂ) ^ K_nm * (Real.sinh (α * ℓ) : ℂ)) := by
    rw [← mul_sub, hsinh]
    ring
  rw [hadd, hsub]
  have hsign : (-1 : ℂ) ^ K_nm ≠ 0 := zpow_ne_zero K_nm (by norm_num)
  have hden_eq :
      (I * (X_nm : ℂ)) * (2 * ((-1 : ℂ) ^ K_nm * (Real.cosh (α * ℓ) : ℂ))) +
        (Z₀ : ℂ) * (2 * ((-1 : ℂ) ^ K_nm * (Real.sinh (α * ℓ) : ℂ))) =
        2 * ((-1 : ℂ) ^ K_nm) * (I * (X_nm : ℂ) * (Real.cosh (α * ℓ) : ℂ) +
          (Z₀ : ℂ) * (Real.sinh (α * ℓ) : ℂ)) := by
    ring
  rw [hden_eq]
  by_cases hD : I * (X_nm : ℂ) * (Real.cosh (α * ℓ) : ℂ) +
      (Z₀ : ℂ) * (Real.sinh (α * ℓ) : ℂ) = 0
  · rw [hD, mul_zero, div_zero, div_zero]
  · field_simp [hsign, hD]
    have heven : Even (K_nm + K_nm) := ⟨K_nm, rfl⟩
    have hsq : (-1 : ℂ) ^ K_nm * (-1 : ℂ) ^ K_nm = 1 := by
      rw [← zpow_add₀ (by norm_num)]
      exact heven.neg_one_zpow
    calc
      -1 = -((-1 : ℂ) ^ K_nm * (-1 : ℂ) ^ K_nm) := by rw [hsq]
      _ = -((-1 : ℂ) ^ K_nm) ^ 2 := by ring

/-- Circle radius $r = \frac{1}{2 Z_0 \sinh(\alpha \ell_{n,m})}$ for Simplified Model A. -/
@[expose] def modelACircleRadius (α ℓ Z₀ : ℝ) : ℝ :=
  1 / (2 * Z₀ * Real.sinh (α * ℓ))

theorem modelACircleRadius_def (α ℓ Z₀ : ℝ) :
    modelACircleRadius α ℓ Z₀ = 1 / (2 * Z₀ * Real.sinh (α * ℓ)) :=
  rfl

/-- Real and imaginary parts of `modelAOffDiagAdmittance`:
$\Re\{[\mathbf{Y}]_{n,m}\} = \frac{-(-1)^{K_{n,m}} Z_0 \sinh(\alpha \ell_{n,m})}
{X_{n,m}^2 \cosh^2(\alpha \ell_{n,m}) + Z_0^2 \sinh^2(\alpha \ell_{n,m})}$ and
$\Im\{[\mathbf{Y}]_{n,m}\} = \frac{(-1)^{K_{n,m}} X_{n,m} \cosh(\alpha \ell_{n,m})}
{X_{n,m}^2 \cosh^2(\alpha \ell_{n,m}) + Z_0^2 \sinh^2(\alpha \ell_{n,m})}$. -/
theorem modelAOffDiagAdmittance_re_im (X_nm α β Z₀ : ℝ) (K_nm : ℤ) :
    let ℓ := (Real.pi / β) * K_nm
    let y := modelAOffDiagAdmittance X_nm α β Z₀ K_nm
    let denom := X_nm ^ 2 * Real.cosh (α * ℓ) ^ 2 + Z₀ ^ 2 * Real.sinh (α * ℓ) ^ 2
    y.re = -((-1 : ℝ) ^ K_nm) * Z₀ * Real.sinh (α * ℓ) / denom ∧
      y.im = (-1 : ℝ) ^ K_nm * X_nm * Real.cosh (α * ℓ) / denom := by
  intro ℓ y denom
  let A : ℝ := Z₀ * Real.sinh (α * ℓ)
  let B : ℝ := X_nm * Real.cosh (α * ℓ)
  let s : ℝ := (-1 : ℝ) ^ K_nm
  have hy : y = ((-s : ℝ) : ℂ) / ((A : ℂ) + (B : ℂ) * I) := by
    simp only [y, modelAOffDiagAdmittance, s, A, B, ℓ]
    congr 1
    · push_cast; rfl
    · push_cast; ring
  have hnormSq : Complex.normSq ((A : ℂ) + (B : ℂ) * I) = denom := by
    rw [Complex.normSq_add_mul_I]
    dsimp [A, B, denom]
    ring
  rw [hy, Complex.div_re, Complex.div_im, hnormSq]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im, mul_zero, zero_mul, sub_zero,
    add_zero, zero_add, mul_one, zero_div]
  constructor
  · dsimp [s, A]; ring
  · dsimp [s, B]; ring

/-- Circle locus in $\mathbb{C}$ for Simplified Model A: every realizable off-diagonal admittance
$[\mathbf{Y}]_{n,m}$ lies on the circle of radius $r = \frac{1}{2 Z_0 \sinh(\alpha \ell_{n,m})}$
centered at $c = (-(-1)^{K_{n,m}} r, 0)$ (when $\sinh(\alpha \ell_{n,m}) \neq 0$
and $Z_0 \neq 0$). -/
theorem modelAOffDiagAdmittance_circle (X_nm α β : ℝ) {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) (K_nm : ℤ)
    (hsinh : Real.sinh (α * ((Real.pi / β) * K_nm)) ≠ 0) :
    let ℓ := (Real.pi / β) * K_nm
    let r := modelACircleRadius α ℓ Z₀
    let c := -((-1 : ℝ) ^ K_nm) * r
    let y := modelAOffDiagAdmittance X_nm α β Z₀ K_nm
    (y.re - c) ^ 2 + y.im ^ 2 = r ^ 2 := by
  intro ℓ r c y
  obtain ⟨hre, him⟩ := modelAOffDiagAdmittance_re_im X_nm α β Z₀ K_nm
  let A : ℝ := Z₀ * Real.sinh (α * ℓ)
  let B : ℝ := X_nm * Real.cosh (α * ℓ)
  let s : ℝ := (-1 : ℝ) ^ K_nm
  have hA : A ≠ 0 := mul_ne_zero hZ₀ hsinh
  have heven : Even (K_nm * (2 : ℕ)) := ⟨K_nm, by ring⟩
  have hs2 : s ^ 2 = 1 := by
    dsimp [s]
    rw [← zpow_natCast, ← _root_.zpow_mul]
    exact heven.neg_one_zpow
  have hden_pos : 0 < A ^ 2 + B ^ 2 := by positivity
  have hden_eq : X_nm ^ 2 * Real.cosh (α * ℓ) ^ 2 + Z₀ ^ 2 * Real.sinh (α * ℓ) ^ 2 =
      A ^ 2 + B ^ 2 := by
    dsimp [A, B]; ring
  have hre' : y.re = -s * A / (A ^ 2 + B ^ 2) := by
    simpa [y, ℓ, A, B, s, hden_eq, mul_assoc] using hre
  have him' : y.im = s * B / (A ^ 2 + B ^ 2) := by
    simpa [y, ℓ, A, B, s, hden_eq, mul_assoc] using him
  have hr' : r = 1 / (2 * A) := by simp [r, modelACircleRadius, A]; ring
  have hc' : c = -s / (2 * A) := by simp [c, hr', s]; ring
  rw [hre', him', hr', hc']
  field_simp [hA, hden_pos.ne']
  calc
    s ^ 2 * ((-(A ^ 2 * 2) - -(A ^ 2 + B ^ 2)) ^ 2 + A ^ 2 * B ^ 2 * 2 ^ 2)
        = 1 * (A ^ 2 + B ^ 2) ^ 2 := by
          rw [hs2]; ring
    _ = (A ^ 2 + B ^ 2) ^ 2 := by ring

/-- Sign of the real part of $[\mathbf{Y}]_{n,m}$ in Simplified Model A: negative when $K_{n,m}$
is even (length is a multiple of $\lambda$) and positive when $K_{n,m}$ is odd, for
$\alpha \ell_{n,m} > 0$ and $Z_0 > 0$. -/
theorem modelAOffDiagAdmittance_re_sign (X_nm α β : ℝ) {Z₀ : ℝ} (hZ₀ : 0 < Z₀) (K_nm : ℤ)
    (hpos : 0 < α * ((Real.pi / β) * K_nm)) :
    (Even K_nm → (modelAOffDiagAdmittance X_nm α β Z₀ K_nm).re < 0) ∧
      (Odd K_nm → 0 < (modelAOffDiagAdmittance X_nm α β Z₀ K_nm).re) := by
  let ℓ := (Real.pi / β) * K_nm
  obtain ⟨hre, _⟩ := modelAOffDiagAdmittance_re_im X_nm α β Z₀ K_nm
  have hsinh_pos : 0 < Real.sinh (α * ℓ) := by
    rw [Real.sinh_eq]
    have hexp : Real.exp (-(α * ℓ)) < Real.exp (α * ℓ) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hden_pos : 0 < X_nm ^ 2 * Real.cosh (α * ℓ) ^ 2 + Z₀ ^ 2 * Real.sinh (α * ℓ) ^ 2 := by
    positivity
  constructor
  · intro heven
    rw [hre, heven.neg_one_zpow]
    exact div_neg_of_neg_of_pos (by nlinarith) hden_pos
  · intro hodd
    rw [hre, hodd.neg_one_zpow]
    exact div_pos (by nlinarith) hden_pos

/-- Every finite reactance $X_{n,m} \in \mathbb{R}$ yields a nonzero off-diagonal admittance
$[\mathbf{Y}]_{n,m} \neq 0$ in Simplified Model A (since the origin corresponds to the
open-circuit limit $|X_{n,m}| \to \infty$). -/
theorem modelAOffDiagAdmittance_ne_zero (X_nm α β : ℝ) {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) (K_nm : ℤ)
    (hsinh : Real.sinh (α * ((Real.pi / β) * K_nm)) ≠ 0) :
    modelAOffDiagAdmittance X_nm α β Z₀ K_nm ≠ 0 := by
  intro hy
  have hre0 : (modelAOffDiagAdmittance X_nm α β Z₀ K_nm).re = 0 := by simp [hy]
  obtain ⟨hre, _⟩ := modelAOffDiagAdmittance_re_im X_nm α β Z₀ K_nm
  let ℓ := (Real.pi / β) * K_nm
  have hden_pos : 0 < X_nm ^ 2 * Real.cosh (α * ℓ) ^ 2 + Z₀ ^ 2 * Real.sinh (α * ℓ) ^ 2 := by
    have : 0 < Z₀ ^ 2 * Real.sinh (α * ℓ) ^ 2 := mul_pos (sq_pos_of_ne_zero hZ₀)
      (sq_pos_of_ne_zero hsinh)
    positivity
  have hnum_ne : -((-1 : ℝ) ^ K_nm) * Z₀ * Real.sinh (α * ℓ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (zpow_ne_zero K_nm (by norm_num))) hZ₀) hsinh
  exact div_ne_zero hnum_ne hden_pos.ne' (hre.symm.trans hre0)

/-- Imaginary-part interval bound $|\Im\{[\mathbf{Y}]_{n,m}\}| \le |r|$ for Simplified Model A. -/
theorem abs_im_modelAOffDiagAdmittance_le_abs_radius (X_nm α β : ℝ) {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0)
    (K_nm : ℤ) (hsinh : Real.sinh (α * ((Real.pi / β) * K_nm)) ≠ 0) :
    |(modelAOffDiagAdmittance X_nm α β Z₀ K_nm).im| ≤
      |modelACircleRadius α ((Real.pi / β) * K_nm) Z₀| := by
  have hcirc := modelAOffDiagAdmittance_circle X_nm α β hZ₀ K_nm hsinh
  dsimp only at hcirc
  have hsq : (modelAOffDiagAdmittance X_nm α β Z₀ K_nm).im ^ 2 ≤
      modelACircleRadius α ((Real.pi / β) * K_nm) Z₀ ^ 2 := by
    nlinarith [sq_nonneg ((modelAOffDiagAdmittance X_nm α β Z₀ K_nm).re -
      -((-1 : ℝ) ^ K_nm) * modelACircleRadius α ((Real.pi / β) * K_nm) Z₀)]
  rw [← sq_abs ((modelAOffDiagAdmittance X_nm α β Z₀ K_nm).im),
    ← sq_abs (modelACircleRadius α ((Real.pi / β) * K_nm) Z₀)] at hsq
  nlinarith [abs_nonneg (modelAOffDiagAdmittance X_nm α β Z₀ K_nm).im,
    abs_nonneg (modelACircleRadius α ((Real.pi / β) * K_nm) Z₀)]

/-- Surjectivity of Simplified Model A onto the punctured circle: every nonzero point $y \in
\mathbb{C}$ on $(y_{\mathrm{re}} - c)^2 + y_{\mathrm{im}}^2 = r^2$ is achieved by a finite
tunable reactance $X_{n,m} \in \mathbb{R}$. -/
theorem exists_reactance_modelAOffDiagAdmittance_eq (α β : ℝ) {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) (K_nm : ℤ)
    (hsinh : Real.sinh (α * ((Real.pi / β) * K_nm)) ≠ 0) {y : ℂ}
    (hcirc : (y.re - -((-1 : ℝ) ^ K_nm) * modelACircleRadius α ((Real.pi / β) * K_nm) Z₀) ^ 2 +
      y.im ^ 2 = modelACircleRadius α ((Real.pi / β) * K_nm) Z₀ ^ 2)
    (hy : y ≠ 0) :
    ∃ X_nm : ℝ, modelAOffDiagAdmittance X_nm α β Z₀ K_nm = y := by
  let ℓ := (Real.pi / β) * K_nm
  let A : ℝ := Z₀ * Real.sinh (α * ℓ)
  let s : ℝ := (-1 : ℝ) ^ K_nm
  have hA : A ≠ 0 := mul_ne_zero hZ₀ hsinh
  have hs2 : s ^ 2 = 1 := by
    dsimp [s]
    have heven : Even (K_nm * (2 : ℕ)) := ⟨K_nm, by ring⟩
    rw [← zpow_natCast, ← _root_.zpow_mul]
    exact heven.neg_one_zpow
  have hnsq_pos : 0 < Complex.normSq y := Complex.normSq_pos.mpr hy
  have hnsq_eq : y.re ^ 2 + y.im ^ 2 = Complex.normSq y := by
    rw [Complex.normSq_apply]; ring
  have hr : modelACircleRadius α ℓ Z₀ = 1 / (2 * A) := by
    simp [modelACircleRadius, A]; ring
  have hcirc' : (y.re - -s * (1 / (2 * A))) ^ 2 + y.im ^ 2 = (1 / (2 * A)) ^ 2 := by
    simpa [ℓ, s, hr] using hcirc
  have hy_re : -s * y.re / Complex.normSq y = A := by
    have hexpand : y.re ^ 2 + y.im ^ 2 + s * y.re / A = 0 := by
      have h1 : (y.re - -s * (1 / (2 * A))) ^ 2 + y.im ^ 2 - (1 / (2 * A)) ^ 2 =
          y.re ^ 2 + y.im ^ 2 + s * y.re / A := by
        field_simp [hA]
        calc
          (y.re * 2 * A - -s) ^ 2 + 2 ^ 2 * A ^ 2 * y.im ^ 2 - 1 =
              4 * A ^ 2 * (y.re ^ 2 + y.im ^ 2) + 4 * A * s * y.re + (s ^ 2 - 1) := by ring
          _ = 2 ^ 2 * A * (A * (y.re ^ 2 + y.im ^ 2) + y.re * s) := by rw [hs2]; ring
      linarith
    rw [hnsq_eq] at hexpand
    rw [div_eq_iff hnsq_pos.ne']
    have hmul := congrArg (· * A) hexpand
    simp only [add_mul, div_mul_cancel₀ _ hA, zero_mul] at hmul
    linarith
  have hcosh_ne : Real.cosh (α * ℓ) ≠ 0 := (Real.cosh_pos _).ne'
  refine ⟨s * y.im / (Complex.normSq y * Real.cosh (α * ℓ)), ?_⟩
  let X_nm : ℝ := s * y.im / (Complex.normSq y * Real.cosh (α * ℓ))
  have hB : X_nm * Real.cosh (α * ℓ) = s * y.im / Complex.normSq y := by
    dsimp [X_nm]; field_simp [hnsq_pos.ne', hcosh_ne]
  have hden : I * (X_nm : ℂ) * (Real.cosh (α * ℓ) : ℂ) + (Z₀ : ℂ) * (Real.sinh (α * ℓ) : ℂ) =
      -((-1 : ℂ) ^ K_nm) / y := by
    have hsc : ((-1 : ℂ) ^ K_nm) = (s : ℂ) := by
      dsimp [s]; rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_zpow]
    rw [hsc]
    apply Complex.ext
    · rw [Complex.add_re, Complex.div_re]
      simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.neg_re, Complex.neg_im, mul_zero, zero_mul, sub_zero, neg_zero, zero_add, zero_div,
        add_zero]
      exact hy_re.symm
    · rw [Complex.add_im, Complex.div_im]
      simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.neg_re, Complex.neg_im, mul_zero, zero_mul, add_zero, zero_add,
        one_mul, neg_zero, zero_div, sub_eq_add_neg]
      rw [hB]; ring
  rw [modelAOffDiagAdmittance_def]
  change -((-1 : ℂ) ^ K_nm) /
      (I * (X_nm : ℂ) * (Real.cosh (α * ℓ) : ℂ) + (Z₀ : ℂ) * (Real.sinh (α * ℓ) : ℂ)) = y
  rw [hden]
  have hs_ne : -((-1 : ℂ) ^ K_nm) ≠ 0 := neg_ne_zero.mpr (zpow_ne_zero K_nm (by norm_num))
  field_simp [hs_ne, hy]

/-- Open-circuit origin limit: as $|X_{n,m}| \to \infty$ (`Filter.cocompact ℝ`),
`modelAOffDiagAdmittance` converges to the origin $0 \in \mathbb{C}$ of the circle locus. -/
theorem tendsto_modelAOffDiagAdmittance_cocompact (α β Z₀ : ℝ) (K_nm : ℤ) :
    Filter.Tendsto (fun X_nm : ℝ ↦ modelAOffDiagAdmittance X_nm α β Z₀ K_nm)
      (Filter.cocompact ℝ) (nhds 0) := by
  let ℓ := (Real.pi / β) * K_nm
  have hcosh_pos : 0 < Real.cosh (α * ℓ) := Real.cosh_pos (α * ℓ)
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [cocompact_eq_atBot_atTop, Filter.eventually_sup]
  let M : ℝ := max 1 (1 / (ε * Real.cosh (α * ℓ)))
  have hM1 : 1 ≤ M := le_max_left 1 (1 / (ε * Real.cosh (α * ℓ)))
  have hbound : ∀ X_nm : ℝ, M < |X_nm| → ‖modelAOffDiagAdmittance X_nm α β Z₀ K_nm‖ < ε := by
    intro X_nm hX
    have hX_pos : 0 < |X_nm| := lt_of_lt_of_le zero_lt_one (hM1.trans hX.le)
    have hXC_pos : 0 < |X_nm| * Real.cosh (α * ℓ) := mul_pos hX_pos hcosh_pos
    have hden_ge : |X_nm| * Real.cosh (α * ℓ) ≤
        ‖I * (X_nm : ℂ) * (Real.cosh (α * ℓ) : ℂ) + (Z₀ : ℂ) * (Real.sinh (α * ℓ) : ℂ)‖ := by
      have him : (I * (X_nm : ℂ) * (Real.cosh (α * ℓ) : ℂ) +
          (Z₀ : ℂ) * (Real.sinh (α * ℓ) : ℂ)).im = X_nm * Real.cosh (α * ℓ) := by
        simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, add_zero, zero_add, one_mul]
      calc |X_nm| * Real.cosh (α * ℓ)
          = |X_nm * Real.cosh (α * ℓ)| := by rw [abs_mul, abs_of_pos hcosh_pos]
        _ = |(I * (X_nm : ℂ) * (Real.cosh (α * ℓ) : ℂ) +
              (Z₀ : ℂ) * (Real.sinh (α * ℓ) : ℂ)).im| := by rw [him]
        _ ≤ _ := Complex.abs_im_le_norm _
    have hnorm_num : ‖-((-1 : ℂ) ^ K_nm)‖ = 1 := by simp
    rw [modelAOffDiagAdmittance_def, norm_div, hnorm_num]
    have hle : 1 / ‖I * (X_nm : ℂ) * (Real.cosh (α * ℓ) : ℂ) +
        (Z₀ : ℂ) * (Real.sinh (α * ℓ) : ℂ)‖ ≤ 1 / (|X_nm| * Real.cosh (α * ℓ)) :=
      one_div_le_one_div_of_le hXC_pos hden_ge
    have hlt_M : 1 / (ε * Real.cosh (α * ℓ)) < |X_nm| :=
      lt_of_le_of_lt (le_max_right _ _) hX
    have hlt_eps : 1 / (|X_nm| * Real.cosh (α * ℓ)) < ε := by
      rw [div_lt_iff₀ hXC_pos]
      have hmul := mul_lt_mul_of_pos_right hlt_M (mul_pos hε hcosh_pos)
      rw [one_div_mul_cancel (mul_pos hε hcosh_pos).ne'] at hmul
      linarith
    exact lt_of_le_of_lt hle hlt_eps
  refine ⟨?_, ?_⟩
  · filter_upwards [Filter.eventually_lt_atBot (-M)] with X_nm hX
    rw [dist_zero_right]
    exact hbound X_nm (by rw [abs_of_neg (by linarith)]; linarith)
  · filter_upwards [Filter.eventually_gt_atTop M] with X_nm hX
    rw [dist_zero_right]
    exact hbound X_nm (lt_of_lt_of_le hX (le_abs_self X_nm))

/-- Simplified Model A diagonal admittance entry:
$[\mathbf{Y}]_{m,m} = \frac{1}{j X_m} + \sum_{n \neq m}
\frac{1}{j X_{n,m} + Z_0 \tanh(\alpha \ell_{n,m})}$. -/
@[expose] def modelADiagAdmittance {N : ℕ} (X_m : ℝ) (X_col : Fin N → ℝ) (α β Z₀ : ℝ)
    (K_col : Fin N → ℤ) (m : Fin N) : ℂ :=
  1 / (I * (X_m : ℂ)) + ∑ n ∈ Finset.univ.erase m,
    1 / (I * (X_col n : ℂ) + (Z₀ : ℂ) * (Real.tanh (α * ((Real.pi / β) * K_col n)) : ℂ))

theorem modelADiagAdmittance_def {N : ℕ} (X_m : ℝ) (X_col : Fin N → ℝ) (α β Z₀ : ℝ)
    (K_col : Fin N → ℤ) (m : Fin N) :
    modelADiagAdmittance X_m X_col α β Z₀ K_col m =
      1 / (I * (X_m : ℂ)) + ∑ n ∈ Finset.univ.erase m,
        1 / (I * (X_col n : ℂ) + (Z₀ : ℂ) * (Real.tanh (α * ((Real.pi / β) * K_col n)) : ℂ)) :=
  rfl

/-- Equivalence between `lossyDiagAdmittance` under Model A assumptions and `modelADiagAdmittance`
(assuming $\cosh(\alpha \ell_{n,m}) \neq 0$, which always holds on $\mathbb{R}$ since
$\cosh \ge 1$). -/
theorem lossyDiagAdmittance_modelA_eq {N : ℕ} (X_m : ℝ) (X_col : Fin N → ℝ) (α : ℝ)
    {β : ℝ} (hβ : β ≠ 0) (Z₀ : ℝ) (K_col : Fin N → ℤ) (m : Fin N) :
    lossyDiagAdmittance (I * (X_m : ℂ)) (fun n ↦ I * (X_col n : ℂ))
      ((α : ℂ) + I * (β : ℂ)) Z₀ (fun n ↦ (Real.pi / β) * K_col n) m =
      modelADiagAdmittance X_m X_col α β Z₀ K_col m := by
  rw [lossyDiagAdmittance, modelADiagAdmittance, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  let ℓ : ℝ := (Real.pi / β) * K_col n
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  have hpos : ((α : ℂ) + I * (β : ℂ)) * (ℓ : ℂ) =
      ((α * ℓ : ℝ) : ℂ) + I * ((Real.pi : ℂ) * K_col n) := by
    dsimp [ℓ]; push_cast; field_simp [hβc]
  have hneg : -((α : ℂ) + I * (β : ℂ)) * (ℓ : ℂ) =
      -((α * ℓ : ℝ) : ℂ) - I * ((Real.pi : ℂ) * K_col n) := by
    calc
      -((α : ℂ) + I * (β : ℂ)) * (ℓ : ℂ) = -(((α : ℂ) + I * (β : ℂ)) * (ℓ : ℂ)) := by ring
      _ = -(((α * ℓ : ℝ) : ℂ) + I * ((Real.pi : ℂ) * K_col n)) := by rw [hpos]
      _ = -((α * ℓ : ℝ) : ℂ) - I * ((Real.pi : ℂ) * K_col n) := by ring
  rw [lossyOffDiagAdmittance_modelA_eq (X_col n) α hβ Z₀ (K_col n)]
  change -((Complex.exp (((α : ℂ) + I * (β : ℂ)) * (ℓ : ℂ)) +
      Complex.exp (-((α : ℂ) + I * (β : ℂ)) * (ℓ : ℂ))) / 2 *
      modelAOffDiagAdmittance (X_col n) α β Z₀ (K_col n)) =
    1 / (I * (X_col n : ℂ) + (Z₀ : ℂ) * (Real.tanh (α * ℓ) : ℂ))
  rw [hpos, hneg, exp_add_I_mul_pi_zsmul, exp_neg_sub_I_mul_pi_zsmul, modelAOffDiagAdmittance]
  have hcosh_sum : (Real.exp (α * ℓ) : ℂ) + (Real.exp (-(α * ℓ)) : ℂ) =
      2 * (Real.cosh (α * ℓ) : ℂ) := by
    rw [Real.cosh_eq]; push_cast; ring
  have hadd : ((-1 : ℂ) ^ K_col n * (Real.exp (α * ℓ) : ℂ) +
      (-1 : ℂ) ^ K_col n * (Real.exp (-(α * ℓ)) : ℂ)) / 2 =
      (-1 : ℂ) ^ K_col n * (Real.cosh (α * ℓ) : ℂ) := by
    rw [← mul_add, hcosh_sum]
    ring
  rw [hadd]
  have heven : Even (K_col n + K_col n) := ⟨K_col n, rfl⟩
  have hsq : (-1 : ℂ) ^ K_col n * (-1 : ℂ) ^ K_col n = 1 := by
    rw [← zpow_add₀ (by norm_num)]
    exact heven.neg_one_zpow
  have hcosh_pos : 0 < Real.cosh (α * ℓ) := Real.cosh_pos (α * ℓ)
  have hcosh_ne : (Real.cosh (α * ℓ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcosh_pos.ne'
  have htanh : (Real.tanh (α * ℓ) : ℂ) = (Real.sinh (α * ℓ) : ℂ) / (Real.cosh (α * ℓ) : ℂ) := by
    rw [Real.tanh_eq_sinh_div_cosh]; push_cast; rfl
  rw [htanh]
  change -((-1 : ℂ) ^ K_col n * (Real.cosh (α * ℓ) : ℂ) * (-((-1 : ℂ) ^ K_col n) /
      (I * (X_col n : ℂ) * (Real.cosh (α * ℓ) : ℂ) + (Z₀ : ℂ) * (Real.sinh (α * ℓ) : ℂ)))) =
    1 / (I * (X_col n : ℂ) + (Z₀ : ℂ) * ((Real.sinh (α * ℓ) : ℂ) / (Real.cosh (α * ℓ) : ℂ)))
  by_cases hD : I * (X_col n : ℂ) * (Real.cosh (α * ℓ) : ℂ) +
      (Z₀ : ℂ) * (Real.sinh (α * ℓ) : ℂ) = 0
  · have hD' : I * (X_col n : ℂ) + (Z₀ : ℂ) * ((Real.sinh (α * ℓ) : ℂ) /
        (Real.cosh (α * ℓ) : ℂ)) = 0 := by
      have hmul : (I * (X_col n : ℂ) + (Z₀ : ℂ) * ((Real.sinh (α * ℓ) : ℂ) /
          (Real.cosh (α * ℓ) : ℂ))) * (Real.cosh (α * ℓ) : ℂ) =
          I * (X_col n : ℂ) * (Real.cosh (α * ℓ) : ℂ) +
            (Z₀ : ℂ) * (Real.sinh (α * ℓ) : ℂ) := by
        field_simp [hcosh_ne]
      exact mul_eq_zero.mp (hmul.trans hD) |>.resolve_right hcosh_ne
    rw [hD, hD', div_zero, div_zero, mul_zero, neg_zero]
  · have hD' : I * (X_col n : ℂ) + (Z₀ : ℂ) * ((Real.sinh (α * ℓ) : ℂ) /
        (Real.cosh (α * ℓ) : ℂ)) ≠ 0 := by
      intro hzero
      apply hD
      calc
        I * (X_col n : ℂ) * (Real.cosh (α * ℓ) : ℂ) + (Z₀ : ℂ) * (Real.sinh (α * ℓ) : ℂ)
            = (I * (X_col n : ℂ) + (Z₀ : ℂ) * ((Real.sinh (α * ℓ) : ℂ) /
                (Real.cosh (α * ℓ) : ℂ))) * (Real.cosh (α * ℓ) : ℂ) := by
              field_simp [hcosh_ne]
        _ = 0 := by rw [hzero, zero_mul]
    have hsq2 : ((-1 : ℂ) ^ K_col n) ^ 2 = 1 := by
      rw [sq]; exact hsq
    field_simp [hcosh_ne, hD, hD']
    rw [hsq2]

/-- Real part of $[\mathbf{Y}]_{m,m}$ in Simplified Model A:
$\Re\{[\mathbf{Y}]_{m,m}\} = \sum_{n \neq m}
\frac{Z_0 \tanh(\alpha \ell_{n,m})}{X_{n,m}^2 + Z_0^2 \tanh^2(\alpha \ell_{n,m})}$. -/
theorem modelADiagAdmittance_re {N : ℕ} (X_m : ℝ) (X_col : Fin N → ℝ) (α β Z₀ : ℝ)
    (K_col : Fin N → ℤ) (m : Fin N) :
    (modelADiagAdmittance X_m X_col α β Z₀ K_col m).re =
      ∑ n ∈ Finset.univ.erase m,
        let t := Real.tanh (α * ((Real.pi / β) * K_col n))
        (Z₀ * t) / (X_col n ^ 2 + Z₀ ^ 2 * t ^ 2) := by
  rw [modelADiagAdmittance, Complex.add_re, Complex.re_sum]
  have hshunt : (1 / (I * (X_m : ℂ))).re = 0 := by
    have h1 : (1 : ℂ) / (I * (X_m : ℂ)) = ((-(X_m⁻¹) : ℝ) : ℂ) * I := by
      by_cases hXm : X_m = 0
      · simp [hXm]
      · have hXmc : (X_m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hXm
        push_cast
        field_simp [hXmc]
        rw [Complex.I_sq]
        ring
    rw [h1]
    simp
  rw [hshunt, zero_add]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  let t : ℝ := Real.tanh (α * ((Real.pi / β) * K_col n))
  have hterm : (1 : ℂ) / (I * (X_col n : ℂ) + (Z₀ : ℂ) * (t : ℂ)) =
      ((1 : ℝ) : ℂ) / (((Z₀ * t : ℝ) : ℂ) + ((X_col n : ℝ) : ℂ) * I) := by
    congr 1
    push_cast
    ring
  rw [hterm, Complex.div_re, Complex.normSq_add_mul_I]
  simp only [Complex.ofReal_one, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    mul_one, zero_add]
  dsimp [t]
  ring

/-- Strict positivity $\Re\{[\mathbf{Y}]_{m,m}\} > 0$ of the Simplified Model A diagonal admittance
entry for $N \ge 2$, $Z_0 > 0$, and positive attenuation-length products $\alpha \ell_{n,m} > 0$. -/
theorem modelADiagAdmittance_re_pos {N : ℕ} (hN : 2 ≤ N) (X_m : ℝ) (X_col : Fin N → ℝ)
    (α β : ℝ) {Z₀ : ℝ} (hZ₀ : 0 < Z₀) (K_col : Fin N → ℤ) (m : Fin N)
    (hpos : ∀ n ∈ Finset.univ.erase m, 0 < α * ((Real.pi / β) * K_col n)) :
    0 < (modelADiagAdmittance X_m X_col α β Z₀ K_col m).re := by
  rw [modelADiagAdmittance_re]
  have hne : (Finset.univ.erase m).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin]; omega)
  refine Finset.sum_pos (fun n hn ↦ ?_) hne
  let x := α * ((Real.pi / β) * K_col n)
  have hx : 0 < x := hpos n hn
  have hsinh : 0 < Real.sinh x := by
    rw [Real.sinh_eq]
    linarith [Real.exp_lt_exp.mpr (show -x < x by linarith)]
  have ht : 0 < Real.tanh x := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos hsinh (Real.cosh_pos x)
  exact div_pos (mul_pos hZ₀ ht) (by positivity)

/-! ### Simplified Models B and C (Sections V-B and V-C) -/

/-- Simplified Model B off-diagonal admittance entry for lossless interconnections ($\alpha = 0$,
$\gamma = j\beta$) of arbitrary length $\ell_{n,m}$:
$[\mathbf{Y}]_{n,m} =
\frac{-1}{j X_{n,m} \cos(\beta \ell_{n,m}) + j Z_0 \sin(\beta \ell_{n,m})}$. -/
@[expose] def modelBOffDiagAdmittance (X_nm β Z₀ ℓ_nm : ℝ) : ℂ :=
  -1 / (I * (X_nm : ℂ) * (Real.cos (β * ℓ_nm) : ℂ) +
    I * (Z₀ : ℂ) * (Real.sin (β * ℓ_nm) : ℂ))

theorem modelBOffDiagAdmittance_def (X_nm β Z₀ ℓ_nm : ℝ) :
    modelBOffDiagAdmittance X_nm β Z₀ ℓ_nm =
      -1 / (I * (X_nm : ℂ) * (Real.cos (β * ℓ_nm) : ℂ) +
        I * (Z₀ : ℂ) * (Real.sin (β * ℓ_nm) : ℂ)) :=
  rfl

/-- Reduction of `lossyOffDiagAdmittance` to `modelBOffDiagAdmittance` when $\alpha = 0$
($\gamma = j\beta$) and $Z_{n,m} = j X_{n,m}$. -/
theorem lossyOffDiagAdmittance_modelB_eq (X_nm β Z₀ ℓ_nm : ℝ) :
    lossyOffDiagAdmittance (I * (X_nm : ℂ)) (I * (β : ℂ)) Z₀ ℓ_nm =
      modelBOffDiagAdmittance X_nm β Z₀ ℓ_nm := by
  rw [lossyOffDiagAdmittance, modelBOffDiagAdmittance]
  have hpos : I * (β : ℂ) * (ℓ_nm : ℂ) = ((β * ℓ_nm : ℝ) : ℂ) * I := by push_cast; ring
  have hneg : -(I * (β : ℂ)) * (ℓ_nm : ℂ) = (((-(β * ℓ_nm) : ℝ) : ℂ) * I) := by
    push_cast; ring
  rw [hpos, hneg, Complex.exp_mul_I, Complex.exp_mul_I]
  have hcos_eq : Complex.cos ((β * ℓ_nm : ℝ) : ℂ) = (Real.cos (β * ℓ_nm) : ℂ) := by
    exact_mod_cast (Complex.ofReal_cos (β * ℓ_nm)).symm
  have hsin_eq : Complex.sin ((β * ℓ_nm : ℝ) : ℂ) = (Real.sin (β * ℓ_nm) : ℂ) := by
    exact_mod_cast (Complex.ofReal_sin (β * ℓ_nm)).symm
  have hcos_neg : Complex.cos ((-(β * ℓ_nm) : ℝ) : ℂ) = (Real.cos (β * ℓ_nm) : ℂ) := by
    rw [Complex.ofReal_neg, Complex.cos_neg, hcos_eq]
  have hsin_neg : Complex.sin ((-(β * ℓ_nm) : ℝ) : ℂ) = -(Real.sin (β * ℓ_nm) : ℂ) := by
    rw [Complex.ofReal_neg, Complex.sin_neg, hsin_eq]
  rw [hcos_eq, hsin_eq, hcos_neg, hsin_neg]
  have hden :
      (I * (X_nm : ℂ)) * (((Real.cos (β * ℓ_nm) : ℂ) + (Real.sin (β * ℓ_nm) : ℂ) * I) +
          ((Real.cos (β * ℓ_nm) : ℂ) + -(Real.sin (β * ℓ_nm) : ℂ) * I)) +
        (Z₀ : ℂ) * (((Real.cos (β * ℓ_nm) : ℂ) + (Real.sin (β * ℓ_nm) : ℂ) * I) -
          ((Real.cos (β * ℓ_nm) : ℂ) + -(Real.sin (β * ℓ_nm) : ℂ) * I)) =
      2 * (I * (X_nm : ℂ) * (Real.cos (β * ℓ_nm) : ℂ) +
        I * (Z₀ : ℂ) * (Real.sin (β * ℓ_nm) : ℂ)) := by
    ring
  rw [hden]
  by_cases hD : I * (X_nm : ℂ) * (Real.cos (β * ℓ_nm) : ℂ) +
      I * (Z₀ : ℂ) * (Real.sin (β * ℓ_nm) : ℂ) = 0
  · rw [hD, mul_zero, div_zero, div_zero]
  · field_simp [hD]

/-- Every off-diagonal entry in Simplified Model B is purely imaginary
($\Re\{[\mathbf{Y}]_{n,m}\} = 0$). -/
theorem modelBOffDiagAdmittance_re_eq_zero (X_nm β Z₀ ℓ_nm : ℝ) :
    (modelBOffDiagAdmittance X_nm β Z₀ ℓ_nm).re = 0 := by
  let s : ℝ := X_nm * Real.cos (β * ℓ_nm) + Z₀ * Real.sin (β * ℓ_nm)
  have h1 : modelBOffDiagAdmittance X_nm β Z₀ ℓ_nm = ((s⁻¹ : ℝ) : ℂ) * I := by
    rw [modelBOffDiagAdmittance]
    have hden : I * (X_nm : ℂ) * (Real.cos (β * ℓ_nm) : ℂ) +
        I * (Z₀ : ℂ) * (Real.sin (β * ℓ_nm) : ℂ) = I * (s : ℂ) := by
      dsimp [s]; push_cast; ring
    rw [hden]
    by_cases hs : s = 0
    · simp [hs]
    · have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
      push_cast
      field_simp [hsc]
      rw [Complex.I_sq]
  rw [h1]
  simp

/-- Simplified Model B diagonal admittance entry:
$[\mathbf{Y}]_{m,m} = \frac{1}{j X_m} -
\sum_{n \neq m} \cos(\beta \ell_{n,m}) [\mathbf{Y}]_{n,m}$. -/
@[expose] def modelBDiagAdmittance {N : ℕ} (X_m : ℝ) (X_col : Fin N → ℝ) (β Z₀ : ℝ)
    (ℓ_col : Fin N → ℝ) (m : Fin N) : ℂ :=
  1 / (I * (X_m : ℂ)) - ∑ n ∈ Finset.univ.erase m,
    (Real.cos (β * ℓ_col n) : ℂ) * modelBOffDiagAdmittance (X_col n) β Z₀ (ℓ_col n)

theorem modelBDiagAdmittance_def {N : ℕ} (X_m : ℝ) (X_col : Fin N → ℝ) (β Z₀ : ℝ)
    (ℓ_col : Fin N → ℝ) (m : Fin N) :
    modelBDiagAdmittance X_m X_col β Z₀ ℓ_col m =
      1 / (I * (X_m : ℂ)) - ∑ n ∈ Finset.univ.erase m,
        (Real.cos (β * ℓ_col n) : ℂ) * modelBOffDiagAdmittance (X_col n) β Z₀ (ℓ_col n) :=
  rfl

/-- Equivalence between `lossyDiagAdmittance` under Model B assumptions and `modelBDiagAdmittance`,
and tangent form
$\frac{1}{j X_m} + \sum_{n \neq m} \frac{1}{j X_{n,m} + j Z_0 \tan(\beta \ell_{n,m})}$
when $\cos(\beta \ell_{n,m}) \neq 0$. -/
theorem lossyDiagAdmittance_modelB_eq {N : ℕ} (X_m : ℝ) (X_col : Fin N → ℝ) (β Z₀ : ℝ)
    (ℓ_col : Fin N → ℝ) (m : Fin N) :
    lossyDiagAdmittance (I * (X_m : ℂ)) (fun n ↦ I * (X_col n : ℂ)) (I * (β : ℂ)) Z₀ ℓ_col m =
      modelBDiagAdmittance X_m X_col β Z₀ ℓ_col m := by
  rw [lossyDiagAdmittance, modelBDiagAdmittance]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hpos : I * (β : ℂ) * (ℓ_col n : ℂ) = ((β * ℓ_col n : ℝ) : ℂ) * I := by push_cast; ring
  have hneg : -(I * (β : ℂ)) * (ℓ_col n : ℂ) = (((-(β * ℓ_col n) : ℝ) : ℂ) * I) := by
    push_cast; ring
  have hcos_eq : Complex.cos ((β * ℓ_col n : ℝ) : ℂ) = (Real.cos (β * ℓ_col n) : ℂ) := by
    exact_mod_cast (Complex.ofReal_cos (β * ℓ_col n)).symm
  have hsin_eq : Complex.sin ((β * ℓ_col n : ℝ) : ℂ) = (Real.sin (β * ℓ_col n) : ℂ) := by
    exact_mod_cast (Complex.ofReal_sin (β * ℓ_col n)).symm
  have hcos_neg : Complex.cos ((-(β * ℓ_col n) : ℝ) : ℂ) = (Real.cos (β * ℓ_col n) : ℂ) := by
    rw [Complex.ofReal_neg, Complex.cos_neg, hcos_eq]
  have hsin_neg : Complex.sin ((-(β * ℓ_col n) : ℝ) : ℂ) = -(Real.sin (β * ℓ_col n) : ℂ) := by
    rw [Complex.ofReal_neg, Complex.sin_neg, hsin_eq]
  have hexp : (Complex.exp (I * (β : ℂ) * (ℓ_col n : ℂ)) +
      Complex.exp (-(I * (β : ℂ)) * (ℓ_col n : ℂ))) / 2 = (Real.cos (β * ℓ_col n) : ℂ) := by
    rw [hpos, hneg, Complex.exp_mul_I, Complex.exp_mul_I, hcos_eq, hsin_eq, hcos_neg, hsin_neg]
    ring
  rw [hexp, lossyOffDiagAdmittance_modelB_eq]

/-- Tangent form of `modelBDiagAdmittance` when $\cos(\beta \ell_{n,m}) \neq 0$. -/
theorem modelBDiagAdmittance_eq_tan {N : ℕ} (X_m : ℝ) (X_col : Fin N → ℝ) (β Z₀ : ℝ)
    (ℓ_col : Fin N → ℝ) (m : Fin N) (hcos : ∀ n ∈ Finset.univ.erase m, Real.cos (β * ℓ_col n) ≠ 0) :
    modelBDiagAdmittance X_m X_col β Z₀ ℓ_col m =
      1 / (I * (X_m : ℂ)) + ∑ n ∈ Finset.univ.erase m,
        1 / (I * (X_col n : ℂ) + I * (Z₀ : ℂ) * (Real.tan (β * ℓ_col n) : ℂ)) := by
  rw [modelBDiagAdmittance, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [modelBOffDiagAdmittance]
  have hcn : (Real.cos (β * ℓ_col n) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hcos n hn)
  have htan : (Real.tan (β * ℓ_col n) : ℂ) =
      (Real.sin (β * ℓ_col n) : ℂ) / (Real.cos (β * ℓ_col n) : ℂ) := by
    rw [Real.tan_eq_sin_div_cos]; push_cast; rfl
  rw [htan]
  by_cases hD : I * (X_col n : ℂ) * (Real.cos (β * ℓ_col n) : ℂ) +
      I * (Z₀ : ℂ) * (Real.sin (β * ℓ_col n) : ℂ) = 0
  · have hD' : I * (X_col n : ℂ) + I * (Z₀ : ℂ) * ((Real.sin (β * ℓ_col n) : ℂ) /
        (Real.cos (β * ℓ_col n) : ℂ)) = 0 := by
      have hmul : (I * (X_col n : ℂ) + I * (Z₀ : ℂ) * ((Real.sin (β * ℓ_col n) : ℂ) /
          (Real.cos (β * ℓ_col n) : ℂ))) * (Real.cos (β * ℓ_col n) : ℂ) =
          I * (X_col n : ℂ) * (Real.cos (β * ℓ_col n) : ℂ) +
            I * (Z₀ : ℂ) * (Real.sin (β * ℓ_col n) : ℂ) := by
        field_simp [hcn]
      exact mul_eq_zero.mp (hmul.trans hD) |>.resolve_right hcn
    rw [hD, hD', div_zero, div_zero, mul_zero, neg_zero]
  · have hD' : I * (X_col n : ℂ) + I * (Z₀ : ℂ) * ((Real.sin (β * ℓ_col n) : ℂ) /
        (Real.cos (β * ℓ_col n) : ℂ)) ≠ 0 := by
      intro hzero
      apply hD
      calc
        I * (X_col n : ℂ) * (Real.cos (β * ℓ_col n) : ℂ) +
            I * (Z₀ : ℂ) * (Real.sin (β * ℓ_col n) : ℂ)
            = (I * (X_col n : ℂ) + I * (Z₀ : ℂ) * ((Real.sin (β * ℓ_col n) : ℂ) /
                (Real.cos (β * ℓ_col n) : ℂ))) * (Real.cos (β * ℓ_col n) : ℂ) := by
              field_simp [hcn]
        _ = 0 := by rw [hzero, zero_mul]
    field_simp [hcn, hD, hD']

/-- Every diagonal entry in Simplified Model B is purely imaginary
($\Re\{[\mathbf{Y}]_{m,m}\} = 0$). -/
theorem modelBDiagAdmittance_re_eq_zero {N : ℕ} (X_m : ℝ) (X_col : Fin N → ℝ) (β Z₀ : ℝ)
    (ℓ_col : Fin N → ℝ) (m : Fin N) :
    (modelBDiagAdmittance X_m X_col β Z₀ ℓ_col m).re = 0 := by
  rw [modelBDiagAdmittance, Complex.sub_re, Complex.re_sum]
  have hshunt : (1 / (I * (X_m : ℂ))).re = 0 := by
    have h1 : (1 : ℂ) / (I * (X_m : ℂ)) = ((-(X_m⁻¹) : ℝ) : ℂ) * I := by
      by_cases hXm : X_m = 0
      · simp [hXm]
      · have hXmc : (X_m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hXm
        push_cast
        field_simp [hXmc]
        rw [Complex.I_sq]
        ring
    rw [h1]
    simp
  have hsum : ∑ n ∈ Finset.univ.erase m,
      ((Real.cos (β * ℓ_col n) : ℂ) * modelBOffDiagAdmittance (X_col n) β Z₀ (ℓ_col n)).re = 0 := by
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [Complex.re_ofReal_mul, modelBOffDiagAdmittance_re_eq_zero, mul_zero]
  rw [hshunt, hsum, sub_zero]

/-- Simplified Model C off-diagonal admittance entry ($\alpha = 0$ and
$\ell_{n,m} = \frac{\pi}{\beta} K_{n,m}$):
$[\mathbf{Y}]_{n,m} = \frac{-(-1)^{K_{n,m}}}{j X_{n,m}}$. -/
@[expose] def modelCOffDiagAdmittance (X_nm : ℝ) (K_nm : ℤ) : ℂ :=
  -((-1 : ℂ) ^ K_nm) / (I * (X_nm : ℂ))

theorem modelCOffDiagAdmittance_def (X_nm : ℝ) (K_nm : ℤ) :
    modelCOffDiagAdmittance X_nm K_nm = -((-1 : ℂ) ^ K_nm) / (I * (X_nm : ℂ)) :=
  rfl

/-- Simplified Model C diagonal admittance entry:
$[\mathbf{Y}]_{m,m} = \frac{1}{j X_m} + \sum_{n \neq m} \frac{1}{j X_{n,m}}$. -/
@[expose] def modelCDiagAdmittance {N : ℕ} (X_m : ℝ) (X_col : Fin N → ℝ) (m : Fin N) : ℂ :=
  1 / (I * (X_m : ℂ)) + ∑ n ∈ Finset.univ.erase m, 1 / (I * (X_col n : ℂ))

theorem modelCDiagAdmittance_def {N : ℕ} (X_m : ℝ) (X_col : Fin N → ℝ) (m : Fin N) :
    modelCDiagAdmittance X_m X_col m =
      1 / (I * (X_m : ℂ)) + ∑ n ∈ Finset.univ.erase m, 1 / (I * (X_col n : ℂ)) :=
  rfl

/-- Equivalence between Model B with $\ell_{n,m} = \frac{\pi}{\beta} K_{n,m}$ and Model C, and
equivalence to the zero-length lumped-element model ($\ell_{n,m} = 0$) when all $K_{n,m}$
are even. -/
theorem modelB_specializes_to_modelC {N : ℕ} (X_m : ℝ) (X_col : Fin N → ℝ)
    {β : ℝ} (hβ : β ≠ 0) (Z₀ : ℝ) (K_col : Fin N → ℤ) (m : Fin N) :
    (∀ n, modelBOffDiagAdmittance (X_col n) β Z₀ ((Real.pi / β) * K_col n) =
        modelCOffDiagAdmittance (X_col n) (K_col n)) ∧
      modelBDiagAdmittance X_m X_col β Z₀ (fun n ↦ (Real.pi / β) * K_col n) m =
        modelCDiagAdmittance X_m X_col m := by
  have htrig : ∀ n, Real.cos (β * ((Real.pi / β) * K_col n)) = (-1 : ℝ) ^ K_col n ∧
      Real.sin (β * ((Real.pi / β) * K_col n)) = 0 := by
    intro n
    have harg : β * ((Real.pi / β) * K_col n) = K_col n * Real.pi := by
      field_simp [hβ]
    rw [harg, Real.cos_int_mul_pi, Real.sin_int_mul_pi]
    exact ⟨rfl, rfl⟩
  constructor
  · intro n
    obtain ⟨hcos, hsin⟩ := htrig n
    rw [modelBOffDiagAdmittance, modelCOffDiagAdmittance, hcos, hsin]
    simp only [Complex.ofReal_zero, mul_zero, add_zero]
    have hs_ne : ((-1 : ℂ) ^ K_col n) ≠ 0 := zpow_ne_zero _ (by norm_num)
    have hpow_cast : (((-1 : ℝ) ^ K_col n : ℝ) : ℂ) = (-1 : ℂ) ^ K_col n := by
      push_cast; rfl
    rw [hpow_cast]
    by_cases hX : (X_col n : ℂ) = 0
    · simp [hX]
    · field_simp [hs_ne, hX]
      have heven : Even (K_col n + K_col n) := ⟨K_col n, rfl⟩
      have hsq : (-1 : ℂ) ^ K_col n * (-1 : ℂ) ^ K_col n = 1 := by
        rw [← zpow_add₀ (by norm_num)]
        exact heven.neg_one_zpow
      calc
        -1 = -((-1 : ℂ) ^ K_col n * (-1 : ℂ) ^ K_col n) := by rw [hsq]
        _ = -((-1 : ℂ) ^ K_col n) ^ 2 := by ring
  · rw [modelBDiagAdmittance, modelCDiagAdmittance, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    obtain ⟨hcos, hsin⟩ := htrig n
    rw [modelBOffDiagAdmittance, hcos, hsin]
    simp only [Complex.ofReal_zero, mul_zero, add_zero]
    have hpow_cast : (((-1 : ℝ) ^ K_col n : ℝ) : ℂ) = (-1 : ℂ) ^ K_col n := by
      push_cast; rfl
    rw [hpow_cast]
    have hs_ne : ((-1 : ℂ) ^ K_col n) ≠ 0 := zpow_ne_zero _ (by norm_num)
    by_cases hX : (X_col n : ℂ) = 0
    · simp [hX]
    · field_simp [hs_ne, hX]

/-- When all $K_{n,m}$ are even ($\ell_{n,m}$ is an integer multiple of $\lambda$), Simplified
Model C coincides identically with the zero-length lumped-element admittance model
($\ell_{n,m} = 0$). -/
theorem modelC_even_eq_zero_length {N : ℕ} (X_m : ℝ) (X_col : Fin N → ℝ) (γ : ℂ) (Z₀ : ℝ)
    (K_col : Fin N → ℤ) (hK : ∀ n, Even (K_col n)) (m : Fin N) :
    (∀ n, modelCOffDiagAdmittance (X_col n) (K_col n) =
        lossyOffDiagAdmittance (I * (X_col n : ℂ)) γ Z₀ 0) ∧
      modelCDiagAdmittance X_m X_col m =
        lossyDiagAdmittance (I * (X_m : ℂ)) (fun n ↦ I * (X_col n : ℂ)) γ Z₀ (fun _ ↦ 0) m := by
  have hoff : ∀ n, modelCOffDiagAdmittance (X_col n) (K_col n) =
      lossyOffDiagAdmittance (I * (X_col n : ℂ)) γ Z₀ 0 := by
    intro n
    rw [modelCOffDiagAdmittance, lossyOffDiagAdmittance, (hK n).neg_one_zpow]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, add_zero]
    by_cases hX : (X_col n : ℂ) = 0
    · simp [hX]
    · field_simp [hX]
      ring
  refine ⟨hoff, ?_⟩
  rw [modelCDiagAdmittance, lossyDiagAdmittance, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← hoff n, modelCOffDiagAdmittance, (hK n).neg_one_zpow]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  ring

end Papers.arxiv_2402_05881
