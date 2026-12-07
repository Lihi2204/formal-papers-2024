module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tara Esmaeilbeig, Kumar Vijay Mishra,
   Mojtaba Soltanalian, "Beyond Diagonal RIS: Key to Next-Generation Integrated Sensing and
   Communications?", arXiv:2402.14157 (v2), https://arxiv.org/abs/2402.14157. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2402_14157.QuadraticUpdates

/-!
# Finite-Alphabet Quantization, Unitary Procrustes Update, and Algorithm 1

This module formalizes the second part of Section IV and Section V of `arXiv:2402.14157v2`:
the finite-alphabet phase update of `\boldsymbol{\phi}_1` (Eqs. (25)–(27)),
the unitary Procrustes / singular value decomposition (SVD) polar factor update of `\mathbf{U}`
(Eqs. (28)–(29)) in both literal unscaled-unitary (`\mathbf{U}^{\mathrm{H}}\mathbf{U} =
\mathbf{I}_L`) and repaired scaled-unitary (`\mathbf{U}^{\mathrm{H}}\mathbf{U} = L\mathbf{I}_L`)
forms, the overall alternating optimization procedure (Algorithm 1) and its continuous-phase
specialization (Remark 1), and a concrete multi-antenna BD-RIS ISAC system verifying joint
satisfiability of all hypotheses.

## Main declarations

* `Papers.arxiv_2402_14157.phi1UpdateC`,
  `Papers.arxiv_2402_14157.lagrangianP2_eq_neg_phi1Linear_add_const`,
  `Papers.arxiv_2402_14157.lagrangianP2FullVec_eq_neg_phi1Linear_add_const`: reduction of
  minimizing `\mathcal{L}` over `\boldsymbol{\phi}_1 \in \mathbf{\Omega}_M^{L(L+1)/2}` to
  maximizing `\mathrm{Re}(\hat{\mathbf{c}}^{(r)\mathrm{H}}\boldsymbol{\phi}_1)` (Eq. (25)).
* `Papers.arxiv_2402_14157.re_star_mul_exp_I_eq_norm_mul_cos`: coordinatewise cosine
  reformulation `\mathrm{Re}(c^* e^{\mathrm{j}\gamma}) = \|c\| \cos(\gamma - \arg c)` (Eq. (26)).
* `Papers.arxiv_2402_14157.quantizedPhaseUpdate`,
  `Papers.arxiv_2402_14157.quantizedPhaseUpdate_maximizes_linear`,
  `Papers.arxiv_2402_14157.quantizedPhaseUpdate_minimizes_lagrangianP2`,
  `Papers.arxiv_2402_14157.quantizedPhaseUpdate_minimizes_lagrangianP2FullVec`: global optimality
  of the exhaustive-search discrete phase update
  `\phi_{1,l}^{(r)} = e^{\mathrm{j} 2\pi m_l^{(r)} / M}` (Eq. (27)).
* `Papers.arxiv_2402_14157.frobeniusDistSq`, `Papers.arxiv_2402_14157.unitaryPolarUpdate`,
  `Papers.arxiv_2402_14157.unitaryPolarUpdate_minimizes_frobeniusDistSq`,
  `Papers.arxiv_2402_14157.unitaryPolarUpdate_minimizes_lagrangianP2FullVec`: global optimality of
  the SVD polar factor `\mathbf{U}^{(r)} = \mathbf{U}_1 \mathbf{U}_2^{\mathrm{H}}` for the literal
  unscaled unitary update problem `\mathbf{U}^{\mathrm{H}}\mathbf{U} = \mathbf{I}_L`
  (Eqs. (28)–(29)).
* `Papers.arxiv_2402_14157.scaledUnitaryPolarUpdate`,
  `Papers.arxiv_2402_14157.scaledUnitaryPolarUpdate_conjTranspose_mul_self`,
  `Papers.arxiv_2402_14157.scaledUnitaryPolarUpdate_minimizes_frobeniusDistSq`,
  `Papers.arxiv_2402_14157.scaledUnitaryPolarUpdate_minimizes_lagrangianP2FullVec`: global
  optimality of the scaled polar factor
  `\mathbf{U}_{\mathrm{scaled}}^{(r)} = \sqrt{L}\,\mathbf{U}_1 \mathbf{U}_2^{\mathrm{H}}` over
  `\mathbf{U}^{\mathrm{H}}\mathbf{U} = L\mathbf{I}_L`, matching the repaired `IsFeasibleP1` /
  `IsFeasibleP2` constraint.
* `Papers.arxiv_2402_14157.unitaryUpdateLiteral`,
  `Papers.arxiv_2402_14157.unitaryUpdateLiteral_counterexample`: the literal expression
  `\mathbf{U}_2 \mathbf{U}_1^{\mathrm{H}}` in Eq. (29) and a counterexample showing it fails to
  minimize `\|\mathbf{\Phi}^{(r)} - \mathbf{U}\|_F^2` when
  `\mathbf{\Phi}^{(r)} = \mathrm{j}\mathbf{I}_L`.
* `Papers.arxiv_2402_14157.reconstructScatteringMatrix`,
  `Papers.arxiv_2402_14157.lagrangianContinuous`,
  `Papers.arxiv_2402_14157.lagrangianContinuousFullVec`: Algorithm 1 output reconstruction
  `\mathbf{\Phi}^* = \mathrm{vec}_{L,L}^{-1}(\mathbf{D}_L\boldsymbol{\phi}^{(r)})` and Remark 1
  continuous-phase Lagrangians.
* `Papers.arxiv_2402_14157.intendedDomain_bdRIS_isac_nonvacuous`: concrete multi-element
  (`L = 2, N = 2, K = 2, M = 4`) BD-RIS ISAC witness demonstrating joint satisfiability of all
  paper hypotheses.

## Source correspondence

* Section IV, Eqs. (25)–(27): `phi1UpdateC`, `lagrangianP2_eq_neg_phi1Linear_add_const`,
  `lagrangianP2FullVec_eq_neg_phi1Linear_add_const`,
  `re_star_mul_exp_I_eq_norm_mul_cos`, `quantizedPhaseUpdate`,
  `isQuantizedVec_quantizedPhaseUpdate`, `quantizedPhaseUpdate_maximizes_linear`,
  `quantizedPhaseUpdate_minimizes_lagrangianP2`,
  `quantizedPhaseUpdate_minimizes_lagrangianP2FullVec`.
* Section IV, Eqs. (28)–(29): `frobeniusDistSq`,
  `unitaryPolarUpdate`, `unitaryPolarUpdate_conjTranspose_mul_self`,
  `unitaryPolarUpdate_minimizes_frobeniusDistSq`,
  `unitaryPolarUpdate_minimizes_lagrangianP2FullVec`,
  `scaledUnitaryPolarUpdate`, `scaledUnitaryPolarUpdate_conjTranspose_mul_self`,
  `scaledUnitaryPolarUpdate_minimizes_frobeniusDistSq`,
  `scaledUnitaryPolarUpdate_minimizes_lagrangianP2FullVec`.
* Section IV, Algorithm 1 and Remark 1: `reconstructScatteringMatrix`,
  `isSymm_reconstructScatteringMatrix`, `lagrangianContinuous`,
  `lagrangianP2_rho1_zero_eq_lagrangianContinuous`, `lagrangianContinuousFullVec`,
  `lagrangianP2FullVec_rho1_zero_eq_lagrangianContinuousFullVec`.
-/

public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2402_14157

section AlternatingOptimization

variable {K L N : ℕ}

/-! ### Update of `\boldsymbol{\phi}_1`: Finite-alphabet phase quantization (Eqs. (25)–(27)) -/

/-- Linear coefficient vector `\hat{\mathbf{c}}^{(r)} = \rho_1 \boldsymbol{\phi}^{(r)}` for the
finite-alphabet `\boldsymbol{\phi}_1` subproblem (Eq. (25), line 267). -/
noncomputable def phi1UpdateC (ρ₁ : ℝ) (ϕ : LowerTriIdx L → ℂ) : LowerTriIdx L → ℂ :=
  ((ρ₁ : ℝ) : ℂ) • ϕ

theorem phi1UpdateC_def (ρ₁ : ℝ) (ϕ : LowerTriIdx L → ℂ) :
    phi1UpdateC ρ₁ ϕ = ((ρ₁ : ℝ) : ℂ) • ϕ := by
  rfl

@[simp]
theorem phi1UpdateC_apply (ρ₁ : ℝ) (ϕ : LowerTriIdx L → ℂ) (l : LowerTriIdx L) :
    phi1UpdateC ρ₁ ϕ l = (ρ₁ : ℂ) * ϕ l := by
  rfl

/-- On the quantized feasible set `\boldsymbol{\phi}_1 \in \mathbf{\Omega}_M^{L(L+1)/2}`, the
Lagrangian `lagrangianP2` equals `-\mathrm{Re}(\hat{\mathbf{c}}^{(r)\mathrm{H}}\boldsymbol{\phi}_1)`
plus a constant independent of `\boldsymbol{\phi}_1`, so minimizing `\mathcal{L}` is equivalent to
maximizing `\mathrm{Re}(\hat{\mathbf{c}}^{(r)\mathrm{H}}\boldsymbol{\phi}_1)` (Eq. (25)). -/
theorem lagrangianP2_eq_neg_phi1Linear_add_const (β σcSq σrSq ρ₀ ρ₁ ρ₂ : ℝ) (αT : ℂ)
    (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ)
    (ϕ ϕ₀ : LowerTriIdx L → ℂ) {ϕ₁ : LowerTriIdx L → ℂ} {M : ℕ}
    (hϕ₁ : IsQuantizedVec M ϕ₁) (U : Matrix (Fin L) (Fin L) ℂ) :
    lagrangianP2 β σcSq σrSq ρ₀ ρ₁ ρ₂ αT F H G a P ϕ ϕ₀ ϕ₁ U =
      -(star (phi1UpdateC ρ₁ ϕ) ⬝ᵥ ϕ₁).re +
      (-surrogateObj β σcSq σrSq αT F H G a P ϕ ϕ₀ +
        (ρ₀ / 2) * vecDistSq ϕ₀ ϕ +
        (ρ₁ / 2) * ((star ϕ ⬝ᵥ ϕ).re + (Fintype.card (LowerTriIdx L) : ℝ)) +
        (ρ₂ / 2) * vecDistSq (vech U) ϕ) := by
  rw [lagrangianP2_def, vecDistSq_comm ϕ₁ ϕ,
    vecDistSq_of_isUnimodularVec ϕ hϕ₁.isUnimodularVec, phi1UpdateC]
  simp only [star_smul, smul_dotProduct, smul_eq_mul, RCLike.star_def, Complex.conj_ofReal,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Full-vectorized penalty Lagrangian analogue of `lagrangianP2_eq_neg_phi1Linear_add_const`:
on `\boldsymbol{\phi}_1 \in \mathbf{\Omega}_M^{L(L+1)/2}`, `lagrangianP2FullVec` equals
`-\mathrm{Re}(\hat{\mathbf{c}}^{(r)\mathrm{H}}\boldsymbol{\phi}_1)` plus a constant independent
of `\boldsymbol{\phi}_1` (Eq. (25)). -/
theorem lagrangianP2FullVec_eq_neg_phi1Linear_add_const (β σcSq σrSq ρ₀ ρ₁ ρ₂ : ℝ) (αT : ℂ)
    (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ)
    (ϕ ϕ₀ : LowerTriIdx L → ℂ) {ϕ₁ : LowerTriIdx L → ℂ} {M : ℕ}
    (hϕ₁ : IsQuantizedVec M ϕ₁) (U : Matrix (Fin L) (Fin L) ℂ) :
    lagrangianP2FullVec β σcSq σrSq ρ₀ ρ₁ ρ₂ αT F H G a P ϕ ϕ₀ ϕ₁ U =
      -(star (phi1UpdateC ρ₁ ϕ) ⬝ᵥ ϕ₁).re +
      (-surrogateObj β σcSq σrSq αT F H G a P ϕ ϕ₀ +
        (ρ₀ / 2) * vecDistSq ϕ₀ ϕ +
        (ρ₁ / 2) * ((star ϕ ⬝ᵥ ϕ).re + (Fintype.card (LowerTriIdx L) : ℝ)) +
        (ρ₂ / 2) * vecDistSq U.vec (duplicationMatrix L ℂ *ᵥ ϕ)) := by
  rw [lagrangianP2FullVec_def, vecDistSq_comm ϕ₁ ϕ,
    vecDistSq_of_isUnimodularVec ϕ hϕ₁.isUnimodularVec, phi1UpdateC]
  simp only [star_smul, smul_dotProduct, smul_eq_mul, RCLike.star_def, Complex.conj_ofReal,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Coordinatewise cosine reformulation (Eq. (26), lines 268–273):
for any complex number `c` and phase angle `γ : ℝ`,
`\mathrm{Re}(c^* e^{\mathrm{j}\gamma}) = \|c\| \cos(\gamma - \arg c)`. -/
theorem re_star_mul_exp_I_eq_norm_mul_cos (c : ℂ) (γ : ℝ) :
    (star c * Complex.exp (Complex.I * (γ : ℂ))).re = ‖c‖ * Real.cos (γ - Complex.arg c) := by
  have hc : (‖c‖ : ℂ) * Complex.exp ((Complex.arg c : ℂ) * Complex.I) = c :=
    Complex.norm_mul_exp_arg_mul_I c
  have hc_re : c.re = ‖c‖ * Real.cos (Complex.arg c) := by
    have h := congrArg Complex.re hc
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero] at h
    exact h.symm
  have hc_im : c.im = ‖c‖ * Real.sin (Complex.arg c) := by
    have h := congrArg Complex.im hc
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_im, zero_mul, add_zero] at h
    exact h.symm
  rw [Complex.star_def, mul_comm Complex.I]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hc_re, hc_im, Real.cos_sub]
  ring

/-- Discrete phase update vector `\boldsymbol{\phi}_1^{(r)}` (Eq. (27)):
`\phi_{1,l}^{(r)} = e^{\mathrm{j} 2\pi m_l^{(r)} / M}` for index choices `m : ι → ℕ`. -/
noncomputable def quantizedPhaseUpdate (M : ℕ) {ι : Type*} (m : ι → ℕ) : ι → ℂ :=
  fun l ↦ Complex.exp (Complex.I * ((2 * Real.pi * (m l : ℝ) / (M : ℝ) : ℝ) : ℂ))

theorem quantizedPhaseUpdate_def (M : ℕ) {ι : Type*} (m : ι → ℕ) (l : ι) :
    quantizedPhaseUpdate M m l =
      Complex.exp (Complex.I * ((2 * Real.pi * (m l : ℝ) / (M : ℝ) : ℝ) : ℂ)) := by
  rfl

/-- If `m l < M` for every coordinate `l`, then `quantizedPhaseUpdate M m` belongs to
`\mathbf{\Omega}_M^{|ι|}` (`IsQuantizedVec M`). -/
theorem isQuantizedVec_quantizedPhaseUpdate {M : ℕ} {ι : Type*} {m : ι → ℕ}
    (hm : ∀ l, m l < M) :
    IsQuantizedVec M (quantizedPhaseUpdate M m) := by
  intro l
  exact ⟨2 * Real.pi * (m l : ℝ) / (M : ℝ), ⟨m l, hm l, rfl⟩, rfl⟩

/-- Global optimality of the coordinatewise exhaustive-search update (Eqs. (25)–(27)):
if for each `l`, `m l < M` maximizes `\cos(2\pi k / M - \arg(\hat{c}_l^{(r)}))` over
`k \in \{0, \ldots, M-1\}`, then `quantizedPhaseUpdate M m` globally maximizes
`\mathrm{Re}(\hat{\mathbf{c}}^{(r)\mathrm{H}}\boldsymbol{\phi}_1)` over all
`\boldsymbol{\phi}_1 \in \mathbf{\Omega}_M^{|ι|}`. -/
theorem quantizedPhaseUpdate_maximizes_linear {M : ℕ} {ι : Type*} [Fintype ι]
    (hatc : ι → ℂ) {m : ι → ℕ}
    (hm_max : ∀ l, ∀ k < M,
      Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ) - Complex.arg (hatc l)) ≤
        Real.cos (2 * Real.pi * (m l : ℝ) / (M : ℝ) - Complex.arg (hatc l)))
    {ϕ₁ : ι → ℂ} (hϕ₁ : IsQuantizedVec M ϕ₁) :
    (star hatc ⬝ᵥ ϕ₁).re ≤ (star hatc ⬝ᵥ quantizedPhaseUpdate M m).re := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, quantizedPhaseUpdate]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  rcases hϕ₁ l with ⟨ω, ⟨k, hkM, rfl⟩, hϕl⟩
  rw [hϕl, re_star_mul_exp_I_eq_norm_mul_cos, re_star_mul_exp_I_eq_norm_mul_cos]
  exact mul_le_mul_of_nonneg_left (hm_max l k hkM) (norm_nonneg (hatc l))

/-- Global optimality of `quantizedPhaseUpdate M m` for minimizing the penalized Lagrangian
`\mathcal{L}(\boldsymbol{\phi}^{(r)}, \boldsymbol{\phi}_0^{(r)}, \boldsymbol{\phi}_1,
\mathbf{U}^{(r-1)})` over `\boldsymbol{\phi}_1 \in \mathbf{\Omega}_M^{L(L+1)/2}`. -/
theorem quantizedPhaseUpdate_minimizes_lagrangianP2 (β σcSq σrSq ρ₀ ρ₁ ρ₂ : ℝ) (αT : ℂ)
    (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ)
    (ϕ ϕ₀ : LowerTriIdx L → ℂ) (U : Matrix (Fin L) (Fin L) ℂ)
    {M : ℕ} {m : LowerTriIdx L → ℕ} (hm_lt : ∀ l, m l < M)
    (hm_max : ∀ l, ∀ k < M,
      Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ) - Complex.arg (phi1UpdateC ρ₁ ϕ l)) ≤
        Real.cos (2 * Real.pi * (m l : ℝ) / (M : ℝ) - Complex.arg (phi1UpdateC ρ₁ ϕ l)))
    {ϕ₁ : LowerTriIdx L → ℂ} (hϕ₁ : IsQuantizedVec M ϕ₁) :
    lagrangianP2 β σcSq σrSq ρ₀ ρ₁ ρ₂ αT F H G a P ϕ ϕ₀ (quantizedPhaseUpdate M m) U ≤
      lagrangianP2 β σcSq σrSq ρ₀ ρ₁ ρ₂ αT F H G a P ϕ ϕ₀ ϕ₁ U := by
  have hQ_opt : IsQuantizedVec M (quantizedPhaseUpdate M m) :=
    isQuantizedVec_quantizedPhaseUpdate hm_lt
  rw [lagrangianP2_eq_neg_phi1Linear_add_const β σcSq σrSq ρ₀ ρ₁ ρ₂ αT F H G a P ϕ ϕ₀ hQ_opt U,
    lagrangianP2_eq_neg_phi1Linear_add_const β σcSq σrSq ρ₀ ρ₁ ρ₂ αT F H G a P ϕ ϕ₀ hϕ₁ U]
  have hLin := quantizedPhaseUpdate_maximizes_linear (phi1UpdateC ρ₁ ϕ) hm_max hϕ₁
  linarith

/-- Global optimality of `quantizedPhaseUpdate M m` for minimizing the full-vectorized penalized
Lagrangian `lagrangianP2FullVec` over `\boldsymbol{\phi}_1 \in \mathbf{\Omega}_M^{L(L+1)/2}`. -/
theorem quantizedPhaseUpdate_minimizes_lagrangianP2FullVec (β σcSq σrSq ρ₀ ρ₁ ρ₂ : ℝ) (αT : ℂ)
    (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ)
    (ϕ ϕ₀ : LowerTriIdx L → ℂ) (U : Matrix (Fin L) (Fin L) ℂ)
    {M : ℕ} {m : LowerTriIdx L → ℕ} (hm_lt : ∀ l, m l < M)
    (hm_max : ∀ l, ∀ k < M,
      Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ) - Complex.arg (phi1UpdateC ρ₁ ϕ l)) ≤
        Real.cos (2 * Real.pi * (m l : ℝ) / (M : ℝ) - Complex.arg (phi1UpdateC ρ₁ ϕ l)))
    {ϕ₁ : LowerTriIdx L → ℂ} (hϕ₁ : IsQuantizedVec M ϕ₁) :
    lagrangianP2FullVec β σcSq σrSq ρ₀ ρ₁ ρ₂ αT F H G a P ϕ ϕ₀ (quantizedPhaseUpdate M m) U ≤
      lagrangianP2FullVec β σcSq σrSq ρ₀ ρ₁ ρ₂ αT F H G a P ϕ ϕ₀ ϕ₁ U := by
  have hQ_opt : IsQuantizedVec M (quantizedPhaseUpdate M m) :=
    isQuantizedVec_quantizedPhaseUpdate hm_lt
  rw [lagrangianP2FullVec_eq_neg_phi1Linear_add_const
      β σcSq σrSq ρ₀ ρ₁ ρ₂ αT F H G a P ϕ ϕ₀ hQ_opt U,
    lagrangianP2FullVec_eq_neg_phi1Linear_add_const
      β σcSq σrSq ρ₀ ρ₁ ρ₂ αT F H G a P ϕ ϕ₀ hϕ₁ U]
  have hLin := quantizedPhaseUpdate_maximizes_linear (phi1UpdateC ρ₁ ϕ) hm_max hϕ₁
  linarith

/-! ### Update of `\mathbf{U}`: Unitary Procrustes / SVD polar factor (Eqs. (28)–(29)) -/

/-- Squared Frobenius distance
`\|\mathbf{A} - \mathbf{B}\|_F^2 =
\mathrm{Re}(\mathrm{Tr}((\mathbf{A} - \mathbf{B})^{\mathrm{H}}(\mathbf{A} - \mathbf{B})))`
between two complex matrices. -/
noncomputable def frobeniusDistSq {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℂ) : ℝ :=
  ((A - B)ᴴ * (A - B)).trace.re

theorem frobeniusDistSq_def {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℂ) :
    frobeniusDistSq A B = ((A - B)ᴴ * (A - B)).trace.re := by
  rfl

/-- The squared Frobenius distance between `A` and `B` coincides with the squared Euclidean
distance between `A.vec` and `B.vec`. -/
theorem frobeniusDistSq_eq_vecDistSq {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℂ) :
    frobeniusDistSq A B = vecDistSq A.vec B.vec := by
  rw [frobeniusDistSq, ← Matrix.star_vec_dotProduct_vec, Matrix.vec_sub, vecDistSq_def]

/-- The squared Frobenius distance is nonnegative. -/
theorem frobeniusDistSq_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℂ) :
    0 ≤ frobeniusDistSq A B := by
  rw [frobeniusDistSq_eq_vecDistSq]
  exact vecDistSq_nonneg A.vec B.vec

@[simp]
theorem frobeniusDistSq_self {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    frobeniusDistSq A A = 0 := by
  simp [frobeniusDistSq]

/-- For any matrix `\mathbf{\Phi}` and any unitary matrix `\mathbf{U}`
(`\mathbf{U}^{\mathrm{H}}\mathbf{U} = \mathbf{I}`),
`\|\mathbf{\Phi} - \mathbf{U}\|_F^2 = \mathrm{Re}(\mathrm{Tr}(\mathbf{\Phi}^{\mathrm{H}}
\mathbf{\Phi})) + L - 2 \mathrm{Re}(\mathrm{Tr}(\mathbf{U}^{\mathrm{H}}\mathbf{\Phi}))`. -/
theorem frobeniusDistSq_of_unitary (Φ : Matrix (Fin L) (Fin L) ℂ)
    {U : Matrix (Fin L) (Fin L) ℂ} (hU : Uᴴ * U = 1) :
    frobeniusDistSq Φ U =
      (Φᴴ * Φ).trace.re + (L : ℝ) - 2 * (Uᴴ * Φ).trace.re := by
  have hExpand : (Φ - U)ᴴ * (Φ - U) = Φᴴ * Φ + Uᴴ * U - (Φᴴ * U + Uᴴ * Φ) := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    abel
  have hTrace : ((Φ - U)ᴴ * (Φ - U)).trace =
      (Φᴴ * Φ).trace + (1 : Matrix (Fin L) (Fin L) ℂ).trace -
        ((Uᴴ * Φ)ᴴ.trace + (Uᴴ * Φ).trace) := by
    rw [hExpand, hU, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hRe := congrArg Complex.re hTrace
  simp only [Complex.sub_re, Complex.add_re, Matrix.trace_one, Fintype.card_fin,
    Complex.natCast_re, Matrix.trace_conjTranspose, RCLike.star_def, Complex.conj_re] at hRe
  rw [frobeniusDistSq, hRe]
  ring

/-- Polar factor update `\mathbf{U}^{(r)} = \mathbf{U}_1 \mathbf{U}_2^{\mathrm{H}}` solving the
unscaled unitary Procrustes subproblem (Eqs. (28)–(29)) for an SVD
`\mathbf{\Phi}^{(r)} = \mathbf{U}_1 \mathbf{\Sigma} \mathbf{U}_2^{\mathrm{H}}`. -/
def unitaryPolarUpdate (U₁ U₂ : Matrix (Fin L) (Fin L) ℂ) : Matrix (Fin L) (Fin L) ℂ :=
  U₁ * U₂ᴴ

theorem unitaryPolarUpdate_def (U₁ U₂ : Matrix (Fin L) (Fin L) ℂ) :
    unitaryPolarUpdate U₁ U₂ = U₁ * U₂ᴴ := by
  rfl

/-- If `\mathbf{U}_1` and `\mathbf{U}_2` are unitary (`\mathbf{U}_1^{\mathrm{H}}\mathbf{U}_1 =
\mathbf{I}` and `\mathbf{U}_2^{\mathrm{H}}\mathbf{U}_2 = \mathbf{I}`), then
`\mathbf{U}^{(r)} = \mathbf{U}_1 \mathbf{U}_2^{\mathrm{H}}` is unitary. -/
theorem unitaryPolarUpdate_conjTranspose_mul_self
    {U₁ U₂ : Matrix (Fin L) (Fin L) ℂ} (hU₁ : U₁ᴴ * U₁ = 1) (hU₂ : U₂ᴴ * U₂ = 1) :
    (unitaryPolarUpdate U₁ U₂)ᴴ * unitaryPolarUpdate U₁ U₂ = 1 := by
  have hU₂' : U₂ * U₂ᴴ = 1 := mul_eq_one_comm.mp hU₂
  calc
    (U₁ * U₂ᴴ)ᴴ * (U₁ * U₂ᴴ) = U₂ * (U₁ᴴ * U₁) * U₂ᴴ := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = U₂ * U₂ᴴ := by rw [hU₁, Matrix.mul_one]
    _ = 1 := hU₂'

private theorem re_diag_le_one_of_unitary {W : Matrix (Fin L) (Fin L) ℂ}
    (hW : Wᴴ * W = 1) (i : Fin L) :
    (W i i).re ≤ 1 := by
  have hEntry : ((Wᴴ * W) i i).re = 1 := by
    rw [hW, Matrix.one_apply_eq, Complex.one_re]
  have hSum : ((Wᴴ * W) i i).re = ∑ k : Fin L, ‖W k i‖ ^ 2 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  have hSqLe : ‖W i i‖ ^ 2 ≤ 1 := by
    rw [← hEntry, hSum]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖W k i‖) (Finset.mem_univ i)
  have hNormLe : ‖W i i‖ ≤ 1 := by
    nlinarith [norm_nonneg (W i i)]
  exact (Complex.re_le_norm (W i i)).trans hNormLe

/-- Global optimality of the SVD polar factor `\mathbf{U}^{(r)} = \mathbf{U}_1
\mathbf{U}_2^{\mathrm{H}}` for Problem (28): given any SVD
`\mathbf{\Phi} = \mathbf{U}_1 \mathbf{\Sigma} \mathbf{U}_2^{\mathrm{H}}` with unitary
`\mathbf{U}_1, \mathbf{U}_2` and nonnegative singular values `\sigma_i \ge 0`,
`unitaryPolarUpdate U₁ U₂` minimizes `\|\mathbf{\Phi} - \mathbf{U}\|_F^2` over all unitary matrices
`\mathbf{U}`. -/
theorem unitaryPolarUpdate_minimizes_frobeniusDistSq
    {Φ U₁ U₂ : Matrix (Fin L) (Fin L) ℂ} {σ : Fin L → ℝ}
    (hU₁ : U₁ᴴ * U₁ = 1) (hU₂ : U₂ᴴ * U₂ = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hSVD : Φ = U₁ * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * U₂ᴴ)
    {U : Matrix (Fin L) (Fin L) ℂ} (hU : Uᴴ * U = 1) :
    frobeniusDistSq Φ (unitaryPolarUpdate U₁ U₂) ≤ frobeniusDistSq Φ U := by
  have hUnitPolar : (unitaryPolarUpdate U₁ U₂)ᴴ * unitaryPolarUpdate U₁ U₂ = 1 :=
    unitaryPolarUpdate_conjTranspose_mul_self hU₁ hU₂
  rw [frobeniusDistSq_of_unitary Φ hUnitPolar, frobeniusDistSq_of_unitary Φ hU]
  let D : Matrix (Fin L) (Fin L) ℂ := Matrix.diagonal (fun i ↦ (σ i : ℂ))
  have hTracePolar : ((unitaryPolarUpdate U₁ U₂)ᴴ * Φ).trace.re = ∑ i : Fin L, σ i := by
    have hProd : (unitaryPolarUpdate U₁ U₂)ᴴ * Φ = U₂ * D * U₂ᴴ := by
      rw [unitaryPolarUpdate, hSVD]
      calc
        (U₁ * U₂ᴴ)ᴴ * (U₁ * D * U₂ᴴ) = U₂ * (U₁ᴴ * U₁) * D * U₂ᴴ := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = U₂ * D * U₂ᴴ := by rw [hU₁, Matrix.mul_one]
    have hTr : (U₂ * D * U₂ᴴ).trace = D.trace := by
      rw [Matrix.trace_mul_cycle, hU₂, Matrix.one_mul]
    rw [hProd, hTr]
    simp [D, Matrix.trace, Matrix.diag]
  let W : Matrix (Fin L) (Fin L) ℂ := U₂ᴴ * Uᴴ * U₁
  have hWUnit : Wᴴ * W = 1 := by
    have hU₂' : U₂ * U₂ᴴ = 1 := mul_eq_one_comm.mp hU₂
    have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
    calc
      Wᴴ * W = U₁ᴴ * U * (U₂ * U₂ᴴ) * Uᴴ * U₁ := by
        simp [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = U₁ᴴ * (U * Uᴴ) * U₁ := by
        rw [hU₂', Matrix.mul_one]
        simp [Matrix.mul_assoc]
      _ = U₁ᴴ * U₁ := by rw [hU', Matrix.mul_one]
      _ = 1 := hU₁
  have hTraceU : (Uᴴ * Φ).trace.re = ∑ i : Fin L, (W i i).re * σ i := by
    have hTr : (Uᴴ * Φ).trace = (W * D).trace := by
      rw [hSVD]
      calc
        (Uᴴ * (U₁ * D * U₂ᴴ)).trace = ((Uᴴ * U₁) * D * U₂ᴴ).trace := by
          simp [Matrix.mul_assoc]
        _ = (U₂ᴴ * (Uᴴ * U₁) * D).trace := Matrix.trace_mul_cycle (Uᴴ * U₁) D U₂ᴴ
        _ = (W * D).trace := by simp [W, Matrix.mul_assoc]
    rw [hTr]
    simp only [Matrix.trace, Matrix.diag, D, Matrix.mul_diagonal, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hSumLe : (Uᴴ * Φ).trace.re ≤ ((unitaryPolarUpdate U₁ U₂)ᴴ * Φ).trace.re := by
    rw [hTraceU, hTracePolar]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hWi := re_diag_le_one_of_unitary hWUnit i
    nlinarith [hσ i]
  linarith

/-- When `\rho_2 \ge 0`, the SVD polar factor `\mathbf{U}^{(r)} = \mathbf{U}_1
\mathbf{U}_2^{\mathrm{H}}` globally minimizes the full-matrix penalized Lagrangian
`lagrangianP2FullVec` over all unscaled unitary matrices `\mathbf{U}`
(`\mathbf{U}^{\mathrm{H}}\mathbf{U} = \mathbf{I}_L`, literal Eq. (28)). -/
theorem unitaryPolarUpdate_minimizes_lagrangianP2FullVec
    (β σcSq σrSq ρ₀ ρ₁ : ℝ) {ρ₂ : ℝ} (hρ₂ : 0 ≤ ρ₂) (αT : ℂ)
    (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ)
    (ϕ ϕ₀ ϕ₁ : LowerTriIdx L → ℂ)
    {U₁ U₂ : Matrix (Fin L) (Fin L) ℂ} {σ : Fin L → ℝ}
    (hU₁ : U₁ᴴ * U₁ = 1) (hU₂ : U₂ᴴ * U₂ = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hSVD : vecInv (duplicationMatrix L ℂ *ᵥ ϕ) =
      U₁ * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * U₂ᴴ)
    {U : Matrix (Fin L) (Fin L) ℂ} (hU : Uᴴ * U = 1) :
    lagrangianP2FullVec β σcSq σrSq ρ₀ ρ₁ ρ₂ αT F H G a P ϕ ϕ₀ ϕ₁ (unitaryPolarUpdate U₁ U₂) ≤
      lagrangianP2FullVec β σcSq σrSq ρ₀ ρ₁ ρ₂ αT F H G a P ϕ ϕ₀ ϕ₁ U := by
  let Φ := vecInv (duplicationMatrix L ℂ *ᵥ ϕ)
  have hVecDist : ∀ V : Matrix (Fin L) (Fin L) ℂ,
      vecDistSq V.vec (duplicationMatrix L ℂ *ᵥ ϕ) = frobeniusDistSq Φ V := by
    intro V
    rw [frobeniusDistSq_eq_vecDistSq, vec_vecInv, vecDistSq_comm]
  simp only [lagrangianP2FullVec_def, hVecDist]
  have hFrob := unitaryPolarUpdate_minimizes_frobeniusDistSq hU₁ hU₂ hσ hSVD hU
  nlinarith

/-- For any matrix `\mathbf{\Phi}` and any scaled unitary matrix `\mathbf{U}`
(`\mathbf{U}^{\mathrm{H}}\mathbf{U} = L\mathbf{I}_L`),
`\|\mathbf{\Phi} - \mathbf{U}\|_F^2 = \mathrm{Re}(\mathrm{Tr}(\mathbf{\Phi}^{\mathrm{H}}
\mathbf{\Phi})) + L^2 - 2 \mathrm{Re}(\mathrm{Tr}(\mathbf{U}^{\mathrm{H}}\mathbf{\Phi}))`. -/
theorem frobeniusDistSq_of_scaledUnitary (Φ : Matrix (Fin L) (Fin L) ℂ)
    {U : Matrix (Fin L) (Fin L) ℂ}
    (hU : Uᴴ * U = (L : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) :
    frobeniusDistSq Φ U =
      (Φᴴ * Φ).trace.re + (L : ℝ) ^ 2 - 2 * (Uᴴ * Φ).trace.re := by
  have hExpand : (Φ - U)ᴴ * (Φ - U) = Φᴴ * Φ + Uᴴ * U - (Φᴴ * U + Uᴴ * Φ) := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    abel
  have hTrace : ((Φ - U)ᴴ * (Φ - U)).trace =
      (Φᴴ * Φ).trace + ((L : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)).trace -
        ((Uᴴ * Φ)ᴴ.trace + (Uᴴ * Φ).trace) := by
    rw [hExpand, hU, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hRe := congrArg Complex.re hTrace
  simp only [Complex.sub_re, Complex.add_re, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    mul_zero, sub_zero, Matrix.trace_conjTranspose, RCLike.star_def, Complex.conj_re] at hRe
  rw [frobeniusDistSq, hRe]
  ring

/-- Scaled polar factor update `\mathbf{U}_{\mathrm{scaled}}^{(r)} =
\sqrt{L}\,\mathbf{U}_1 \mathbf{U}_2^{\mathrm{H}}` solving the repaired scaled-unitary Procrustes
subproblem `\mathbf{U}^{\mathrm{H}}\mathbf{U} = L\mathbf{I}_L` consistent with `IsFeasibleP1` and
`IsFeasibleP2` (coinciding with `unitaryPolarUpdate` when `L = 1`). -/
noncomputable def scaledUnitaryPolarUpdate (U₁ U₂ : Matrix (Fin L) (Fin L) ℂ) :
    Matrix (Fin L) (Fin L) ℂ :=
  ((Real.sqrt (L : ℝ) : ℝ) : ℂ) • unitaryPolarUpdate U₁ U₂

theorem scaledUnitaryPolarUpdate_def (U₁ U₂ : Matrix (Fin L) (Fin L) ℂ) :
    scaledUnitaryPolarUpdate U₁ U₂ =
      ((Real.sqrt (L : ℝ) : ℝ) : ℂ) • unitaryPolarUpdate U₁ U₂ := by
  rfl

/-- For `L = 1`, `scaledUnitaryPolarUpdate` coincides with `unitaryPolarUpdate`. -/
theorem scaledUnitaryPolarUpdate_one (U₁ U₂ : Matrix (Fin 1) (Fin 1) ℂ) :
    scaledUnitaryPolarUpdate U₁ U₂ = unitaryPolarUpdate U₁ U₂ := by
  simp [scaledUnitaryPolarUpdate]

/-- If `\mathbf{U}_1` and `\mathbf{U}_2` are unitary, then
`\mathbf{U}_{\mathrm{scaled}}^{(r)} = \sqrt{L}\,\mathbf{U}_1 \mathbf{U}_2^{\mathrm{H}}` satisfies
the repaired scaled unitarity constraint `\mathbf{U}^{\mathrm{H}}\mathbf{U} = L\mathbf{I}_L` from
`IsFeasibleP1` and `IsFeasibleP2`. -/
theorem scaledUnitaryPolarUpdate_conjTranspose_mul_self
    {U₁ U₂ : Matrix (Fin L) (Fin L) ℂ} (hU₁ : U₁ᴴ * U₁ = 1) (hU₂ : U₂ᴴ * U₂ = 1) :
    (scaledUnitaryPolarUpdate U₁ U₂)ᴴ * scaledUnitaryPolarUpdate U₁ U₂ =
      (L : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) := by
  rw [scaledUnitaryPolarUpdate, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, unitaryPolarUpdate_conjTranspose_mul_self hU₁ hU₂]
  have hSq : (star ((Real.sqrt (L : ℝ) : ℝ) : ℂ)) * ((Real.sqrt (L : ℝ) : ℝ) : ℂ) = (L : ℂ) := by
    rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg L), Complex.ofReal_natCast]
  rw [hSq]

private theorem re_trace_conjTranspose_mul_le_unitaryPolarUpdate
    {Φ U₁ U₂ : Matrix (Fin L) (Fin L) ℂ} {σ : Fin L → ℝ}
    (hU₁ : U₁ᴴ * U₁ = 1) (hU₂ : U₂ᴴ * U₂ = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hSVD : Φ = U₁ * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * U₂ᴴ)
    {V : Matrix (Fin L) (Fin L) ℂ} (hV : Vᴴ * V = 1) :
    (Vᴴ * Φ).trace.re ≤ ((unitaryPolarUpdate U₁ U₂)ᴴ * Φ).trace.re := by
  have hFrob := unitaryPolarUpdate_minimizes_frobeniusDistSq hU₁ hU₂ hσ hSVD hV
  rw [frobeniusDistSq_of_unitary Φ (unitaryPolarUpdate_conjTranspose_mul_self hU₁ hU₂),
    frobeniusDistSq_of_unitary Φ hV] at hFrob
  linarith

/-- Global optimality of the scaled SVD polar factor `\mathbf{U}_{\mathrm{scaled}}^{(r)} =
\sqrt{L}\,\mathbf{U}_1 \mathbf{U}_2^{\mathrm{H}}` over all scaled-unitary matrices
`\mathbf{U}^{\mathrm{H}}\mathbf{U} = L\mathbf{I}_L` matching `IsFeasibleP1` and
`IsFeasibleP2`. -/
theorem scaledUnitaryPolarUpdate_minimizes_frobeniusDistSq
    {Φ U₁ U₂ : Matrix (Fin L) (Fin L) ℂ} {σ : Fin L → ℝ}
    (hU₁ : U₁ᴴ * U₁ = 1) (hU₂ : U₂ᴴ * U₂ = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hSVD : Φ = U₁ * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * U₂ᴴ)
    {U : Matrix (Fin L) (Fin L) ℂ}
    (hU : Uᴴ * U = (L : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) :
    frobeniusDistSq Φ (scaledUnitaryPolarUpdate U₁ U₂) ≤ frobeniusDistSq Φ U := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have hEq : scaledUnitaryPolarUpdate U₁ U₂ = U := Subsingleton.elim _ _
    rw [hEq]
  · have hs_pos : (0 : ℝ) < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hL)
    have hs_ne : Real.sqrt (L : ℝ) ≠ 0 := ne_of_gt hs_pos
    let V : Matrix (Fin L) (Fin L) ℂ := (Real.sqrt (L : ℝ))⁻¹ • U
    have hReal : (Real.sqrt (L : ℝ))⁻¹ * (Real.sqrt (L : ℝ))⁻¹ * (L : ℝ) = 1 := by
      have hSq : Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) = (L : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg L)
      calc
        (Real.sqrt (L : ℝ))⁻¹ * (Real.sqrt (L : ℝ))⁻¹ * (L : ℝ)
            = (Real.sqrt (L : ℝ))⁻¹ * (Real.sqrt (L : ℝ))⁻¹ *
                (Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ)) := by rw [hSq]
        _ = 1 := by field_simp [hs_ne]
    have hV : Vᴴ * V = 1 := by
      have hU_real : Uᴴ * U = (L : ℝ) • (1 : Matrix (Fin L) (Fin L) ℂ) := by
        rw [hU]
        ext i j
        simp
      calc
        Vᴴ * V = ((Real.sqrt (L : ℝ))⁻¹ * (Real.sqrt (L : ℝ))⁻¹) • (Uᴴ * U) := by
          simp [V, Matrix.conjTranspose_smul, smul_smul]
        _ = (1 : ℝ) • (1 : Matrix (Fin L) (Fin L) ℂ) := by
          rw [hU_real, smul_smul, hReal]
        _ = 1 := one_smul _ _
    have hUV : U = Real.sqrt (L : ℝ) • V := by
      simp only [V, smul_smul, mul_inv_cancel₀ hs_ne, one_smul]
    have hScaledUnit := scaledUnitaryPolarUpdate_conjTranspose_mul_self hU₁ hU₂
    rw [frobeniusDistSq_of_scaledUnitary Φ hScaledUnit, frobeniusDistSq_of_scaledUnitary Φ hU]
    have hTrPolar :
        ((scaledUnitaryPolarUpdate U₁ U₂)ᴴ * Φ).trace.re =
          Real.sqrt (L : ℝ) * ((unitaryPolarUpdate U₁ U₂)ᴴ * Φ).trace.re := by
      rw [scaledUnitaryPolarUpdate, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul,
        smul_eq_mul, RCLike.star_def, Complex.conj_ofReal, Complex.re_ofReal_mul]
    have hTrU : (Uᴴ * Φ).trace.re = Real.sqrt (L : ℝ) * (Vᴴ * Φ).trace.re := by
      rw [hUV, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul,
        star_trivial, Complex.real_smul, Complex.re_ofReal_mul]
    have hLe := mul_le_mul_of_nonneg_left
      (re_trace_conjTranspose_mul_le_unitaryPolarUpdate hU₁ hU₂ hσ hSVD hV) (le_of_lt hs_pos)
    linarith

/-- When `\rho_2 \ge 0`, the scaled SVD polar factor `\mathbf{U}_{\mathrm{scaled}}^{(r)} =
\sqrt{L}\,\mathbf{U}_1 \mathbf{U}_2^{\mathrm{H}}` globally minimizes `lagrangianP2FullVec` over
all scaled-unitary matrices `\mathbf{U}^{\mathrm{H}}\mathbf{U} = L\mathbf{I}_L` matching
`IsFeasibleP2`. -/
theorem scaledUnitaryPolarUpdate_minimizes_lagrangianP2FullVec
    (β σcSq σrSq ρ₀ ρ₁ : ℝ) {ρ₂ : ℝ} (hρ₂ : 0 ≤ ρ₂) (αT : ℂ)
    (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ)
    (ϕ ϕ₀ ϕ₁ : LowerTriIdx L → ℂ)
    {U₁ U₂ : Matrix (Fin L) (Fin L) ℂ} {σ : Fin L → ℝ}
    (hU₁ : U₁ᴴ * U₁ = 1) (hU₂ : U₂ᴴ * U₂ = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hSVD : vecInv (duplicationMatrix L ℂ *ᵥ ϕ) =
      U₁ * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * U₂ᴴ)
    {U : Matrix (Fin L) (Fin L) ℂ}
    (hU : Uᴴ * U = (L : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) :
    lagrangianP2FullVec β σcSq σrSq ρ₀ ρ₁ ρ₂ αT F H G a P ϕ ϕ₀ ϕ₁
        (scaledUnitaryPolarUpdate U₁ U₂) ≤
      lagrangianP2FullVec β σcSq σrSq ρ₀ ρ₁ ρ₂ αT F H G a P ϕ ϕ₀ ϕ₁ U := by
  let Φ := vecInv (duplicationMatrix L ℂ *ᵥ ϕ)
  have hVecDist : ∀ V : Matrix (Fin L) (Fin L) ℂ,
      vecDistSq V.vec (duplicationMatrix L ℂ *ᵥ ϕ) = frobeniusDistSq Φ V := by
    intro V
    rw [frobeniusDistSq_eq_vecDistSq, vec_vecInv, vecDistSq_comm]
  simp only [lagrangianP2FullVec_def, hVecDist]
  have hFrob := scaledUnitaryPolarUpdate_minimizes_frobeniusDistSq hU₁ hU₂ hσ hSVD hU
  nlinarith

/-- Literal matrix `\mathbf{U}_{\mathrm{lit}}^{(r)} = \mathbf{U}_2 \mathbf{U}_1^{\mathrm{H}}`. -/
def unitaryUpdateLiteral (U₁ U₂ : Matrix (Fin L) (Fin L) ℂ) : Matrix (Fin L) (Fin L) ℂ :=
  U₂ * U₁ᴴ

theorem unitaryUpdateLiteral_def (U₁ U₂ : Matrix (Fin L) (Fin L) ℂ) :
    unitaryUpdateLiteral U₁ U₂ = U₂ * U₁ᴴ := by
  rfl

/-- Counterexample showing that the literal expression `\mathbf{U}_2 \mathbf{U}_1^{\mathrm{H}}`
in Eq. (29) does not minimize `\|\mathbf{\Phi}^{(r)} - \mathbf{U}\|_F^2` over unitary
`\mathbf{U}`: for any `L > 0`, `\mathbf{\Phi}^{(r)} = \mathrm{j}\mathbf{I}_L` is a complex
symmetric unitary BD-RIS scattering matrix (`IsBDRISScattering`) with SVD
`\mathbf{U}_1 = \mathrm{j}\mathbf{I}_L`, `\mathbf{\Sigma} = \mathbf{I}_L`, `\mathbf{U}_2 =
\mathbf{I}_L`; the polar factor `\mathbf{U}_1 \mathbf{U}_2^{\mathrm{H}} = \mathrm{j}\mathbf{I}_L`
achieves squared Frobenius distance `0`, whereas `\mathbf{U}_2 \mathbf{U}_1^{\mathrm{H}} =
-\mathrm{j}\mathbf{I}_L` has squared Frobenius distance `4L > 0`. -/
theorem unitaryUpdateLiteral_counterexample {L : ℕ} (hL : 0 < L) :
    ∃ (Φ U₁ U₂ : Matrix (Fin L) (Fin L) ℂ) (σ : Fin L → ℝ),
      IsBDRISScattering Φ ∧
      U₁ᴴ * U₁ = 1 ∧ U₂ᴴ * U₂ = 1 ∧ (∀ i, 0 ≤ σ i) ∧
      Φ = U₁ * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * U₂ᴴ ∧
      frobeniusDistSq Φ (unitaryPolarUpdate U₁ U₂) = 0 ∧
      frobeniusDistSq Φ (unitaryUpdateLiteral U₁ U₂) = 4 * (L : ℝ) ∧
      frobeniusDistSq Φ (unitaryPolarUpdate U₁ U₂) <
        frobeniusDistSq Φ (unitaryUpdateLiteral U₁ U₂) := by
  let Φ : Matrix (Fin L) (Fin L) ℂ := Complex.I • (1 : Matrix (Fin L) (Fin L) ℂ)
  let U₁ : Matrix (Fin L) (Fin L) ℂ := Complex.I • (1 : Matrix (Fin L) (Fin L) ℂ)
  let U₂ : Matrix (Fin L) (Fin L) ℂ := 1
  let σ : Fin L → ℝ := fun _ ↦ 1
  have hU₁_unit : U₁ᴴ * U₁ = 1 := by
    simp [U₁, Matrix.conjTranspose_smul, smul_smul]
  have hU₂_unit : U₂ᴴ * U₂ = 1 := by
    simp [U₂]
  have hΦ_symm : Φ.IsSymm := by
    ext i j
    simp [Φ, Matrix.one_apply, eq_comm]
  have hSVD : Φ = U₁ * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * U₂ᴴ := by
    simp [Φ, U₁, U₂, σ]
  have hPolar : unitaryPolarUpdate U₁ U₂ = Φ := by
    simp [unitaryPolarUpdate, U₁, U₂, Φ]
  have hFrobPolar : frobeniusDistSq Φ (unitaryPolarUpdate U₁ U₂) = 0 := by
    rw [hPolar, frobeniusDistSq_self]
  have hLit :
      Φ - unitaryUpdateLiteral U₁ U₂ =
        (2 * Complex.I) • (1 : Matrix (Fin L) (Fin L) ℂ) := by
    ext i j
    simp [Φ, unitaryUpdateLiteral, U₁, U₂, sub_neg_eq_add, ← two_mul, mul_assoc]
  have hFrobLit : frobeniusDistSq Φ (unitaryUpdateLiteral U₁ U₂) = 4 * (L : ℝ) := by
    rw [frobeniusDistSq, hLit, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      Matrix.trace_smul, Matrix.trace_one]
    simp only [Fintype.card_fin, smul_eq_mul, map_mul, Complex.star_def, Complex.conj_I,
      Complex.conj_ofNat, mul_neg, mul_assoc, neg_mul]
    norm_num
    ring
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  refine ⟨Φ, U₁, U₂, σ, ⟨hΦ_symm, hU₁_unit⟩, hU₁_unit, hU₂_unit, fun _ ↦ zero_le_one,
    hSVD, hFrobPolar, hFrobLit, ?_⟩
  linarith

/-! ### Algorithm 1 output reconstruction, Remark 1, and intended-domain non-vacuity -/

/-- Output reconstruction
`\mathbf{\Phi}^* = \mathrm{vec}_{L,L}^{-1}(\mathbf{D}_L\boldsymbol{\phi}^{(r)})`. -/
def reconstructScatteringMatrix (ϕ : LowerTriIdx L → ℂ) : Matrix (Fin L) (Fin L) ℂ :=
  vecInv (duplicationMatrix L ℂ *ᵥ ϕ)

theorem reconstructScatteringMatrix_def (ϕ : LowerTriIdx L → ℂ) :
    reconstructScatteringMatrix ϕ = vecInv (duplicationMatrix L ℂ *ᵥ ϕ) := by
  rfl

/-- The reconstructed matrix
`\mathbf{\Phi}^* = \mathrm{vec}_{L,L}^{-1}(\mathbf{D}_L\boldsymbol{\phi})`
is always complex symmetric (`(\mathbf{\Phi}^*)^{\top} = \mathbf{\Phi}^*`). -/
theorem isSymm_reconstructScatteringMatrix (ϕ : LowerTriIdx L → ℂ) :
    (reconstructScatteringMatrix ϕ).IsSymm :=
  isSymm_vecInv_duplicationMatrix_mulVec ϕ

@[simp]
theorem vech_reconstructScatteringMatrix (ϕ : LowerTriIdx L → ℂ) :
    vech (reconstructScatteringMatrix ϕ) = ϕ :=
  vech_vecInv_duplicationMatrix_mulVec ϕ

/-- If `\boldsymbol{\phi}` is unimodular (`\boldsymbol{\phi} \in \mathbf{\Omega}^{L(L+1)/2}`),
then every entry of `reconstructScatteringMatrix ϕ` lies in `\mathbf{\Omega}`. -/
theorem mem_unitCirclePhaseSet_reconstructScatteringMatrix
    {ϕ : LowerTriIdx L → ℂ} (hϕ : IsUnimodularVec ϕ) (i j : Fin L) :
    reconstructScatteringMatrix ϕ i j ∈ unitCirclePhaseSet := by
  simp only [reconstructScatteringMatrix, vecInv_apply, duplicationMatrix_mulVec]
  exact hϕ (symmPair (j, i))

/-- Continuous-phase penalized Lagrangian obtained by
removing the discrete-alphabet auxiliary variable `\boldsymbol{\phi}_1`. -/
noncomputable def lagrangianContinuous (β σcSq σrSq ρ₀ ρ₂ : ℝ) (αT : ℂ)
    (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ)
    (ϕ ϕ₀ : LowerTriIdx L → ℂ) (U : Matrix (Fin L) (Fin L) ℂ) : ℝ :=
  -surrogateObj β σcSq σrSq αT F H G a P ϕ ϕ₀ +
    (ρ₀ / 2) * vecDistSq ϕ₀ ϕ +
    (ρ₂ / 2) * vecDistSq (vech U) ϕ

/-- Setting `\rho_1 = 0` in `lagrangianP2` recovers the continuous-phase Lagrangian. -/
@[simp]
theorem lagrangianP2_rho1_zero_eq_lagrangianContinuous (β σcSq σrSq ρ₀ ρ₂ : ℝ) (αT : ℂ)
    (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ)
    (ϕ ϕ₀ ϕ₁ : LowerTriIdx L → ℂ) (U : Matrix (Fin L) (Fin L) ℂ) :
    lagrangianP2 β σcSq σrSq ρ₀ 0 ρ₂ αT F H G a P ϕ ϕ₀ ϕ₁ U =
      lagrangianContinuous β σcSq σrSq ρ₀ ρ₂ αT F H G a P ϕ ϕ₀ U := by
  simp [lagrangianP2_def, lagrangianContinuous]

/-- Full-vectorized continuous-phase penalized Lagrangian obtained by removing the
discrete-alphabet auxiliary variable `\boldsymbol{\phi}_1` (Remark 1). -/
noncomputable def lagrangianContinuousFullVec (β σcSq σrSq ρ₀ ρ₂ : ℝ) (αT : ℂ)
    (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ)
    (ϕ ϕ₀ : LowerTriIdx L → ℂ) (U : Matrix (Fin L) (Fin L) ℂ) : ℝ :=
  -surrogateObj β σcSq σrSq αT F H G a P ϕ ϕ₀ +
    (ρ₀ / 2) * vecDistSq ϕ₀ ϕ +
    (ρ₂ / 2) * vecDistSq U.vec (duplicationMatrix L ℂ *ᵥ ϕ)

/-- Setting `\rho_1 = 0` in `lagrangianP2FullVec` recovers `lagrangianContinuousFullVec`. -/
@[simp]
theorem lagrangianP2FullVec_rho1_zero_eq_lagrangianContinuousFullVec
    (β σcSq σrSq ρ₀ ρ₂ : ℝ) (αT : ℂ)
    (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ)
    (ϕ ϕ₀ ϕ₁ : LowerTriIdx L → ℂ) (U : Matrix (Fin L) (Fin L) ℂ) :
    lagrangianP2FullVec β σcSq σrSq ρ₀ 0 ρ₂ αT F H G a P ϕ ϕ₀ ϕ₁ U =
      lagrangianContinuousFullVec β σcSq σrSq ρ₀ ρ₂ αT F H G a P ϕ ϕ₀ U := by
  simp [lagrangianP2FullVec_def, lagrangianContinuousFullVec]

/-- Concrete multi-element (`L = 2, N = 2, K = 2, M = 4`) BD-RIS ISAC system witness demonstrating
that all standing and main-theorem hypotheses (feasible complex symmetric unitary BD-RIS scattering
matrix, `M`-ary quantized phases, positive noise variances, non-zero target reflectivity, strictly
positive communications, radar, and weighted total SNRs, and agreement between the matrix trace SNR
and the half-vectorized surrogate form) are jointly satisfied. -/
theorem intendedDomain_bdRIS_isac_nonvacuous :
    ∃ (F H Φ G P : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 2 → ℂ),
      ¬ Φ.IsDiag ∧
      IsFeasibleP1 4 Φ ∧
      IsFeasibleP2 4 (vech Φ) (vech Φ) (vech Φ) Φ ∧
      0 < snrComm 1 F H Φ G P ∧
      0 < snrRadar 1 1 G Φ a P ∧
      0 < snrTotal (1 / 2) 1 1 1 F H Φ G a P ∧
      snrTotal (1 / 2) 1 1 1 F H Φ G a P =
        surrogateObj (1 / 2) 1 1 1 F H G a P (vech Φ) (vech Φ) +
          (1 - (1 / 2 : ℝ)) * (star F.vec ⬝ᵥ (hatP 1 P *ᵥ F.vec)).re := by
  let F : Matrix (Fin 2) (Fin 2) ℂ := 0
  let H : Matrix (Fin 2) (Fin 2) ℂ := 1
  let Φ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 1 else Complex.I
  let G : Matrix (Fin 2) (Fin 2) ℂ := 1
  let P : Matrix (Fin 2) (Fin 2) ℂ := 1
  let a : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else 0
  have hNotDiag : ¬ Φ.IsDiag := by
    intro hD
    have h01 : Φ 0 1 = 0 := hD (by decide)
    simp [Φ] at h01
  have hSymm : Φ.IsSymm := by
    ext i j
    simp [Φ, eq_comm]
  have hI_mem : Complex.I ∈ discretePhaseSet 4 := by
    refine ⟨2 * Real.pi * ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ), ⟨1, by decide, rfl⟩, ?_⟩
    have hAngle :
        Complex.I * ((2 * Real.pi * ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) : ℝ) : ℂ) =
          (Real.pi / 2 : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hAngle, Complex.exp_pi_div_two_mul_I]
  have hUnit : Φᴴ * Φ = ((2 : ℕ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Φ, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring
  have hFeas1 : IsFeasibleP1 4 Φ := by
    refine ⟨?_, hUnit, hSymm⟩
    intro i j
    dsimp [Φ]
    split_ifs
    · exact one_mem_discretePhaseSet (by decide)
    · exact hI_mem
  have hComm : 0 < snrComm 1 F H Φ G P := by
    simp [snrComm_def, commChannel_def, F, H, Φ, G, P, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_two]
  have hRadar : 0 < snrRadar 1 1 G Φ a P := by
    simp [snrRadar_def, radarRespMatrix_def, steeringOuter_def, Matrix.vecMulVec, G, Φ, a, P,
      Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  have hTotal : 0 < snrTotal (1 / 2) 1 1 1 F H Φ G a P := by
    rw [snrTotal_def]
    linarith
  refine ⟨F, H, Φ, G, P, a, hNotDiag, hFeas1, hFeas1.toIsFeasibleP2, hComm, hRadar, hTotal,
    snrTotal_eq_surrogateObj_add_const (1 / 2) 1 1 1 F H hSymm G a P⟩

end AlternatingOptimization

end Papers.arxiv_2402_14157
