module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Li, Bruno Clerckx, "Non-Reciprocal
   Beyond Diagonal RIS: Multiport Network Models and Performance Benefits in Full-Duplex
   Systems", arXiv:2411.04370 (v2), https://arxiv.org/abs/2411.04370v2. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04370.ReciprocalDesign
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Line-of-Sight Performance Evaluation, 4x Gain, and Beam Analysis (`arXiv:2411.04370v2`)

This module formalizes Section V of Hongyu Li and Bruno Clerckx, *Non-Reciprocal Beyond Diagonal
RIS: Multiport Network Models and Performance Benefits in Full-Duplex Systems*
(`arXiv:2411.04370v2`): LoS ULA propagation, closed-form reciprocal BD-RIS solutions
`optRecipThetaSS` and `optRecipThetaNoSS`, the 4x structural-scattering uplink gain and specular
characterization, repaired mismatch cancellation, beam patterns, aligned singular values, and the
structural-scattering self-interference peak.

## Source correspondence

- `FINAL_VERSION.tex` Sec. V, Eq. (46): `ulaSteering`, `losFading`, `losChannel`.
- `FINAL_VERSION.tex` Sec. V, Eqs. (47)–(50) and Remark 4: `optRecipThetaSS`,
  `optRecipThetaNoSS`, `strengthSS_U_optRecipThetaSS_eq_max`, `maxStrengthSS_U_los_eq`,
  `maxStrengthSS_U_los_le_four_mul`, `maxStrengthSS_U_los_eq_four_mul_of_sum_pi`,
  `maxStrengthSS_U_los_eq_four_mul_iff`, `strengthNoSS_U_optRecipThetaNoSS_eq_max`,
  `remark4_four_times_los_gain`.
- `FINAL_VERSION.tex` Sec. V.A, Eqs. (51a)–(52d): `beamImpingingNoSS`, `beamReflectedNoSS`,
  `beamImpingingSS`, `beamReflectedSS`, and evaluation theorems.
- `FINAL_VERSION.tex` Sec. V.B.1–2: `aligned_los_incidentMatrix_singularValues`,
  `normalizedStrengthSS_D_optRecipThetaSS_of_mirror`.
- `FINAL_VERSION.tex` Sec. V.B.3, Eq. (55) (repaired):
  `normalizedStrengthSS_U_optRecipThetaNoSS_eq`,
  `normalizedStrengthSS_U_optRecipThetaNoSS_eq_zero`.
- `FINAL_VERSION.tex` Sec. V.C.2: `los_structural_scattering_interference_max`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2411_04370/Errata.lean` for the Eq. (55)
missing-modulus counterexample (`erratum_eq55_missing_abs_display`).
-/

public section

namespace Papers.arxiv_2411_04370

open Matrix
open scoped InnerProductSpace

/-! ### 1. Half-Wavelength ULA Steering Vectors and Line-of-Sight Channels -/

section LoSModel

private lemma norm_exp_I_mul_pi_mul_real (r : ℝ) :
    ‖Complex.exp (Complex.I * Real.pi * (r : ℂ))‖ = 1 := by
  have h : Complex.I * (Real.pi : ℂ) * (r : ℂ) = (((Real.pi * r : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma star_exp_I_mul_pi_mul_real (r : ℝ) :
    star (Complex.exp (Complex.I * Real.pi * (r : ℂ))) =
      Complex.exp (-Complex.I * Real.pi * (r : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1; simp [Complex.conj_I]

private lemma cos_add_cos_of_sum_pi {a b : ℝ} (h : a + b = Real.pi) :
    (Real.cos a : ℂ) + (Real.cos b : ℂ) = 0 := by
  rw [← Complex.ofReal_add, show a = Real.pi - b by linarith, Real.cos_pi_sub,
    neg_add_cancel, Complex.ofReal_zero]

/-- Unit-norm half-wavelength uniform linear array steering vector at angle `φ : ℝ` with `N_I`
elements: `k ↦ (√N_I)⁻¹ * exp (I * π * k * cos φ)`. -/
noncomputable def ulaSteering (N_I : ℕ) (φ : ℝ) : Fin N_I → ℂ :=
  fun k ↦ ((Real.sqrt N_I : ℂ)⁻¹) * Complex.exp (Complex.I * Real.pi * (k : ℂ) * Real.cos φ)

/-- Definitional unfolding of `ulaSteering`. -/
theorem ulaSteering_def (N_I : ℕ) (φ : ℝ) :
    ulaSteering N_I φ = fun k : Fin N_I ↦
      ((Real.sqrt N_I : ℂ)⁻¹) * Complex.exp (Complex.I * Real.pi * (k : ℂ) * Real.cos φ) := by
  rfl

/-- Pointwise evaluation of `ulaSteering`. -/
theorem ulaSteering_apply (N_I : ℕ) (φ : ℝ) (k : Fin N_I) :
    ulaSteering N_I φ k =
      ((Real.sqrt N_I : ℂ)⁻¹) * Complex.exp (Complex.I * Real.pi * (k : ℂ) * Real.cos φ) := by
  rfl

private lemma norm_ulaSteering_entry (N_I : ℕ) (φ : ℝ) (k : Fin N_I) :
    ‖ulaSteering N_I φ k‖ = (Real.sqrt N_I)⁻¹ := by
  rw [ulaSteering_apply, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),
    show Complex.I * (Real.pi : ℂ) * (k : ℂ) * (Real.cos φ : ℂ) =
      Complex.I * Real.pi * (((k : ℝ) * Real.cos φ : ℝ) : ℂ) by push_cast; ring,
    norm_exp_I_mul_pi_mul_real, mul_one]

/-- Every non-degenerate half-wavelength ULA steering vector has unit Euclidean norm. -/
theorem norm_ulaSteering {N_I : ℕ} (hN : 0 < N_I) (φ : ℝ) :
    ‖WithLp.toLp 2 (ulaSteering N_I φ)‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 (ulaSteering N_I φ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [norm_ulaSteering_entry, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N_I),
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

/-- A half-wavelength ULA steering vector with `0 < N_I` is nonzero. -/
theorem ulaSteering_ne_zero {N_I : ℕ} (hN : 0 < N_I) (φ : ℝ) : ulaSteering N_I φ ≠ 0 := by
  intro h
  have hnorm := norm_ulaSteering hN φ
  have hzero : WithLp.toLp 2 (ulaSteering N_I φ) = 0 := by rw [h]; rfl
  rw [hzero, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Normalizing a non-degenerate ULA steering vector returns the vector unchanged. -/
theorem normalizeVec_ulaSteering {N_I : ℕ} (hN : 0 < N_I) (φ : ℝ) :
    normalizeVec (ulaSteering N_I φ) = ulaSteering N_I φ := by
  rw [normalizeVec_def, norm_ulaSteering hN, Complex.ofReal_one, inv_one, one_smul]

private lemma ulaSteering_dot_star_self {N_I : ℕ} (hN : 0 < N_I) (φ : ℝ) :
    ulaSteering N_I φ ⬝ᵥ star (ulaSteering N_I φ) = 1 := by
  have hinner : ulaSteering N_I φ ⬝ᵥ star (ulaSteering N_I φ) =
      ⟪WithLp.toLp 2 (ulaSteering N_I φ), WithLp.toLp 2 (ulaSteering N_I φ)⟫_ℂ := by
    simp only [dotProduct, Pi.star_apply, PiLp.inner_apply, RCLike.inner_apply',
      Complex.star_def]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hinner, inner_self_eq_norm_sq_to_K, norm_ulaSteering hN φ]
  simp

/-- Explicit exponential-sum formula for the bilinear dot product of two ULA steering vectors. -/
theorem ulaSteering_dot_ulaSteering (N_I : ℕ) (φ ψ : ℝ) :
    ulaSteering N_I φ ⬝ᵥ ulaSteering N_I ψ =
      (N_I : ℂ)⁻¹ * ∑ k : Fin N_I,
        Complex.exp (Complex.I * Real.pi * (k : ℂ) * (Real.cos φ + Real.cos ψ)) := by
  by_cases hN : N_I = 0
  · subst hN; simp [dotProduct]
  · have hsqrt : ((Real.sqrt N_I : ℂ)⁻¹) * ((Real.sqrt N_I : ℂ)⁻¹) = (N_I : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N_I)]
      push_cast; rfl
    simp only [dotProduct, ulaSteering_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc ((Real.sqrt N_I : ℂ)⁻¹ * Complex.exp (Complex.I * Real.pi * (k : ℂ) * Real.cos φ)) *
          ((Real.sqrt N_I : ℂ)⁻¹ * Complex.exp (Complex.I * Real.pi * (k : ℂ) * Real.cos ψ))
        = (((Real.sqrt N_I : ℂ)⁻¹) * ((Real.sqrt N_I : ℂ)⁻¹)) *
            (Complex.exp (Complex.I * Real.pi * (k : ℂ) * Real.cos φ) *
              Complex.exp (Complex.I * Real.pi * (k : ℂ) * Real.cos ψ)) := by ring
      _ = (N_I : ℂ)⁻¹ *
            Complex.exp (Complex.I * Real.pi * (k : ℂ) * (Real.cos φ + Real.cos ψ)) := by
          rw [hsqrt, ← Complex.exp_add]; congr 2; ring

/-- The bilinear dot product of two ULA steering vectors has complex norm at most `1`. -/
theorem ulaSteering_dot_ulaSteering_norm_le_one (N_I : ℕ) (φ ψ : ℝ) :
    ‖ulaSteering N_I φ ⬝ᵥ ulaSteering N_I ψ‖ ≤ 1 := by
  by_cases hN : N_I = 0
  · subst hN; simp [dotProduct]
  · have hNpos : 0 < N_I := Nat.pos_of_ne_zero hN
    have hstar : ‖WithLp.toLp 2 (star (ulaSteering N_I φ))‖ = 1 := by
      have hsq : ‖WithLp.toLp 2 (star (ulaSteering N_I φ))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Pi.star_apply, norm_star, norm_ulaSteering_entry, inv_pow,
          Real.sq_sqrt (Nat.cast_nonneg N_I), Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hNpos.ne')
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
    have hinner : ulaSteering N_I φ ⬝ᵥ ulaSteering N_I ψ =
        ⟪WithLp.toLp 2 (star (ulaSteering N_I φ)), WithLp.toLp 2 (ulaSteering N_I ψ)⟫_ℂ := by
      simp only [dotProduct, Pi.star_apply, PiLp.inner_apply, RCLike.inner_apply',
        Complex.star_def, Complex.conj_conj]
    rw [hinner]
    calc ‖⟪WithLp.toLp 2 (star (ulaSteering N_I φ)), WithLp.toLp 2 (ulaSteering N_I ψ)⟫_ℂ‖
        ≤ ‖WithLp.toLp 2 (star (ulaSteering N_I φ))‖ *
            ‖WithLp.toLp 2 (ulaSteering N_I ψ)‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [hstar, norm_ulaSteering hNpos ψ, mul_one]

/-- Distance-dependent large-scale path-loss factor `ζ₀ * (d / d₀) ^ (-ε)`. -/
noncomputable def losFading (ζ₀ d₀ ε d : ℝ) : ℝ :=
  ζ₀ * (d / d₀) ^ (-ε)

/-- Definitional unfolding of `losFading`. -/
theorem losFading_def (ζ₀ d₀ ε d : ℝ) :
    losFading ζ₀ d₀ ε d = ζ₀ * (d / d₀) ^ (-ε) := by
  rfl

/-- Line-of-sight channel vector `√ζ • ulaSteering N_I φ` with large-scale fading `ζ`. -/
noncomputable def losChannel (ζ : ℝ) (N_I : ℕ) (φ : ℝ) : Fin N_I → ℂ :=
  ((Real.sqrt ζ : ℝ) : ℂ) • ulaSteering N_I φ

/-- Definitional unfolding of `losChannel`. -/
theorem losChannel_def (ζ : ℝ) (N_I : ℕ) (φ : ℝ) :
    losChannel ζ N_I φ = ((Real.sqrt ζ : ℝ) : ℂ) • ulaSteering N_I φ := by
  rfl

/-- Pointwise evaluation of `losChannel`. -/
theorem losChannel_apply (ζ : ℝ) (N_I : ℕ) (φ : ℝ) (k : Fin N_I) :
    losChannel ζ N_I φ k = (Real.sqrt ζ : ℂ) * ulaSteering N_I φ k := by
  rfl

/-- Euclidean norm of `losChannel ζ N_I φ` for `0 < N_I`. -/
theorem norm_losChannel {ζ : ℝ} {N_I : ℕ} (hN : 0 < N_I) (φ : ℝ) :
    ‖WithLp.toLp 2 (losChannel ζ N_I φ)‖ = Real.sqrt ζ := by
  have hsmul : WithLp.toLp 2 (losChannel ζ N_I φ) =
      (Real.sqrt ζ : ℂ) • WithLp.toLp 2 (ulaSteering N_I φ) := rfl
  rw [hsmul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg ζ),
    norm_ulaSteering hN φ, mul_one]

/-- A line-of-sight channel with `0 < ζ` and `0 < N_I` is nonzero. -/
theorem losChannel_ne_zero {ζ : ℝ} (hζ : 0 < ζ) {N_I : ℕ} (hN : 0 < N_I) (φ : ℝ) :
    losChannel ζ N_I φ ≠ 0 := by
  intro h
  have hnorm := norm_losChannel (ζ := ζ) hN φ
  have hzero : WithLp.toLp 2 (losChannel ζ N_I φ) = 0 := by rw [h]; rfl
  rw [hzero, norm_zero] at hnorm
  exact (Real.sqrt_pos.mpr hζ).ne' hnorm.symm

/-- Normalizing a non-degenerate LoS channel recovers its ULA steering vector. -/
theorem normalizeVec_losChannel {ζ : ℝ} (hζ : 0 < ζ) {N_I : ℕ} (hN : 0 < N_I) (φ : ℝ) :
    normalizeVec (losChannel ζ N_I φ) = ulaSteering N_I φ := by
  rw [normalizeVec_def, norm_losChannel hN φ, losChannel_def, smul_smul,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr hζ).ne',
    Complex.ofReal_one, one_smul]

end LoSModel

/-! ### 2. Closed-Form Reciprocal BD-RIS Solutions -/

section ReciprocalSolutions

private lemma diagonal_mem_unitaryGroup_of_norm_eq_one {n : ℕ} {d : Fin n → ℂ}
    (hd : ∀ k, ‖d k‖ = 1) :
    Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hct : (Matrix.diagonal d)ᴴ = Matrix.diagonal (star d) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
  rw [hct, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    have hmul : star (d i) * d i = 1 := by rw [RCLike.star_def, RCLike.conj_mul, hd i]; simp
    simpa [Matrix.diagonal_apply_eq, Matrix.one_apply] using hmul
  · simp [Matrix.diagonal_apply_ne, hij]

/-- Closed-form diagonal symmetric unitary RIS matrix maximizing `strengthSS_U` under LoS
propagation with structural scattering. -/
noncomputable def optRecipThetaSS (ζ_BI ζ_ITU : ℝ) (N_I : ℕ) (φ_BI φ_ITU : ℝ) :
    Matrix (Fin N_I) (Fin N_I) ℂ :=
  Matrix.diagonal fun k : Fin N_I ↦
    alphaU (losChannel ζ_BI N_I φ_BI) (losChannel ζ_ITU N_I φ_ITU) *
      Complex.exp (-Complex.I * Real.pi * (k : ℂ) * (Real.cos φ_BI + Real.cos φ_ITU))

/-- Definitional unfolding of `optRecipThetaSS`. -/
theorem optRecipThetaSS_def (ζ_BI ζ_ITU : ℝ) (N_I : ℕ) (φ_BI φ_ITU : ℝ) :
    optRecipThetaSS ζ_BI ζ_ITU N_I φ_BI φ_ITU =
      Matrix.diagonal fun k : Fin N_I ↦
        alphaU (losChannel ζ_BI N_I φ_BI) (losChannel ζ_ITU N_I φ_ITU) *
          Complex.exp (-Complex.I * Real.pi * (k : ℂ) * (Real.cos φ_BI + Real.cos φ_ITU)) := by
  rfl

/-- Diagonal entry formula for `optRecipThetaSS`. -/
theorem optRecipThetaSS_diag (ζ_BI ζ_ITU : ℝ) (N_I : ℕ) (φ_BI φ_ITU : ℝ) (k : Fin N_I) :
    optRecipThetaSS ζ_BI ζ_ITU N_I φ_BI φ_ITU k k =
      alphaU (losChannel ζ_BI N_I φ_BI) (losChannel ζ_ITU N_I φ_ITU) *
        Complex.exp (-Complex.I * Real.pi * (k : ℂ) * (Real.cos φ_BI + Real.cos φ_ITU)) := by
  rw [optRecipThetaSS_def, Matrix.diagonal_apply_eq]

/-- `optRecipThetaSS` is diagonal (requiring only a D-RIS architecture in LoS). -/
theorem isDiag_optRecipThetaSS (ζ_BI ζ_ITU : ℝ) (N_I : ℕ) (φ_BI φ_ITU : ℝ) :
    (optRecipThetaSS ζ_BI ζ_ITU N_I φ_BI φ_ITU).IsDiag := by
  rw [optRecipThetaSS_def]; exact Matrix.isDiag_diagonal _

/-- `optRecipThetaSS` is symmetric (reciprocal). -/
theorem isSymm_optRecipThetaSS (ζ_BI ζ_ITU : ℝ) (N_I : ℕ) (φ_BI φ_ITU : ℝ) :
    (optRecipThetaSS ζ_BI ζ_ITU N_I φ_BI φ_ITU).IsSymm :=
  (isDiag_optRecipThetaSS ζ_BI ζ_ITU N_I φ_BI φ_ITU).isSymm

/-- `optRecipThetaSS` is unitary for all LoS parameters. -/
theorem optRecipThetaSS_mem_unitaryGroup (ζ_BI ζ_ITU : ℝ) (N_I : ℕ) (φ_BI φ_ITU : ℝ) :
    optRecipThetaSS ζ_BI ζ_ITU N_I φ_BI φ_ITU ∈ Matrix.unitaryGroup (Fin N_I) ℂ := by
  rw [optRecipThetaSS_def]
  refine diagonal_mem_unitaryGroup_of_norm_eq_one fun k ↦ ?_
  rw [norm_mul, alphaU_def, norm_phaseFactor, one_mul,
    show -Complex.I * (Real.pi : ℂ) * (k : ℂ) * ((Real.cos φ_BI : ℂ) + (Real.cos φ_ITU : ℂ)) =
      Complex.I * Real.pi * ((-(k : ℝ) * (Real.cos φ_BI + Real.cos φ_ITU) : ℝ) : ℂ) by
      push_cast; ring,
    norm_exp_I_mul_pi_mul_real]

/-- Closed-form diagonal symmetric unitary RIS matrix maximizing `strengthNoSS_U` under LoS
propagation without structural scattering. -/
noncomputable def optRecipThetaNoSS (N_I : ℕ) (φ_BI φ_ITU : ℝ) :
    Matrix (Fin N_I) (Fin N_I) ℂ :=
  Matrix.diagonal fun k : Fin N_I ↦
    Complex.exp (-Complex.I * Real.pi * (k : ℂ) * (Real.cos φ_BI + Real.cos φ_ITU))

/-- Definitional unfolding of `optRecipThetaNoSS`. -/
theorem optRecipThetaNoSS_def (N_I : ℕ) (φ_BI φ_ITU : ℝ) :
    optRecipThetaNoSS N_I φ_BI φ_ITU =
      Matrix.diagonal fun k : Fin N_I ↦
        Complex.exp (-Complex.I * Real.pi * (k : ℂ) * (Real.cos φ_BI + Real.cos φ_ITU)) := by
  rfl

/-- Diagonal entry formula for `optRecipThetaNoSS`. -/
theorem optRecipThetaNoSS_diag (N_I : ℕ) (φ_BI φ_ITU : ℝ) (k : Fin N_I) :
    optRecipThetaNoSS N_I φ_BI φ_ITU k k =
      Complex.exp (-Complex.I * Real.pi * (k : ℂ) * (Real.cos φ_BI + Real.cos φ_ITU)) := by
  rw [optRecipThetaNoSS_def, Matrix.diagonal_apply_eq]

/-- `optRecipThetaNoSS` is diagonal (D-RIS architecture). -/
theorem isDiag_optRecipThetaNoSS (N_I : ℕ) (φ_BI φ_ITU : ℝ) :
    (optRecipThetaNoSS N_I φ_BI φ_ITU).IsDiag := by
  rw [optRecipThetaNoSS_def]; exact Matrix.isDiag_diagonal _

/-- `optRecipThetaNoSS` is symmetric (reciprocal). -/
theorem isSymm_optRecipThetaNoSS (N_I : ℕ) (φ_BI φ_ITU : ℝ) :
    (optRecipThetaNoSS N_I φ_BI φ_ITU).IsSymm :=
  (isDiag_optRecipThetaNoSS N_I φ_BI φ_ITU).isSymm

/-- `optRecipThetaNoSS` is unitary for all LoS parameters. -/
theorem optRecipThetaNoSS_mem_unitaryGroup (N_I : ℕ) (φ_BI φ_ITU : ℝ) :
    optRecipThetaNoSS N_I φ_BI φ_ITU ∈ Matrix.unitaryGroup (Fin N_I) ℂ := by
  rw [optRecipThetaNoSS_def]
  refine diagonal_mem_unitaryGroup_of_norm_eq_one fun k ↦ ?_
  rw [show -Complex.I * (Real.pi : ℂ) * (k : ℂ) * ((Real.cos φ_BI : ℂ) + (Real.cos φ_ITU : ℂ)) =
      Complex.I * Real.pi * ((-(k : ℝ) * (Real.cos φ_BI + Real.cos φ_ITU) : ℝ) : ℂ) by
      push_cast; ring,
    norm_exp_I_mul_pi_mul_real]

end ReciprocalSolutions

/-! ### 3. LoS Uplink Bounds, Specular Characterization, and 4x Gain -/

section LoSBoundsAndGain

private lemma optRecipThetaNoSS_mulVec_ulaSteering (N_I : ℕ) (φ_BI φ_ITU : ℝ) :
    optRecipThetaNoSS N_I φ_BI φ_ITU *ᵥ ulaSteering N_I φ_ITU = star (ulaSteering N_I φ_BI) := by
  ext k
  have hstar_inv : star ((Real.sqrt N_I : ℂ)⁻¹) = (Real.sqrt N_I : ℂ)⁻¹ := by simp
  simp only [optRecipThetaNoSS_def, Matrix.mulVec_diagonal, Pi.star_apply, ulaSteering_apply,
    star_mul', hstar_inv]
  rw [show Complex.I * (Real.pi : ℂ) * (k : ℂ) * (Real.cos φ_BI : ℂ) =
      Complex.I * Real.pi * (((k : ℝ) * Real.cos φ_BI : ℝ) : ℂ) by push_cast; ring,
    star_exp_I_mul_pi_mul_real, mul_left_comm, ← Complex.exp_add]
  congr 2; push_cast; ring

private lemma optRecipThetaSS_mulVec_ulaSteering (ζ_BI ζ_ITU : ℝ) (N_I : ℕ)
    (φ_BI φ_ITU : ℝ) :
    optRecipThetaSS ζ_BI ζ_ITU N_I φ_BI φ_ITU *ᵥ ulaSteering N_I φ_ITU =
      alphaU (losChannel ζ_BI N_I φ_BI) (losChannel ζ_ITU N_I φ_ITU) •
        star (ulaSteering N_I φ_BI) := by
  ext k
  have h := congrFun (optRecipThetaNoSS_mulVec_ulaSteering N_I φ_BI φ_ITU) k
  rw [optRecipThetaNoSS_def, Matrix.mulVec_diagonal] at h
  rw [optRecipThetaSS_def, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, mul_assoc, h]

/-- In LoS propagation with structural scattering, the diagonal symmetric unitary matrix
`optRecipThetaSS` achieves `maxStrengthSS_U`. -/
theorem strengthSS_U_optRecipThetaSS_eq_max {ζ_BI ζ_ITU : ℝ} (hBI : 0 < ζ_BI)
    (hITU : 0 < ζ_ITU) {N_I : ℕ} (hN : 0 < N_I) (φ_BI φ_ITU : ℝ) :
    strengthSS_U (losChannel ζ_BI N_I φ_BI) (losChannel ζ_ITU N_I φ_ITU)
        (optRecipThetaSS ζ_BI ζ_ITU N_I φ_BI φ_ITU) =
      maxStrengthSS_U (losChannel ζ_BI N_I φ_BI) (losChannel ζ_ITU N_I φ_ITU) := by
  refine strengthSS_U_eq_maxStrengthSS_U_of_cond
    (losChannel_ne_zero hBI hN φ_BI) (losChannel_ne_zero hITU hN φ_ITU) ?_
  rw [normalizeVec_losChannel hBI hN φ_BI, normalizeVec_losChannel hITU hN φ_ITU]
  exact (optRecipThetaSS_mulVec_ulaSteering ζ_BI ζ_ITU N_I φ_BI φ_ITU).symm

/-- Explicit closed-form formula for the LoS uplink channel-strength upper bound with structural
scattering. -/
theorem maxStrengthSS_U_los_eq {ζ_BI ζ_ITU : ℝ} (hBI : 0 < ζ_BI)
    (hITU : 0 < ζ_ITU) {N_I : ℕ} (hN : 0 < N_I) (φ_BI φ_ITU : ℝ) :
    maxStrengthSS_U (losChannel ζ_BI N_I φ_BI) (losChannel ζ_ITU N_I φ_ITU) =
      ζ_BI * ζ_ITU *
        (‖∑ k : Fin N_I,
          Complex.exp (Complex.I * Real.pi * (k : ℂ) * (Real.cos φ_BI + Real.cos φ_ITU))‖ /
            (N_I : ℝ) + 1) ^ 2 := by
  rw [maxStrengthSS_U_def, norm_losChannel hN φ_ITU, norm_losChannel hN φ_BI]
  have hdot : losChannel ζ_ITU N_I φ_ITU ⬝ᵥ losChannel ζ_BI N_I φ_BI =
      ((Real.sqrt ζ_ITU * Real.sqrt ζ_BI : ℝ) : ℂ) * (N_I : ℂ)⁻¹ *
        ∑ k : Fin N_I,
          Complex.exp (Complex.I * Real.pi * (k : ℂ) * (Real.cos φ_BI + Real.cos φ_ITU)) := by
    rw [losChannel_def, losChannel_def, smul_dotProduct, dotProduct_smul,
      ulaSteering_dot_ulaSteering, smul_eq_mul, smul_eq_mul, add_comm (Real.cos φ_ITU : ℂ)]
    push_cast; ring
  have hnorm_dot : ‖losChannel ζ_ITU N_I φ_ITU ⬝ᵥ losChannel ζ_BI N_I φ_BI‖ =
      Real.sqrt ζ_ITU * Real.sqrt ζ_BI *
        (‖∑ k : Fin N_I,
          Complex.exp (Complex.I * Real.pi * (k : ℂ) * (Real.cos φ_BI + Real.cos φ_ITU))‖ /
            (N_I : ℝ)) := by
    rw [hdot, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      norm_inv, Complex.norm_natCast, div_eq_mul_inv]
    ring
  rw [hnorm_dot, ← mul_add_one, mul_pow, mul_pow, Real.sq_sqrt hITU.le, Real.sq_sqrt hBI.le]
  ring

/-- Universal `4 * ζ_BI * ζ_ITU` upper bound on the LoS uplink channel strength with structural
scattering. -/
theorem maxStrengthSS_U_los_le_four_mul {ζ_BI ζ_ITU : ℝ} (hBI : 0 < ζ_BI)
    (hITU : 0 < ζ_ITU) {N_I : ℕ} (hN : 0 < N_I) (φ_BI φ_ITU : ℝ) :
    maxStrengthSS_U (losChannel ζ_BI N_I φ_BI) (losChannel ζ_ITU N_I φ_ITU) ≤
      4 * ζ_BI * ζ_ITU := by
  rw [maxStrengthSS_U_los_eq hBI hITU hN φ_BI φ_ITU]
  have hterm (k : Fin N_I) :
      ‖Complex.exp (Complex.I * Real.pi * (k : ℂ) *
        ((Real.cos φ_BI : ℂ) + (Real.cos φ_ITU : ℂ)))‖ = 1 := by
    rw [show Complex.I * (Real.pi : ℂ) * (k : ℂ) * ((Real.cos φ_BI : ℂ) + (Real.cos φ_ITU : ℂ)) =
        Complex.I * Real.pi * (((k : ℝ) * (Real.cos φ_BI + Real.cos φ_ITU) : ℝ) : ℂ) by
        push_cast; ring,
      norm_exp_I_mul_pi_mul_real]
  have hsum : ‖∑ k : Fin N_I,
      Complex.exp (Complex.I * Real.pi * (k : ℂ) * (Real.cos φ_BI + Real.cos φ_ITU))‖ ≤
      (N_I : ℝ) :=
    (norm_sum_le _ _).trans_eq <| by
      simp only [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  have hdiv : ‖∑ k : Fin N_I,
      Complex.exp (Complex.I * Real.pi * (k : ℂ) * (Real.cos φ_BI + Real.cos φ_ITU))‖ /
        (N_I : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hN)).mpr hsum
  have hsq : (‖∑ k : Fin N_I,
      Complex.exp (Complex.I * Real.pi * (k : ℂ) * (Real.cos φ_BI + Real.cos φ_ITU))‖ /
        (N_I : ℝ) + 1) ^ 2 ≤ 4 := by
    have hnonneg : 0 ≤ ‖∑ k : Fin N_I,
        Complex.exp (Complex.I * Real.pi * (k : ℂ) * (Real.cos φ_BI + Real.cos φ_ITU))‖ /
          (N_I : ℝ) + 1 := by positivity
    nlinarith
  linarith [mul_le_mul_of_nonneg_left hsq (mul_nonneg hBI.le hITU.le)]

/-- At specular reflection (`φ_BI + φ_ITU = Real.pi`), `maxStrengthSS_U` achieves `4 * ζ_BI * ζ_ITU`
in LoS propagation. -/
theorem maxStrengthSS_U_los_eq_four_mul_of_sum_pi {ζ_BI ζ_ITU : ℝ} (hBI : 0 < ζ_BI)
    (hITU : 0 < ζ_ITU) {N_I : ℕ} (hN : 0 < N_I) {φ_BI φ_ITU : ℝ}
    (hsum : φ_BI + φ_ITU = Real.pi) :
    maxStrengthSS_U (losChannel ζ_BI N_I φ_BI) (losChannel ζ_ITU N_I φ_ITU) =
      4 * ζ_BI * ζ_ITU := by
  rw [maxStrengthSS_U_los_eq hBI hITU hN φ_BI φ_ITU, cos_add_cos_of_sum_pi hsum]
  simp only [mul_zero, Complex.exp_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
    Complex.norm_natCast]
  rw [div_self (Nat.cast_ne_zero.mpr hN.ne')]
  ring

private lemma unit_geom_sum_norm_eq_card_imp_eq_one {N_I : ℕ} (hN2 : 2 ≤ N_I) {z : ℂ}
    (hz : ‖z‖ = 1) (hsum : ‖∑ k : Fin N_I, z ^ (k : ℕ)‖ = (N_I : ℝ)) :
    z = 1 := by
  let i₀ : Fin N_I := ⟨0, by omega⟩
  let i₁ : Fin N_I := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h ↦ by have hv := congrArg Fin.val h; simp [i₀, i₁] at hv
  have hsplit : ∑ k : Fin N_I, z ^ (k : ℕ) =
      (1 + z) + ∑ k ∈ (Finset.univ.erase i₀).erase i₁, z ^ (k : ℕ) := by
    rw [← Finset.add_sum_erase Finset.univ (fun k : Fin N_I ↦ z ^ (k : ℕ)) (Finset.mem_univ i₀),
      ← Finset.add_sum_erase (Finset.univ.erase i₀) (fun k : Fin N_I ↦ z ^ (k : ℕ))
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩)]
    simp only [i₀, i₁, pow_zero, pow_one]; ring
  have hcard : ((Finset.univ.erase i₀).erase i₁).card = N_I - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin, Nat.sub_sub]
  have htri : (N_I : ℝ) ≤ ‖1 + z‖ + ((N_I - 2 : ℕ) : ℝ) := by
    calc (N_I : ℝ) = ‖∑ k : Fin N_I, z ^ (k : ℕ)‖ := hsum.symm
      _ ≤ ‖1 + z‖ + ‖∑ k ∈ (Finset.univ.erase i₀).erase i₁, z ^ (k : ℕ)‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ ‖1 + z‖ + ∑ k ∈ (Finset.univ.erase i₀).erase i₁, ‖z ^ (k : ℕ)‖ :=
          add_le_add le_rfl (norm_sum_le _ _)
      _ = ‖1 + z‖ + ((N_I - 2 : ℕ) : ℝ) := by simp [norm_pow, hz, hcard]
  have hcast : ((N_I - 2 : ℕ) : ℝ) = (N_I : ℝ) - 2 := by rw [Nat.cast_sub hN2]; norm_num
  have hnorm1z : 2 ≤ ‖1 + z‖ := by linarith
  have hsq4 : 4 ≤ ‖1 + z‖ ^ 2 := by nlinarith
  have hnormSq_z : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq z
    rwa [Complex.normSq_apply, hz, one_pow, ← sq, ← sq] at h
  have hnormSq_1z : ‖1 + z‖ ^ 2 = 2 + 2 * z.re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
    nlinarith [hnormSq_z]
  have hre_ge : 1 ≤ z.re := by linarith
  have hre_sq : z.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg z.im]
  have hre : z.re = 1 := by nlinarith
  have him : z.im = 0 := by nlinarith [sq_nonneg z.im]
  exact Complex.ext hre him

/-- Exact interior specular-mirror characterization of the `4 * ζ_BI * ζ_ITU` bound: for `2 ≤ N_I`
and `φ_BI, φ_ITU ∈ Set.Ioo 0 Real.pi`, `maxStrengthSS_U = 4 * ζ_BI * ζ_ITU` if and only if
`φ_BI + φ_ITU = Real.pi`. -/
theorem maxStrengthSS_U_los_eq_four_mul_iff {ζ_BI ζ_ITU : ℝ} (hBI : 0 < ζ_BI)
    (hITU : 0 < ζ_ITU) {N_I : ℕ} (hN2 : 2 ≤ N_I) {φ_BI φ_ITU : ℝ}
    (hφ1 : φ_BI ∈ Set.Ioo 0 Real.pi) (hφ2 : φ_ITU ∈ Set.Ioo 0 Real.pi) :
    maxStrengthSS_U (losChannel ζ_BI N_I φ_BI) (losChannel ζ_ITU N_I φ_ITU) =
        4 * ζ_BI * ζ_ITU ↔
      φ_BI + φ_ITU = Real.pi := by
  have hN : 0 < N_I := by omega
  refine ⟨fun heq ↦ ?_, maxStrengthSS_U_los_eq_four_mul_of_sum_pi hBI hITU hN⟩
  rw [maxStrengthSS_U_los_eq hBI hITU hN φ_BI φ_ITU] at heq
  set S : ℂ := ∑ k : Fin N_I,
    Complex.exp (Complex.I * Real.pi * (k : ℂ) * (Real.cos φ_BI + Real.cos φ_ITU))
  have hsq : (‖S‖ / (N_I : ℝ) + 1) ^ 2 = 4 :=
    mul_left_cancel₀ (mul_pos hBI hITU).ne' (by linarith)
  have hdiv : ‖S‖ / (N_I : ℝ) = 1 := by
    have hnonneg : 0 ≤ ‖S‖ / (N_I : ℝ) := by positivity
    nlinarith
  have hnormS : ‖S‖ = (N_I : ℝ) :=
    (div_eq_one_iff_eq (Nat.cast_ne_zero.mpr hN.ne')).mp hdiv
  let z : ℂ := Complex.exp (Complex.I * Real.pi * (Real.cos φ_BI + Real.cos φ_ITU : ℂ))
  have hz_norm : ‖z‖ = 1 := by
    dsimp only [z]
    rw [← Complex.ofReal_add]
    exact norm_exp_I_mul_pi_mul_real _
  have hS_eq : S = ∑ k : Fin N_I, z ^ (k : ℕ) :=
    Finset.sum_congr rfl fun k _ ↦ by dsimp only [z]; rw [← Complex.exp_nat_mul]; congr 1; ring
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp
    (unit_geom_sum_norm_eq_card_imp_eq_one hN2 hz_norm (hS_eq ▸ hnormS))
  have hm_real : Real.cos φ_BI + Real.cos φ_ITU = 2 * (m : ℝ) := by
    have him := congrArg Complex.im hm
    have hm1 : (Complex.I * (Real.pi : ℂ) * (Real.cos φ_BI + Real.cos φ_ITU : ℂ)).im =
        Real.pi * (Real.cos φ_BI + Real.cos φ_ITU) := by
      rw [← Complex.ofReal_add]
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hm2 : ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im = 2 * Real.pi * (m : ℝ) := by
      rw [show (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
        ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      simp [Complex.mul_im]
    rw [hm1, hm2] at him
    exact mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  have hcos_lt (φ : ℝ) (hφ : φ ∈ Set.Ioo 0 Real.pi) : Real.cos φ < 1 := by
    simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hφ.1.le, hφ.2.le⟩ hφ.1
  have hcos_gt (φ : ℝ) (hφ : φ ∈ Set.Ioo 0 Real.pi) : -1 < Real.cos φ := by
    simpa [Real.cos_pi] using Real.strictAntiOn_cos ⟨hφ.1.le, hφ.2.le⟩
      ⟨Real.pi_pos.le, le_rfl⟩ hφ.2
  have hm_zero : m = 0 := by
    have h1 : (-1 : ℤ) < m := by
      exact_mod_cast (by linarith [hcos_gt φ_BI hφ1, hcos_gt φ_ITU hφ2] : (-1 : ℝ) < m)
    have h2 : m < (1 : ℤ) := by
      exact_mod_cast (by linarith [hcos_lt φ_BI hφ1, hcos_lt φ_ITU hφ2] : (m : ℝ) < 1)
    omega
  have hcos_eq : Real.cos φ_BI = Real.cos (Real.pi - φ_ITU) := by
    rw [Real.cos_pi_sub]; rw [hm_zero, Int.cast_zero, mul_zero] at hm_real; linarith
  have hinj := Real.strictAntiOn_cos.injOn ⟨hφ1.1.le, hφ1.2.le⟩
    ⟨by linarith [hφ2.2], by linarith [hφ2.1]⟩ hcos_eq
  linarith

/-- Without structural scattering, `optRecipThetaNoSS` achieves `maxStrengthNoSS_U`, which equals
`ζ_BI * ζ_ITU` in LoS propagation. -/
theorem strengthNoSS_U_optRecipThetaNoSS_eq_max {ζ_BI ζ_ITU : ℝ} (hBI : 0 < ζ_BI)
    (hITU : 0 < ζ_ITU) {N_I : ℕ} (hN : 0 < N_I) (φ_BI φ_ITU : ℝ) :
    strengthNoSS_U (losChannel ζ_BI N_I φ_BI) (losChannel ζ_ITU N_I φ_ITU)
        (optRecipThetaNoSS N_I φ_BI φ_ITU) =
      maxStrengthNoSS_U (losChannel ζ_BI N_I φ_BI) (losChannel ζ_ITU N_I φ_ITU) ∧
    maxStrengthNoSS_U (losChannel ζ_BI N_I φ_BI) (losChannel ζ_ITU N_I φ_ITU) =
      ζ_BI * ζ_ITU := by
  refine ⟨?_, ?_⟩
  · refine strengthNoSS_U_eq_maxStrengthNoSS_U_of_cond
      (losChannel_ne_zero hBI hN φ_BI) (losChannel_ne_zero hITU hN φ_ITU) ?_
    rw [normalizeVec_losChannel hBI hN φ_BI, normalizeVec_losChannel hITU hN φ_ITU]
    exact (optRecipThetaNoSS_mulVec_ulaSteering N_I φ_BI φ_ITU).symm
  · rw [maxStrengthNoSS_U_def, norm_losChannel hN φ_ITU, norm_losChannel hN φ_BI,
      Real.sq_sqrt hITU.le, Real.sq_sqrt hBI.le, mul_comm]

/-- Capturing structural scattering yields up to four times the LoS uplink channel-strength upper
bound of the no-structural-scattering model, with equality at specular reflection
`φ_BI + φ_ITU = Real.pi`. -/
theorem remark4_four_times_los_gain {ζ_BI ζ_ITU : ℝ} (hBI : 0 < ζ_BI)
    (hITU : 0 < ζ_ITU) {N_I : ℕ} (hN : 0 < N_I) (φ_BI φ_ITU : ℝ) :
    maxStrengthSS_U (losChannel ζ_BI N_I φ_BI) (losChannel ζ_ITU N_I φ_ITU) ≤
        4 * maxStrengthNoSS_U (losChannel ζ_BI N_I φ_BI) (losChannel ζ_ITU N_I φ_ITU) ∧
      (φ_BI + φ_ITU = Real.pi →
        maxStrengthSS_U (losChannel ζ_BI N_I φ_BI) (losChannel ζ_ITU N_I φ_ITU) =
          4 * maxStrengthNoSS_U (losChannel ζ_BI N_I φ_BI) (losChannel ζ_ITU N_I φ_ITU)) := by
  rw [(strengthNoSS_U_optRecipThetaNoSS_eq_max hBI hITU hN φ_BI φ_ITU).2]
  exact ⟨by simpa [mul_assoc] using maxStrengthSS_U_los_le_four_mul hBI hITU hN φ_BI φ_ITU,
    fun hsum ↦ by
      simpa [mul_assoc] using maxStrengthSS_U_los_eq_four_mul_of_sum_pi hBI hITU hN hsum⟩

end LoSBoundsAndGain

/-! ### 4. Structural-Scattering Mismatch Cancellation -/

section MismatchCancellation

/-- Normalized uplink channel strength with structural scattering evaluated at the mismatch design
`optRecipThetaNoSS`: equals `|1 - N_I⁻¹ ∑ k, exp (I * π * k * (cos φ_BI + cos φ_ITU))| ^ 2`. -/
theorem normalizedStrengthSS_U_optRecipThetaNoSS_eq {N_I : ℕ} (hN : 0 < N_I)
    (φ_BI φ_ITU : ℝ) :
    strengthSS_U (ulaSteering N_I φ_BI) (ulaSteering N_I φ_ITU)
        (optRecipThetaNoSS N_I φ_BI φ_ITU) =
      Complex.normSq (1 - (N_I : ℂ)⁻¹ * ∑ k : Fin N_I,
        Complex.exp (Complex.I * Real.pi * (k : ℂ) * (Real.cos φ_BI + Real.cos φ_ITU))) := by
  rw [strengthSS_U_def, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
    optRecipThetaNoSS_mulVec_ulaSteering, ulaSteering_dot_ulaSteering,
    ulaSteering_dot_star_self hN φ_BI]

/-- At specular reflection (`φ_BI + φ_ITU = Real.pi`), designing without structural scattering
(`optRecipThetaNoSS`) cancels the true normalized uplink channel strength to zero. -/
theorem normalizedStrengthSS_U_optRecipThetaNoSS_eq_zero {N_I : ℕ} (hN : 0 < N_I)
    {φ_BI φ_ITU : ℝ} (hsum : φ_BI + φ_ITU = Real.pi) :
    strengthSS_U (ulaSteering N_I φ_BI) (ulaSteering N_I φ_ITU)
        (optRecipThetaNoSS N_I φ_BI φ_ITU) = 0 := by
  rw [normalizedStrengthSS_U_optRecipThetaNoSS_eq hN φ_BI φ_ITU, cos_add_cos_of_sum_pi hsum]
  simp only [mul_zero, Complex.exp_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), sub_self, Complex.normSq_zero]

end MismatchCancellation

/-! ### 5. Beam Patterns, Mirror Downlink Equality, Singular Values, and Interference -/

section BeamsAndInterference

/-- Normalized impinging beam pattern without structural scattering as a function of angle `φ`. -/
noncomputable def beamImpingingNoSS (N_I : ℕ) (φ_rx : ℝ)
    (Θ : Matrix (Fin N_I) (Fin N_I) ℂ) (φ : ℝ) : ℝ :=
  Complex.normSq (ulaSteering N_I φ_rx ⬝ᵥ (Θ *ᵥ ulaSteering N_I φ))

/-- Definitional unfolding of `beamImpingingNoSS`. -/
theorem beamImpingingNoSS_def (N_I : ℕ) (φ_rx : ℝ)
    (Θ : Matrix (Fin N_I) (Fin N_I) ℂ) (φ : ℝ) :
    beamImpingingNoSS N_I φ_rx Θ φ =
      Complex.normSq (ulaSteering N_I φ_rx ⬝ᵥ (Θ *ᵥ ulaSteering N_I φ)) := by
  rfl

/-- Normalized reflected beam pattern without structural scattering as a function of angle `φ`. -/
noncomputable def beamReflectedNoSS (N_I : ℕ) (φ_tx : ℝ)
    (Θ : Matrix (Fin N_I) (Fin N_I) ℂ) (φ : ℝ) : ℝ :=
  Complex.normSq (ulaSteering N_I φ ⬝ᵥ (Θ *ᵥ ulaSteering N_I φ_tx))

/-- Definitional unfolding of `beamReflectedNoSS`. -/
theorem beamReflectedNoSS_def (N_I : ℕ) (φ_tx : ℝ)
    (Θ : Matrix (Fin N_I) (Fin N_I) ℂ) (φ : ℝ) :
    beamReflectedNoSS N_I φ_tx Θ φ =
      Complex.normSq (ulaSteering N_I φ ⬝ᵥ (Θ *ᵥ ulaSteering N_I φ_tx)) := by
  rfl

/-- Normalized impinging beam pattern with structural scattering as a function of angle `φ`. -/
noncomputable def beamImpingingSS (N_I : ℕ) (φ_BI φ_ITU φ_rx : ℝ)
    (Θ : Matrix (Fin N_I) (Fin N_I) ℂ) (φ : ℝ) : ℝ :=
  Complex.normSq (ulaSteering N_I φ_rx ⬝ᵥ ((Θ - 1) *ᵥ ulaSteering N_I φ)) /
    (‖ulaSteering N_I φ_ITU ⬝ᵥ ulaSteering N_I φ_BI‖ + 1) ^ 2

/-- Definitional unfolding of `beamImpingingSS`. -/
theorem beamImpingingSS_def (N_I : ℕ) (φ_BI φ_ITU φ_rx : ℝ)
    (Θ : Matrix (Fin N_I) (Fin N_I) ℂ) (φ : ℝ) :
    beamImpingingSS N_I φ_BI φ_ITU φ_rx Θ φ =
      Complex.normSq (ulaSteering N_I φ_rx ⬝ᵥ ((Θ - 1) *ᵥ ulaSteering N_I φ)) /
        (‖ulaSteering N_I φ_ITU ⬝ᵥ ulaSteering N_I φ_BI‖ + 1) ^ 2 := by
  rfl

/-- Normalized reflected beam pattern with structural scattering as a function of angle `φ`. -/
noncomputable def beamReflectedSS (N_I : ℕ) (φ_BI φ_ITU φ_tx : ℝ)
    (Θ : Matrix (Fin N_I) (Fin N_I) ℂ) (φ : ℝ) : ℝ :=
  Complex.normSq (ulaSteering N_I φ ⬝ᵥ ((Θ - 1) *ᵥ ulaSteering N_I φ_tx)) /
    (‖ulaSteering N_I φ_ITU ⬝ᵥ ulaSteering N_I φ_BI‖ + 1) ^ 2

/-- Definitional unfolding of `beamReflectedSS`. -/
theorem beamReflectedSS_def (N_I : ℕ) (φ_BI φ_ITU φ_tx : ℝ)
    (Θ : Matrix (Fin N_I) (Fin N_I) ℂ) (φ : ℝ) :
    beamReflectedSS N_I φ_BI φ_ITU φ_tx Θ φ =
      Complex.normSq (ulaSteering N_I φ ⬝ᵥ ((Θ - 1) *ᵥ ulaSteering N_I φ_tx)) /
        (‖ulaSteering N_I φ_ITU ⬝ᵥ ulaSteering N_I φ_BI‖ + 1) ^ 2 := by
  rfl

/-- Downlink impinging beam without structural scattering evaluated at `φ_BI` equals the
normalized downlink channel strength. -/
theorem beamImpingingNoSS_eq_strengthNoSS_D (N_I : ℕ) (φ_RDI φ_BI : ℝ)
    (Θ : Matrix (Fin N_I) (Fin N_I) ℂ) :
    beamImpingingNoSS N_I φ_RDI Θ φ_BI =
      strengthNoSS_D (ulaSteering N_I φ_RDI) (ulaSteering N_I φ_BI) Θ := by
  rw [beamImpingingNoSS_def, strengthNoSS_D_def]

/-- Downlink reflected beam without structural scattering evaluated at `φ_RDI` equals the
normalized downlink channel strength. -/
theorem beamReflectedNoSS_eq_strengthNoSS_D (N_I : ℕ) (φ_BI φ_RDI : ℝ)
    (Θ : Matrix (Fin N_I) (Fin N_I) ℂ) :
    beamReflectedNoSS N_I φ_BI Θ φ_RDI =
      strengthNoSS_D (ulaSteering N_I φ_RDI) (ulaSteering N_I φ_BI) Θ := by
  rw [beamReflectedNoSS_def, strengthNoSS_D_def]

/-- Uplink impinging beam without structural scattering evaluated at `φ_ITU` equals the
normalized uplink channel strength. -/
theorem beamImpingingNoSS_eq_strengthNoSS_U (N_I : ℕ) (φ_BI φ_ITU : ℝ)
    (Θ : Matrix (Fin N_I) (Fin N_I) ℂ) :
    beamImpingingNoSS N_I φ_BI Θ φ_ITU =
      strengthNoSS_U (ulaSteering N_I φ_BI) (ulaSteering N_I φ_ITU) Θ := by
  rw [beamImpingingNoSS_def, strengthNoSS_U_def]

/-- Uplink reflected beam without structural scattering evaluated at `φ_BI` equals the
normalized uplink channel strength. -/
theorem beamReflectedNoSS_eq_strengthNoSS_U (N_I : ℕ) (φ_ITU φ_BI : ℝ)
    (Θ : Matrix (Fin N_I) (Fin N_I) ℂ) :
    beamReflectedNoSS N_I φ_ITU Θ φ_BI =
      strengthNoSS_U (ulaSteering N_I φ_BI) (ulaSteering N_I φ_ITU) Θ := by
  rw [beamReflectedNoSS_def, strengthNoSS_U_def]

/-- Under `optRecipThetaNoSS`, the uplink impinging beam achieves `1` at `φ_ITU`. -/
theorem beamImpingingNoSS_optRecipThetaNoSS_eq_one {N_I : ℕ} (hN : 0 < N_I)
    (φ_BI φ_ITU : ℝ) :
    beamImpingingNoSS N_I φ_BI (optRecipThetaNoSS N_I φ_BI φ_ITU) φ_ITU = 1 := by
  rw [beamImpingingNoSS_eq_strengthNoSS_U]
  have h := strengthNoSS_U_optRecipThetaNoSS_eq_max one_pos one_pos hN φ_BI φ_ITU
  have hlos (φ : ℝ) : losChannel 1 N_I φ = ulaSteering N_I φ := by
    rw [losChannel_def, Real.sqrt_one, Complex.ofReal_one, one_smul]
  rw [hlos φ_BI, hlos φ_ITU] at h
  linarith

/-- Under `optRecipThetaNoSS`, the uplink reflected beam achieves `1` at `φ_BI`. -/
theorem beamReflectedNoSS_optRecipThetaNoSS_eq_one {N_I : ℕ} (hN : 0 < N_I)
    (φ_BI φ_ITU : ℝ) :
    beamReflectedNoSS N_I φ_ITU (optRecipThetaNoSS N_I φ_BI φ_ITU) φ_BI = 1 := by
  rw [beamReflectedNoSS_eq_strengthNoSS_U, ← beamImpingingNoSS_eq_strengthNoSS_U]
  exact beamImpingingNoSS_optRecipThetaNoSS_eq_one hN φ_BI φ_ITU

/-- When uplink and downlink users are aligned (`φ_RDI = φ_ITU`), the downlink impinging and
reflected beams under `optRecipThetaNoSS` also achieve `1` at `φ_BI` and `φ_RDI`. -/
theorem beam_noSS_optRecipThetaNoSS_aligned_eq_one {N_I : ℕ} (hN : 0 < N_I)
    {φ_BI φ_RDI φ_ITU : ℝ} (halign : φ_RDI = φ_ITU) :
    beamImpingingNoSS N_I φ_RDI (optRecipThetaNoSS N_I φ_BI φ_ITU) φ_BI = 1 ∧
      beamReflectedNoSS N_I φ_BI (optRecipThetaNoSS N_I φ_BI φ_ITU) φ_RDI = 1 := by
  subst halign
  rw [beamImpingingNoSS_eq_strengthNoSS_D, beamReflectedNoSS_eq_strengthNoSS_D,
    strengthNoSS_D_def, dotProduct_mulVec, ← mulVec_transpose,
    (isSymm_optRecipThetaNoSS N_I φ_BI φ_RDI).eq, dotProduct_comm, ← strengthNoSS_U_def,
    ← beamImpingingNoSS_eq_strengthNoSS_U]
  have h := beamImpingingNoSS_optRecipThetaNoSS_eq_one hN φ_BI φ_RDI
  exact ⟨h, h⟩

/-- Downlink impinging beam with structural scattering evaluated at `φ_BI` equals the normalized
downlink strength divided by the normalized uplink upper bound. -/
theorem beamImpingingSS_eq_strengthSS_D {N_I : ℕ} (hN : 0 < N_I)
    (φ_BI φ_ITU φ_RDI : ℝ) (Θ : Matrix (Fin N_I) (Fin N_I) ℂ) :
    beamImpingingSS N_I φ_BI φ_ITU φ_RDI Θ φ_BI =
      strengthSS_D (ulaSteering N_I φ_RDI) (ulaSteering N_I φ_BI) Θ /
        maxStrengthSS_U (ulaSteering N_I φ_BI) (ulaSteering N_I φ_ITU) := by
  rw [beamImpingingSS_def, strengthSS_D_def, maxStrengthSS_U_def, norm_ulaSteering hN φ_ITU,
    norm_ulaSteering hN φ_BI, mul_one]

/-- Downlink reflected beam with structural scattering evaluated at `φ_RDI` equals the normalized
downlink strength divided by the normalized uplink upper bound. -/
theorem beamReflectedSS_eq_strengthSS_D {N_I : ℕ} (hN : 0 < N_I)
    (φ_BI φ_ITU φ_RDI : ℝ) (Θ : Matrix (Fin N_I) (Fin N_I) ℂ) :
    beamReflectedSS N_I φ_BI φ_ITU φ_BI Θ φ_RDI =
      strengthSS_D (ulaSteering N_I φ_RDI) (ulaSteering N_I φ_BI) Θ /
        maxStrengthSS_U (ulaSteering N_I φ_BI) (ulaSteering N_I φ_ITU) := by
  rw [beamReflectedSS_def, strengthSS_D_def, maxStrengthSS_U_def, norm_ulaSteering hN φ_ITU,
    norm_ulaSteering hN φ_BI, mul_one]

/-- Uplink impinging beam with structural scattering evaluated at `φ_ITU` equals the normalized
uplink strength divided by the normalized uplink upper bound. -/
theorem beamImpingingSS_eq_strengthSS_U {N_I : ℕ} (hN : 0 < N_I)
    (φ_BI φ_ITU : ℝ) (Θ : Matrix (Fin N_I) (Fin N_I) ℂ) :
    beamImpingingSS N_I φ_BI φ_ITU φ_BI Θ φ_ITU =
      strengthSS_U (ulaSteering N_I φ_BI) (ulaSteering N_I φ_ITU) Θ /
        maxStrengthSS_U (ulaSteering N_I φ_BI) (ulaSteering N_I φ_ITU) := by
  rw [beamImpingingSS_def, strengthSS_U_def, maxStrengthSS_U_def, norm_ulaSteering hN φ_ITU,
    norm_ulaSteering hN φ_BI, mul_one]

/-- Uplink reflected beam with structural scattering evaluated at `φ_BI` equals the normalized
uplink strength divided by the normalized uplink upper bound. -/
theorem beamReflectedSS_eq_strengthSS_U {N_I : ℕ} (hN : 0 < N_I)
    (φ_BI φ_ITU : ℝ) (Θ : Matrix (Fin N_I) (Fin N_I) ℂ) :
    beamReflectedSS N_I φ_BI φ_ITU φ_ITU Θ φ_BI =
      strengthSS_U (ulaSteering N_I φ_BI) (ulaSteering N_I φ_ITU) Θ /
        maxStrengthSS_U (ulaSteering N_I φ_BI) (ulaSteering N_I φ_ITU) := by
  rw [beamReflectedSS_def, strengthSS_U_def, maxStrengthSS_U_def, norm_ulaSteering hN φ_ITU,
    norm_ulaSteering hN φ_BI, mul_one]

private lemma alphaU_losChannel_eq {ζ_BI ζ_ITU : ℝ} (hBI : 0 < ζ_BI)
    (hITU : 0 < ζ_ITU) (N_I : ℕ) (φ_BI φ_ITU : ℝ) :
    alphaU (losChannel ζ_BI N_I φ_BI) (losChannel ζ_ITU N_I φ_ITU) =
      alphaU (ulaSteering N_I φ_BI) (ulaSteering N_I φ_ITU) := by
  have hc : 0 < Real.sqrt ζ_BI * Real.sqrt ζ_ITU :=
    mul_pos (Real.sqrt_pos.mpr hBI) (Real.sqrt_pos.mpr hITU)
  have hdot : -(losChannel ζ_BI N_I φ_BI ⬝ᵥ losChannel ζ_ITU N_I φ_ITU) =
      ((Real.sqrt ζ_BI * Real.sqrt ζ_ITU : ℝ) : ℂ) *
        (-(ulaSteering N_I φ_BI ⬝ᵥ ulaSteering N_I φ_ITU)) := by
    rw [losChannel_def, losChannel_def, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
    push_cast; ring
  rw [alphaU_def, alphaU_def, phaseFactor_def, phaseFactor_def, hdot, Complex.arg_real_mul _ hc]

private lemma maxStrengthSS_U_ulaSteering_pos {N_I : ℕ} (hN : 0 < N_I) (φ_BI φ_ITU : ℝ) :
    0 < maxStrengthSS_U (ulaSteering N_I φ_BI) (ulaSteering N_I φ_ITU) := by
  rw [maxStrengthSS_U_def, norm_ulaSteering hN φ_ITU, norm_ulaSteering hN φ_BI, mul_one]
  positivity

/-- Under `optRecipThetaSS`, the uplink impinging beam with structural scattering achieves `1` at
`φ_ITU`. -/
theorem beamImpingingSS_optRecipThetaSS_eq_one {ζ_BI ζ_ITU : ℝ} (hBI : 0 < ζ_BI)
    (hITU : 0 < ζ_ITU) {N_I : ℕ} (hN : 0 < N_I) (φ_BI φ_ITU : ℝ) :
    beamImpingingSS N_I φ_BI φ_ITU φ_BI (optRecipThetaSS ζ_BI ζ_ITU N_I φ_BI φ_ITU) φ_ITU =
      1 := by
  rw [beamImpingingSS_eq_strengthSS_U hN]
  have hcond : alphaU (ulaSteering N_I φ_BI) (ulaSteering N_I φ_ITU) •
        star (normalizeVec (ulaSteering N_I φ_BI)) =
      optRecipThetaSS ζ_BI ζ_ITU N_I φ_BI φ_ITU *ᵥ normalizeVec (ulaSteering N_I φ_ITU) := by
    rw [normalizeVec_ulaSteering hN φ_BI, normalizeVec_ulaSteering hN φ_ITU,
      ← alphaU_losChannel_eq hBI hITU N_I φ_BI φ_ITU]
    exact (optRecipThetaSS_mulVec_ulaSteering ζ_BI ζ_ITU N_I φ_BI φ_ITU).symm
  rw [strengthSS_U_eq_maxStrengthSS_U_of_cond (ulaSteering_ne_zero hN φ_BI)
    (ulaSteering_ne_zero hN φ_ITU) hcond,
    div_self (maxStrengthSS_U_ulaSteering_pos hN φ_BI φ_ITU).ne']

/-- Under `optRecipThetaSS`, the uplink reflected beam with structural scattering achieves `1` at
`φ_BI`. -/
theorem beamReflectedSS_optRecipThetaSS_eq_one {ζ_BI ζ_ITU : ℝ} (hBI : 0 < ζ_BI)
    (hITU : 0 < ζ_ITU) {N_I : ℕ} (hN : 0 < N_I) (φ_BI φ_ITU : ℝ) :
    beamReflectedSS N_I φ_BI φ_ITU φ_ITU (optRecipThetaSS ζ_BI ζ_ITU N_I φ_BI φ_ITU) φ_BI =
      1 := by
  rw [beamReflectedSS_eq_strengthSS_U hN,
    ← beamImpingingSS_eq_strengthSS_U hN φ_BI φ_ITU (optRecipThetaSS ζ_BI ζ_ITU N_I φ_BI φ_ITU)]
  exact beamImpingingSS_optRecipThetaSS_eq_one hBI hITU hN φ_BI φ_ITU

/-- When uplink and downlink users are aligned (`φ_RDI = φ_ITU`), the downlink impinging and
reflected beams under `optRecipThetaSS` also achieve `1` at `φ_BI` and `φ_RDI`. -/
theorem beam_SS_optRecipThetaSS_aligned_eq_one {ζ_BI ζ_ITU : ℝ} (hBI : 0 < ζ_BI)
    (hITU : 0 < ζ_ITU) {N_I : ℕ} (hN : 0 < N_I) {φ_BI φ_RDI φ_ITU : ℝ}
    (halign : φ_RDI = φ_ITU) :
    beamImpingingSS N_I φ_BI φ_ITU φ_RDI (optRecipThetaSS ζ_BI ζ_ITU N_I φ_BI φ_ITU) φ_BI = 1 ∧
      beamReflectedSS N_I φ_BI φ_ITU φ_BI (optRecipThetaSS ζ_BI ζ_ITU N_I φ_BI φ_ITU) φ_RDI =
        1 := by
  subst halign
  rw [beamImpingingSS_eq_strengthSS_D hN, beamReflectedSS_eq_strengthSS_D hN,
    strengthSS_D_def, dotProduct_mulVec, ← mulVec_transpose, transpose_sub, transpose_one,
    (isSymm_optRecipThetaSS ζ_BI ζ_ITU N_I φ_BI φ_RDI).eq, dotProduct_comm, ← strengthSS_U_def,
    ← beamImpingingSS_eq_strengthSS_U hN φ_BI φ_RDI]
  have h := beamImpingingSS_optRecipThetaSS_eq_one hBI hITU hN φ_BI φ_RDI
  exact ⟨h, h⟩

/-- When the downlink user is mirror-symmetric to the base station (`φ_RDI + φ_BI = Real.pi`), the
normalized downlink channel strength under `optRecipThetaSS` matches the normalized uplink channel
strength `maxStrengthSS_U`. -/
theorem normalizedStrengthSS_D_optRecipThetaSS_of_mirror {ζ_BI ζ_ITU : ℝ} (hBI : 0 < ζ_BI)
    (hITU : 0 < ζ_ITU) {N_I : ℕ} (hN : 0 < N_I) {φ_RDI φ_BI : ℝ}
    (hmirror : φ_RDI + φ_BI = Real.pi) (φ_ITU : ℝ) :
    strengthSS_D (ulaSteering N_I φ_RDI) (ulaSteering N_I φ_BI)
        (optRecipThetaSS ζ_BI ζ_ITU N_I φ_BI φ_ITU) =
      maxStrengthSS_U (ulaSteering N_I φ_BI) (ulaSteering N_I φ_ITU) := by
  have hcos : Real.cos φ_RDI = -Real.cos φ_BI := by
    rw [show φ_RDI = Real.pi - φ_BI by linarith, Real.cos_pi_sub]
  have hRDI_star : ulaSteering N_I φ_RDI = star (ulaSteering N_I φ_BI) := by
    ext k
    have hstar_inv : star ((Real.sqrt N_I : ℂ)⁻¹) = (Real.sqrt N_I : ℂ)⁻¹ := by simp
    rw [ulaSteering_apply, Pi.star_apply, ulaSteering_apply, star_mul', hstar_inv,
      show Complex.I * (Real.pi : ℂ) * (k : ℂ) * (Real.cos φ_BI : ℂ) =
        Complex.I * Real.pi * (((k : ℝ) * Real.cos φ_BI : ℝ) : ℂ) by push_cast; ring,
      star_exp_I_mul_pi_mul_real, hcos]
    congr 2; push_cast; ring
  have hΘ_mul : (optRecipThetaSS ζ_BI ζ_ITU N_I φ_BI φ_ITU) *ᵥ ulaSteering N_I φ_BI =
      alphaU (ulaSteering N_I φ_BI) (ulaSteering N_I φ_ITU) • star (ulaSteering N_I φ_ITU) := by
    rw [← alphaU_losChannel_eq hBI hITU N_I φ_BI φ_ITU]
    ext k
    have h := congrFun (optRecipThetaNoSS_mulVec_ulaSteering N_I φ_ITU φ_BI) k
    rw [optRecipThetaNoSS_def, Matrix.mulVec_diagonal] at h
    rw [optRecipThetaSS_def, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, mul_assoc,
      add_comm (Real.cos φ_BI : ℂ), h]
  set z : ℂ := ulaSteering N_I φ_BI ⬝ᵥ ulaSteering N_I φ_ITU
  have hα_conj :
      alphaU (ulaSteering N_I φ_BI) (ulaSteering N_I φ_ITU) * star z = -(‖z‖ : ℂ) := by
    have hα_mul_z : -z = (‖z‖ : ℂ) * alphaU (ulaSteering N_I φ_BI) (ulaSteering N_I φ_ITU) := by
      rw [alphaU_def]; simpa [norm_neg] using (norm_mul_phaseFactor (-z)).symm
    have hstar := congrArg star hα_mul_z
    have hreal : star (‖z‖ : ℂ) = (‖z‖ : ℂ) := by simp
    simp only [star_neg, star_mul', hreal] at hstar
    have hu : alphaU (ulaSteering N_I φ_BI) (ulaSteering N_I φ_ITU) *
        star (alphaU (ulaSteering N_I φ_BI) (ulaSteering N_I φ_ITU)) = 1 := by
      rw [RCLike.star_def, RCLike.mul_conj, alphaU_def, norm_phaseFactor]; simp
    have hmul := congrArg (alphaU (ulaSteering N_I φ_BI) (ulaSteering N_I φ_ITU) * ·) hstar
    calc alphaU (ulaSteering N_I φ_BI) (ulaSteering N_I φ_ITU) * star z
        = -(alphaU (ulaSteering N_I φ_BI) (ulaSteering N_I φ_ITU) * (-star z)) := by ring
      _ = -(alphaU (ulaSteering N_I φ_BI) (ulaSteering N_I φ_ITU) *
            ((‖z‖ : ℂ) * star (alphaU (ulaSteering N_I φ_BI) (ulaSteering N_I φ_ITU)))) := by
          rw [hmul]
      _ = -(‖z‖ : ℂ) := by
          linear_combination -(‖z‖ : ℂ) * hu
  have hself : star (ulaSteering N_I φ_BI) ⬝ᵥ ulaSteering N_I φ_BI = 1 := by
    rw [dotProduct_comm, ulaSteering_dot_star_self hN φ_BI]
  have hstar_dot : star (ulaSteering N_I φ_BI) ⬝ᵥ star (ulaSteering N_I φ_ITU) = star z := by
    simp [z, dotProduct]
  rw [strengthSS_D_def, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hRDI_star, hΘ_mul,
    dotProduct_smul, hself, hstar_dot, smul_eq_mul, hα_conj,
    show -(‖z‖ : ℂ) - 1 = -((‖z‖ + 1 : ℝ) : ℂ) by push_cast; ring, Complex.normSq_neg,
    Complex.normSq_ofReal, maxStrengthSS_U_def, norm_ulaSteering hN φ_ITU,
    norm_ulaSteering hN φ_BI, mul_one, dotProduct_comm (ulaSteering N_I φ_ITU)]
  ring

/-- When the uplink user is aligned with the base station (`φ_ITU = φ_BI`), the normalized LoS
incident matrix `Y = [a(φ_BI), a(φ_BI)]` has singular values `√2` and `0`. -/
theorem aligned_los_incidentMatrix_singularValues {N_I : ℕ} (hN : 0 < N_I) (φ_BI : ℝ) :
    let Y : Matrix (Fin N_I) (Fin 2) ℂ :=
      Matrix.of fun (i : Fin N_I) (_ : Fin 2) ↦ ulaSteering N_I φ_BI i
    Y.toEuclideanLin.singularValues 0 = Real.sqrt 2 ∧
      Y.toEuclideanLin.singularValues 1 = 0 := by
  intro Y
  have hrange : Y.toEuclideanLin.range ≤
      Submodule.span ℂ {WithLp.toLp 2 (ulaSteering N_I φ_BI)} := by
    rintro _ ⟨x, rfl⟩
    have hx : Y.toEuclideanLin x = (x 0 + x 1) • WithLp.toLp 2 (ulaSteering N_I φ_BI) := by
      ext i
      change (Y *ᵥ x.ofLp) i = ((x 0 + x 1) • ulaSteering N_I φ_BI) i
      simp only [Y, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two,
        Pi.smul_apply, smul_eq_mul]
      ring
    rw [hx]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have hfinrank : Module.finrank ℂ Y.toEuclideanLin.range ≤ 1 := by
    have hne0 : WithLp.toLp 2 (ulaSteering N_I φ_BI) ≠ 0 := fun h ↦
      ulaSteering_ne_zero hN φ_BI (funext fun i ↦ congrFun (congrArg WithLp.ofLp h) i)
    exact (Submodule.finrank_mono hrange).trans (finrank_span_singleton hne0).le
  have hσ1 : Y.toEuclideanLin.singularValues 1 = 0 := by
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range]; exact hfinrank
  have hσ0 : Y.toEuclideanLin.singularValues 0 = Real.sqrt 2 := by
    open scoped Matrix.Norms.Frobenius in
    have hfrob_sum := Matrix.frobenius_norm_sq_eq_sum_sq_singularValues Y
    open scoped Matrix.Norms.Frobenius in
    have hfrob_tr := Matrix.frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self Y
    have hdot : ∑ i : Fin N_I, star (ulaSteering N_I φ_BI i) * ulaSteering N_I φ_BI i = 1 := by
      simpa only [dotProduct, Pi.star_apply, mul_comm] using ulaSteering_dot_star_self hN φ_BI
    have hYY : (Yᴴ * Y).trace = 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Y,
        Matrix.of_apply, hdot, Fin.sum_univ_two]
      norm_num
    have hsum2 : ∑ i : Fin (Fintype.card (Fin 2)), Y.toEuclideanLin.singularValues i ^ 2 =
        Y.toEuclideanLin.singularValues 0 ^ 2 := by
      rw [Fintype.sum_equiv (finCongr (Fintype.card_fin 2))
        (fun i : Fin (Fintype.card (Fin 2)) ↦ Y.toEuclideanLin.singularValues i ^ 2)
        (fun i : Fin 2 ↦ Y.toEuclideanLin.singularValues i ^ 2) (fun _ ↦ rfl), Fin.sum_univ_two]
      simp [hσ1]
    have hnorm_sq : Y.toEuclideanLin.singularValues 0 ^ 2 = 2 := by
      rw [hfrob_tr, show RCLike.re (Yᴴ * Y).trace = 2 by rw [hYY]; simp, hsum2] at hfrob_sum
      exact hfrob_sum.symm
    exact (sq_eq_sq₀ (LinearMap.singularValues_nonneg _ 0) (Real.sqrt_nonneg 2)).mp
      (by rw [hnorm_sq, Real.sq_sqrt (by norm_num)])
  exact ⟨hσ0, hσ1⟩

/-- Structural-scattering interference power `|-h_RDIᵀ * h_ITU|^2` is bounded above by
`ζ_RDI * ζ_ITU`, and attains this maximum whenever `φ_RDI + φ_ITU = Real.pi` (in particular at
`φ_RDI = φ_ITU = Real.pi / 2`). -/
theorem los_structural_scattering_interference_max {ζ_RDI ζ_ITU : ℝ}
    (hRDI : 0 ≤ ζ_RDI) (hITU : 0 ≤ ζ_ITU) {N_I : ℕ} (hN : 0 < N_I)
    (φ_RDI φ_ITU : ℝ) :
    Complex.normSq (-(losChannel ζ_RDI N_I φ_RDI ⬝ᵥ losChannel ζ_ITU N_I φ_ITU)) ≤
        ζ_RDI * ζ_ITU ∧
      (φ_RDI + φ_ITU = Real.pi →
        Complex.normSq (-(losChannel ζ_RDI N_I φ_RDI ⬝ᵥ losChannel ζ_ITU N_I φ_ITU)) =
          ζ_RDI * ζ_ITU) ∧
      Complex.normSq (-(losChannel ζ_RDI N_I (Real.pi / 2) ⬝ᵥ
        losChannel ζ_ITU N_I (Real.pi / 2))) = ζ_RDI * ζ_ITU := by
  have hpow (a b : ℝ) :
      Complex.normSq (-(losChannel ζ_RDI N_I a ⬝ᵥ losChannel ζ_ITU N_I b)) =
        ζ_RDI * ζ_ITU * ‖ulaSteering N_I a ⬝ᵥ ulaSteering N_I b‖ ^ 2 := by
    rw [Complex.normSq_neg, Complex.normSq_eq_norm_sq, losChannel_def, losChannel_def,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg ζ_RDI),
      Real.norm_of_nonneg (Real.sqrt_nonneg ζ_ITU), mul_pow, mul_pow,
      Real.sq_sqrt hRDI, Real.sq_sqrt hITU]
    ring
  have heq_pi {a b : ℝ} (hab : a + b = Real.pi) :
      Complex.normSq (-(losChannel ζ_RDI N_I a ⬝ᵥ losChannel ζ_ITU N_I b)) = ζ_RDI * ζ_ITU := by
    rw [hpow a b, ulaSteering_dot_ulaSteering, cos_add_cos_of_sum_pi hab]
    simp only [mul_zero, Complex.exp_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_one]
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), norm_one, one_pow, mul_one]
  refine ⟨?_, heq_pi, heq_pi (by ring)⟩
  rw [hpow φ_RDI φ_ITU]
  have hle1 : ‖ulaSteering N_I φ_RDI ⬝ᵥ ulaSteering N_I φ_ITU‖ ^ 2 ≤ 1 := by
    nlinarith [ulaSteering_dot_ulaSteering_norm_le_one N_I φ_RDI φ_ITU,
      norm_nonneg (ulaSteering N_I φ_RDI ⬝ᵥ ulaSteering N_I φ_ITU)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hle1 (mul_nonneg hRDI hITU)

end BeamsAndInterference

end Papers.arxiv_2411_04370
