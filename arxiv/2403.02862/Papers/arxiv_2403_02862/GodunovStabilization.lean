module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ha Pham, Florian Faucher, Hélène Barucq,
   "Numerical investigation of stabilization in the Hybridizable Discontinuous Galerkin method
   for linear anisotropic elastic equation", arXiv:2403.02862 (v2),
   https://arxiv.org/abs/2403.02862v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02862.GodunovFluxSpectrum
public import Mathlib.Basic.Complex.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Anisotropic and Isotropic Godunov Stabilization Operators via Rankine–Hugoniot Elimination

Subsections 4.2 and 5.2 (and time-harmonic displacement stabilization in Section 6) of Ha Pham,
Florian Faucher, and Hélène Barucq, *Numerical investigation of stabilization in the Hybridizable
Discontinuous Galerkin method for linear anisotropic elastic equation* (`arXiv:2403.02862v2`).

## Main declarations

- Step 1a & 1b (`\label{sum_ran_hug_jump_ani_strain_minus}`–`\label{diff_qa_ql}`): `rhAlpha`,
  `rhAlphaTilde`, `rhBeta`, `rhBetaTilde`, `rhSysMat`, `rhSysMatInv`, `rh_step1a_sum`,
  `rh_step1a_weighted_sum`, `rh_step1b_second_order`, `rh_step1b_linear_system`, `det_rhSysMat`,
  `rh_step1b_qa_qb_closed_form`, `rh_step1b_qa_pre`, `rh_step1b_diff_qa_qm`.
- Step 2a & 2b (`\label{rel_Aqstar_qm_0}`–`\label{eq:MGodunov-aniso}`): `waveElemSymm1`,
  `waveElemSymm2`, `waveElemSymm3`, `godunovGamma`, `cubic_factor_fluxMat`,
  `rh_step2a_cubic_of_jumps`, `rh_step2a_cubic_of_neg_eigenspaces`, `godunovMatAniso`,
  `godunovMatAniso_eq_inv_mul`, `rh_step2b_traction_jump_left`, `rh_step2b_traction_jump_right`.
- Spectral, isotropic & HDG traces:
  `godunovMatAniso_mulVec_eigenvector`, `posDef_godunovMatAniso`,
  `godunovMatAniso_sq_eq_smul_kelvinChristoffel`, `godunovMatIso`, `posDef_godunovMatIso`,
  `godunovMatAniso_iso_eq_godunovMatIso`, `godunov_hybridized_trace_iff`, `tauUGodunovScaled`,
  `neg_im_quad_tauUGodunovScaled_pos`, `timeHarmonic_godunov_traction_eq`.
-/

public section

namespace Papers.arxiv_2403_02862

open Matrix Elasticity

/-! ### 1. Rankine–Hugoniot Step 1a and Step 1b: Intermediate-State Elimination -/

/-- Wave-speed difference $\alpha = c_{q\mathrm{P}} - c_{q\mathrm{S}1}$. -/
def rhAlpha {R : Type*} [Sub R] (cp cs1 : R) : R := cp - cs1
theorem rhAlpha_def {R : Type*} [Sub R] (cp cs1 : R) : rhAlpha cp cs1 = cp - cs1 := by rfl

/-- Wave-speed sum $\tilde{\alpha} = c_{q\mathrm{S}1} + c_{q\mathrm{P}}$. -/
def rhAlphaTilde {R : Type*} [Add R] (cp cs1 : R) : R := cs1 + cp
theorem rhAlphaTilde_def {R : Type*} [Add R] (cp cs1 : R) : rhAlphaTilde cp cs1 = cs1 + cp := by rfl

/-- Wave-speed difference $\beta = c_{q\mathrm{S}1} - c_{q\mathrm{S}2}$. -/
def rhBeta {R : Type*} [Sub R] (cs1 cs2 : R) : R := cs1 - cs2
theorem rhBeta_def {R : Type*} [Sub R] (cs1 cs2 : R) : rhBeta cs1 cs2 = cs1 - cs2 := by rfl

/-- Wave-speed sum $\tilde{\beta} = c_{q\mathrm{S}1} + c_{q\mathrm{S}2}$. -/
def rhBetaTilde {R : Type*} [Add R] (cs1 cs2 : R) : R := cs1 + cs2
theorem rhBetaTilde_def {R : Type*} [Add R] (cs1 cs2 : R) :
    rhBetaTilde cs1 cs2 = cs1 + cs2 := by rfl

/-- Step 1a telescoping sum across the three negative-speed Rankine–Hugoniot jumps. -/
theorem rh_step1a_sum {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {B : Matrix ι ι R}
    {cp cs1 cs2 : R} {qm qa qb qstar : ι → R}
    (h1 : B *ᵥ (qa - qm) = (-cp) • (qa - qm)) (h2 : B *ᵥ (qb - qa) = (-cs1) • (qb - qa))
    (h3 : B *ᵥ (qstar - qb) = (-cs2) • (qstar - qb)) :
    (cp - cs1) • qa + (cs1 - cs2) • qb = -(B *ᵥ (qstar - qm)) - cs2 • qstar + cp • qm := by
  have hsum : B *ᵥ (qstar - qm) =
      (-cp) • (qa - qm) + (-cs1) • (qb - qa) + (-cs2) • (qstar - qb) := by
    rw [show qstar - qm = (qa - qm) + (qb - qa) + (qstar - qb) by abel, mulVec_add, mulVec_add,
      h1, h2, h3]
  ext i; have hi := congr_fun hsum i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  linear_combination hi

/-- Step 1a speed-weighted sum of the three negative-speed Rankine–Hugoniot jumps. -/
theorem rh_step1a_weighted_sum {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    {B : Matrix ι ι R} {cp cs1 cs2 : R} {qm qa qb qstar : ι → R}
    (h1 : B *ᵥ (qa - qm) = (-cp) • (qa - qm)) (h2 : B *ᵥ (qb - qa) = (-cs1) • (qb - qa))
    (h3 : B *ᵥ (qstar - qb) = (-cs2) • (qstar - qb)) :
    B *ᵥ ((cp - cs1) • qa + (cs1 - cs2) • qb) =
      cp • (B *ᵥ qm) - cs2 • (B *ᵥ qstar) + (cs1 ^ 2 - cp ^ 2) • qa +
        (cs2 ^ 2 - cs1 ^ 2) • qb - cs2 ^ 2 • qstar + cp ^ 2 • qm := by
  have hcomb : (cp - cs1) • qa + (cs1 - cs2) • qb =
      cp • (qa - qm) + cs1 • (qb - qa) + cs2 • (qstar - qb) + cp • qm - cs2 • qstar := by
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hcomb, mulVec_sub, mulVec_add, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul,
    mulVec_smul, mulVec_smul, mulVec_smul, h1, h2, h3]
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Step 1b second-order jump identity eliminating first powers of $\mathfrak{B}_-$. -/
theorem rh_step1b_second_order {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι R} {cp cs1 cs2 : R} {qm qa qb qstar : ι → R}
    (h1 : B *ᵥ (qa - qm) = (-cp) • (qa - qm)) (h2 : B *ᵥ (qb - qa) = (-cs1) • (qb - qa))
    (h3 : B *ᵥ (qstar - qb) = (-cs2) • (qstar - qb)) :
    -(B ^ 2 *ᵥ (qstar - qm)) =
      (-cp ^ 2 + cs1 ^ 2) • qa + (-cs1 ^ 2 + cs2 ^ 2) • qb - cs2 ^ 2 • qstar + cp ^ 2 • qm := by
  have hw := rh_step1a_weighted_sum h1 h2 h3
  rw [rh_step1a_sum h1 h2 h3, mulVec_add, mulVec_sub, mulVec_neg, mulVec_smul, mulVec_smul,
    mulVec_mulVec, ← sq] at hw
  ext i; have hi := congr_fun hw i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  linear_combination hi

/-- Step 1b $2 \times 2$ linear system for $(\mathbf{q}^a, \mathbf{q}^b)$. -/
theorem rh_step1b_linear_system {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι R} {cp cs1 cs2 : R} {qm qa qb qstar : ι → R}
    (h1 : B *ᵥ (qa - qm) = (-cp) • (qa - qm)) (h2 : B *ᵥ (qb - qa) = (-cs1) • (qb - qa))
    (h3 : B *ᵥ (qstar - qb) = (-cs2) • (qstar - qb)) :
    rhAlpha cp cs1 • qa + rhBeta cs1 cs2 • qb =
        -(B *ᵥ (qstar - qm)) - cs2 • qstar + cp • qm ∧
      (rhAlpha cp cs1 * rhAlphaTilde cp cs1) • qa +
          (rhBeta cs1 cs2 * rhBetaTilde cs1 cs2) • qb =
        B ^ 2 *ᵥ (qstar - qm) - cs2 ^ 2 • qstar + cp ^ 2 • qm := by
  refine ⟨by rw [rhAlpha_def, rhBeta_def]; exact rh_step1a_sum h1 h2 h3, ?_⟩
  have h2nd := rh_step1b_second_order h1 h2 h3
  ext i; have hi := congr_fun h2nd i
  simp only [rhAlpha_def, rhAlphaTilde_def, rhBeta_def, rhBetaTilde_def, Pi.add_apply,
    Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  linear_combination hi

/-- Coefficient $2 \times 2$ matrix of the Step 1b intermediate-state system. -/
def rhSysMat {R : Type*} [CommRing R] (cp cs1 cs2 : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![rhAlpha cp cs1, rhBeta cs1 cs2],
    ![rhAlpha cp cs1 * rhAlphaTilde cp cs1, rhBeta cs1 cs2 * rhBetaTilde cs1 cs2]]
theorem rhSysMat_def {R : Type*} [CommRing R] (cp cs1 cs2 : R) :
    rhSysMat cp cs1 cs2 = Matrix.of ![![rhAlpha cp cs1, rhBeta cs1 cs2],
      ![rhAlpha cp cs1 * rhAlphaTilde cp cs1, rhBeta cs1 cs2 * rhBetaTilde cs1 cs2]] := by rfl

/-- Vandermonde determinant factorization of `rhSysMat`. -/
theorem det_rhSysMat {R : Type*} [CommRing R] (cp cs1 cs2 : R) :
    (rhSysMat cp cs1 cs2).det =
        rhAlpha cp cs1 * rhBeta cs1 cs2 * (rhBetaTilde cs1 cs2 - rhAlphaTilde cp cs1) ∧
      rhAlpha cp cs1 * rhBeta cs1 cs2 * (rhBetaTilde cs1 cs2 - rhAlphaTilde cp cs1) =
        (cp - cs1) * (cs1 - cs2) * (cs2 - cp) :=
  ⟨by simp [rhSysMat_def, det_fin_two]; ring,
    by rw [rhAlpha_def, rhAlphaTilde_def, rhBeta_def, rhBetaTilde_def]; ring⟩

/-- Over a field, `rhSysMat cp cs1 cs2` is invertible iff the wave speeds are pairwise distinct. -/
theorem isUnit_rhSysMat_iff {K : Type*} [Field K] (cp cs1 cs2 : K) :
    IsUnit (rhSysMat cp cs1 cs2) ↔ cp ≠ cs1 ∧ cs1 ≠ cs2 ∧ cs2 ≠ cp := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, (det_rhSysMat cp cs1 cs2).1,
    (det_rhSysMat cp cs1 cs2).2, mul_ne_zero_iff, mul_ne_zero_iff, sub_ne_zero, sub_ne_zero,
    sub_ne_zero, and_assoc]

/-- Explicit $2 \times 2$ inverse matrix of `rhSysMat`. -/
noncomputable def rhSysMatInv {K : Type*} [Field K] (cp cs1 cs2 : K) : Matrix (Fin 2) (Fin 2) K :=
  (rhBetaTilde cs1 cs2 - rhAlphaTilde cp cs1)⁻¹ •
    Matrix.of ![![rhBetaTilde cs1 cs2 / rhAlpha cp cs1, -(1 / rhAlpha cp cs1)],
      ![-(rhAlphaTilde cp cs1 / rhBeta cs1 cs2), 1 / rhBeta cs1 cs2]]
theorem rhSysMatInv_def {K : Type*} [Field K] (cp cs1 cs2 : K) :
    rhSysMatInv cp cs1 cs2 = (rhBetaTilde cs1 cs2 - rhAlphaTilde cp cs1)⁻¹ •
      Matrix.of ![![rhBetaTilde cs1 cs2 / rhAlpha cp cs1, -(1 / rhAlpha cp cs1)],
        ![-(rhAlphaTilde cp cs1 / rhBeta cs1 cs2), 1 / rhBeta cs1 cs2]] := by rfl

/-- Exact matrix inversion `rhSysMatInv cp cs1 cs2 * rhSysMat cp cs1 cs2 = 1`. -/
theorem rhSysMatInv_mul_rhSysMat {K : Type*} [Field K] {cp cs1 cs2 : K}
    (h12 : cp ≠ cs1) (h23 : cs1 ≠ cs2) (h31 : cs2 ≠ cp) :
    rhSysMatInv cp cs1 cs2 * rhSysMat cp cs1 cs2 = 1 := by
  have hα : rhAlpha cp cs1 ≠ 0 := sub_ne_zero.mpr h12
  have hβ : rhBeta cs1 cs2 ≠ 0 := sub_ne_zero.mpr h23
  have hδ : rhBetaTilde cs1 cs2 - rhAlphaTilde cp cs1 ≠ 0 := by
    rw [rhBetaTilde_def, rhAlphaTilde_def, show cs1 + cs2 - (cs1 + cp) = cs2 - cp by ring]
    exact sub_ne_zero.mpr h31
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, rhSysMatInv_def, rhSysMat_def,
      Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, of_apply,
      cons_val_zero, cons_val_one, Matrix.one_apply, Fin.reduceEq, ↓reduceIte] <;>
    field_simp [hα, hβ, hδ] <;> ring

/-- Closed-form Step 1b solution for $(\mathbf{q}^a, \mathbf{q}^b)$ under distinct wave speeds. -/
theorem rh_step1b_qa_qb_closed_form {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι K} {cp cs1 cs2 : K} (h12 : cp ≠ cs1) (h23 : cs1 ≠ cs2) (h31 : cs2 ≠ cp)
    {qm qa qb qstar : ι → K}
    (h1 : B *ᵥ (qa - qm) = (-cp) • (qa - qm)) (h2 : B *ᵥ (qb - qa) = (-cs1) • (qb - qa))
    (h3 : B *ᵥ (qstar - qb) = (-cs2) • (qstar - qb)) :
    let r₁ := -(B *ᵥ (qstar - qm)) - cs2 • qstar + cp • qm
    let r₂ := B ^ 2 *ᵥ (qstar - qm) - (cs2 ^ 2) • qstar + (cp ^ 2) • qm
    qa = (rhBetaTilde cs1 cs2 - rhAlphaTilde cp cs1)⁻¹ •
        ((rhBetaTilde cs1 cs2 / rhAlpha cp cs1) • r₁ - (1 / rhAlpha cp cs1) • r₂) ∧
      qb = (rhBetaTilde cs1 cs2 - rhAlphaTilde cp cs1)⁻¹ •
        (-(rhAlphaTilde cp cs1 / rhBeta cs1 cs2) • r₁ + (1 / rhBeta cs1 cs2) • r₂) := by
  obtain ⟨hs1, hs2⟩ := rh_step1b_linear_system h1 h2 h3
  have hinv := rhSysMatInv_mul_rhSysMat h12 h23 h31
  set r₁ := -(B *ᵥ (qstar - qm)) - cs2 • qstar + cp • qm
  set r₂ := B ^ 2 *ᵥ (qstar - qm) - (cs2 ^ 2) • qstar + (cp ^ 2) • qm
  have hsys : ∀ i, rhSysMat cp cs1 cs2 *ᵥ ![qa i, qb i] = ![r₁ i, r₂ i] := fun i ↦ by
    rw [← congr_fun hs1 i, ← congr_fun hs2 i]
    ext k; fin_cases k <;> simp [rhSysMat_def, mulVec, dotProduct]
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · have hm := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ (M *ᵥ ![qa i, qb i]) 0) hinv
    simp only [one_mulVec, cons_val_zero, ← mulVec_mulVec, hsys i] at hm
    rw [← hm]; simp [rhSysMatInv_def, mulVec, dotProduct]; ring
  · have hm := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ (M *ᵥ ![qa i, qb i]) 1) hinv
    simp only [one_mulVec, cons_val_one, cons_val_zero, ← mulVec_mulVec, hsys i] at hm
    rw [← hm]; simp [rhSysMatInv_def, mulVec, dotProduct]; ring

/-- Division-free Step 1b elimination identity for $\alpha(\tilde{\beta} - \tilde{\alpha})
\mathbf{q}^a$. -/
theorem rh_step1b_qa_pre {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι R} {cp cs1 cs2 : R} {qm qa qb qstar : ι → R}
    (h1 : B *ᵥ (qa - qm) = (-cp) • (qa - qm)) (h2 : B *ᵥ (qb - qa) = (-cs1) • (qb - qa))
    (h3 : B *ᵥ (qstar - qb) = (-cs2) • (qstar - qb)) :
    (rhAlpha cp cs1 * (rhBetaTilde cs1 cs2 - rhAlphaTilde cp cs1)) • qa =
      -((rhBetaTilde cs1 cs2 • B + B ^ 2) *ᵥ (qstar - qm)) -
        (cs2 * cs1) • qstar + (cp * (rhBetaTilde cs1 cs2 - cp)) • qm := by
  obtain ⟨hs1, hs2⟩ := rh_step1b_linear_system h1 h2 h3
  rw [add_mulVec, smul_mulVec]
  ext i; have h1i := congr_fun hs1 i; have h2i := congr_fun hs2 i
  simp only [rhBetaTilde_def, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
    smul_eq_mul] at h1i h2i ⊢
  linear_combination (cs1 + cs2) * h1i - h2i

/-- Algebraic wave-speed identity
$c_{q\mathrm{P}}(\tilde{\beta} - c_{q\mathrm{P}}) - \alpha(\tilde{\beta} - \tilde{\alpha}) =
c_{q\mathrm{S}1} c_{q\mathrm{S}2}$. -/
theorem rh_speed_algebraic_id {R : Type*} [CommRing R] (cp cs1 cs2 : R) :
    cp * (rhBetaTilde cs1 cs2 - cp) -
      rhAlpha cp cs1 * (rhBetaTilde cs1 cs2 - rhAlphaTilde cp cs1) = cs1 * cs2 := by
  rw [rhAlpha_def, rhAlphaTilde_def, rhBetaTilde_def]; ring

/-- Step 1b wave-jump identity relating $\mathbf{q}^a - \mathbf{q}^-$ to
$\mathbf{q}^\star - \mathbf{q}^-$. -/
theorem rh_step1b_diff_qa_qm {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι R} {cp cs1 cs2 : R} {qm qa qb qstar : ι → R}
    (h1 : B *ᵥ (qa - qm) = (-cp) • (qa - qm)) (h2 : B *ᵥ (qb - qa) = (-cs1) • (qb - qa))
    (h3 : B *ᵥ (qstar - qb) = (-cs2) • (qstar - qb)) :
    (rhAlpha cp cs1 * (rhBetaTilde cs1 cs2 - rhAlphaTilde cp cs1)) • (qa - qm) =
      -((rhBetaTilde cs1 cs2 • B + B ^ 2 + (cs1 * cs2) • (1 : Matrix ι ι R)) *ᵥ (qstar - qm)) := by
  have hpre := rh_step1b_qa_pre h1 h2 h3
  have hid := rh_speed_algebraic_id cp cs1 cs2
  rw [add_mulVec, smul_mulVec, one_mulVec]
  ext i; have hpi := congr_fun hpre i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hpi ⊢
  linear_combination hpi + qm i * hid

/-! ### 2. Rankine–Hugoniot Step 2a and Step 2b: Cubic Elimination and Anisotropic Godunov Matrix -/

/-- First elementary symmetric wave-speed sum $\mathfrak{p}_1$. -/
def waveElemSymm1 {R : Type*} [Add R] (cp cs1 cs2 : R) : R := cs1 + cs2 + cp
theorem waveElemSymm1_def {R : Type*} [Add R] (cp cs1 cs2 : R) :
    waveElemSymm1 cp cs1 cs2 = cs1 + cs2 + cp := by rfl

/-- Second elementary symmetric wave-speed polynomial $\mathfrak{p}_2$. -/
def waveElemSymm2 {R : Type*} [CommSemiring R] (cp cs1 cs2 : R) : R :=
  cs1 * cs2 + cs1 * cp + cs2 * cp
theorem waveElemSymm2_def {R : Type*} [CommSemiring R] (cp cs1 cs2 : R) :
    waveElemSymm2 cp cs1 cs2 = cs1 * cs2 + cs1 * cp + cs2 * cp := by rfl

/-- Third elementary symmetric wave-speed product $\mathfrak{p}_3$. -/
def waveElemSymm3 {R : Type*} [Mul R] (cp cs1 cs2 : R) : R := cs1 * cs2 * cp
theorem waveElemSymm3_def {R : Type*} [Mul R] (cp cs1 cs2 : R) :
    waveElemSymm3 cp cs1 cs2 = cs1 * cs2 * cp := by rfl

/-- Auxiliary scalar $\gamma = \mathfrak{p}_3 / \mathfrak{p}_1 - \mathfrak{p}_2$. -/
noncomputable def godunovGamma {K : Type*} [Field K] (cp cs1 cs2 : K) : K :=
  waveElemSymm3 cp cs1 cs2 / waveElemSymm1 cp cs1 cs2 - waveElemSymm2 cp cs1 cs2
theorem godunovGamma_def {K : Type*} [Field K] (cp cs1 cs2 : K) :
    godunovGamma cp cs1 cs2 =
      waveElemSymm3 cp cs1 cs2 / waveElemSymm1 cp cs1 cs2 - waveElemSymm2 cp cs1 cs2 := by rfl

/-- Identity $\mathfrak{p}_2 = c_{q\mathrm{S}1} c_{q\mathrm{S}2} + c_{q\mathrm{P}}\tilde{\beta}$. -/
theorem waveElemSymm2_eq {R : Type*} [CommRing R] (cp cs1 cs2 : R) :
    waveElemSymm2 cp cs1 cs2 = cs1 * cs2 + cp * rhBetaTilde cs1 cs2 := by
  rw [waveElemSymm2_def, rhBetaTilde_def]; ring

/-- Cubic matrix polynomial factorization of
$\mathfrak{B}^3 + \mathfrak{p}_1 \mathfrak{B}^2 + \mathfrak{p}_2 \mathfrak{B} +
\mathfrak{p}_3 I$. -/
theorem cubic_factor_fluxMat {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) (cp cs1 cs2 : R) :
    (B + cp • 1) * (rhBetaTilde cs1 cs2 • B + B ^ 2 + (cs1 * cs2) • 1) =
        B ^ 3 + waveElemSymm1 cp cs1 cs2 • B ^ 2 + waveElemSymm2 cp cs1 cs2 • B +
          waveElemSymm3 cp cs1 cs2 • 1 ∧
      (B + cp • 1) * (B + cs1 • 1) * (B + cs2 • 1) =
        B ^ 3 + waveElemSymm1 cp cs1 cs2 • B ^ 2 + waveElemSymm2 cp cs1 cs2 • B +
          waveElemSymm3 cp cs1 cs2 • 1 := by
  have hquad : (B + cs1 • (1 : Matrix ι ι R)) * (B + cs2 • 1) =
      rhBetaTilde cs1 cs2 • B + B ^ 2 + (cs1 * cs2) • 1 := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, sq, rhBetaTilde_def]
    ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hcub : (B + cp • (1 : Matrix ι ι R)) *
      (rhBetaTilde cs1 cs2 • B + B ^ 2 + (cs1 * cs2) • 1) =
      B ^ 3 + waveElemSymm1 cp cs1 cs2 • B ^ 2 + waveElemSymm2 cp cs1 cs2 • B +
        waveElemSymm3 cp cs1 cs2 • 1 := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, pow_three, sq, rhBetaTilde_def, waveElemSymm1_def, waveElemSymm2_def,
      waveElemSymm3_def]
    ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  exact ⟨hcub, by rw [Matrix.mul_assoc, hquad, hcub]⟩

/-- Step 2a cubic annihilation identity derived from the three Rankine–Hugoniot jump equations. -/
theorem rh_step2a_cubic_of_jumps {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι R} {cp cs1 cs2 : R} {qm qa qb qstar : ι → R}
    (h1 : B *ᵥ (qa - qm) = (-cp) • (qa - qm)) (h2 : B *ᵥ (qb - qa) = (-cs1) • (qb - qa))
    (h3 : B *ᵥ (qstar - qb) = (-cs2) • (qstar - qb)) :
    (B ^ 3 + waveElemSymm1 cp cs1 cs2 • B ^ 2 + waveElemSymm2 cp cs1 cs2 • B +
        waveElemSymm3 cp cs1 cs2 • 1) *ᵥ (qstar - qm) = 0 := by
  have h1' : (B + cp • (1 : Matrix ι ι R)) *ᵥ (qa - qm) = 0 := by
    rw [add_mulVec, smul_mulVec, one_mulVec, h1, neg_smul, neg_add_cancel]
  have hscal := congrArg
    ((rhAlpha cp cs1 * (rhBetaTilde cs1 cs2 - rhAlphaTilde cp cs1)) • ·) h1'
  rwa [smul_zero, ← mulVec_smul, rh_step1b_diff_qa_qm h1 h2 h3, mulVec_neg, neg_eq_zero,
    mulVec_mulVec, (cubic_factor_fluxMat B cp cs1 cs2).1] at hscal

/-- General Step 2a cubic annihilation identity whenever $\mathbf{q}^\star - \mathbf{q}^-$ lies in
$\sum_k \ker(\mathfrak{B}_- + c_k I)$ (including coalescing wave speeds). -/
theorem rh_step2a_cubic_of_neg_eigenspaces {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {B : Matrix ι ι R} {cp cs1 cs2 : R} {qm qstar d1 d2 d3 : ι → R}
    (hdecomp : qstar - qm = d1 + d2 + d3) (hd1 : (B + cp • 1) *ᵥ d1 = 0)
    (hd2 : (B + cs1 • 1) *ᵥ d2 = 0) (hd3 : (B + cs2 • 1) *ᵥ d3 = 0) :
    (B ^ 3 + waveElemSymm1 cp cs1 cs2 • B ^ 2 + waveElemSymm2 cp cs1 cs2 • B +
        waveElemSymm3 cp cs1 cs2 • 1) *ᵥ (qstar - qm) = 0 := by
  have heig : ∀ (c : R) (d : ι → R), (B + c • 1) *ᵥ d = 0 → B *ᵥ d = (-c) • d := fun c d hd ↦ by
    rw [add_mulVec, smul_mulVec, one_mulVec] at hd
    exact eq_neg_of_add_eq_zero_left hd |>.trans (neg_smul c d).symm
  refine rh_step2a_cubic_of_jumps (qa := qm + d1) (qb := qm + d1 + d2)
    (by simpa using heig cp d1 hd1) (by simpa using heig cs1 d2 hd2) ?_
  rw [show qstar - (qm + d1 + d2) = d3 by
    calc qstar - (qm + d1 + d2) = (qstar - qm) - d1 - d2 := by abel
      _ = d3 := by rw [hdecomp]; abel]
  exact heig cs2 d3 hd3

/-- Step 2b action of $\mathfrak{B}(\boldsymbol{\nu})^2$ on a strain–momentum state. -/
theorem fluxMatB_sq_mulVec_elasticStateVec {K : Type*} [Field K] [Invertible (2 : K)] {rho : K}
    (hrho : rho ≠ 0) {C : FourthOrderGen K} (hC : IsElasticSymm C) (ν : Fin 3 → K)
    {ε : Matrix (Fin 3) (Fin 3) K} (hε : ε.IsSymm) (v : Fin 3 → K) :
    (fluxMatB rho C ν) ^ 2 *ᵥ elasticStateVec rho ε v =
      Sum.elim (rho⁻¹ • ((voigtMatA ν)ᵀ *ᵥ (tensorAct C ε *ᵥ ν)))
        (kelvinChristoffel C ν *ᵥ v) := by
  rw [sq, ← mulVec_mulVec, fluxMatB_mulVec_elasticStateVec hrho hC ν hε v, mulVec_neg,
    fluxMatB_mulVec_elim, neg_neg, mulVec_mulVec v, ← (kelvinChristoffel_eq_voigt hC ν).1]

/-- Step 2b action of $\mathfrak{B}(\boldsymbol{\nu})^3$ on a strain–momentum state. -/
theorem fluxMatB_cube_mulVec_elasticStateVec {K : Type*} [Field K] [Invertible (2 : K)] {rho : K}
    (hrho : rho ≠ 0) {C : FourthOrderGen K} (hC : IsElasticSymm C) (ν : Fin 3 → K)
    {ε : Matrix (Fin 3) (Fin 3) K} (hε : ε.IsSymm) (v : Fin 3 → K) :
    (fluxMatB rho C ν) ^ 3 *ᵥ elasticStateVec rho ε v =
      -(rho⁻¹ • Sum.elim ((voigtMatA ν)ᵀ *ᵥ (kelvinChristoffel C ν *ᵥ v))
        (kelvinChristoffel C ν *ᵥ (tensorAct C ε *ᵥ ν))) := by
  rw [pow_succ', ← mulVec_mulVec, fluxMatB_sq_mulVec_elasticStateVec hrho hC ν hε v,
    fluxMatB_mulVec_elim, mulVec_smul, mulVec_mulVec (tensorAct C ε *ᵥ ν),
    ← (kelvinChristoffel_eq_voigt hC ν).1]
  ext (J | i) <;> simp

/-- Strict positive definiteness of $\rho^{-1}\boldsymbol{\Gamma}(\boldsymbol{\nu}) + p_2 I_3$. -/
theorem posDef_kelvinChristoffel_shift {rho p2 : ℝ} (hrho : 0 < rho) (hp2 : 0 ≤ p2)
    {C : Elasticity.FourthOrderTensor (Fin 3)} (hC : IsHookePosDef C) {ν : Fin 3 → ℝ}
    (hν : ν ≠ 0) :
    (rho⁻¹ • kelvinChristoffel C ν + p2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := by
  have hsym : IsElasticSymm C := isElasticSymm_real_iff.mpr (isHookePosDef_def C ▸ hC).1
  have hpd := (Matrix.posDef_iff_dotProduct_mulVec).mp (posDef_kelvinChristoffel hC hν)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨((isSymm_kelvinChristoffel hsym ν).smul rho⁻¹).add (Matrix.isSymm_one.smul p2),
    fun x hx ↦ ?_⟩
  rw [star_trivial, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1 : 0 < rho⁻¹ * (x ⬝ᵥ (kelvinChristoffel C ν *ᵥ x)) :=
    mul_pos (inv_pos.mpr hrho) (by simpa using hpd.2 hx)
  have h2 : 0 ≤ p2 * (x ⬝ᵥ x) :=
    mul_nonneg hp2 (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i))
  linarith

/-- Anisotropic $3 \times 3$ Godunov stabilization matrix $M_{\mathrm{Gani}}(\boldsymbol{\nu})$. -/
noncomputable def godunovMatAniso {K : Type*} [Field K] (rho : K) (C : FourthOrderGen K)
    (ν : Fin 3 → K) (cp cs1 cs2 : K) : Matrix (Fin 3) (Fin 3) K :=
  (rho * waveElemSymm1 cp cs1 cs2) • ((1 : Matrix (Fin 3) (Fin 3) K) +
    godunovGamma cp cs1 cs2 • (rho⁻¹ • kelvinChristoffel C ν + waveElemSymm2 cp cs1 cs2 • 1)⁻¹)
theorem godunovMatAniso_def {K : Type*} [Field K] (rho : K) (C : FourthOrderGen K)
    (ν : Fin 3 → K) (cp cs1 cs2 : K) :
    godunovMatAniso rho C ν cp cs1 cs2 = (rho * waveElemSymm1 cp cs1 cs2) •
      ((1 : Matrix (Fin 3) (Fin 3) K) + godunovGamma cp cs1 cs2 •
        (rho⁻¹ • kelvinChristoffel C ν + waveElemSymm2 cp cs1 cs2 • 1)⁻¹) := by rfl

/-- Equivalent factored forms $M_{\mathrm{Gani}} = \rho D^{-1} N = \rho N D^{-1}$. -/
theorem godunovMatAniso_eq_inv_mul {K : Type*} [Field K] (rho : K) (C : FourthOrderGen K)
    (ν : Fin 3 → K) {cp cs1 cs2 : K} (hp1 : waveElemSymm1 cp cs1 cs2 ≠ 0)
    (hD : IsUnit (rho⁻¹ • kelvinChristoffel C ν + waveElemSymm2 cp cs1 cs2 • 1)) :
    let D := rho⁻¹ • kelvinChristoffel C ν + waveElemSymm2 cp cs1 cs2 • 1
    let N := waveElemSymm1 cp cs1 cs2 • (rho⁻¹ • kelvinChristoffel C ν) +
      waveElemSymm3 cp cs1 cs2 • 1
    godunovMatAniso rho C ν cp cs1 cs2 = rho • (D⁻¹ * N) ∧
      godunovMatAniso rho C ν cp cs1 cs2 = rho • (N * D⁻¹) := by
  dsimp only
  set D := rho⁻¹ • kelvinChristoffel C ν + waveElemSymm2 cp cs1 cs2 • 1
  set N := waveElemSymm1 cp cs1 cs2 • (rho⁻¹ • kelvinChristoffel C ν) +
    waveElemSymm3 cp cs1 cs2 • 1
  have hdet : IsUnit D.det := (isUnit_iff_isUnit_det D).mp hD
  have hDN : N = waveElemSymm1 cp cs1 cs2 • D +
      (waveElemSymm1 cp cs1 cs2 * godunovGamma cp cs1 cs2) • 1 := by
    have hγ : waveElemSymm1 cp cs1 cs2 * godunovGamma cp cs1 cs2 =
        waveElemSymm3 cp cs1 cs2 - waveElemSymm1 cp cs1 cs2 * waveElemSymm2 cp cs1 cs2 := by
      rw [godunovGamma_def]; field_simp [hp1]
    dsimp only [D, N]; rw [hγ, smul_add, smul_smul]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  constructor
  · rw [godunovMatAniso_def, mul_smul, hDN, Matrix.mul_add, Matrix.mul_smul,
      Matrix.nonsing_inv_mul D hdet, Matrix.mul_smul, Matrix.mul_one, ← smul_smul, ← smul_add]
  · rw [godunovMatAniso_def, mul_smul, hDN, Matrix.add_mul, Matrix.smul_mul,
      Matrix.mul_nonsing_inv D hdet, Matrix.smul_mul, Matrix.one_mul, ← smul_smul, ← smul_add]

/-- Step 2b interface traction–velocity jump relation for cell $K^-$:
$(\boldsymbol{\sigma}\boldsymbol{\nu})^{\star-} - (\boldsymbol{\sigma}\boldsymbol{\nu})^- =
M_{\mathrm{Gani}}(\boldsymbol{\nu})^- (\mathbf{v}^{\star-} - \mathbf{v}^-)$. -/
theorem rh_step2b_traction_jump_left {K : Type*} [Field K] [Invertible (2 : K)] {rho : K}
    (hrho : rho ≠ 0) {C : FourthOrderGen K} (hC : IsElasticSymm C) (ν : Fin 3 → K)
    {cp cs1 cs2 : K} (hp1 : waveElemSymm1 cp cs1 cs2 ≠ 0)
    (hD : IsUnit (rho⁻¹ • kelvinChristoffel C ν + waveElemSymm2 cp cs1 cs2 • 1))
    {εm εstar : Matrix (Fin 3) (Fin 3) K} (hεm : εm.IsSymm) (hεstar : εstar.IsSymm)
    {vm vstar : Fin 3 → K}
    (hcub : ((fluxMatB rho C ν) ^ 3 + waveElemSymm1 cp cs1 cs2 • (fluxMatB rho C ν) ^ 2 +
        waveElemSymm2 cp cs1 cs2 • fluxMatB rho C ν + waveElemSymm3 cp cs1 cs2 • 1) *ᵥ
      (elasticStateVec rho εstar vstar - elasticStateVec rho εm vm) = 0) :
    tensorAct C εstar *ᵥ ν - tensorAct C εm *ᵥ ν =
      godunovMatAniso rho C ν cp cs1 cs2 *ᵥ (vstar - vm) := by
  have hdiff : elasticStateVec rho εstar vstar - elasticStateVec rho εm vm =
      elasticStateVec rho (εstar - εm) (vstar - vm) := by
    ext (J | i) <;> simp [elasticStateVec_def, voigtVecGen_apply, mul_sub]
  have hact : tensorAct C (εstar - εm) *ᵥ ν = tensorAct C εstar *ᵥ ν - tensorAct C εm *ᵥ ν := by
    rw [show tensorAct C (εstar - εm) = tensorAct C εstar - tensorAct C εm by
      ext i j; simp [tensorAct_apply, mul_sub, Finset.sum_sub_distrib], sub_mulVec]
  have hεd : (εstar - εm).IsSymm := hεstar.sub hεm
  rw [hdiff, add_mulVec, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec,
    one_mulVec, fluxMatB_mulVec_elasticStateVec hrho hC ν hεd,
    fluxMatB_sq_mulVec_elasticStateVec hrho hC ν hεd,
    fluxMatB_cube_mulVec_elasticStateVec hrho hC ν hεd, hact] at hcub
  set Δσν := tensorAct C εstar *ᵥ ν - tensorAct C εm *ᵥ ν
  set Δv := vstar - vm
  set D := rho⁻¹ • kelvinChristoffel C ν + waveElemSymm2 cp cs1 cs2 • (1 : Matrix (Fin 3) (Fin 3) K)
  set N := waveElemSymm1 cp cs1 cs2 • (rho⁻¹ • kelvinChristoffel C ν) +
    waveElemSymm3 cp cs1 cs2 • (1 : Matrix (Fin 3) (Fin 3) K)
  have hinr : D *ᵥ Δσν = rho • (N *ᵥ Δv) := funext fun i ↦ by
    have hi := congr_fun hcub (Sum.inr i)
    have hkc : rho * (waveElemSymm1 cp cs1 cs2 * (rho⁻¹ * (kelvinChristoffel C ν *ᵥ Δv) i)) =
        waveElemSymm1 cp cs1 cs2 * (kelvinChristoffel C ν *ᵥ Δv) i := by field_simp [hrho]
    simp only [D, N, elasticStateVec_inr, add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply,
      Pi.neg_apply, Pi.smul_apply, Sum.elim_inr, smul_eq_mul, Pi.zero_apply] at hi ⊢
    linear_combination -hi - hkc
  have hsol := congrArg (D⁻¹ *ᵥ ·) hinr
  rwa [mulVec_mulVec, Matrix.nonsing_inv_mul D ((isUnit_iff_isUnit_det D).mp hD), one_mulVec,
    mulVec_smul, mulVec_mulVec, ← smul_mulVec, ← (godunovMatAniso_eq_inv_mul rho C ν hp1 hD).1]
    at hsol

/-- Step 2b traction–velocity jump relation for cell $K^+$ in outward and common normals. -/
theorem rh_step2b_traction_jump_right {K : Type*} [Field K] [Invertible (2 : K)] {rho : K}
    (hrho : rho ≠ 0) {C : FourthOrderGen K} (hC : IsElasticSymm C) (ν : Fin 3 → K)
    {cp cs1 cs2 : K} (hp1 : waveElemSymm1 cp cs1 cs2 ≠ 0)
    (hD : IsUnit (rho⁻¹ • kelvinChristoffel C ν + waveElemSymm2 cp cs1 cs2 • 1))
    {εp εstar : Matrix (Fin 3) (Fin 3) K} (hεp : εp.IsSymm) (hεstar : εstar.IsSymm)
    {vp vstar : Fin 3 → K}
    (hcub_pos : ((fluxMatB rho C (-ν)) ^ 3 +
        waveElemSymm1 cp cs1 cs2 • (fluxMatB rho C (-ν)) ^ 2 +
        waveElemSymm2 cp cs1 cs2 • fluxMatB rho C (-ν) + waveElemSymm3 cp cs1 cs2 • 1) *ᵥ
      (elasticStateVec rho εstar vstar - elasticStateVec rho εp vp) = 0) :
    tensorAct C εstar *ᵥ (-ν) - tensorAct C εp *ᵥ (-ν) =
        godunovMatAniso rho C (-ν) cp cs1 cs2 *ᵥ (vstar - vp) ∧
      tensorAct C εstar *ᵥ ν - tensorAct C εp *ᵥ ν =
        -(godunovMatAniso rho C ν cp cs1 cs2 *ᵥ (vstar - vp)) := by
  have hD' : IsUnit (rho⁻¹ • kelvinChristoffel C (-ν) + waveElemSymm2 cp cs1 cs2 • 1) := by
    rwa [kelvinChristoffel_neg]
  have hout := rh_step2b_traction_jump_left hrho hC (-ν) hp1 hD' hεp hεstar hcub_pos
  refine ⟨hout, funext fun i ↦ ?_⟩
  rw [mulVec_neg, mulVec_neg, godunovMatAniso_def, kelvinChristoffel_neg,
    ← godunovMatAniso_def] at hout
  have hi := congr_fun hout i
  simp only [Pi.sub_apply, Pi.neg_apply] at hi ⊢; linear_combination -hi

/-! ### 3. Spectral Properties, Isotropic Coalescence, and HDG Hybridization -/

private theorem dotProduct_self_pos {x : Fin 3 → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

private theorem vecMulVec_mulVec_self {R : Type*} [CommRing R] (ν w : Fin 3 → R) :
    vecMulVec ν ν *ᵥ w = (ν ⬝ᵥ w) • ν := by
  ext i; simp [mulVec, dotProduct, vecMulVec_apply, Fin.sum_univ_three]; ring

/-- Symmetry of $M_{\mathrm{Gani}}(\boldsymbol{\nu})$ when $\mathbf{C} \in \mathcal{S}_4$. -/
theorem isSymm_godunovMatAniso {K : Type*} [Field K] (rho : K) {C : FourthOrderGen K}
    (hC : IsElasticSymm C) (ν : Fin 3 → K) (cp cs1 cs2 : K) :
    (godunovMatAniso rho C ν cp cs1 cs2).IsSymm := by
  set D := rho⁻¹ • kelvinChristoffel C ν + waveElemSymm2 cp cs1 cs2 • (1 : Matrix (Fin 3) (Fin 3) K)
  have hDsym : D.IsSymm := ((isSymm_kelvinChristoffel hC ν).smul rho⁻¹).add (isSymm_one.smul _)
  have hInvsym : D⁻¹.IsSymm := by rw [IsSymm, transpose_nonsing_inv, hDsym.eq]
  exact (isSymm_one.add (hInvsym.smul _)).smul _

/-- Evenness $M_{\mathrm{Gani}}(-\boldsymbol{\nu}) = M_{\mathrm{Gani}}(\boldsymbol{\nu})$. -/
@[simp] theorem godunovMatAniso_neg {K : Type*} [Field K] (rho : K) (C : FourthOrderGen K)
    (ν : Fin 3 → K) (cp cs1 cs2 : K) :
    godunovMatAniso rho C (-ν) cp cs1 cs2 = godunovMatAniso rho C ν cp cs1 cs2 := by
  rw [godunovMatAniso_def, kelvinChristoffel_neg, ← godunovMatAniso_def]

/-- Acoustic impedance eigenpairs of $M_{\mathrm{Gani}}(\boldsymbol{\nu})$. -/
theorem godunovMatAniso_mulVec_eigenvector {K : Type*} [Field K] {rho : K} (hrho : rho ≠ 0)
    (C : FourthOrderGen K) (ν : Fin 3 → K) {cp cs1 cs2 : K}
    (hp1 : waveElemSymm1 cp cs1 cs2 ≠ 0)
    (hD : IsUnit (rho⁻¹ • kelvinChristoffel C ν + waveElemSymm2 cp cs1 cs2 • 1))
    (k : Fin 3) {w : Fin 3 → K}
    (hw : kelvinChristoffel C ν *ᵥ w = (rho * (![cp, cs1, cs2] k) ^ 2) • w) :
    godunovMatAniso rho C ν cp cs1 cs2 *ᵥ w = (rho * ![cp, cs1, cs2] k) • w := by
  set ck := (![cp, cs1, cs2] : Fin 3 → K) k
  set D := rho⁻¹ • kelvinChristoffel C ν + waveElemSymm2 cp cs1 cs2 • (1 : Matrix (Fin 3) (Fin 3) K)
  set N := waveElemSymm1 cp cs1 cs2 • (rho⁻¹ • kelvinChristoffel C ν) +
    waveElemSymm3 cp cs1 cs2 • (1 : Matrix (Fin 3) (Fin 3) K)
  have hvieta : waveElemSymm1 cp cs1 cs2 * ck ^ 2 + waveElemSymm3 cp cs1 cs2 =
      ck * (ck ^ 2 + waveElemSymm2 cp cs1 cs2) := by
    fin_cases k <;> simp only [ck, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons, waveElemSymm1_def,
      waveElemSymm2_def, waveElemSymm3_def] <;> ring
  have hGw : (rho⁻¹ • kelvinChristoffel C ν) *ᵥ w = ck ^ 2 • w := by
    rw [smul_mulVec, hw, smul_smul, inv_mul_cancel_left₀ hrho]
  have hNw : N *ᵥ w = ck • (D *ᵥ w) := by
    dsimp only [N, D]
    rw [add_mulVec, smul_mulVec, hGw, smul_mulVec, one_mulVec, add_mulVec, hGw, smul_mulVec,
      one_mulVec, smul_add, smul_smul, smul_smul]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination w i * hvieta
  rw [(godunovMatAniso_eq_inv_mul rho C ν hp1 hD).1, smul_mulVec, ← mulVec_mulVec, hNw,
    mulVec_smul, mulVec_mulVec, Matrix.nonsing_inv_mul D ((isUnit_iff_isUnit_det D).mp hD),
    one_mulVec, smul_smul]

/-- Strict positive definiteness of $M_{\mathrm{Gani}}(\boldsymbol{\nu})$ for $\rho > 0$,
`IsHookePosDef C`, $\boldsymbol{\nu} \neq 0$, and $c_{q\mathrm{P}}, c_{q\mathrm{S}1},
c_{q\mathrm{S}2} > 0$. -/
theorem posDef_godunovMatAniso {rho cp cs1 cs2 : ℝ} (hrho : 0 < rho) (hcp : 0 < cp)
    (hcs1 : 0 < cs1) (hcs2 : 0 < cs2) {C : Elasticity.FourthOrderTensor (Fin 3)}
    (hC : IsHookePosDef C) {ν : Fin 3 → ℝ} (hν : ν ≠ 0) :
    (godunovMatAniso rho C ν cp cs1 cs2).PosDef := by
  have hsym : IsElasticSymm C := isElasticSymm_real_iff.mpr (isHookePosDef_def C ▸ hC).1
  have hp1 : 0 < waveElemSymm1 cp cs1 cs2 := by rw [waveElemSymm1_def]; positivity
  have hp2 : 0 < waveElemSymm2 cp cs1 cs2 := by rw [waveElemSymm2_def]; positivity
  have hp3 : 0 < waveElemSymm3 cp cs1 cs2 := by rw [waveElemSymm3_def]; positivity
  set G := rho⁻¹ • kelvinChristoffel C ν
  set D := G + waveElemSymm2 cp cs1 cs2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  set N := waveElemSymm1 cp cs1 cs2 • G + waveElemSymm3 cp cs1 cs2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  have hDpd : D.PosDef := posDef_kelvinChristoffel_shift hrho hp2.le hC hν
  have hdet : IsUnit D.det := (isUnit_iff_isUnit_det D).mp hDpd.isUnit
  have hKpd := (Matrix.posDef_iff_dotProduct_mulVec).mp (posDef_kelvinChristoffel hC hν)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isSymm_godunovMatAniso rho hsym ν cp cs1 cs2, fun x hx ↦ ?_⟩
  let y := D⁻¹ *ᵥ x
  have hDy : D *ᵥ y = x := by rw [mulVec_mulVec, Matrix.mul_nonsing_inv D hdet, one_mulVec]
  have hy : y ≠ 0 := fun h0 ↦ hx (by rw [← hDy, h0, mulVec_zero])
  rw [star_trivial, (godunovMatAniso_eq_inv_mul rho C ν hp1.ne' hDpd.isUnit).2, ← hDy,
    smul_mulVec, ← mulVec_mulVec (D *ᵥ y), mulVec_mulVec y, Matrix.nonsing_inv_mul D hdet,
    one_mulVec, dotProduct_smul, smul_eq_mul]
  have hquad : (D *ᵥ y) ⬝ᵥ (N *ᵥ y) = waveElemSymm1 cp cs1 cs2 * ((G *ᵥ y) ⬝ᵥ (G *ᵥ y)) +
      (waveElemSymm1 cp cs1 cs2 * waveElemSymm2 cp cs1 cs2 + waveElemSymm3 cp cs1 cs2) *
        (rho⁻¹ * (y ⬝ᵥ (kelvinChristoffel C ν *ᵥ y))) +
      (waveElemSymm2 cp cs1 cs2 * waveElemSymm3 cp cs1 cs2) * (y ⬝ᵥ y) := by
    simp only [D, N, G, add_mulVec, smul_mulVec, one_mulVec, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, dotProduct_comm (kelvinChristoffel C ν *ᵥ y) y, smul_eq_mul]
    ring
  rw [hquad]
  have hG2 : 0 ≤ (G *ᵥ y) ⬝ᵥ (G *ᵥ y) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hGy : 0 < y ⬝ᵥ (kelvinChristoffel C ν *ᵥ y) := by simpa using hKpd.2 hy
  have hyy : 0 < y ⬝ᵥ y := dotProduct_self_pos hy
  positivity

/-- Exact spectral square-root property $M_{\mathrm{Gani}}(\boldsymbol{\nu})^2 =
\rho \boldsymbol{\Gamma}(\boldsymbol{\nu})$ on any eigenbasis of
$\boldsymbol{\Gamma}(\boldsymbol{\nu})$. -/
theorem godunovMatAniso_sq_eq_smul_kelvinChristoffel {rho cp cs1 cs2 : ℝ} (hrho : rho ≠ 0)
    (C : Elasticity.FourthOrderTensor (Fin 3)) (ν : Fin 3 → ℝ)
    (hp1 : waveElemSymm1 cp cs1 cs2 ≠ 0)
    (hD : IsUnit (rho⁻¹ • kelvinChristoffel C ν + waveElemSymm2 cp cs1 cs2 • 1))
    {w : Fin 3 → (Fin 3 → ℝ)} (hw_li : LinearIndependent ℝ w)
    (hw : ∀ k : Fin 3, kelvinChristoffel C ν *ᵥ w k = (rho * (![cp, cs1, cs2] k) ^ 2) • w k) :
    (godunovMatAniso rho C ν cp cs1 cs2) ^ 2 = rho • kelvinChristoffel C ν := by
  let bw := basisOfLinearIndependentOfCardEqFinrank hw_li (by simp : Fintype.card (Fin 3) = _)
  have hact : ∀ k : Fin 3, (godunovMatAniso rho C ν cp cs1 cs2) ^ 2 *ᵥ bw k =
      (rho • kelvinChristoffel C ν) *ᵥ bw k := fun k ↦ by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank, sq, ← mulVec_mulVec,
      godunovMatAniso_mulVec_eigenvector hrho C ν hp1 hD k (hw k), mulVec_smul,
      godunovMatAniso_mulVec_eigenvector hrho C ν hp1 hD k (hw k), smul_mulVec, hw k, smul_smul,
      smul_smul]
    congr 1; ring
  exact Matrix.toLin'.injective (bw.ext fun k ↦ by simp only [toLin'_apply, hact k])

/-- Isotropic $3 \times 3$ Godunov stabilization matrix $M_{\mathrm{Giso}}(\boldsymbol{\nu})$. -/
def godunovMatIso {R : Type*} [CommRing R] (rho cp cs : R) (ν : Fin 3 → R) :
    Matrix (Fin 3) (Fin 3) R :=
  rho • (cs • (1 : Matrix (Fin 3) (Fin 3) R) + (cp - cs) • vecMulVec ν ν)
theorem godunovMatIso_def {R : Type*} [CommRing R] (rho cp cs : R) (ν : Fin 3 → R) :
    godunovMatIso rho cp cs ν =
      rho • (cs • (1 : Matrix (Fin 3) (Fin 3) R) + (cp - cs) • vecMulVec ν ν) := by rfl

/-- Kelvin–Christoffel representation of $M_{\mathrm{Giso}}(\boldsymbol{\nu})$ on unit normals. -/
theorem godunovMatIso_eq_kelvinChristoffel {lam mu rho cp cs : ℝ} (hrho : rho ≠ 0)
    (hcps : cp + cs ≠ 0) {ν : Fin 3 → ℝ} (hν : ν ⬝ᵥ ν = 1) (hmu : mu = rho * cs ^ 2)
    (hlam : lam + 2 * mu = rho * cp ^ 2) :
    godunovMatIso rho cp cs ν = (rho / (cp + cs)) • ((cp * cs) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
      rho⁻¹ • kelvinChristoffel (isoStiffnessTensor lam mu) ν) := by
  rw [kelvinChristoffel_iso_wavespeed hν hmu hlam, inv_smul_smul₀ hrho, godunovMatIso_def]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; field_simp [hcps]; ring

/-- Symmetry of $M_{\mathrm{Giso}}(\boldsymbol{\nu})$. -/
theorem isSymm_godunovMatIso {R : Type*} [CommRing R] (rho cp cs : R) (ν : Fin 3 → R) :
    (godunovMatIso rho cp cs ν).IsSymm := by
  have hP : (vecMulVec ν ν).IsSymm := by ext i j; simp [vecMulVec_apply, mul_comm]
  exact (Matrix.isSymm_one.smul cs |>.add (hP.smul (cp - cs))).smul rho

/-- Evenness $M_{\mathrm{Giso}}(-\boldsymbol{\nu}) = M_{\mathrm{Giso}}(\boldsymbol{\nu})$. -/
@[simp] theorem godunovMatIso_neg {R : Type*} [CommRing R] (rho cp cs : R) (ν : Fin 3 → R) :
    godunovMatIso rho cp cs (-ν) = godunovMatIso rho cp cs ν := by
  ext i j; simp [godunovMatIso_def, vecMulVec_apply]

/-- Longitudinal eigenpair $M_{\mathrm{Giso}}(\boldsymbol{\nu})\boldsymbol{\nu} =
(\rho c_{\mathrm{P}})\boldsymbol{\nu}$ on unit normals. -/
theorem godunovMatIso_mulVec_parallel {R : Type*} [CommRing R] (rho cp cs : R) {ν : Fin 3 → R}
    (hν : ν ⬝ᵥ ν = 1) : godunovMatIso rho cp cs ν *ᵥ ν = (rho * cp) • ν := by
  rw [godunovMatIso_def, smul_mulVec, add_mulVec, smul_mulVec, one_mulVec, smul_mulVec,
    vecMulVec_mulVec_self, hν, one_smul]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Shear eigenpairs $M_{\mathrm{Giso}}(\boldsymbol{\nu})\mathbf{w} = (\rho c_{\mathrm{S}})
\mathbf{w}$ for $\mathbf{w} \perp \boldsymbol{\nu}$. -/
theorem godunovMatIso_mulVec_perp {R : Type*} [CommRing R] (rho cp cs : R) {ν w : Fin 3 → R}
    (hw : ν ⬝ᵥ w = 0) : godunovMatIso rho cp cs ν *ᵥ w = (rho * cs) • w := by
  rw [godunovMatIso_def, smul_mulVec, add_mulVec, smul_mulVec, one_mulVec, smul_mulVec,
    vecMulVec_mulVec_self, hw, zero_smul, smul_zero, add_zero, smul_smul]

/-- Strict positive definiteness of $M_{\mathrm{Giso}}(\boldsymbol{\nu})$ on unit normals. -/
theorem posDef_godunovMatIso {rho cp cs : ℝ} (hrho : 0 < rho) (hcp : 0 < cp) (hcs : 0 < cs)
    {ν : Fin 3 → ℝ} (hν : ν ⬝ᵥ ν = 1) : (godunovMatIso rho cp cs ν).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isSymm_godunovMatIso rho cp cs ν, fun x hx ↦ ?_⟩
  let w := x - (ν ⬝ᵥ x) • ν
  have hw : ν ⬝ᵥ w = 0 := by simp [w, dotProduct_sub, dotProduct_smul, hν]
  have hx_eq : x = (ν ⬝ᵥ x) • ν + w := by simp [w]
  have hMx : godunovMatIso rho cp cs ν *ᵥ x =
      ((ν ⬝ᵥ x) * (rho * cp)) • ν + (rho * cs) • w := by
    conv_lhs => rw [hx_eq]
    rw [mulVec_add, mulVec_smul, godunovMatIso_mulVec_parallel rho cp cs hν,
      godunovMatIso_mulVec_perp rho cp cs hw, smul_smul]
  have hquad : x ⬝ᵥ (godunovMatIso rho cp cs ν *ᵥ x) =
      rho * (cp * (ν ⬝ᵥ x) ^ 2 + cs * (w ⬝ᵥ w)) := by
    rw [hMx]; conv_lhs => rw [hx_eq]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hν, hw,
      dotProduct_comm w ν, smul_eq_mul]; ring
  rw [star_trivial, hquad]
  have hww : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  by_cases hnx : ν ⬝ᵥ x = 0
  · have hww_pos := dotProduct_self_pos (show w ≠ 0 by simpa [w, hnx] using hx)
    rw [hnx]; positivity
  · have hnx2 : 0 < (ν ⬝ᵥ x) ^ 2 := sq_pos_of_ne_zero hnx
    positivity

/-- Spectral square-root identity $M_{\mathrm{Giso}}(\boldsymbol{\nu})^2 =
\rho \boldsymbol{\Gamma}_{\mathrm{iso}}(\boldsymbol{\nu})$ on unit normals. -/
theorem godunovMatIso_sq_eq_smul_kelvinChristoffel {lam mu rho cp cs : ℝ} {ν : Fin 3 → ℝ}
    (hν : ν ⬝ᵥ ν = 1) (hmu : mu = rho * cs ^ 2) (hlam : lam + 2 * mu = rho * cp ^ 2) :
    (godunovMatIso rho cp cs ν) ^ 2 =
      rho • kelvinChristoffel (isoStiffnessTensor lam mu) ν := by
  have hν' : ν 0 * ν 0 + ν 1 * ν 1 + ν 2 * ν 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using hν
  have hP2 : vecMulVec ν ν * vecMulVec ν ν = vecMulVec ν ν := by
    ext i j; simp only [Matrix.mul_apply, vecMulVec_apply, Fin.sum_univ_three]
    linear_combination ν i * ν j * hν'
  rw [kelvinChristoffel_iso_wavespeed hν hmu hlam, godunovMatIso_def, sq, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, hP2, smul_smul]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Wave-speed coalescence theorem: `godunovMatAniso` on an isotropic medium with coalescing
shear speeds $(c_{\mathrm{P}}, c_{\mathrm{S}}, c_{\mathrm{S}})$ recovers `godunovMatIso`. -/
theorem godunovMatAniso_iso_eq_godunovMatIso {lam mu rho cp cs : ℝ} (hrho : 0 < rho)
    (hcp : 0 < cp) (hcs : 0 < cs) (hmu : mu = rho * cs ^ 2) (hlam : lam + 2 * mu = rho * cp ^ 2)
    {ν : Fin 3 → ℝ} (hν : ν ⬝ᵥ ν = 1) :
    godunovMatAniso rho (isoStiffnessTensor lam mu) ν cp cs cs = godunovMatIso rho cp cs ν := by
  have hp1 : 0 < waveElemSymm1 cp cs cs := by rw [waveElemSymm1_def]; positivity
  have hp2 : 0 < waveElemSymm2 cp cs cs := by rw [waveElemSymm2_def]; positivity
  have hD_eq : rho⁻¹ • kelvinChristoffel (isoStiffnessTensor lam mu) ν +
      waveElemSymm2 cp cs cs • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
      godunovMatIso 1 (cp ^ 2 + waveElemSymm2 cp cs cs) (cs ^ 2 + waveElemSymm2 cp cs cs) ν := by
    rw [kelvinChristoffel_iso_wavespeed hν hmu hlam, inv_smul_smul₀ hrho.ne', godunovMatIso_def]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hD : IsUnit (rho⁻¹ • kelvinChristoffel (isoStiffnessTensor lam mu) ν +
      waveElemSymm2 cp cs cs • 1) := by
    rw [hD_eq]; exact (posDef_godunovMatIso zero_lt_one (by positivity) (by positivity) hν).isUnit
  refine Matrix.toLin'.injective (LinearMap.ext fun x ↦ ?_)
  let w := x - (ν ⬝ᵥ x) • ν
  have hw : ν ⬝ᵥ w = 0 := by simp [w, dotProduct_sub, dotProduct_smul, hν]
  have hx_eq : x = (ν ⬝ᵥ x) • ν + w := by simp [w]
  have hpar : godunovMatAniso rho (isoStiffnessTensor lam mu) ν cp cs cs *ᵥ ν =
      godunovMatIso rho cp cs ν *ᵥ ν := by
    rw [godunovMatAniso_mulVec_eigenvector hrho.ne' _ ν hp1.ne' hD 0
      (by simpa [hlam] using kelvinChristoffel_iso_mulVec_parallel lam mu hν),
      godunovMatIso_mulVec_parallel rho cp cs hν]; rfl
  have hperp : godunovMatAniso rho (isoStiffnessTensor lam mu) ν cp cs cs *ᵥ w =
      godunovMatIso rho cp cs ν *ᵥ w := by
    rw [godunovMatAniso_mulVec_eigenvector hrho.ne' _ ν hp1.ne' hD 1
      (by simpa [hmu] using kelvinChristoffel_iso_mulVec_perp lam mu hν hw),
      godunovMatIso_mulVec_perp rho cp cs hw]; rfl
  simp only [toLin'_apply]; conv_lhs => rw [hx_eq]
  conv_rhs => rw [hx_eq]
  rw [mulVec_add, mulVec_smul, hpar, hperp, ← mulVec_smul, ← mulVec_add]

/-- Sum of two symmetric positive-definite stabilization matrices is positive definite. -/
theorem posDef_add_godunovMat {M₁ M₂ : Matrix (Fin 3) (Fin 3) ℝ} (h₁ : M₁.PosDef)
    (h₂ : M₂.PosDef) : (M₁ + M₂).PosDef := by
  have hp₁ := posDef_iff_dotProduct_mulVec.mp h₁; have hp₂ := posDef_iff_dotProduct_mulVec.mp h₂
  exact posDef_iff_dotProduct_mulVec.mpr ⟨hp₁.1.add hp₂.1, fun x hx ↦ by
    rw [add_mulVec, dotProduct_add]; exact add_pos (hp₁.2 hx) (hp₂.2 hx)⟩

/-- Hybridized Godunov numerical traction $\widehat{\boldsymbol{\sigma}\boldsymbol{\nu}} =
\boldsymbol{\sigma}\boldsymbol{\nu} + M (\boldsymbol{\lambda}_{\mathbf{v}} - \mathbf{v})$. -/
def godunovHybridTraction {R : Type*} [CommRing R] (σν : Fin 3 → R) (M : Matrix (Fin 3) (Fin 3) R)
    (lamV v : Fin 3 → R) : Fin 3 → R := σν + M *ᵥ (lamV - v)
theorem godunovHybridTraction_def {R : Type*} [CommRing R] (σν : Fin 3 → R)
    (M : Matrix (Fin 3) (Fin 3) R) (lamV v : Fin 3 → R) :
    godunovHybridTraction σν M lamV v = σν + M *ᵥ (lamV - v) := by rfl

/-- Unique characterization of the single-valued hybridized interface velocity trace
$\boldsymbol{\lambda}_{\mathbf{v}}$ from numerical traction balance across $\mathsf{F}$. -/
theorem godunov_hybridized_trace_iff {K : Type*} [Field K]
    {M_minus M_plus : Matrix (Fin 3) (Fin 3) K} (hsum : IsUnit (M_minus + M_plus))
    (σνM σνP vM vP lamV : Fin 3 → K) :
    godunovHybridTraction σνM M_minus lamV vM + godunovHybridTraction σνP M_plus lamV vP = 0 ↔
      lamV = (M_minus + M_plus)⁻¹ *ᵥ (M_minus *ᵥ vM + M_plus *ᵥ vP - (σνM + σνP)) := by
  have hdet : IsUnit (M_minus + M_plus).det := (isUnit_iff_isUnit_det _).mp hsum
  rw [show godunovHybridTraction σνM M_minus lamV vM + godunovHybridTraction σνP M_plus lamV vP =
    (M_minus + M_plus) *ᵥ lamV - (M_minus *ᵥ vM + M_plus *ᵥ vP - (σνM + σνP)) by
      simp only [godunovHybridTraction_def, mulVec_sub, add_mulVec]; abel, sub_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]⟩
  simpa [mulVec_mulVec, nonsing_inv_mul _ hdet] using congrArg ((M_minus + M_plus)⁻¹ *ᵥ ·) h

/-- Time-harmonic scaled Godunov displacement stabilization
$\boldsymbol{\tau}_{\mathbf{u}\mathrm{G}}(\tau) = -\mathrm{i}\omega\tau M_{\mathrm{Godunov}}$. -/
def tauUGodunovScaled (ω τ : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (-(Complex.I * ↑ω * ↑τ)) • M.map Complex.ofReal
theorem tauUGodunovScaled_def (ω τ : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    tauUGodunovScaled ω τ M = (-(Complex.I * ↑ω * ↑τ)) • M.map Complex.ofReal := by rfl

/-- Unscaled ($\tau = 1$) time-harmonic Godunov displacement stabilization
$\boldsymbol{\tau}_{\mathbf{u}\mathrm{G}_1} = -\mathrm{i}\omega M_{\mathrm{Godunov}}$. -/
def tauUGodunovUnit (ω : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  tauUGodunovScaled ω 1 M
theorem tauUGodunovUnit_def (ω : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    tauUGodunovUnit ω M = tauUGodunovScaled ω 1 M := by rfl

/-- Complex symmetry of $\boldsymbol{\tau}_{\mathbf{u}\mathrm{G}}(\tau)$ when $M$ is symmetric. -/
theorem isSymm_tauUGodunovScaled (ω τ : ℝ) {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) :
    (tauUGodunovScaled ω τ M).IsSymm := by
  have hmap : (M.map Complex.ofReal).IsSymm := by ext i j; simp [transpose_apply, hM.apply i j]
  exact hmap.smul _

/-- Strict boundary dissipativity $-\mathrm{Im} (\bar{\mathbf{z}} \cdot
\boldsymbol{\tau}_{\mathbf{u}\mathrm{G}}(\tau)\mathbf{z}) > 0$ for $\omega, \tau > 0$, $M$ positive
definite, and $\mathbf{z} \in \mathbb{C}^3 \setminus \{0\}$. -/
theorem neg_im_quad_tauUGodunovScaled_pos {ω τ : ℝ} (hω : 0 < ω) (hτ : 0 < τ)
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.PosDef) {z : Fin 3 → ℂ} (hz : z ≠ 0) :
    0 < -(star z ⬝ᵥ (tauUGodunovScaled ω τ M *ᵥ z)).im := by
  have hp := posDef_iff_dotProduct_mulVec.mp hM
  have h10 : M 1 0 = M 0 1 := by simpa using congr_fun (congr_fun hp.1 0) 1
  have h20 : M 2 0 = M 0 2 := by simpa using congr_fun (congr_fun hp.1 0) 2
  have h21 : M 2 1 = M 1 2 := by simpa using congr_fun (congr_fun hp.1 1) 2
  let xr : Fin 3 → ℝ := fun i ↦ (z i).re; let xi : Fin 3 → ℝ := fun i ↦ (z i).im
  have him : -(star z ⬝ᵥ (tauUGodunovScaled ω τ M *ᵥ z)).im =
      ω * τ * (xr ⬝ᵥ (M *ᵥ xr) + xi ⬝ᵥ (M *ᵥ xi)) := by
    simp [tauUGodunovScaled_def, dotProduct, mulVec, Fin.sum_univ_three, xr, xi, h10, h20, h21]
    ring
  rw [him]
  have hnn : ∀ u : Fin 3 → ℝ, 0 ≤ u ⬝ᵥ (M *ᵥ u) := fun u ↦
    if h0 : u = 0 then by simp [h0] else (by simpa using hp.2 h0 : (0 : ℝ) < _).le
  have hsum_pos : 0 < xr ⬝ᵥ (M *ᵥ xr) + xi ⬝ᵥ (M *ᵥ xi) := by
    by_cases h0 : xr = 0
    · have hxi_ne : xi ≠ 0 := fun h1 ↦ hz (funext fun i ↦ Complex.ext (congr_fun h0 i)
        (congr_fun h1 i))
      linarith [show 0 < xi ⬝ᵥ (M *ᵥ xi) by simpa using hp.2 hxi_ne, hnn xr]
    · linarith [show 0 < xr ⬝ᵥ (M *ᵥ xr) by simpa using hp.2 h0, hnn xi]
  exact mul_pos (mul_pos hω hτ) hsum_pos

/-- Exact equivalence between velocity-form and displacement-form Godunov numerical tractions under
$\exp(-\mathrm{i}\omega t)$ convention $\mathbf{v} = -\mathrm{i}\omega \mathbf{u}$,
$\boldsymbol{\lambda}_{\mathbf{v}} = -\mathrm{i}\omega \boldsymbol{\lambda}_{\mathbf{u}}$. -/
theorem timeHarmonic_godunov_traction_eq (ω : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ)
    (σν u lamU : Fin 3 → ℂ) :
    godunovHybridTraction σν (M.map Complex.ofReal)
        ((-(Complex.I * ↑ω)) • lamU) ((-(Complex.I * ↑ω)) • u) =
      σν - tauUGodunovUnit ω M *ᵥ (u - lamU) := by
  rw [godunovHybridTraction_def, tauUGodunovUnit_def, tauUGodunovScaled_def, Complex.ofReal_one,
    mul_one, ← smul_sub, show lamU - u = -(u - lamU) by abel, smul_neg, mulVec_neg, mulVec_smul,
    smul_mulVec, ← sub_eq_add_neg]

end Papers.arxiv_2403_02862
