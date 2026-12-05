module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Viktor Mirjanić and Challenger Mishra, "Symbolic Approximations to Ricci-flat Metrics Via Extrinsic
Symmetries of Calabi-Yau Hypersurfaces", arXiv:2412.19778 (v1), https://arxiv.org/abs/2412.19778.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Geometry.Complex.ProjectiveSpace
public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerWirtinger
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Affine Fubini–Study Pullback Determinants and Integration Weights

Formalization of the affine Fubini–Study metric matrix, hypersurface pullback determinant
identities, and closed-form integration weights from Viktor Mirjanić and Challenger Mishra,
*"Symbolic Approximations to Ricci-flat Metrics Via Extrinsic Symmetries of Calabi-Yau
Hypersurfaces"* (`arXiv:2412.19778v1`):

## Source correspondence (`arXiv:2412.19778v1`)

1. **Affine Fubini–Study Hermitian matrices and Kähler form bridge** (`body.tex` §2.3):
   `rawFubiniStudyMatrix`, `normalizedFubiniStudyMatrix`, `kahlerMetricMatrix`,
   `rawFubiniStudyMatrix_isHermitian`, `rawFubiniStudyMatrix_posDef`,
   `hermMat_pullback_affineChart_fubiniStudyKahlerForm`,
   `kahlerMetricMatrix_pullback_affineChart_fubiniStudyKahlerForm`,
   `det_kahlerMetricMatrix_pullback_affineChart_fubiniStudyKahlerForm`,
   `kahlerMetricMatrix_realIDelDelBar`, `kahlerMetricMatrix_realIDelDelBar_symm`.
2. **Pullback Jacobian and Fubini–Study determinant identity** (`appendix.tex` §A.1, Lemma A.3,
   `\label{lemm:pullbacked_fs_det}`): `hypersurfacePullbackJacobian`,
   `hypersurfacePullbackJacobian_mul_conjTranspose_det`,
   `conjTranspose_mul_inv_mul_hypersurfacePullbackJacobian`, `pullbacked_fs_det_general`,
   `pullbacked_fs_det`, `pullbacked_fs_det_eq_grad_sum`.
3. **Integration weights identity and $\sigma$-measure** (`body.tex` §3.3.1, Theorem 3.4,
   `\label{thm:closed_form_w}`, `\label{eq:sigma_measure}`, and Theorem A.4):
   `integrationWeight`, `sigmaMeasure`, `closed_form_w`, `closed_form_w_scaled`.

## Formalization notes

Two typographical misprints appear in the proof of Lemma A.3 (`appendix.tex:44,59`): line 44
prints `+` instead of `-` before the rank-one projector term, and line 59 prints
`(1 + ‖z‖²)^{n - 1}` instead of `(1 + ‖z‖²)^n`. Both are corrected in the formalized proofs.
-/

@[expose] public section
noncomputable section

open Finset Matrix Set Topology
open scoped ComplexConjugate ComplexOrder ContDiff Manifold Matrix Topology

namespace Papers.arxiv_2412_19778

/-! ### Part 1: Affine Fubini–Study Hermitian Matrices & Kähler Form Bridge -/

section AffineFubiniStudy

/-- The raw affine Fubini–Study Hermitian metric matrix
`g_FS(z) = (1 + ‖z‖²)⁻¹ I - (1 + ‖z‖²)⁻² (z† ⊗ z)` on `Fin n → ℂ`. -/
def rawFubiniStudyMatrix {n : ℕ} (z : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ((1 / (TauCeti.fsR2 z : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ)) -
    ((1 / (TauCeti.fsR2 z : ℂ) ^ 2) • Matrix.vecMulVec (star z) z)

/-- Definitional unfolding of `rawFubiniStudyMatrix`. -/
theorem rawFubiniStudyMatrix_def {n : ℕ} (z : Fin n → ℂ) :
    rawFubiniStudyMatrix z =
      ((1 / (TauCeti.fsR2 z : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ)) -
        ((1 / (TauCeti.fsR2 z : ℂ) ^ 2) • Matrix.vecMulVec (star z) z) := rfl

/-- Entrywise formula for `rawFubiniStudyMatrix`. -/
@[simp, grind =]
theorem rawFubiniStudyMatrix_apply {n : ℕ} (z : Fin n → ℂ) (a b : Fin n) :
    rawFubiniStudyMatrix z a b =
      (1 / (TauCeti.fsR2 z : ℂ)) * (if a = b then 1 else 0) -
        (1 / (TauCeti.fsR2 z : ℂ) ^ 2) * (star (z a) * z b) := by
  simp [rawFubiniStudyMatrix_def, Matrix.one_apply, Matrix.vecMulVec_apply]

/-- The `π`-normalized affine Fubini–Study metric matrix `g_FS^{(π)}(z) = π⁻¹ g_FS(z)`. -/
def normalizedFubiniStudyMatrix {n : ℕ} (z : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ((Real.pi : ℂ)⁻¹) • rawFubiniStudyMatrix z

/-- Definitional unfolding of `normalizedFubiniStudyMatrix`. -/
theorem normalizedFubiniStudyMatrix_def {n : ℕ} (z : Fin n → ℂ) :
    normalizedFubiniStudyMatrix z = ((Real.pi : ℂ)⁻¹) • rawFubiniStudyMatrix z := rfl

/-- Entrywise formula for `normalizedFubiniStudyMatrix`. -/
@[simp, grind =]
theorem normalizedFubiniStudyMatrix_apply {n : ℕ} (z : Fin n → ℂ) (a b : Fin n) :
    normalizedFubiniStudyMatrix z a b = (Real.pi : ℂ)⁻¹ * rawFubiniStudyMatrix z a b := rfl

/-- The Hermitian metric matrix `g_α(z) = (1/2) hermMat α z` associated to a smooth real `2`-form
`α` on an open subset `U ⊆ Fin n → ℂ`. -/
def kahlerMetricMatrix {n : ℕ} {U : TopologicalSpace.Opens (Fin n → ℂ)}
    (α : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U) (z : U) : Matrix (Fin n) (Fin n) ℂ :=
  (2 : ℂ)⁻¹ • TauCeti.hermMat α z

/-- Definitional unfolding of `kahlerMetricMatrix`. -/
theorem kahlerMetricMatrix_def {n : ℕ} {U : TopologicalSpace.Opens (Fin n → ℂ)}
    (α : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U) (z : U) :
    kahlerMetricMatrix α z = (2 : ℂ)⁻¹ • TauCeti.hermMat α z := rfl

/-- Entrywise formula for `kahlerMetricMatrix`. -/
@[simp, grind =]
theorem kahlerMetricMatrix_apply {n : ℕ} {U : TopologicalSpace.Opens (Fin n → ℂ)}
    (α : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U) (z : U) (a b : Fin n) :
    kahlerMetricMatrix α z a b = (2 : ℂ)⁻¹ * TauCeti.hermMat α z a b := rfl

/-- `rawFubiniStudyMatrix z` is Hermitian for every `z : Fin n → ℂ`. -/
theorem rawFubiniStudyMatrix_isHermitian {n : ℕ} (z : Fin n → ℂ) :
    (rawFubiniStudyMatrix z).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, rawFubiniStudyMatrix_apply, star_sub, star_mul',
    star_div₀, star_one, star_pow, Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
  by_cases hab : a = b
  · subst hab; simp [mul_comm]
  · simp [hab, Ne.symm hab, mul_comm]

/-- `rawFubiniStudyMatrix z` is positive definite for every `z : Fin n → ℂ`. -/
theorem rawFubiniStudyMatrix_posDef {n : ℕ} (z : Fin n → ℂ) :
    (rawFubiniStudyMatrix z).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (rawFubiniStudyMatrix_isHermitian z) fun v hv ↦ ?_
  have hr : 0 < TauCeti.fsR2 z := TauCeti.fsR2_pos z
  have hquad : star v ⬝ᵥ (rawFubiniStudyMatrix z *ᵥ v) =
      (2 : ℂ)⁻¹ * TauCeti.fsHerm z (star v) (star v) := by
    rw [rawFubiniStudyMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul, TauCeti.fsHerm_def]
    have hv1 : star v ⬝ᵥ v = TauCeti.fsHinner (star v) (star v) := by
      simp [dotProduct, TauCeti.fsHinner_def]
    have hv2 : star v ⬝ᵥ (Matrix.vecMulVec (star z) z *ᵥ v) =
        TauCeti.fsHinner (star v) z * TauCeti.fsHinner z (star v) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
        TauCeti.fsHinner_def, RCLike.star_def, starRingEnd_self_apply]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hv1, hv2]
    simp only [smul_eq_mul]
    ring
  have hre : (star v ⬝ᵥ (rawFubiniStudyMatrix z *ᵥ v)).re =
      (2 : ℝ)⁻¹ * TauCeti.fsMetric z (star v) (star v) := by
    rw [hquad, TauCeti.fsMetric_def]
    simp [Complex.mul_re]
  have him : (star v ⬝ᵥ (rawFubiniStudyMatrix z *ᵥ v)).im = 0 := by
    have hherm_im : (TauCeti.fsHerm z (star v) (star v)).im = 0 :=
      Complex.conj_eq_iff_im.mp (TauCeti.conj_fsHerm z (star v) (star v))
    rw [hquad]
    simp [Complex.mul_im, hherm_im]
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  have hsum_pos : 0 < ∑ k : Fin n, ‖star v k‖ ^ 2 :=
    Finset.sum_pos' (fun k _ ↦ sq_nonneg _)
      ⟨j, Finset.mem_univ j, sq_pos_of_pos (norm_pos_iff.mpr (by simpa using hj))⟩
  have hmet_pos : 0 < TauCeti.fsMetric z (star v) (star v) :=
    lt_of_lt_of_le (mul_pos (div_pos two_pos (sq_pos_of_pos hr)) hsum_pos)
      (TauCeti.fsMetric_self_ge z (star v))
  rw [RCLike.pos_iff]
  simp only [RCLike.re_to_complex, RCLike.im_to_complex]
  exact ⟨by rw [hre]; positivity, him⟩

/-- On the `i`-th affine chart `(affineChart i).symm : (Fin n → ℂ) → ℙ ℂ (Fin (n + 1) → ℂ)`
restricted to `⊤ : Opens (Fin n → ℂ)`, the `TauCeti.hermMat` matrix of the pulled-back
Fubini–Study Kähler form equals `(2 : ℂ) • (rawFubiniStudyMatrix z.1)ᵀ` (reflecting the
index-ordering convention `g_{a b̄} = ∂_a ∂_{b̄} K` in `rawFubiniStudyMatrix` versus
`(hermMat α)_{a b} = 2 ∂_{ā} ∂_b K` in `TauCeti.hermMat`). -/
theorem hermMat_pullback_affineChart_fubiniStudyKahlerForm {n : ℕ} (i : Fin (n + 1))
    (z : (⊤ : TopologicalSpace.Opens (Fin n → ℂ))) :
    TauCeti.hermMat
        (TauCeti.SmoothForm.mpullback
          ((Projectivization.affineChart (K := ℂ) i).symm ∘ Subtype.val)
          ((TauCeti.contMDiff_affineChart_symm_real i ∞).comp contMDiff_subtype_val)
          (TauCeti.fubiniStudyKahlerForm n)) z =
      (2 : ℂ) • (rawFubiniStudyMatrix z.1)ᵀ := by
  let U : TopologicalSpace.Opens (Fin n → ℂ) := ⊤
  let ω₀ : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) (Fin n → ℂ) :=
    TauCeti.SmoothForm.mpullback (Projectivization.affineChart (K := ℂ) i).symm
      (TauCeti.contMDiff_affineChart_symm_real i ∞) (TauCeti.fubiniStudyKahlerForm n)
  have hpull :
      TauCeti.SmoothForm.mpullback
        ((Projectivization.affineChart (K := ℂ) i).symm ∘ (Subtype.val : U → Fin n → ℂ))
        ((TauCeti.contMDiff_affineChart_symm_real i ∞).comp contMDiff_subtype_val)
        (TauCeti.fubiniStudyKahlerForm n) =
      TauCeti.SmoothForm.mpullback (Subtype.val : U → Fin n → ℂ) contMDiff_subtype_val ω₀ :=
    (TauCeti.SmoothForm.mpullback_mpullback (Subtype.val : U → Fin n → ℂ)
      (Projectivization.affineChart (K := ℂ) i).symm contMDiff_subtype_val
      (TauCeti.contMDiff_affineChart_symm_real i ∞) (TauCeti.fubiniStudyKahlerForm n)).symm
  have heval (u v : TangentSpace 𝓘(ℝ, Fin n → ℂ) z) :
      (TauCeti.SmoothForm.mpullback
        ((Projectivization.affineChart (K := ℂ) i).symm ∘ (Subtype.val : U → Fin n → ℂ))
        ((TauCeti.contMDiff_affineChart_symm_real i ∞).comp contMDiff_subtype_val)
        (TauCeti.fubiniStudyKahlerForm n)).eval₂ z u v =
        -(TauCeti.fsHerm z.1 u v).im := by
    rw [hpull, TauCeti.SmoothForm.eval₂_mpullback]
    simp only [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
      TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
    exact TauCeti.mpullback_affineChart_symm_fubiniStudyKahlerForm_eval₂ i z.1 u v
  ext a b
  rw [TauCeti.hermMat_apply, heval (TauCeti.stdReVec a) (TauCeti.stdImVec b),
    heval (TauCeti.stdReVec a) (TauCeti.stdReVec b), ← TauCeti.I_smul_stdReVec b,
    TauCeti.fsHerm_smul_right, Complex.conj_I]
  set w : ℂ := TauCeti.fsHerm z.1 (TauCeti.stdReVec a) (TauCeti.stdReVec b)
  have hconj : ((-((-Complex.I * w).im) : ℝ) : ℂ) + Complex.I * ((-w.im : ℝ) : ℂ) = conj w := by
    apply Complex.ext <;> simp [Complex.mul_im]
  rw [hconj, TauCeti.conj_fsHerm]
  have hba : TauCeti.fsHinner (TauCeti.stdReVec b) (TauCeti.stdReVec a) =
      if b = a then 1 else 0 := by
    rw [TauCeti.fsHinner_def, Finset.sum_eq_single b]
    · by_cases h : b = a <;> simp [TauCeti.stdReVec_apply, h]
    · intro k _ hk; simp [TauCeti.stdReVec_apply, hk]
    · intro h; exact (h (Finset.mem_univ b)).elim
  have hbz : TauCeti.fsHinner (TauCeti.stdReVec b) z.1 = star (z.1 b) := by
    rw [TauCeti.fsHinner_def, Finset.sum_eq_single b]
    · simp [TauCeti.stdReVec_apply]
    · intro k _ hk; simp [TauCeti.stdReVec_apply, hk]
    · intro h; exact (h (Finset.mem_univ b)).elim
  have hza : TauCeti.fsHinner z.1 (TauCeti.stdReVec a) = z.1 a := by
    rw [TauCeti.fsHinner_def, Finset.sum_eq_single a]
    · simp [TauCeti.stdReVec_apply]
    · intro k _ hk; simp [TauCeti.stdReVec_apply, hk]
    · intro h; exact (h (Finset.mem_univ a)).elim
  simp only [TauCeti.fsHerm_def, hba, hbz, hza, Matrix.smul_apply, Matrix.transpose_apply,
    rawFubiniStudyMatrix_apply, smul_eq_mul, div_eq_mul_inv]
  ring

/-- The `kahlerMetricMatrix` of the pulled-back Fubini–Study Kähler form on the `i`-th affine
chart equals `(rawFubiniStudyMatrix z.1)ᵀ`. -/
theorem kahlerMetricMatrix_pullback_affineChart_fubiniStudyKahlerForm {n : ℕ} (i : Fin (n + 1))
    (z : (⊤ : TopologicalSpace.Opens (Fin n → ℂ))) :
    kahlerMetricMatrix
        (TauCeti.SmoothForm.mpullback
          ((Projectivization.affineChart (K := ℂ) i).symm ∘ Subtype.val)
          ((TauCeti.contMDiff_affineChart_symm_real i ∞).comp contMDiff_subtype_val)
          (TauCeti.fubiniStudyKahlerForm n)) z =
      (rawFubiniStudyMatrix z.1)ᵀ := by
  rw [kahlerMetricMatrix_def, hermMat_pullback_affineChart_fubiniStudyKahlerForm, smul_smul]
  norm_num

/-- The determinant of `kahlerMetricMatrix` for the pulled-back Fubini–Study Kähler form on any
standard affine chart equals `(rawFubiniStudyMatrix z.1).det`. -/
theorem det_kahlerMetricMatrix_pullback_affineChart_fubiniStudyKahlerForm {n : ℕ}
    (i : Fin (n + 1))
    (z : (⊤ : TopologicalSpace.Opens (Fin n → ℂ))) :
    (kahlerMetricMatrix
        (TauCeti.SmoothForm.mpullback
          ((Projectivization.affineChart (K := ℂ) i).symm ∘ Subtype.val)
          ((TauCeti.contMDiff_affineChart_symm_real i ∞).comp contMDiff_subtype_val)
          (TauCeti.fubiniStudyKahlerForm n)) z).det =
      (rawFubiniStudyMatrix z.1).det := by
  rw [kahlerMetricMatrix_pullback_affineChart_fubiniStudyKahlerForm, Matrix.det_transpose]

/-- For a smooth real potential `φ` on `U ⊆ Fin n → ℂ`, the `(a, b)` entry of
`kahlerMetricMatrix (realIDelDelBar φ) z` equals `∂_{ā} ∂_b φ(z)`. -/
theorem kahlerMetricMatrix_realIDelDelBar {n : ℕ} {U : TopologicalSpace.Opens (Fin n → ℂ)}
    (φ : C^∞⟮𝓘(ℝ, Fin n → ℂ), U; 𝓘(ℝ, ℝ), ℝ⟯) (z : U) (a b : Fin n) :
    kahlerMetricMatrix (TauCeti.realIDelDelBar (Fin n → ℂ) φ) z a b =
      TauCeti.wirtDelBar
        (fun w ↦ TauCeti.wirtDel (fun u ↦ (TauCeti.extZero (F := ℝ) (φ : U → ℝ) u : ℂ)) w b)
        z.1 a := by
  rw [kahlerMetricMatrix_apply, TauCeti.hermMat_realIDelDelBar, ← mul_assoc]
  norm_num

/-- Schwarz-commuted form of `kahlerMetricMatrix_realIDelDelBar`: the `(a, b)` entry of
`kahlerMetricMatrix (realIDelDelBar φ) z` also equals `∂_b ∂_{ā} φ(z)`. -/
theorem kahlerMetricMatrix_realIDelDelBar_symm {n : ℕ} {U : TopologicalSpace.Opens (Fin n → ℂ)}
    (φ : C^∞⟮𝓘(ℝ, Fin n → ℂ), U; 𝓘(ℝ, ℝ), ℝ⟯) (z : U) (a b : Fin n) :
    kahlerMetricMatrix (TauCeti.realIDelDelBar (Fin n → ℂ) φ) z a b =
      TauCeti.wirtDel
        (fun w ↦ TauCeti.wirtDelBar (fun u ↦ (TauCeti.extZero (F := ℝ) (φ : U → ℝ) u : ℂ)) w a)
        z.1 b := by
  have hφ : ContDiffAt ℝ 2 (TauCeti.extZero (F := ℝ) (φ : U → ℝ)) z.1 :=
    TauCeti.contDiffAt_extZero_of_contMDiffAt ((φ.contMDiff.of_le (by simp)).contMDiffAt)
  have hφC : ContDiffAt ℝ 2 (fun u ↦ (TauCeti.extZero (F := ℝ) (φ : U → ℝ) u : ℂ)) z.1 :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z.1 hφ
  rw [kahlerMetricMatrix_realIDelDelBar, TauCeti.wirtDelBar_wirtDel_comm hφC a b]

end AffineFubiniStudy

/-! ### Part 2: Pullback Jacobian & Fubini–Study Determinant Identity -/

section PullbackDeterminant

/-- The `d × (d + 1)` hypersurface pullback Jacobian matrix `J` on the affine patch `Z₀ = 1`
where the last coordinate is eliminated via `Q(1, z_1, …, z_{d+1}) = 0`:
rows `0 ≤ i < d` have `1` in column `i`, `-u_{i+1} / u_{d+1}` in column `d`, and `0` elsewhere. -/
def hypersurfacePullbackJacobian {d : ℕ} (grad : Fin (d + 1) → ℂ) :
    Matrix (Fin d) (Fin (d + 1)) ℂ :=
  Matrix.of fun i k ↦
    Fin.lastCases (-grad (Fin.castSucc i) / grad (Fin.last d))
      (fun j ↦ if i = j then 1 else 0) k

/-- Definitional unfolding of `hypersurfacePullbackJacobian`. -/
theorem hypersurfacePullbackJacobian_def {d : ℕ} (grad : Fin (d + 1) → ℂ) :
    hypersurfacePullbackJacobian grad =
      Matrix.of fun i k ↦
        Fin.lastCases (-grad (Fin.castSucc i) / grad (Fin.last d))
          (fun j ↦ if i = j then 1 else 0) k := rfl

/-- Entries of `hypersurfacePullbackJacobian grad` in the first `d` columns. -/
@[simp, grind =]
theorem hypersurfacePullbackJacobian_apply_castSucc {d : ℕ} (grad : Fin (d + 1) → ℂ)
    (i j : Fin d) :
    hypersurfacePullbackJacobian grad i (Fin.castSucc j) = if i = j then 1 else 0 := by
  simp [hypersurfacePullbackJacobian_def]

/-- Entries of `hypersurfacePullbackJacobian grad` in the final column `Fin.last d`. -/
@[simp, grind =]
theorem hypersurfacePullbackJacobian_apply_last {d : ℕ} (grad : Fin (d + 1) → ℂ) (i : Fin d) :
    hypersurfacePullbackJacobian grad i (Fin.last d) =
      -grad (Fin.castSucc i) / grad (Fin.last d) := by
  simp [hypersurfacePullbackJacobian_def]

private lemma hypersurfacePullbackJacobian_mul_conjTranspose_eq {d : ℕ}
    (grad : Fin (d + 1) → ℂ) :
    hypersurfacePullbackJacobian grad * (hypersurfacePullbackJacobian grad)ᴴ =
      (1 : Matrix (Fin d) (Fin d) ℂ) +
        (((‖grad (Fin.last d)‖ ^ 2 : ℝ) : ℂ)⁻¹) •
          Matrix.vecMulVec (fun i : Fin d ↦ grad (Fin.castSucc i))
            (star (fun i : Fin d ↦ grad (Fin.castSucc i))) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  have hsum :
      (∑ l : Fin d, hypersurfacePullbackJacobian grad i (Fin.castSucc l) *
        (hypersurfacePullbackJacobian grad)ᴴ (Fin.castSucc l) j) =
        if i = j then 1 else 0 := by
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.conjTranspose_apply, hypersurfacePullbackJacobian_apply_castSucc,
        ↓reduceIte, one_mul]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · intro l _ hl
      simp [hypersurfacePullbackJacobian_apply_castSucc, Ne.symm hl]
    · intro h; exact (h (Finset.mem_univ i)).elim
  rw [hsum]
  simp only [Matrix.conjTranspose_apply, hypersurfacePullbackJacobian_apply_last,
    Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    smul_eq_mul, star_div₀, star_neg]
  congr 1
  have hnorm : grad (Fin.last d) * star (grad (Fin.last d)) =
      ((‖grad (Fin.last d)‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [div_mul_div_comm, neg_mul_neg, hnorm, div_eq_inv_mul]

/-- Determinant of `J * Jᴴ` for the hypersurface pullback Jacobian `J`:
`det(J Jᴴ) = (∑ k, ‖grad k‖²) / ‖grad (Fin.last d)‖²`. -/
theorem hypersurfacePullbackJacobian_mul_conjTranspose_det {d : ℕ} {grad : Fin (d + 1) → ℂ}
    (hlast : grad (Fin.last d) ≠ 0) :
    (hypersurfacePullbackJacobian grad * (hypersurfacePullbackJacobian grad)ᴴ).det =
      (∑ k : Fin (d + 1), ‖grad k‖ ^ 2 : ℂ) / (‖grad (Fin.last d)‖ ^ 2 : ℂ) := by
  let uInit : Fin d → ℂ := fun i ↦ grad (Fin.castSucc i)
  let c : ℂ := ((‖grad (Fin.last d)‖ ^ 2 : ℝ) : ℂ)⁻¹
  have hc_smul : c • Matrix.vecMulVec uInit (star uInit) =
      Matrix.vecMulVec (c • uInit) (star uInit) := by
    ext i j; simp [Matrix.vecMulVec_apply, mul_assoc]
  rw [hypersurfacePullbackJacobian_mul_conjTranspose_eq, hc_smul,
    Matrix.det_add_vecMulVec isUnit_one (c • uInit) (star uInit)]
  simp only [Matrix.det_one, one_mul, inv_one, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have hdot : star uInit ⬝ᵥ uInit = ∑ i : Fin d, (‖grad (Fin.castSucc i)‖ ^ 2 : ℂ) := by
    simp only [dotProduct, Pi.star_apply, uInit]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hlast_ne : (‖grad (Fin.last d)‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hlast)
  have hlast_sq_ne : (‖grad (Fin.last d)‖ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hlast_ne
  rw [hdot, Fin.sum_univ_castSucc]
  dsimp only [c]
  rw [Complex.ofReal_pow]
  field_simp [hlast_sq_ne]
  exact add_comm _ _

/-- Orthogonal projection identity for the hypersurface pullback Jacobian `J`:
`Jᴴ * (J * Jᴴ)⁻¹ * J = I - (1 / ∑ k, ‖grad k‖²) • (grad ⊗ grad†)`. -/
theorem conjTranspose_mul_inv_mul_hypersurfacePullbackJacobian {d : ℕ}
    {grad : Fin (d + 1) → ℂ} (hlast : grad (Fin.last d) ≠ 0) :
    (hypersurfacePullbackJacobian grad)ᴴ *
        (hypersurfacePullbackJacobian grad * (hypersurfacePullbackJacobian grad)ᴴ)⁻¹ *
        hypersurfacePullbackJacobian grad =
      1 - ((1 / (∑ k : Fin (d + 1), ‖grad k‖ ^ 2 : ℂ)) • Matrix.vecMulVec grad (star grad)) := by
  let uInit : Fin d → ℂ := fun i ↦ grad (Fin.castSucc i)
  let L : ℂ := ((‖grad (Fin.last d)‖ ^ 2 : ℝ) : ℂ)
  let SInit : ℂ := ((∑ i : Fin d, ‖grad (Fin.castSucc i)‖ ^ 2 : ℝ) : ℂ)
  let S : ℂ := ((∑ k : Fin (d + 1), ‖grad k‖ ^ 2 : ℝ) : ℂ)
  have hL_pos : 0 < ‖grad (Fin.last d)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hlast)
  have hSInit_nonneg : 0 ≤ ∑ i : Fin d, ‖grad (Fin.castSucc i)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS_eq : S = SInit + L := by
    dsimp only [S, SInit, L]
    rw [Fin.sum_univ_castSucc, Complex.ofReal_add]
  have hL_ne : L ≠ 0 := Complex.ofReal_ne_zero.mpr hL_pos.ne'
  have hS_ne : S ≠ 0 := Complex.ofReal_ne_zero.mpr (by
    rw [Fin.sum_univ_castSucc]; linarith)
  have hSL_ne : SInit + L ≠ 0 := hS_eq ▸ hS_ne
  have hdot : star uInit ⬝ᵥ uInit = SInit := by
    simp only [dotProduct, Pi.star_apply, uInit, SInit, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hdenom : 1 + L⁻¹ * (star uInit ⬝ᵥ ((1 : Matrix (Fin d) (Fin d) ℂ)⁻¹ *ᵥ uInit)) ≠ 0 := by
    rw [inv_one, Matrix.one_mulVec, hdot]
    have heq : 1 + L⁻¹ * SInit = S / L := by
      rw [hS_eq]; field_simp [hL_ne]; ring
    rw [heq]
    exact div_ne_zero hS_ne hL_ne
  have hinv :
      (hypersurfacePullbackJacobian grad * (hypersurfacePullbackJacobian grad)ᴴ)⁻¹ =
        (1 : Matrix (Fin d) (Fin d) ℂ) - S⁻¹ • Matrix.vecMulVec uInit (star uInit) := by
    rw [hypersurfacePullbackJacobian_mul_conjTranspose_eq]
    have hsm := Matrix.sherman_morrison_inv_add_smul_vecMulVec isUnit_one L⁻¹ hdenom
    have hcoeff : L⁻¹ / (1 + L⁻¹ * (star uInit ⬝ᵥ ((1 : Matrix (Fin d) (Fin d) ℂ)⁻¹ *ᵥ uInit))) =
        S⁻¹ := by
      rw [inv_one, Matrix.one_mulVec, hdot, hS_eq]
      field_simp [hL_ne, hSL_ne]
      rw [add_comm SInit L, div_self (by rw [add_comm]; exact hSL_ne)]
    rw [hsm, hcoeff, inv_one, Matrix.one_mulVec, Matrix.vecMul_one]
  have hL_prod : grad (Fin.last d) * star (grad (Fin.last d)) = L := by
    dsimp only [L]
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have h1_sub : (1 : ℂ) - S⁻¹ * SInit = L / S := by
    rw [hS_eq]; field_simp [hSL_ne]; ring
  have hJM_cast (i₀ j : Fin d) :
      ((hypersurfacePullbackJacobian grad)ᴴ *
          (hypersurfacePullbackJacobian grad * (hypersurfacePullbackJacobian grad)ᴴ)⁻¹)
        (Fin.castSucc i₀) j =
        (if i₀ = j then 1 else 0) -
          S⁻¹ * grad (Fin.castSucc i₀) * star (grad (Fin.castSucc j)) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i₀]
    · simp only [Matrix.conjTranspose_apply, hypersurfacePullbackJacobian_apply_castSucc,
        ↓reduceIte, star_one, one_mul, hinv, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, uInit, smul_eq_mul, mul_assoc]
    · intro i _ hi
      simp [Matrix.conjTranspose_apply, hypersurfacePullbackJacobian_apply_castSucc, hi]
    · intro h; exact (h (Finset.mem_univ i₀)).elim
  have hJM_last (j : Fin d) :
      ((hypersurfacePullbackJacobian grad)ᴴ *
          (hypersurfacePullbackJacobian grad * (hypersurfacePullbackJacobian grad)ᴴ)⁻¹)
        (Fin.last d) j =
        -S⁻¹ * grad (Fin.last d) * star (grad (Fin.castSucc j)) := by
    rw [Matrix.mul_apply]
    have hterm (i : Fin d) :
        (hypersurfacePullbackJacobian grad)ᴴ (Fin.last d) i *
            (hypersurfacePullbackJacobian grad * (hypersurfacePullbackJacobian grad)ᴴ)⁻¹ i j =
          (-star (grad (Fin.last d))⁻¹) *
            (star (grad (Fin.castSucc i)) * (if i = j then 1 else 0) -
              S⁻¹ * (star (grad (Fin.castSucc i)) * grad (Fin.castSucc i)) *
                star (grad (Fin.castSucc j))) := by
      simp only [Matrix.conjTranspose_apply, hypersurfacePullbackJacobian_apply_last, star_div₀,
        star_neg, star_inv₀, hinv, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, uInit, smul_eq_mul]
      ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have h1 : (∑ i : Fin d, star (grad (Fin.castSucc i)) * (if i = j then (1 : ℂ) else 0)) =
        star (grad (Fin.castSucc j)) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact (h (Finset.mem_univ j)).elim
    have h2 : (∑ i : Fin d, S⁻¹ * (star (grad (Fin.castSucc i)) * grad (Fin.castSucc i)) *
        star (grad (Fin.castSucc j))) = S⁻¹ * SInit * star (grad (Fin.castSucc j)) := by
      have hf : ∀ i : Fin d, S⁻¹ * (star (grad (Fin.castSucc i)) * grad (Fin.castSucc i)) *
          star (grad (Fin.castSucc j)) =
          (S⁻¹ * star (grad (Fin.castSucc j))) *
            (star (grad (Fin.castSucc i)) * grad (Fin.castSucc i)) := fun i ↦ by ring
      simp_rw [hf, ← Finset.mul_sum]
      rw [← hdot]
      simp [dotProduct, uInit, mul_left_comm, mul_comm]
    rw [h1, h2]
    have hstar_ne : star (grad (Fin.last d)) ≠ 0 := star_ne_zero.mpr hlast
    have hL_div : L / star (grad (Fin.last d)) = grad (Fin.last d) := by
      rw [← hL_prod, mul_div_cancel_right₀ _ hstar_ne]
    calc (-star (grad (Fin.last d))⁻¹) *
          (star (grad (Fin.castSucc j)) - S⁻¹ * SInit * star (grad (Fin.castSucc j)))
        = (-star (grad (Fin.last d))⁻¹) * star (grad (Fin.castSucc j)) * (1 - S⁻¹ * SInit) := by
          ring
      _ = (-star (grad (Fin.last d))⁻¹) * star (grad (Fin.castSucc j)) * (L / S) := by
          rw [h1_sub]
      _ = -S⁻¹ * (L / star (grad (Fin.last d))) * star (grad (Fin.castSucc j)) := by
          simp only [star_inv₀]; ring
      _ = -S⁻¹ * grad (Fin.last d) * star (grad (Fin.castSucc j)) := by rw [hL_div]
  have hS_cast : (∑ k : Fin (d + 1), (‖grad k‖ : ℂ) ^ 2) = S := by
    simp [S, Complex.ofReal_sum, Complex.ofReal_pow]
  ext a b
  rw [Matrix.mul_apply]
  induction b using Fin.lastCases with
  | last =>
    have hL_div2 : L / grad (Fin.last d) = star (grad (Fin.last d)) := by
      rw [← hL_prod, mul_div_cancel_left₀ _ hlast]
    induction a using Fin.lastCases with
    | last =>
      have hterm (j : Fin d) :
          ((hypersurfacePullbackJacobian grad)ᴴ *
              (hypersurfacePullbackJacobian grad * (hypersurfacePullbackJacobian grad)ᴴ)⁻¹)
            (Fin.last d) j * hypersurfacePullbackJacobian grad j (Fin.last d) =
            (S⁻¹ / grad (Fin.last d)) * grad (Fin.last d) *
              (star (grad (Fin.castSucc j)) * grad (Fin.castSucc j)) := by
        rw [hJM_last j, hypersurfacePullbackJacobian_apply_last]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hsum : (∑ j : Fin d, star (grad (Fin.castSucc j)) * grad (Fin.castSucc j)) = SInit := by
        simpa [dotProduct, uInit] using hdot
      rw [hsum]
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, smul_eq_mul, hS_cast]
      calc (S⁻¹ / grad (Fin.last d)) * grad (Fin.last d) * SInit
          = S⁻¹ * SInit := by field_simp [hlast]
        _ = 1 - L / S := by rw [hS_eq]; field_simp [hSL_ne]; ring
        _ = 1 - 1 / S * (grad (Fin.last d) * star (grad (Fin.last d))) := by
          rw [hL_prod]; ring
    | cast i₀ =>
      have hterm (j : Fin d) :
          ((hypersurfacePullbackJacobian grad)ᴴ *
              (hypersurfacePullbackJacobian grad * (hypersurfacePullbackJacobian grad)ᴴ)⁻¹)
            (Fin.castSucc i₀) j * hypersurfacePullbackJacobian grad j (Fin.last d) =
            -(grad (Fin.castSucc i₀) / grad (Fin.last d)) * (if i₀ = j then 1 else 0) +
              (S⁻¹ * grad (Fin.castSucc i₀) / grad (Fin.last d)) *
                (star (grad (Fin.castSucc j)) * grad (Fin.castSucc j)) := by
        rw [hJM_cast i₀ j, hypersurfacePullbackJacobian_apply_last]
        by_cases hij : i₀ = j <;> simp [hij, eq_comm] <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 : (∑ j : Fin d, if i₀ = j then (1 : ℂ) else 0) = 1 := by
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro j _ hj; simp [hj.symm]
        · intro h; exact (h (Finset.mem_univ i₀)).elim
      have hsum : (∑ j : Fin d, star (grad (Fin.castSucc j)) * grad (Fin.castSucc j)) = SInit := by
        simpa [dotProduct, uInit] using hdot
      rw [h1, hsum]
      simp only [Matrix.sub_apply, Matrix.one_apply, Fin.castSucc_ne_last, ↓reduceIte, zero_sub,
        Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, hS_cast]
      calc -(grad (Fin.castSucc i₀) / grad (Fin.last d)) * 1 +
            S⁻¹ * grad (Fin.castSucc i₀) / grad (Fin.last d) * SInit
          = -(grad (Fin.castSucc i₀) / grad (Fin.last d)) * (1 - S⁻¹ * SInit) := by ring
        _ = -(grad (Fin.castSucc i₀) / grad (Fin.last d)) * (L / S) := by rw [h1_sub]
        _ = -S⁻¹ * grad (Fin.castSucc i₀) * (L / grad (Fin.last d)) := by ring
        _ = -(1 / S * (grad (Fin.castSucc i₀) * star (grad (Fin.last d)))) := by
          rw [hL_div2]; ring
  | cast j₀ =>
    rw [Finset.sum_eq_single j₀]
    · simp only [hypersurfacePullbackJacobian_apply_castSucc, ↓reduceIte, mul_one]
      induction a using Fin.lastCases with
      | last =>
        rw [hJM_last j₀]
        simp only [Matrix.sub_apply, Matrix.one_apply, (Fin.castSucc_ne_last j₀).symm, ↓reduceIte,
          zero_sub, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, hS_cast]
        ring
      | cast i₀ =>
        rw [hJM_cast i₀ j₀]
        simp only [Matrix.sub_apply, Matrix.one_apply, Fin.castSucc_inj, Matrix.smul_apply,
          Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, hS_cast]
        ring
    · intro j _ hj
      simp [hypersurfacePullbackJacobian_apply_castSucc, hj]
    · intro h; exact (h (Finset.mem_univ j₀)).elim

/-- General algebraic form of the pulled-back Fubini–Study determinant on the patch `Z₀ = 1`
before substituting Euler's homogeneous polynomial identity:
`det(J g_FS(z) Jᴴ) = (∑ k, ‖grad k‖² + ‖z ⬝ᵥ grad‖²) / (‖grad (Fin.last d)‖² * (1+‖z‖²)^(d+1))`.
-/
theorem pullbacked_fs_det_general {d : ℕ} {grad : Fin (d + 1) → ℂ}
    (hlast : grad (Fin.last d) ≠ 0) (z : Fin (d + 1) → ℂ) :
    (hypersurfacePullbackJacobian grad * rawFubiniStudyMatrix z *
        (hypersurfacePullbackJacobian grad)ᴴ).det =
      (((∑ k : Fin (d + 1), ‖grad k‖ ^ 2) + ‖z ⬝ᵥ grad‖ ^ 2 : ℝ) : ℂ) /
        ((‖grad (Fin.last d)‖ ^ 2 : ℂ) * ((TauCeti.fsR2 z : ℂ) ^ (d + 1))) := by
  let J := hypersurfacePullbackJacobian grad
  let r : ℂ := (TauCeti.fsR2 z : ℂ)
  let L : ℂ := ((‖grad (Fin.last d)‖ ^ 2 : ℝ) : ℂ)
  let S : ℂ := ((∑ k : Fin (d + 1), ‖grad k‖ ^ 2 : ℝ) : ℂ)
  have hr_ne : r ≠ 0 := Complex.ofReal_ne_zero.mpr (TauCeti.fsR2_ne_zero z)
  have hL_pos : 0 < ‖grad (Fin.last d)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hlast)
  have hS_pos : 0 < ∑ k : Fin (d + 1), ‖grad k‖ ^ 2 := by
    rw [Fin.sum_univ_castSucc]
    linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin d)))
      (fun i _ ↦ sq_nonneg ‖grad (Fin.castSucc i)‖)]
  have hL_ne : L ≠ 0 := Complex.ofReal_ne_zero.mpr hL_pos.ne'
  have hS_ne : S ≠ 0 := Complex.ofReal_ne_zero.mpr hS_pos.ne'
  have hmat :
      J * rawFubiniStudyMatrix z * Jᴴ =
        r⁻¹ • (J * Jᴴ + Matrix.vecMulVec ((-r⁻¹) • (J *ᵥ star z)) (star (J *ᵥ star z))) := by
    ext i j
    simp only [rawFubiniStudyMatrix_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, one_div]
    have hquad_ij :
        (J * Matrix.vecMulVec (star z) z * Jᴴ) i j =
          (J *ᵥ star z) i * star ((J *ᵥ star z) j) := by
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
        Matrix.mulVec, dotProduct, Pi.star_apply, Finset.sum_mul, Finset.mul_sum, star_sum,
        star_mul', star_star]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    rw [hquad_ij]
    ring
  have hJJ_det : (J * Jᴴ).det = S / L := by
    simpa [J, S, L, Complex.ofReal_sum, Complex.ofReal_pow] using
      hypersurfacePullbackJacobian_mul_conjTranspose_det hlast
  have hJJ_unit : IsUnit (J * Jᴴ) := by
    rw [Matrix.isUnit_iff_isUnit_det, hJJ_det, isUnit_iff_ne_zero]
    exact div_ne_zero hS_ne hL_ne
  have hdet1 :
      (J * rawFubiniStudyMatrix z * Jᴴ).det =
        (r⁻¹) ^ d * (S / L) *
          (1 - r⁻¹ * (star (J *ᵥ star z) ⬝ᵥ ((J * Jᴴ)⁻¹ *ᵥ (J *ᵥ star z)))) := by
    rw [hmat, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_add_vecMulVec hJJ_unit ((-r⁻¹) • (J *ᵥ star z)) (star (J *ᵥ star z)), hJJ_det]
    simp only [smul_eq_mul, Matrix.mulVec_smul, dotProduct_smul]
    ring
  have hquad_eq :
      star (J *ᵥ star z) ⬝ᵥ ((J * Jᴴ)⁻¹ *ᵥ (J *ᵥ star z)) =
        z ⬝ᵥ ((Jᴴ * (J * Jᴴ)⁻¹ * J) *ᵥ star z) := by
    rw [Matrix.star_mulVec, star_star, ← Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hproj :
      Jᴴ * (J * Jᴴ)⁻¹ * J =
        1 - (S⁻¹ • Matrix.vecMulVec grad (star grad)) := by
    simpa [J, S, Complex.ofReal_sum, Complex.ofReal_pow] using
      conjTranspose_mul_inv_mul_hypersurfacePullbackJacobian hlast
  have hz_star : z ⬝ᵥ star z = r - 1 := by
    have hr_def : r = 1 + ∑ k : Fin (d + 1), ((‖z k‖ ^ 2 : ℝ) : ℂ) := by
      simp [r, TauCeti.fsR2_def, Complex.ofReal_add, Complex.ofReal_sum]
    rw [hr_def]
    simp only [dotProduct, Pi.star_apply, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hz_grad :
      z ⬝ᵥ ((S⁻¹ • Matrix.vecMulVec grad (star grad)) *ᵥ star z) =
        S⁻¹ * ((‖z ⬝ᵥ grad‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm : (z ⬝ᵥ grad) * star (z ⬝ᵥ grad) = ((‖z ⬝ᵥ grad‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [← hnorm]
    simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      smul_eq_mul, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
    symm
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    symm
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [hdet1, hquad_eq, hproj, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
    hz_star, hz_grad]
  have hS_cast : ((∑ k : Fin (d + 1), ‖grad k‖ ^ 2 : ℝ) : ℂ) = S := rfl
  have hL_cast : (‖grad (Fin.last d)‖ ^ 2 : ℂ) = L := by
    dsimp only [L]; rw [Complex.ofReal_pow]
  rw [Complex.ofReal_add, hS_cast, hL_cast]
  change (r⁻¹) ^ d * (S / L) * (1 - r⁻¹ * (r - 1 - S⁻¹ * ((‖z ⬝ᵥ grad‖ ^ 2 : ℝ) : ℂ))) =
    (S + ((‖z ⬝ᵥ grad‖ ^ 2 : ℝ) : ℂ)) / (L * r ^ (d + 1))
  have h1 : 1 - r⁻¹ * (r - 1 - S⁻¹ * ((‖z ⬝ᵥ grad‖ ^ 2 : ℝ) : ℂ)) =
      r⁻¹ * (S + ((‖z ⬝ᵥ grad‖ ^ 2 : ℝ) : ℂ)) / S := by
    field_simp [hr_ne, hS_ne]
    ring
  rw [h1]
  have hrpow : (r⁻¹) ^ d * r⁻¹ = (r ^ (d + 1))⁻¹ := by
    rw [pow_succ, mul_inv, inv_pow]
  calc (r⁻¹) ^ d * (S / L) * (r⁻¹ * (S + ((‖z ⬝ᵥ grad‖ ^ 2 : ℝ) : ℂ)) / S)
      = ((r⁻¹) ^ d * r⁻¹) * (S / S) * ((S + ((‖z ⬝ᵥ grad‖ ^ 2 : ℝ) : ℂ)) / L) := by ring
    _ = (r ^ (d + 1))⁻¹ * 1 * ((S + ((‖z ⬝ᵥ grad‖ ^ 2 : ℝ) : ℂ)) / L) := by
        rw [hrpow, div_self hS_ne]
    _ = (S + ((‖z ⬝ᵥ grad‖ ^ 2 : ℝ) : ℂ)) / (L * r ^ (d + 1)) := by ring

/-- **Pullback of Fubini–Study Determinant Identity**: for a homogeneous polynomial `Q` of
degree `d + 2` on `ℂ^{d + 2}` and `Z = (1, z_1, …, z_{d + 1})` with `Q(Z) = 0` and
`∂Q/∂Z_{d + 1}(Z) ≠ 0`,
`det(J g_FS(z) Jᴴ) = (‖u₀‖² + ∑ k, ‖grad k‖²) / (‖grad (Fin.last d)‖² * (1 + ‖z‖²)^(d + 1))`. -/
theorem pullbacked_fs_det {d : ℕ} {Q : MvPolynomial (Fin (d + 2)) ℂ}
    (hQ : Q.IsHomogeneous (d + 2)) (z : Fin (d + 1) → ℂ)
    (hZ : MvPolynomial.eval (Fin.cons 1 z) Q = 0)
    (hlast : MvPolynomial.eval (Fin.cons 1 z) (MvPolynomial.pderiv (Fin.last d).succ Q) ≠ 0) :
    let Z : Fin (d + 2) → ℂ := Fin.cons 1 z
    let u₀ : ℂ := MvPolynomial.eval Z (MvPolynomial.pderiv 0 Q)
    let grad : Fin (d + 1) → ℂ := fun k ↦ MvPolynomial.eval Z (MvPolynomial.pderiv k.succ Q)
    (hypersurfacePullbackJacobian grad * rawFubiniStudyMatrix z *
        (hypersurfacePullbackJacobian grad)ᴴ).det =
      ((‖u₀‖ ^ 2 + ∑ k : Fin (d + 1), ‖grad k‖ ^ 2 : ℝ) : ℂ) /
        ((‖grad (Fin.last d)‖ ^ 2 : ℂ) * ((TauCeti.fsR2 z : ℂ) ^ (d + 1))) := by
  intro Z u₀ grad
  have heuler := congrArg (MvPolynomial.eval Z) hQ.sum_X_mul_pderiv
  rw [map_sum, Fin.sum_univ_succ, map_nsmul, hZ, smul_zero] at heuler
  simp only [map_mul, MvPolynomial.eval_X, Z, Fin.cons_zero, Fin.cons_succ, one_mul] at heuler
  have hdot : z ⬝ᵥ grad = -u₀ := eq_neg_of_add_eq_zero_right heuler
  rw [pullbacked_fs_det_general hlast z, hdot, norm_neg, add_comm]

/-- Equivalent form of `pullbacked_fs_det` writing the numerator directly as the full ambient
squared gradient norm `∑ j : Fin (d + 2), ‖∂Q/∂Z_j(Z)‖²`. -/
theorem pullbacked_fs_det_eq_grad_sum {d : ℕ} {Q : MvPolynomial (Fin (d + 2)) ℂ}
    (hQ : Q.IsHomogeneous (d + 2)) (z : Fin (d + 1) → ℂ)
    (hZ : MvPolynomial.eval (Fin.cons 1 z) Q = 0)
    (hlast : MvPolynomial.eval (Fin.cons 1 z) (MvPolynomial.pderiv (Fin.last d).succ Q) ≠ 0) :
    (hypersurfacePullbackJacobian
          (fun k : Fin (d + 1) ↦
            MvPolynomial.eval (Fin.cons 1 z) (MvPolynomial.pderiv k.succ Q)) *
        rawFubiniStudyMatrix z *
        (hypersurfacePullbackJacobian
          (fun k : Fin (d + 1) ↦
            MvPolynomial.eval (Fin.cons 1 z) (MvPolynomial.pderiv k.succ Q)))ᴴ).det =
      ((∑ j : Fin (d + 2),
          ‖MvPolynomial.eval (Fin.cons 1 z) (MvPolynomial.pderiv j Q)‖ ^ 2 : ℝ) : ℂ) /
        ((‖MvPolynomial.eval (Fin.cons 1 z)
            (MvPolynomial.pderiv (Fin.last d).succ Q)‖ ^ 2 : ℂ) *
          ((TauCeti.fsR2 z : ℂ) ^ (d + 1))) := by
  have h1 := pullbacked_fs_det hQ z hZ hlast
  dsimp only at h1
  have hsum :
      ‖MvPolynomial.eval (Fin.cons 1 z) (MvPolynomial.pderiv 0 Q)‖ ^ 2 +
          ∑ k : Fin (d + 1), ‖MvPolynomial.eval (Fin.cons 1 z) (MvPolynomial.pderiv k.succ Q)‖ ^ 2 =
        ∑ j : Fin (d + 2), ‖MvPolynomial.eval (Fin.cons 1 z) (MvPolynomial.pderiv j Q)‖ ^ 2 :=
    (Fin.sum_univ_succ fun j ↦
      ‖MvPolynomial.eval (Fin.cons 1 z) (MvPolynomial.pderiv j Q)‖ ^ 2).symm
  rw [h1, hsum]

end PullbackDeterminant

/-! ### Part 3: Integration Weights Identity & $\sigma$-Measure -/

section IntegrationWeights

/-- Local coordinate ratio `w = det(g_fl) / det(ι* g_FS)` defining the integration weight
of a Calabi–Yau hypersurface metric. -/
def integrationWeight (detFlat detFS : ℝ) : ℝ :=
  detFlat / detFS

/-- Definitional unfolding of `integrationWeight`. -/
theorem integrationWeight_def (detFlat detFS : ℝ) :
    integrationWeight detFlat detFS = detFlat / detFS := rfl

/-- Pointwise Monge–Ampère residual (`σ`-measure) `L_σ = |1 - det(ĝ) / det(g_fl)|`. -/
def sigmaMeasure (detHat detFlat : ℝ) : ℝ :=
  |1 - detHat / detFlat|

/-- Definitional unfolding of `sigmaMeasure`. -/
theorem sigmaMeasure_def (detHat detFlat : ℝ) :
    sigmaMeasure detHat detFlat = |1 - detHat / detFlat| := rfl

/-- The `σ`-measure is everywhere non-negative. -/
theorem sigmaMeasure_nonneg (detHat detFlat : ℝ) :
    0 ≤ sigmaMeasure detHat detFlat :=
  abs_nonneg _

/-- When `det(ĝ) = det(g_fl) ≠ 0`, the `σ`-measure vanishes identically. -/
theorem sigmaMeasure_self {detFlat : ℝ} (h : detFlat ≠ 0) :
    sigmaMeasure detFlat detFlat = 0 := by
  simp [sigmaMeasure_def, div_self h]

private lemma real_div_pow_re (G L R : ℝ) (n : ℕ) :
    ((G : ℂ) / (((L : ℝ) ^ 2 : ℂ) * ((R : ℂ) ^ n))).re = G / (L ^ 2 * R ^ n) := by
  have hcast :
      ((G : ℂ) / (((L : ℝ) ^ 2 : ℂ) * ((R : ℂ) ^ n))) =
        ((G / (L ^ 2 * R ^ n) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow]
  rw [hcast, Complex.ofReal_re]

private lemma integrationWeight_ratio_aux {G L R detFS detFlat : ℝ} {n : ℕ}
    (hL : 0 < L) (hR : 0 < R) (hLG : L ≤ G)
    (hdetFS : detFS = G / (L * R ^ n)) (hdetFlat : detFlat = 1 / L) :
    integrationWeight detFlat detFS = R ^ n / G := by
  have hG : 0 < G := lt_of_lt_of_le hL hLG
  rw [integrationWeight_def, hdetFlat, hdetFS]
  field_simp [hL.ne', hR.ne', hG.ne']

/-- **Integration Weights Identity**: on a Calabi–Yau hypersurface `{Q = 0} ⊆ ℙ^{d + 1}` with
`Q` homogeneous of degree `d + 2`, the ratio `w = det(g_fl) / det(ι* g_FS)` equals
`‖Z‖^{2(d + 1)} / ‖∇Q(Z)‖²`. -/
theorem closed_form_w {d : ℕ} {Q : MvPolynomial (Fin (d + 2)) ℂ}
    (hQ : Q.IsHomogeneous (d + 2)) (z : Fin (d + 1) → ℂ)
    (hZ : MvPolynomial.eval (Fin.cons 1 z) Q = 0)
    (hlast : MvPolynomial.eval (Fin.cons 1 z) (MvPolynomial.pderiv (Fin.last d).succ Q) ≠ 0) :
    let grad := fun k : Fin (d + 1) ↦
      MvPolynomial.eval (Fin.cons 1 z) (MvPolynomial.pderiv k.succ Q)
    let J := hypersurfacePullbackJacobian grad
    integrationWeight
        (1 / ‖MvPolynomial.eval (Fin.cons 1 z) (MvPolynomial.pderiv (Fin.last d).succ Q)‖ ^ 2)
        (J * rawFubiniStudyMatrix z * Jᴴ).det.re =
      (∑ j : Fin (d + 2), ‖(Fin.cons 1 z : Fin (d + 2) → ℂ) j‖ ^ 2) ^ (d + 1) /
        (∑ j : Fin (d + 2), ‖MvPolynomial.eval (Fin.cons 1 z) (MvPolynomial.pderiv j Q)‖ ^ 2) := by
  intro grad J
  have hdetC := pullbacked_fs_det_eq_grad_sum hQ z hZ hlast
  have hdetFS_val :
      (J * rawFubiniStudyMatrix z * Jᴴ).det.re =
        (∑ j : Fin (d + 2), ‖MvPolynomial.eval (Fin.cons 1 z) (MvPolynomial.pderiv j Q)‖ ^ 2) /
          (‖MvPolynomial.eval (Fin.cons 1 z) (MvPolynomial.pderiv (Fin.last d).succ Q)‖ ^ 2 *
            (TauCeti.fsR2 z) ^ (d + 1)) := by
    change (hypersurfacePullbackJacobian _ * rawFubiniStudyMatrix z *
      (hypersurfacePullbackJacobian _)ᴴ).det.re = _
    rw [hdetC, real_div_pow_re]
  have hZ_norm :
      (∑ j : Fin (d + 2), ‖(Fin.cons 1 z : Fin (d + 2) → ℂ) j‖ ^ 2) = TauCeti.fsR2 z := by
    rw [Fin.sum_univ_succ]
    simp [TauCeti.fsR2_def]
  have hle :
      ‖MvPolynomial.eval (Fin.cons 1 z) (MvPolynomial.pderiv (Fin.last d).succ Q)‖ ^ 2 ≤
        ∑ j : Fin (d + 2), ‖MvPolynomial.eval (Fin.cons 1 z) (MvPolynomial.pderiv j Q)‖ ^ 2 :=
    Finset.single_le_sum
      (f := fun j : Fin (d + 2) ↦ ‖MvPolynomial.eval (Fin.cons 1 z) (MvPolynomial.pderiv j Q)‖ ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ (Fin.last d).succ)
  rw [hZ_norm]
  exact integrationWeight_ratio_aux (sq_pos_of_pos (norm_pos_iff.mpr hlast)) (TauCeti.fsR2_pos z)
    hle hdetFS_val rfl

/-- Scaled version of `closed_form_w` when `det(g_fl) = κ / ‖∂Q/∂Z_{d + 1}(Z)‖²` for an
arbitrary normalization constant `κ : ℝ`. -/
theorem closed_form_w_scaled {d : ℕ} {Q : MvPolynomial (Fin (d + 2)) ℂ}
    (hQ : Q.IsHomogeneous (d + 2)) (z : Fin (d + 1) → ℂ)
    (hZ : MvPolynomial.eval (Fin.cons 1 z) Q = 0)
    (hlast : MvPolynomial.eval (Fin.cons 1 z) (MvPolynomial.pderiv (Fin.last d).succ Q) ≠ 0)
    (κ : ℝ) :
    let grad := fun k : Fin (d + 1) ↦
      MvPolynomial.eval (Fin.cons 1 z) (MvPolynomial.pderiv k.succ Q)
    let J := hypersurfacePullbackJacobian grad
    integrationWeight
        (κ / ‖MvPolynomial.eval (Fin.cons 1 z) (MvPolynomial.pderiv (Fin.last d).succ Q)‖ ^ 2)
        (J * rawFubiniStudyMatrix z * Jᴴ).det.re =
      κ * ((∑ j : Fin (d + 2), ‖(Fin.cons 1 z : Fin (d + 2) → ℂ) j‖ ^ 2) ^ (d + 1) /
        (∑ j : Fin (d + 2), ‖MvPolynomial.eval (Fin.cons 1 z) (MvPolynomial.pderiv j Q)‖ ^ 2)) := by
  intro grad J
  have h1 := closed_form_w hQ z hZ hlast
  dsimp only at h1
  rw [integrationWeight_def] at h1 ⊢
  rw [← h1]
  ring

/-- Counterexample refuting two algebraic misprints in the pullback-determinant derivation:
(1) for `grad = ![3, 3]`, replacing `-` by `+` in
`Jᴴ * (1 ± (‖grad 1‖² + ‖grad 0‖²)⁻¹ • Matrix.vecMulVec uInit (star uInit)) * J`
fails to equal `1 - (∑ k, ‖grad k‖²)⁻¹ • Matrix.vecMulVec grad (star grad)` (at the `(0, 0)`
entry); and (2) for every nonzero `z : Fin 2 → ℂ`, `(TauCeti.fsR2 z : ℂ) ^ 1 ≠`
`(TauCeti.fsR2 z : ℂ) ^ 2` (exponent `n - 1 = 1` vs `n = 2`). -/
theorem not_pullbacked_fs_det_proof_typos :
    let grad : Fin 2 → ℂ := ![3, 3]
    let uInit : Fin 1 → ℂ := fun i ↦ grad (Fin.castSucc i)
    let J := hypersurfacePullbackJacobian grad
    (Jᴴ * (1 + ((‖grad (Fin.last 1)‖ ^ 2 + ‖grad (Fin.castSucc 0)‖ ^ 2 : ℝ) : ℂ)⁻¹ •
        Matrix.vecMulVec uInit (star uInit)) * J ≠
      1 - ((1 / (∑ k : Fin 2, ‖grad k‖ ^ 2 : ℂ)) • Matrix.vecMulVec grad (star grad))) ∧
    ∀ z : Fin 2 → ℂ, z ≠ 0 →
      (TauCeti.fsR2 z : ℂ) ^ 1 ≠ (TauCeti.fsR2 z : ℂ) ^ 2 := by
  intro grad uInit J
  refine ⟨?_, ?_⟩
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have hJ00 : hypersurfacePullbackJacobian grad 0 0 = 1 :=
      by simpa using hypersurfacePullbackJacobian_apply_castSucc grad 0 0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_one,
      Fin.sum_univ_two, Fin.isValue, J, hJ00, grad, uInit, ↓reduceIte, Pi.star_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at h00
    have h3 : ‖(3 : ℂ)‖ = 3 := by
      have : (3 : ℂ) = ((3 : ℝ) : ℂ) := by norm_num
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    rw [h3] at h00
    norm_num at h00
  · intro z hz heq
    have hr : 1 < TauCeti.fsR2 z := by
      rw [TauCeti.fsR2_def]
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hz
      have hpos : 0 < ∑ i : Fin 2, ‖z i‖ ^ 2 :=
        Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
          ⟨k, Finset.mem_univ k, sq_pos_of_pos (norm_pos_iff.mpr hk)⟩
      linarith
    have hr_real : TauCeti.fsR2 z = (TauCeti.fsR2 z) ^ 2 := by
      have h1 : ((TauCeti.fsR2 z : ℝ) : ℂ) = (((TauCeti.fsR2 z) ^ 2 : ℝ) : ℂ) := by
        simpa [pow_one, Complex.ofReal_pow] using heq
      exact Complex.ofReal_injective h1
    nlinarith

end IntegrationWeights


end Papers.arxiv_2412_19778
